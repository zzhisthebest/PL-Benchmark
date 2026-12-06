From diris.lambdabar Require Import definitions.
From Stdlib Require Import Eqdep_dec Classical_Prop.


Definition msplit (Σ Σ1 Σ2 : gmap nat type) := Σ = Σ1 ∪ Σ2 ∧ Σ1 ##ₘ Σ2.

Inductive rtyped : env -> gmap nat type -> expr -> type -> Prop :=
  | RVal Γ Σ v t :
    env_unr Γ -> vtyped Σ v t -> rtyped Γ Σ (Val v) t
  | RVar Γ x t :
    env_var Γ x t -> rtyped Γ ∅ (Var x) t
  | RFun Γ Γ' Σ x e t1 t2 l :
    env_bind Γ' x t1 Γ ->
    (l = Unr -> env_unr Γ ∧ Σ = ∅) ->
    rtyped Γ' Σ e t2 ->
    rtyped Γ Σ (Fun x e) (FunT l t1 t2)
  | RApp Γ Γ1 Γ2 Σ Σ1 Σ2 e1 e2 t1 t2 l :
    env_split Γ Γ1 Γ2 -> msplit Σ Σ1 Σ2 ->
    rtyped Γ1 Σ1 e1 (FunT l t1 t2) ->
    rtyped Γ2 Σ2 e2 t1 ->
    rtyped Γ Σ (App e1 e2) t2
  | RUnit Γ :
    env_unr Γ -> rtyped Γ ∅ Unit UnitT
  | RPair Γ Γ1 Γ2 Σ Σ1 Σ2 e1 e2 t1 t2 :
    env_split Γ Γ1 Γ2 -> msplit Σ Σ1 Σ2 ->
    rtyped Γ1 Σ1 e1 t1 ->
    rtyped Γ2 Σ2 e2 t2 ->
    rtyped Γ Σ (Pair e1 e2) (PairT t1 t2)
  | RLetPair Γ Γ1 Γ2 Σ Σ1 Σ2 e1 e2 t1 t2 t :
    env_split Γ Γ1 Γ2 -> msplit Σ Σ1 Σ2 ->
    rtyped Γ1 Σ1 e1 (PairT t1 t2) ->
    rtyped Γ2 Σ2 e2 (FunT Lin t1 (FunT Lin t2 t)) ->
    rtyped Γ Σ (LetPair e1 e2) t
  | RSum Γ Σ n (ts : fin n -> type) i e :
    rtyped Γ Σ e (ts i) ->
    rtyped Γ Σ (Sum i e) (SumT n ts)
  | RMatch n Γ Γ1 Γ2 Σ Σ1 Σ2 t (ts : fin n -> type) es e :
    env_split Γ Γ1 Γ2 -> msplit Σ Σ1 Σ2 ->
    (n = 0 -> env_unr Γ2 ∧ Σ2 = ∅) ->
    rtyped Γ1 Σ1 e (SumT n ts) ->
    (∀ i, rtyped Γ2 Σ2 (es i) (FunT Lin (ts i) t)) ->
    rtyped Γ Σ (MatchSum n e es) t
  | RFork Γ Σ e t1 t2 :
    rtyped Γ Σ e (FunT Lin (FunT Lin t2 t1) UnitT) ->
    rtyped Γ Σ (Fork e) (FunT Lin t1 t2)
with vtyped : gmap nat type -> val -> type -> Prop :=
  | VFun Σ x e t1 t2 l :
    (l = Unr -> Σ = ∅) ->
    rtyped {[ x := t1 ]} Σ e t2 ->
    vtyped Σ (FunV x e) (FunT l t1 t2)
  | VUnit : vtyped ∅ UnitV UnitT
  | VPair Σ Σ1 Σ2 v1 v2 t1 t2 :
    msplit Σ Σ1 Σ2 ->
    vtyped Σ1 v1 t1 -> vtyped Σ2 v2 t2 ->
    vtyped Σ (PairV v1 v2) (PairT t1 t2)
  | VSum Σ n (ts : fin n -> type) (i : fin n) v :
    vtyped Σ v (ts i) -> vtyped Σ (SumV i v) (SumT n ts)
  | VBar n t1 t2 :
    vtyped {[ n := FunT Lin t1 t2 ]} (BarrierV n) (FunT Lin t1 t2).

Lemma SumT_inj n ts ts' : SumT n ts = SumT n ts' -> ts = ts'.
Proof.
  intros H. injection H as H. apply inj_pair2_eq_dec in H; [done|].
  intros ??; apply Nat.eq_dec.
Qed.

Lemma unr_inv t : unr t ->
  match t with
  | FunT l _ _ => l = Unr
  | UnitT => True
  | PairT t1 t2 => unr t1 ∧ unr t2
  | SumT n ts => ∀ i, unr (ts i)
  end.
Proof. intros []; auto. Qed.

Lemma vtyped_unr Σ v t : vtyped Σ v t -> unr t -> Σ = ∅.
Proof.
  induction 1; intros Hu; apply unr_inv in Hu; try done.
  - auto.
  - match goal with H : msplit _ _ _ |- _ => destruct H as [-> ?] end. destruct Hu. rewrite IHvtyped1, IHvtyped2 by done. apply map_empty_union.
  - eauto.
Qed.

Lemma rtyped_inv Γ Σ e t : rtyped Γ Σ e t ->
  match e with
  | Val v => env_unr Γ ∧ vtyped Σ v t
  | Var x => env_var Γ x t ∧ Σ = ∅
  | Fun x e => ∃ Γ' t1 t2 l, t = FunT l t1 t2 ∧ env_bind Γ' x t1 Γ ∧
      (l = Unr -> env_unr Γ ∧ Σ = ∅) ∧ rtyped Γ' Σ e t2
  | App e1 e2 => ∃ Γ1 Γ2 Σ1 Σ2 t1 l, env_split Γ Γ1 Γ2 ∧ msplit Σ Σ1 Σ2 ∧
      rtyped Γ1 Σ1 e1 (FunT l t1 t) ∧ rtyped Γ2 Σ2 e2 t1
  | Unit => env_unr Γ ∧ Σ = ∅ ∧ t = UnitT
  | Pair e1 e2 => ∃ Γ1 Γ2 Σ1 Σ2 t1 t2, t = PairT t1 t2 ∧ env_split Γ Γ1 Γ2 ∧
      msplit Σ Σ1 Σ2 ∧ rtyped Γ1 Σ1 e1 t1 ∧ rtyped Γ2 Σ2 e2 t2
  | LetPair e1 e2 => ∃ Γ1 Γ2 Σ1 Σ2 t1 t2, env_split Γ Γ1 Γ2 ∧ msplit Σ Σ1 Σ2 ∧
      rtyped Γ1 Σ1 e1 (PairT t1 t2) ∧ rtyped Γ2 Σ2 e2 (FunT Lin t1 (FunT Lin t2 t))
  | Sum k e => ∃ n ts (i : fin n), t = SumT n ts ∧ k = fin_to_nat i ∧ rtyped Γ Σ e (ts i)
  | MatchSum n e es => ∃ Γ1 Γ2 Σ1 Σ2 ts, env_split Γ Γ1 Γ2 ∧ msplit Σ Σ1 Σ2 ∧
      (n = 0 -> env_unr Γ2 ∧ Σ2 = ∅) ∧ rtyped Γ1 Σ1 e (SumT n ts) ∧
      ∀ i, rtyped Γ2 Σ2 (es i) (FunT Lin (ts i) t)
  | Fork e => ∃ t1 t2, t = FunT Lin t1 t2 ∧ rtyped Γ Σ e (FunT Lin (FunT Lin t2 t1) UnitT)
  end.
Proof. destruct 1; eauto 20. Qed.

Lemma vtyped_inv Σ v t : vtyped Σ v t ->
  match v with
  | FunV x e => ∃ t1 t2 l, t = FunT l t1 t2 ∧ (l = Unr -> Σ = ∅) ∧ rtyped {[ x := t1 ]} Σ e t2
  | UnitV => Σ = ∅ ∧ t = UnitT
  | PairV v1 v2 => ∃ Σ1 Σ2 t1 t2, t = PairT t1 t2 ∧ msplit Σ Σ1 Σ2 ∧
      vtyped Σ1 v1 t1 ∧ vtyped Σ2 v2 t2
  | SumV k v => ∃ n ts (i : fin n), t = SumT n ts ∧ k = fin_to_nat i ∧ vtyped Σ v (ts i)
  | BarrierV n => ∃ t1 t2, t = FunT Lin t1 t2 ∧ Σ = {[ n := FunT Lin t1 t2 ]}
  end.
Proof. destruct 1; eauto 20. Qed.


Lemma canon_fun Σ v l t1 t2 : vtyped Σ v (FunT l t1 t2) ->
  (∃ x e, v = FunV x e ∧ (l = Unr -> Σ = ∅) ∧ rtyped {[ x := t1 ]} Σ e t2) ∨
  (∃ n, v = BarrierV n ∧ l = Lin ∧ Σ = {[ n := FunT Lin t1 t2 ]}).
Proof.
  intros H. apply vtyped_inv in H. destruct v.
  - destruct H as (?&?&?&[=]&?&?); subst; eauto 10.
  - destruct H as [_ [=]].
  - destruct H as (?&?&?&?&[=]&_).
  - destruct H as (?&?&?&[=]&_).
  - destruct H as (?&?&[=]&?); subst; eauto 10.
Qed.

Lemma canon_pair Σ v t1 t2 : vtyped Σ v (PairT t1 t2) ->
  ∃ v1 v2 Σ1 Σ2, v = PairV v1 v2 ∧ msplit Σ Σ1 Σ2 ∧ vtyped Σ1 v1 t1 ∧ vtyped Σ2 v2 t2.
Proof.
  intros H. apply vtyped_inv in H. destruct v.
  - destruct H as (?&?&?&[=]&_).
  - destruct H as [_ [=]].
  - destruct H as (?&?&?&?&[=]&?&?&?); subst; eauto 10.
  - destruct H as (?&?&?&[=]&_).
  - destruct H as (?&?&[=]&?).
Qed.

Lemma canon_sum Σ v n ts : vtyped Σ v (SumT n ts) ->
  ∃ (i : fin n) w, v = SumV i w ∧ vtyped Σ w (ts i).
Proof.
  intros H. apply vtyped_inv in H. destruct v.
  - destruct H as (?&?&?&[=]&_).
  - destruct H as [_ [=]].
  - destruct H as (?&?&?&?&[=]&_).
  - destruct H as (n'&ts'&i&Heq&->&?).
    assert (n' = n) as -> by (by injection Heq).
    apply SumT_inj in Heq as ->. eauto.
  - destruct H as (?&?&[=]&?).
Qed.

Lemma canon_unit Σ v : vtyped Σ v UnitT -> Σ = ∅.
Proof. intros H. eapply vtyped_unr; [done|constructor]. Qed.



Lemma msplit_l Σ : msplit Σ Σ ∅.
Proof. split; [by rewrite (right_id_L ∅ (∪))|apply map_disjoint_empty_r]. Qed.
Lemma msplit_r Σ : msplit Σ ∅ Σ.
Proof. split; [by rewrite (left_id_L ∅ (∪))|apply map_disjoint_empty_l]. Qed.
Lemma msplit_comm Σ Σ1 Σ2 : msplit Σ Σ1 Σ2 -> msplit Σ Σ2 Σ1.
Proof. intros [-> ?]; split; [by apply map_union_comm|done]. Qed.

Lemma union4 Σ Σ1 Σ2 Σv Σv1 Σv2 :
  msplit Σ Σ1 Σ2 -> msplit Σv Σv1 Σv2 -> Σ ##ₘ Σv ->
  msplit (Σ ∪ Σv) (Σ1 ∪ Σv1) (Σ2 ∪ Σv2) ∧ Σ1 ##ₘ Σv1 ∧ Σ2 ##ₘ Σv2.
Proof.
  intros [-> H1] [-> H2] H3.
  apply map_disjoint_union_l in H3 as [H3 H4].
  apply map_disjoint_union_r in H3 as [H3 H3'].
  apply map_disjoint_union_r in H4 as [H4 H4'].
  split; [split; [|solve_map_disjoint]|split; done].
  rewrite <-!(assoc_L (∪)). f_equal.
  rewrite (assoc_L (∪)), (map_union_comm Σ2 Σv1) by done.
  by rewrite <-(assoc_L (∪)).
Qed.

Lemma env_split_empty Γ1 Γ2 : env_split ∅ Γ1 Γ2 -> Γ1 = ∅ ∧ Γ2 = ∅.
Proof.
  intros [H _]. unfold env in *.
  assert (∀ i, Γ1 !! i = None ∧ Γ2 !! i = None) as Hi.
  { intros i. pose proof (f_equal (.!! i) H) as Hi. simpl in Hi.
    rewrite lookup_empty in Hi. apply lookup_union_None. symmetry. exact Hi. }
  split; apply map_empty; intros i; apply Hi.
Qed.

Lemma env_split_empty_2 : env_split ∅ ∅ ∅.
Proof. unfold env_split, disj, env in *. split; [by rewrite (left_id_L ∅ (∪))|]. intros ???; by rewrite lookup_empty. Qed.

Lemma env_unr_empty : env_unr ∅.
Proof. unfold env_unr, env in *. intros ??; by rewrite lookup_empty. Qed.

Lemma env_unr_delete Γ x : env_unr Γ -> env_unr (delete x Γ).
Proof. unfold env_unr, env in *. intros H y t. rewrite lookup_delete_Some. intros [_ ?]; eauto. Qed.

Lemma env_split_delete Γ Γ1 Γ2 x :
  env_split Γ Γ1 Γ2 -> env_split (delete x Γ) (delete x Γ1) (delete x Γ2).
Proof.
  unfold env_split, disj, env in *. intros [-> H]. split; [apply delete_union|].
  intros i t1 t2. rewrite !lookup_delete_Some. intros [_ ?] [_ ?]; eauto.
Qed.

(* typing embedding *)
Lemma typed_rtyped Γ e t : typed Γ e t -> rtyped Γ ∅ e t.
Proof.
  induction 1.
  - by constructor.
  - econstructor; eauto; intros Hl; split; auto.
  - econstructor; eauto using msplit_l.
  - by constructor.
  - econstructor; eauto using msplit_l.
  - econstructor; eauto using msplit_l.
  - by constructor.
  - econstructor; eauto using msplit_l.
  - by constructor.
Qed.

Definition sub (Γ : gmap string type) x v Σv :=
  (∃ tx, Γ !! x = Some tx ∧ vtyped Σv v tx) ∨ (Γ !! x = None ∧ Σv = ∅).

Lemma sub_unr Γ x v Σv : env_unr Γ -> sub Γ x v Σv -> Σv = ∅.
Proof. intros HΓ [(tx&Hx&Hv)|[_ ?]]; [|done]. eauto using vtyped_unr. Qed.

Lemma sub_split Γ Γ1 Γ2 x v Σv : env_split Γ Γ1 Γ2 -> sub Γ x v Σv ->
  ∃ Σv1 Σv2, msplit Σv Σv1 Σv2 ∧ sub Γ1 x v Σv1 ∧ sub Γ2 x v Σv2.
Proof.
  unfold env_split, disj, env in *. intros [-> Hd] Hs.
  destruct (Γ1 !! x) as [t1|] eqn:E1, (Γ2 !! x) as [t2|] eqn:E2.
  - destruct (Hd _ _ _ E1 E2) as [<- Hu].
    destruct Hs as [(tx&Hx&Hv)|[Hx _]];
      rewrite (lookup_union_Some_l _ _ _ _ E1) in Hx; simplify_eq.
    assert (Σv = ∅) as -> by eauto using vtyped_unr.
    exists ∅, ∅. split_and!; [apply msplit_l|left;eauto|left;eauto].
  - destruct Hs as [(tx&Hx&Hv)|[Hx _]];
      rewrite (lookup_union_Some_l _ _ _ _ E1) in Hx; simplify_eq.
    exists Σv, ∅. split_and!; [apply msplit_l|left;eauto|right;eauto].
  - destruct Hs as [(tx&Hx&Hv)|[Hx _]];
      rewrite lookup_union, E1, E2 in Hx; cbn in Hx; simplify_eq.
    exists ∅, Σv. split_and!; [apply msplit_r|right;eauto|left;eauto].
  - destruct Hs as [(tx&Hx&Hv)|[Hx ->]];
      rewrite lookup_union, E1, E2 in Hx; cbn in Hx; simplify_eq.
    exists ∅, ∅. split_and!; [apply msplit_l|right;eauto|right;eauto].
Qed.

Lemma subst_rtyped Γ Σ e t : rtyped Γ Σ e t -> ∀ x v Σv,
  sub Γ x v Σv -> Σ ##ₘ Σv -> rtyped (delete x Γ) (Σ ∪ Σv) (subst x v e) t.
Proof.
  induction 1; intros x' w Σv Hs Hd; unfold env_var, env_bind, env in *; simpl.
  - assert (Σv = ∅) as -> by eauto using sub_unr.
    rewrite (right_id_L ∅ (∪)). constructor; eauto using env_unr_delete.
  - destruct H as (Γ'&->&HΓ'). case_decide as Hx.
    + subst x'. destruct Hs as [(tx&Hx&Hv)|[Hx _]];
        rewrite lookup_insert_eq in Hx; simplify_eq.
      rewrite (left_id_L ∅ (∪)). constructor; [|done].
      rewrite delete_insert_eq. eauto using env_unr_delete.
    + assert (Σv = ∅) as ->.
      { destruct Hs as [(tx&Hx'&Hv)|[_ ?]]; [|done].
        rewrite lookup_insert_ne in Hx' by done. eauto using vtyped_unr. }
      rewrite (left_id_L ∅ (∪)). constructor. exists (delete x' Γ').
      split; [by rewrite delete_insert_ne|eauto using env_unr_delete].
  - destruct H as [-> HΓ]. case_decide as Hx.
    + subst x'. assert (Σv = ∅) as ->.
      { destruct Hs as [(tx&Hx'&Hv)|[_ ?]]; [|done]. eauto using vtyped_unr. }
      rewrite (right_id_L ∅ (∪)). econstructor; [|intros Hl; destruct (H0 Hl); split; eauto using env_unr_delete|done].
      unfold env_bind, env; split; [by rewrite insert_delete_eq|]. intros t'. by rewrite lookup_delete_eq.
    + eapply RFun; [| |apply IHrtyped; [|done]].
      * unfold env_bind, env; split; [by rewrite delete_insert_ne by done|]. intros t'.
        rewrite lookup_delete_ne by done. eauto.
      * intros Hl. destruct (H0 Hl) as [HΓu ->]. split; [eauto using env_unr_delete|].
        rewrite (sub_unr Γ x' w Σv) by done. by rewrite (left_id_L ∅ (∪)).
      * unfold sub. by rewrite lookup_insert_ne by done.
  - destruct (sub_split _ _ _ _ _ _ H Hs) as (Σv1&Σv2&Hsp&Hs1&Hs2).
    destruct (union4 _ _ _ _ _ _ H0 Hsp Hd) as (Hm&Hd1&Hd2).
    econstructor; eauto using env_split_delete.
  - assert (Σv = ∅) as -> by eauto using sub_unr.
    rewrite (left_id_L ∅ (∪)). constructor; eauto using env_unr_delete.
  - destruct (sub_split _ _ _ _ _ _ H Hs) as (Σv1&Σv2&Hsp&Hs1&Hs2).
    destruct (union4 _ _ _ _ _ _ H0 Hsp Hd) as (Hm&Hd1&Hd2).
    econstructor; eauto using env_split_delete.
  - destruct (sub_split _ _ _ _ _ _ H Hs) as (Σv1&Σv2&Hsp&Hs1&Hs2).
    destruct (union4 _ _ _ _ _ _ H0 Hsp Hd) as (Hm&Hd1&Hd2).
    econstructor; eauto using env_split_delete.
  - constructor. eauto.
  - destruct (sub_split _ _ _ _ _ _ H Hs) as (Σv1&Σv2&Hsp&Hs1&Hs2).
    destruct (union4 _ _ _ _ _ _ H0 Hsp Hd) as (Hm&Hd1&Hd2).
    econstructor; eauto using env_split_delete.
    intros Hn. destruct (H1 Hn) as [Hu ->]. split; [eauto using env_unr_delete|].
    rewrite (sub_unr Γ2 x' w Σv2) by done. by rewrite (left_id_L ∅ (∪)).
  - constructor. eauto.
Qed.

Lemma pure_preservation Σ e e' t :
  rtyped ∅ Σ e t -> pure_step e e' -> rtyped ∅ Σ e' t.
Proof.
  intros H Hs. destruct Hs; apply rtyped_inv in H.
  - destruct H as (Γ'&t1&t2&l&->&[-> _]&Hl&He).
    constructor; [apply env_unr_empty|]. constructor.
    + intros Hl'. by destruct (Hl Hl').
    + unfold env in *. by rewrite insert_empty in He.
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&l&Hsp&[-> Hd]&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    apply rtyped_inv in H1 as [_ H1]. apply rtyped_inv in H2 as [_ H2].
    apply canon_fun in H1 as [(x'&e'&[=<- <-]&_&He)|(?&[=]&_)].
    pose proof (subst_rtyped _ _ _ _ He x a Σ2) as Hsub. unfold env in Hsub. rewrite delete_singleton_eq in Hsub.
    apply Hsub; [|done]. left. rewrite lookup_singleton_eq. eauto.
  - destruct H as (_&->&->). constructor; [apply env_unr_empty|constructor].
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&t2&->&Hsp&Hm&H1&H2).
    apply rtyped_inv in H1 as [_ H1]. apply rtyped_inv in H2 as [_ H2].
    constructor; [apply env_unr_empty|]. econstructor; eauto.
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&t2&Hsp&[-> Hd]&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    apply rtyped_inv in H1 as [_ H1].
    apply canon_pair in H1 as (w1&w2&Σa&Σb&[=<- <-]&[-> Hab]&Hv1&Hv2).
    apply map_disjoint_union_l in Hd as [Hd1 Hd2].
    eapply (RApp _ ∅ ∅ _ (Σ2 ∪ Σa) Σb);
      [apply env_split_empty_2| |eapply (RApp _ ∅ ∅ _ Σ2 Σa);
        [apply env_split_empty_2|split;[done|solve_map_disjoint]|exact H2|]|].
    + split; [|solve_map_disjoint].
      rewrite (map_union_comm Σ2 Σa) by solve_map_disjoint.
      rewrite <-!(assoc_L (∪)). f_equal. by apply map_union_comm.
    + constructor; [apply env_unr_empty|done].
    + constructor; [apply env_unr_empty|done].
  - destruct H as (m&ts&i&->&->&H). apply rtyped_inv in H as [_ H].
    constructor; [apply env_unr_empty|]. by constructor.
  - destruct H as (Γ1&Γ2&Σ1&Σ2&ts&Hsp&Hm&_&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    apply rtyped_inv in H1 as [_ H1]. apply vtyped_inv in H1 as (n'&ts'&j&Heq&Hij&Hv).
    assert (n = n') as <- by (by injection Heq).
    apply SumT_inj in Heq as <-. apply fin_to_nat_inj in Hij as <-.
    econstructor; [apply env_split_empty_2|by apply msplit_comm|apply H2|].
    constructor; [apply env_unr_empty|done].
Qed.

Lemma ctx1_typed k Σ e t : ctx1 k -> rtyped ∅ Σ (k e) t ->
  ∃ Σ1 Σ2 t', msplit Σ Σ1 Σ2 ∧ rtyped ∅ Σ1 e t' ∧
    ∀ e' Σ1', Σ1' ##ₘ Σ2 -> rtyped ∅ Σ1' e' t' -> rtyped ∅ (Σ1' ∪ Σ2) (k e') t.
Proof.
  intros Hk H. destruct Hk; apply rtyped_inv in H.
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&l&Hsp&Hm&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    eexists Σ1, Σ2, _. split_and!; [done|exact H1|].
    intros e' Σ1' Hd He'. econstructor; [apply env_split_empty_2|split;[done|done]|done|done].
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&l&Hsp&Hm&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    eexists Σ2, Σ1, _. split_and!; [by apply msplit_comm|exact H2|].
    intros e' Σ1' Hd He'. econstructor; [apply env_split_empty_2|apply msplit_comm;split;[done|done]|done|done].
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&t2&->&Hsp&Hm&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    eexists Σ1, Σ2, _. split_and!; [done|exact H1|].
    intros e' Σ1' Hd He'. econstructor; [apply env_split_empty_2|split;[done|done]|done|done].
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&t2&->&Hsp&Hm&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    eexists Σ2, Σ1, _. split_and!; [by apply msplit_comm|exact H2|].
    intros e' Σ1' Hd He'. econstructor; [apply env_split_empty_2|apply msplit_comm;split;[done|done]|done|done].
  - destruct H as (Γ1&Γ2&Σ1&Σ2&t1&t2&Hsp&Hm&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    eexists Σ1, Σ2, _. split_and!; [done|exact H1|].
    intros e' Σ1' Hd He'. econstructor; [apply env_split_empty_2|split;[done|done]|done|done].
  - destruct H as (m&ts&j&->&->&H).
    eexists Σ, ∅, _. split_and!; [apply msplit_l|exact H|].
    intros e' Σ1' Hd He'. rewrite (right_id_L ∅ (∪)). by constructor.
  - destruct H as (Γ1&Γ2&Σ1&Σ2&ts&Hsp&Hm&Hn&H1&H2).
    apply env_split_empty in Hsp as [-> ->].
    eexists Σ1, Σ2, _. split_and!; [done|exact H1|].
    intros e' Σ1' Hd He'. econstructor; [apply env_split_empty_2|split;[done|done]|done|done|done].
  - destruct H as (t1&t2&->&H).
    eexists Σ, ∅, _. split_and!; [apply msplit_l|exact H|].
    intros e' Σ1' Hd He'. rewrite (right_id_L ∅ (∪)). by constructor.
Qed.

Lemma ctx_typed k Σ e t : ctx k -> rtyped ∅ Σ (k e) t ->
  ∃ Σ1 Σ2 t', msplit Σ Σ1 Σ2 ∧ rtyped ∅ Σ1 e t' ∧
    ∀ e' Σ1', Σ1' ##ₘ Σ2 -> rtyped ∅ Σ1' e' t' -> rtyped ∅ (Σ1' ∪ Σ2) (k e') t.
Proof.
  intros Hk. revert Σ t. induction Hk; intros Σ t H0.
  - exists Σ, ∅, t. split_and!; [apply msplit_l|done|].
    intros. by rewrite (right_id_L ∅ (∪)).
  - simpl in H0. destruct (ctx1_typed _ _ _ _ H H0) as (Σa&Σb&ta&[-> Hab]&Ha&Hpa).
    destruct (IHHk _ _ Ha) as (Σc&Σd&tc&[-> Hcd]&Hc&Hpc).
    exists Σc, (Σd ∪ Σb), tc. split_and!.
    + split; [by rewrite (assoc_L (∪))|solve_map_disjoint].
    + done.
    + intros e' Σ1' Hd He'. simpl.
      rewrite (assoc_L (∪)). apply Hpa; [solve_map_disjoint|]. apply Hpc; [solve_map_disjoint|done].
Qed.


Definition active e :=
  (∃ k e1 e2, ctx k ∧ e = k e1 ∧ pure_step e1 e2) ∨
  (∃ k v, ctx k ∧ e = k (Fork (Val v))) ∨
  (∃ k n v, ctx k ∧ e = k (App (Val (BarrierV n)) (Val v))).

Lemma active_ctx1 k e : ctx1 k -> active e -> active (k e).
Proof.
  intros Hk [(k'&e1&e2&Hk'&->&Hs)|[(k'&v&Hk'&->)|(k'&n&v&Hk'&->)]].
  - left. exists (k ∘ k'), e1, e2. split_and!; [by constructor|done|done].
  - right; left. exists (k ∘ k'), v. split; [by constructor|done].
  - right; right. exists (k ∘ k'), n, v. split; [by constructor|done].
Qed.

Lemma active_pure e e' : pure_step e e' -> active e.
Proof. intros Hs. left. exists id, e, e'. split_and!; [constructor|done|done]. Qed.

Lemma progress Γ Σ e t : rtyped Γ Σ e t -> Γ = ∅ -> (∃ v, e = Val v) ∨ active e.
Proof.
  induction 1; intros HΓ; subst.
  - eauto.
  - exfalso. destruct H as (Γ'&HΓ'&_). unfold env in *.
    by apply (insert_non_empty Γ' x t).
  - right. eapply active_pure. constructor.
  - apply env_split_empty in H as [-> ->].
    destruct (IHrtyped2 eq_refl) as [[v2 ->]|Ha]; [|right; by apply (active_ctx1 (λ x, App e1 x)); [constructor|]].
    destruct (IHrtyped1 eq_refl) as [[v1 ->]|Ha]; [|right; by apply (active_ctx1 (λ x, App x (Val v2))); [constructor|]].
    right. apply rtyped_inv in H1 as [_ H1].
    apply canon_fun in H1 as [(x&e&->&_)|(n&->&_)].
    + eapply active_pure. constructor.
    + right; right. exists id, n, v2. split; [constructor|done].
  - right. eapply active_pure. constructor.
  - apply env_split_empty in H as [-> ->].
    destruct (IHrtyped1 eq_refl) as [[v1 ->]|Ha]; [|right; by apply (active_ctx1 (λ x, Pair x e2)); [constructor|]].
    destruct (IHrtyped2 eq_refl) as [[v2 ->]|Ha]; [|right; by apply (active_ctx1 (λ x, Pair (Val v1) x)); [constructor|]].
    right. eapply active_pure. constructor.
  - apply env_split_empty in H as [-> ->].
    destruct (IHrtyped1 eq_refl) as [[v1 ->]|Ha]; [|right; by apply (active_ctx1 (λ x, LetPair x e2)); [constructor|]].
    right. apply rtyped_inv in H1 as [_ H1].
    apply canon_pair in H1 as (w1&w2&?&?&->&_).
    eapply active_pure. constructor.
  - destruct (IHrtyped eq_refl) as [[v ->]|Ha]; [|right; by apply (active_ctx1 (λ x, Sum i x)); [constructor|]].
    right. eapply active_pure. constructor.
  - apply env_split_empty in H as [-> ->].
    destruct (IHrtyped eq_refl) as [[v ->]|Ha]; [|right; by apply (active_ctx1 (λ x, MatchSum n x es)); [constructor|]].
    right. apply rtyped_inv in H2 as [_ H2].
    apply canon_sum in H2 as (i&w&->&_).
    eapply active_pure. constructor.
  - destruct (IHrtyped eq_refl) as [[v ->]|Ha]; [|right; by apply (active_ctx1 (λ x, Fork x)); [constructor|]].
    right; right; left. exists id, v. split; [constructor|done].
Qed.

Lemma blocked_typed k Σ n v t : ctx k ->
  rtyped ∅ Σ (k (App (Val (BarrierV n)) (Val v))) t ->
  ∃ t1 t2 Σv Σr, Σ = <[n := FunT Lin t1 t2]> (Σv ∪ Σr) ∧
    (Σv ∪ Σr) !! n = None ∧ Σv ##ₘ Σr ∧ vtyped Σv v t1 ∧
    ∀ v' Σ', vtyped Σ' v' t2 -> Σ' ##ₘ Σr -> rtyped ∅ (Σ' ∪ Σr) (k (Val v')) t.
Proof.
  intros Hk H. destruct (ctx_typed _ _ _ _ Hk H) as (Σ1&Σr&t'&[-> H1r]&H1&Hp).
  apply rtyped_inv in H1 as (Γ1&Γ2&Σf&Σv&t1&l&Hsp&[-> Hfv]&Hf&Hv).
  apply env_split_empty in Hsp as [-> ->].
  apply rtyped_inv in Hf as [_ Hf]. apply rtyped_inv in Hv as [_ Hv].
  apply canon_fun in Hf as [(?&?&[=]&_)|(n'&[=<-]&->&->)].
  apply map_disjoint_union_l in H1r as [Hnr Hvr].
  apply map_disjoint_singleton_l in Hfv. apply map_disjoint_singleton_l in Hnr.
  exists t1, t', Σv, Σr. split_and!.
  - by rewrite insert_union_singleton_l, (assoc_L (∪)).
  - by apply lookup_union_None.
  - done.
  - done.
  - intros v' Σ' Hv' Hd. apply Hp; [done|]. constructor; [apply env_unr_empty|done].
Qed.

Lemma fork_typed k Σ v t : ctx k ->
  rtyped ∅ Σ (k (Fork (Val v))) t ->
  ∃ t1 t2 Σ1 Σ2, msplit Σ Σ1 Σ2 ∧ vtyped Σ1 v (FunT Lin (FunT Lin t2 t1) UnitT) ∧
    ∀ v' Σ', vtyped Σ' v' (FunT Lin t1 t2) -> Σ' ##ₘ Σ2 -> rtyped ∅ (Σ' ∪ Σ2) (k (Val v')) t.
Proof.
  intros Hk H. destruct (ctx_typed _ _ _ _ Hk H) as (Σ1&Σ2&t'&Hm&H1&Hp).
  apply rtyped_inv in H1 as (t1&t2&->&H1).
  apply rtyped_inv in H1 as [_ H1].
  exists t1, t2, Σ1, Σ2. split_and!; [done|done|].
  intros v' Σ' Hv' Hd. apply Hp; [done|]. constructor; [apply env_unr_empty|done].
Qed.

Lemma val_typed_unit Σ v : rtyped ∅ Σ (Val v) UnitT -> Σ = ∅.
Proof. intros H. apply rtyped_inv in H as [_ H]. by eapply canon_unit. Qed.


Definition is_thread (ρ : gmap nat obj) i := ∃ e, ρ !! i = Some (Thread e).

Record inv_at (ρ : gmap nat obj) (Σs : nat -> gmap nat type) (r up dn : nat -> nat) : Prop := {
  inv_typed : ∀ i e, ρ !! i = Some (Thread e) -> rtyped ∅ (Σs i) e UnitT;
  inv_own : ∀ i e b t, ρ !! i = Some (Thread e) -> Σs i !! b = Some t ->
    ρ !! b = Some Barrier ∧ (i = up b ∨ i = dn b);
  inv_bar : ∀ b, ρ !! b = Some Barrier ->
    is_thread ρ (up b) ∧ is_thread ρ (dn b) ∧ r (up b) < r (dn b) ∧
    ∃ t1 t2, Σs (up b) !! b = Some (FunT Lin t1 t2) ∧ Σs (dn b) !! b = Some (FunT Lin t2 t1);
  inv_dn : ∀ b b', ρ !! b = Some Barrier -> ρ !! b' = Some Barrier -> dn b = dn b' -> b = b';
}.

Definition inv (ρ : gmap nat obj) := ∃ Σs r up dn, inv_at ρ Σs r up dn.

(* ---------- stepping ---------- *)

Lemma step_local i ρ ρl ρl' : local_step i ρl ρl' -> ρl ⊆ ρ -> ρl' ##ₘ ρ ∖ ρl ->
  can_step ρ i.
Proof. unfold cfg in *.
  intros Hl Hsub Hd. unfold cfg in *. exists (ρl' ∪ ρ ∖ ρl).
  assert (Hst : step i (ρl ∪ ρ ∖ ρl) (ρl' ∪ ρ ∖ ρl)).
  { constructor; [|done|done]. by apply map_disjoint_difference_r1. }
  unfold cfg in *. by rewrite map_difference_union in Hst.
Qed.

Lemma diff_None (ρ ρl : gmap nat obj) i x : ρl !! i = Some x -> (ρ ∖ ρl) !! i = None.
Proof. unfold cfg in *. intros H. apply lookup_difference_None. right. by rewrite H. Qed.

Lemma can_step_exit ρ i v : ρ !! i = Some (Thread (Val v)) -> can_step ρ i.
Proof. unfold cfg in *.
  intros H. eapply (step_local _ _ _ ∅); [constructor| |apply map_disjoint_empty_l].
  by apply map_singleton_subseteq_l.
Qed.

Lemma can_step_pure ρ i k e e' : ρ !! i = Some (Thread (k e)) -> ctx k -> pure_step e e' ->
  can_step ρ i.
Proof. unfold cfg in *.
  intros H Hk Hs. eapply step_local; [by constructor|by apply map_singleton_subseteq_l|].
  apply map_disjoint_singleton_l. eapply diff_None. apply lookup_singleton_eq.
Qed.

Lemma can_step_fork ρ i k v : ρ !! i = Some (Thread (k (Fork (Val v)))) -> ctx k ->
  can_step ρ i.
Proof. unfold cfg in *.
  intros H Hk.
  set (j := fresh (dom ρ)). set (n := fresh (dom ρ ∪ {[j]})).
  assert (Hj : j ∉ dom ρ) by apply is_fresh.
  assert (Hn : n ∉ dom ρ ∪ {[j]}) by apply is_fresh.
  apply not_elem_of_union in Hn as [Hn1 Hn2]. apply not_elem_of_singleton in Hn2.
  apply not_elem_of_dom in Hj, Hn1.
  assert (i ≠ j) by (intros ->; congruence).
  assert (i ≠ n) by (intros ->; congruence).
  eapply step_local; [apply (Fork_step i j n k v); [done|done|by apply not_eq_sym|done]|by apply map_singleton_subseteq_l|].
  apply map_disjoint_insert_l; split; [eapply diff_None, lookup_singleton_eq|].
  apply map_disjoint_insert_l; split.
  { apply lookup_difference_None. by left. }
  apply map_disjoint_singleton_l. apply lookup_difference_None. by left.
Qed.

Lemma can_step_sync ρ i j n k1 k2 v1 v2 : i ≠ j ->
  ρ !! i = Some (Thread (k1 (App (Val (BarrierV n)) (Val v1)))) ->
  ρ !! j = Some (Thread (k2 (App (Val (BarrierV n)) (Val v2)))) ->
  ρ !! n = Some Barrier -> ctx k1 -> ctx k2 -> can_step ρ n.
Proof. unfold cfg in *.
  intros Hij Hi Hj Hn Hk1 Hk2.
  assert (i ≠ n) by (intros ->; congruence).
  assert (j ≠ n) by (intros ->; congruence).
  eapply step_local; [apply (Sync_step i j n k1 k2 v1 v2); done| |]; unfold cfg in *.
  - apply map_subseteq_spec. intros x y.
    rewrite !lookup_insert_Some, lookup_singleton_Some. naive_solver.
  - apply map_disjoint_insert_l; split.
    { eapply diff_None. apply lookup_insert_eq. }
    apply map_disjoint_singleton_l. eapply diff_None.
    rewrite lookup_insert_ne by done. apply lookup_insert_eq.
Qed.

(* ---------- progress ---------- *)

Definition blocked (ρ : gmap nat obj) t b := ∃ k v, ctx k ∧
  ρ !! t = Some (Thread (k (App (Val (BarrierV b)) (Val v)))).

Lemma sync_ok ρ t d b : blocked ρ t b -> blocked ρ d b -> t ≠ d ->
  ρ !! b = Some Barrier -> can_step ρ b.
Proof. unfold cfg in *.
  intros (k1&v1&Hk1&H1) (k2&v2&Hk2&H2) Htd Hb. eapply can_step_sync; eauto.
Qed.

Lemma thread_cases ρ Σs r up dn t : inv_at ρ Σs r up dn -> is_thread ρ t ->
  can_step ρ t ∨ ∃ b, blocked ρ t b ∧ ρ !! b = Some Barrier ∧ (t = up b ∨ t = dn b).
Proof. unfold cfg in *.
  intros Hinv [e He]. pose proof (inv_typed _ _ _ _ _ Hinv _ _ He) as Ht.
  destruct (progress _ _ _ _ Ht eq_refl) as [[v ->]|[(k&e1&e2&Hk&->&Hs)|[(k&v&Hk&->)|(k&b&v&Hk&->)]]].
  - left. by eapply can_step_exit.
  - left. by eapply can_step_pure.
  - left. by eapply can_step_fork.
  - right. destruct (blocked_typed _ _ _ _ _ Hk Ht) as (t1&t2&Σv&Σr&HΣ&_).
    assert (Σs t !! b = Some (FunT Lin t1 t2)) as Hb by (rewrite HΣ; apply lookup_insert_eq).
    destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ He Hb) as [? ?].
    exists b. split_and!; [|done|done]. exists k, v. done.
Qed.

Lemma rank_bound (ρ : cfg) (f : nat -> nat) : ∃ M, ∀ i x, ρ !! i = Some x -> f i ≤ M.
Proof. unfold cfg in *.
  induction ρ as [|i x m Hi IH] using map_ind.
  - exists 0. intros ??. by rewrite lookup_empty.
  - destruct IH as [M HM]. exists (max M (f i)). intros i' x'.
    rewrite lookup_insert_Some. intros [[-> _]|[_ H]]; [lia|]. apply HM in H. lia.
Qed.

Section walk.
  Context ρ Σs r up dn (Hinv : inv_at ρ Σs r up dn).
  Context M (HM : ∀ i x, ρ !! i = Some x -> r i ≤ M).

  Lemma walk_down m : ∀ t b, M - r t < m -> blocked ρ t b -> ρ !! b = Some Barrier ->
    t = up b -> ∃ i, can_step ρ i.
  Proof. unfold cfg in *.
    induction m as [|m IH]; intros t b Hm Hbl Hb Ht; [lia|].
    destruct (inv_bar _ _ _ _ _ Hinv b Hb) as (_&Hd&Hr&_).
    destruct (thread_cases _ _ _ _ _ _ Hinv Hd) as [?|(b'&Hbl'&Hb'&Hud)]; [eauto|].
    destruct (decide (b' = b)) as [->|Hne].
    - exists b. eapply sync_ok; [exact Hbl|exact Hbl'| |done]. intros Heq. subst t. rewrite Heq in Hr. lia.
    - destruct Hud as [Hu|Hdn].
      + apply (IH (dn b) b'); [|done|done|done].
        destruct Hd as [? Hd]. apply HM in Hd. subst. lia.
      + exfalso. apply Hne. eapply (inv_dn _ _ _ _ _ Hinv); [done|done|]. done.
  Qed.

  Lemma walk_up m : ∀ t b, r t < m -> blocked ρ t b -> ρ !! b = Some Barrier ->
    t = dn b -> ∃ i, can_step ρ i.
  Proof. unfold cfg in *.
    induction m as [|m IH]; intros t b Hm Hbl Hb Ht; [lia|].
    destruct (inv_bar _ _ _ _ _ Hinv b Hb) as (Hu&_&Hr&_).
    destruct (thread_cases _ _ _ _ _ _ Hinv Hu) as [?|(b'&Hbl'&Hb'&Hud)]; [eauto|].
    destruct (decide (b' = b)) as [->|Hne].
    - exists b. eapply sync_ok; [exact Hbl|exact Hbl'| |done]. intros Heq. subst t. rewrite Heq in Hr. lia.
    - destruct Hud as [Hu'|Hdn].
      + eapply (walk_down (S (M - r (up b))) (up b) b'); [lia|exact Hbl'|done|done].
      + apply (IH (up b) b'); [subst t; lia|done|done|done].
  Qed.
End walk.

Lemma inv_progress ρ : inv ρ -> global_progress ρ.
Proof. unfold cfg in *.
  intros (Σs&r&up&dn&Hinv).
  destruct (map_choose_or_empty ρ) as [(x&o&Hx)| ->].
  2:{ left. intros i. apply lookup_empty. }
  right.
  assert (∃ t, is_thread ρ t) as [t0 Ht0].
  { destruct o as [e|].
    - exists x, e. done.
    - exists (up x). by destruct (inv_bar _ _ _ _ _ Hinv x Hx) as (?&_). }
  destruct (rank_bound ρ r) as [M HM].
  destruct (thread_cases _ _ _ _ _ _ Hinv Ht0) as [?|(b&Hbl&Hb&[Hu|Hd])]; [eauto| |].
  - eapply (walk_down _ _ _ _ _ Hinv M HM (S (M - r t0)) t0 b); [lia|done..].
  - eapply (walk_up _ _ _ _ _ Hinv M HM (S (r t0)) t0 b); [lia|done..].
Qed.


Lemma inv_shape (ρ ρ' : gmap nat obj) Σs r up dn :
  inv_at ρ Σs r up dn ->
  (∀ b, ρ' !! b = Some Barrier <-> ρ !! b = Some Barrier) ->
  (∀ k, is_thread ρ' k <-> is_thread ρ k) ->
  (∀ k e', ρ' !! k = Some (Thread e') -> rtyped ∅ (Σs k) e' UnitT) ->
  inv_at ρ' Σs r up dn.
Proof.
  intros Hinv HB HT Hty. constructor.
  - done.
  - intros i e b t Hi Hb. destruct (proj1 (HT i) (ex_intro _ e Hi)) as [e0 He0].
    destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ He0 Hb) as [? ?]. split; [by apply HB|done].
  - intros b Hb. apply HB in Hb. destruct (inv_bar _ _ _ _ _ Hinv _ Hb) as (H1&H2&?&?).
    split_and!; [by apply HT|by apply HT|done|done].
  - intros b b' Hb Hb'. apply HB in Hb, Hb'. by apply (inv_dn _ _ _ _ _ Hinv).
Qed.

Lemma inv_pure (ρf : gmap nat obj) i e e' Σs r up dn :
  ρf !! i = None ->
  inv_at (<[i:=Thread e]> ρf) Σs r up dn ->
  (rtyped ∅ (Σs i) e UnitT -> rtyped ∅ (Σs i) e' UnitT) ->
  inv_at (<[i:=Thread e']> ρf) Σs r up dn.
Proof.
  intros Hi Hinv Hpres. eapply inv_shape; [exact Hinv| | |].
  - intros b. destruct (decide (i = b)) as [<-|?].
    + by rewrite !lookup_insert_eq.
    + by rewrite !lookup_insert_ne.
  - intros x. unfold is_thread. destruct (decide (i = x)) as [<-|?].
    + rewrite !lookup_insert_eq. split; eauto.
    + by rewrite !lookup_insert_ne.
  - intros x e0. destruct (decide (i = x)) as [<-|?].
    + rewrite lookup_insert_eq. intros [= <-]. apply Hpres.
      apply (inv_typed _ _ _ _ _ Hinv i e). apply lookup_insert_eq.
    + rewrite lookup_insert_ne by done. intros H.
      apply (inv_typed _ _ _ _ _ Hinv x e0). by rewrite lookup_insert_ne.
Qed.

Lemma inv_exit (ρf : gmap nat obj) i v Σs r up dn :
  ρf !! i = None -> inv_at (<[i:=Thread (Val v)]> ρf) Σs r up dn -> inv_at ρf Σs r up dn.
Proof.
  intros Hi Hinv.
  assert (HΣ : Σs i = ∅).
  { eapply val_typed_unit, (inv_typed _ _ _ _ _ Hinv). apply lookup_insert_eq. }
  assert (Hne : ∀ k o, ρf !! k = Some o -> i ≠ k) by (intros k o Hk ->; congruence).
  constructor.
  - intros k e Hk. apply (inv_typed _ _ _ _ _ Hinv k). rewrite lookup_insert_ne; eauto.
  - intros k e b t Hk Hb.
    destruct (inv_own _ _ _ _ _ Hinv k e b t) as [Hb' ?]; [by rewrite lookup_insert_ne; eauto|done|].
    split; [|done]. rewrite lookup_insert_ne in Hb'; [done|]. intros ->.
    by rewrite lookup_insert_eq in Hb'.
  - intros b Hb.
    destruct (inv_bar _ _ _ _ _ Hinv b) as (Hu&Hd&Hr&t1&t2&Htu&Htd);
      [by rewrite lookup_insert_ne; eauto|].
    assert (i ≠ up b) by (intros Heq; rewrite <-Heq, HΣ in Htu; by rewrite lookup_empty in Htu).
    assert (i ≠ dn b) by (intros Heq; rewrite <-Heq, HΣ in Htd; by rewrite lookup_empty in Htd).
    destruct Hu as [eu Hu], Hd as [ed Hd]. rewrite lookup_insert_ne in Hu, Hd by done.
    split_and!; [eexists; done|eexists; done|done|eauto].
  - intros b b' Hb Hb'. apply (inv_dn _ _ _ _ _ Hinv); rewrite lookup_insert_ne; eauto.
Qed.

(* ---------- fork ---------- *)

Section fork.
  Context (ρf : gmap nat obj) (i j n : nat) (k : expr -> expr) (v : val).
  Context (Hi : ρf !! i = None) (Hj : ρf !! j = None) (Hn : ρf !! n = None).
  Context (Hij : i ≠ j) (Hin : i ≠ n) (Hjn : j ≠ n).
  Context (Σs : nat -> gmap nat type) (r up dn : nat -> nat).
  Context (Hinv : inv_at (<[i:=Thread (k (Fork (Val v)))]> ρf) Σs r up dn).
  Context (t1 t2 : type) (Σ1 Σ2 : gmap nat type).
  Context (Hm : msplit (Σs i) Σ1 Σ2) (Hv : vtyped Σ1 v (FunT Lin (FunT Lin t2 t1) UnitT)).
  Context (Hplug : ∀ v' Σ', vtyped Σ' v' (FunT Lin t1 t2) -> Σ' ##ₘ Σ2 ->
    rtyped ∅ (Σ' ∪ Σ2) (k (Val v')) UnitT).

  Local Notation ρ := (<[i:=Thread (k (Fork (Val v)))]> ρf).
  Local Notation ρ' := (<[i:=Thread (k (Val (BarrierV n)))]>
    (<[j:=Thread (App (Val v) (Val (BarrierV n)))]> (<[n:=Barrier]> ρf))).

  Definition ff x b := if decide (x = i) then (if decide (is_Some (Σ1 !! b)) then j else i) else x.
  Definition fΣ x := if decide (x = i) then <[n:=FunT Lin t1 t2]> Σ2
     else if decide (x = j) then <[n:=FunT Lin t2 t1]> Σ1 else Σs x.

  Lemma fΣ_i : fΣ i = <[n:=FunT Lin t1 t2]> Σ2.
  Proof. unfold fΣ. by rewrite decide_True. Qed.
  Lemma fΣ_j : fΣ j = <[n:=FunT Lin t2 t1]> Σ1.
  Proof. unfold fΣ. rewrite decide_False by congruence. by rewrite decide_True. Qed.
  Lemma fΣ_o x : x ≠ i -> x ≠ j -> fΣ x = Σs x.
  Proof. intros. unfold fΣ. by rewrite !decide_False. Qed.

  Lemma ff_spec x b : (ff x b = x ∧ (x = i -> ¬is_Some (Σ1 !! b))) ∨
    (x = i ∧ is_Some (Σ1 !! b) ∧ ff x b = j).
  Proof. unfold ff. repeat case_decide; naive_solver. Qed.

  Lemma rho_thread x : is_thread ρ x -> x = i ∨ (x ≠ i ∧ x ≠ j ∧ x ≠ n ∧ is_thread ρf x).
  Proof.
    intros [e He]. destruct (decide (i = x)) as [<-|?]; [by left|right].
    rewrite lookup_insert_ne in He by done.
    split_and!; [congruence|intros ->; congruence|intros ->; congruence|eexists; done].
  Qed.

  Lemma rho_barrier b : ρ !! b = Some Barrier -> b ≠ i ∧ b ≠ j ∧ b ≠ n ∧ ρf !! b = Some Barrier.
  Proof.
    intros Hb. destruct (decide (i = b)) as [<-|?]; [by rewrite lookup_insert_eq in Hb|].
    rewrite lookup_insert_ne in Hb by done.
    split_and!; [congruence|intros ->; congruence|intros ->; congruence|done].
  Qed.

  Lemma rho'_lookup x o : ρ' !! x = Some o ->
    (x = i ∧ o = Thread (k (Val (BarrierV n)))) ∨
    (x = j ∧ o = Thread (App (Val v) (Val (BarrierV n)))) ∨
    (x = n ∧ o = Barrier) ∨
    (x ≠ i ∧ x ≠ j ∧ x ≠ n ∧ ρf !! x = Some o).
  Proof. rewrite !lookup_insert_Some. naive_solver. Qed.

  Lemma rho'_i : ρ' !! i = Some (Thread (k (Val (BarrierV n)))).
  Proof. apply lookup_insert_eq. Qed.
  Lemma rho'_j : ρ' !! j = Some (Thread (App (Val v) (Val (BarrierV n)))).
  Proof. rewrite lookup_insert_ne by done. apply lookup_insert_eq. Qed.
  Lemma rho'_n : ρ' !! n = Some Barrier.
  Proof. rewrite !lookup_insert_ne by done. apply lookup_insert_eq. Qed.
  Lemma rho'_o x : x ≠ i -> x ≠ j -> x ≠ n -> ρ' !! x = ρf !! x.
  Proof. intros. by rewrite !lookup_insert_ne. Qed.

  Lemma Σs_n x : is_thread ρ x -> Σs x !! n = None.
  Proof.
    intros [e He]. destruct (Σs x !! n) eqn:E; [|done].
    destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ He E) as [Hb _].
    rewrite lookup_insert_ne in Hb by done. congruence.
  Qed.

  Lemma i_thread : is_thread ρ i.
  Proof. eexists. apply lookup_insert_eq. Qed.

  Lemma Σ12_n : Σ1 !! n = None ∧ Σ2 !! n = None.
  Proof.
    pose proof (Σs_n i i_thread) as H. destruct Hm as [Heq _]. rewrite Heq in H.
    by apply lookup_union_None in H.
  Qed.

  Lemma ff_thread x b : is_thread ρ x -> is_thread ρ' (ff x b).
  Proof.
    intros Hx. destruct (ff_spec x b) as [[-> _]|(->&_&->)].
    - destruct (rho_thread x Hx) as [->|(?&?&?&[e He])].
      + eexists. apply rho'_i.
      + exists e. by rewrite rho'_o.
    - eexists. apply rho'_j.
  Qed.

  Lemma ff_lookup x b T : is_thread ρ x -> b ≠ n -> Σs x !! b = Some T ->
    fΣ (ff x b) !! b = Some T.
  Proof.
    intros Hx Hb HT. destruct Hm as [Heq Hd].
    destruct (ff_spec x b) as [[-> Hx']|(->&[T' HT']&->)].
    - destruct (rho_thread x Hx) as [->|(?&?&?&_)].
      + rewrite fΣ_i, lookup_insert_ne by done.
        rewrite Heq, lookup_union_r in HT; [done|].
        destruct (Σ1 !! b) eqn:E; [|done]. exfalso. apply Hx'; [done|eauto].
      + by rewrite fΣ_o.
    - rewrite fΣ_j, lookup_insert_ne by done. rewrite HT'.
      rewrite Heq, (lookup_union_Some_l _ _ _ _ HT') in HT. done.
  Qed.

  Lemma ff_inj x y b b' : is_thread ρ x -> is_thread ρ y -> ff x b = ff y b' -> x = y.
  Proof.
    intros Hx Hy.
    destruct (ff_spec x b) as [[-> _]|(->&_&->)], (ff_spec y b') as [[-> _]|(->&_&->)]; [done| | |done].
    - destruct (rho_thread x Hx) as [->|(?&?&?&_)]; [done|]. intros ->; done.
    - destruct (rho_thread y Hy) as [->|(?&?&?&_)]; [done|]. intros <-; done.
  Qed.

  Lemma fork_generic a c r' :
    (a = i ∧ c = j) ∨ (a = j ∧ c = i) -> r' a < r' c ->
    (∀ b, ρf !! b = Some Barrier -> r' (ff (up b) b) < r' (ff (dn b) b)) ->
    (∀ b, ρf !! b = Some Barrier -> ff (dn b) b ≠ c) ->
    inv_at ρ' fΣ r' (λ b, if decide (b = n) then a else ff (up b) b)
                    (λ b, if decide (b = n) then c else ff (dn b) b).
  Proof.
    intros Hac Hrac HR2 HR3. destruct Σ12_n as [H1n H2n].
    pose proof Hm as [HΣi HΣd].
    assert (Hbar : ∀ b, ρf !! b = Some Barrier -> ρ !! b = Some Barrier).
    { intros b Hb. rewrite lookup_insert_ne; [done|]. intros ->; congruence. }
    constructor.
    - intros x e Hx. apply rho'_lookup in Hx as [(->&[= ->])|[(->&[= ->])|[(->&[=])|(?&?&?&Hx)]]].
      + rewrite fΣ_i, insert_union_singleton_l. apply Hplug; [constructor|].
        by apply map_disjoint_singleton_l.
      + rewrite fΣ_j. eapply (RApp _ ∅ ∅ _ Σ1 {[n := FunT Lin t2 t1]}).
        * apply env_split_empty_2.
        * split; [by apply insert_union_singleton_r|by apply map_disjoint_singleton_r].
        * constructor; [apply env_unr_empty|exact Hv].
        * constructor; [apply env_unr_empty|constructor].
      + rewrite fΣ_o by done. apply (inv_typed _ _ _ _ _ Hinv x e).
        by rewrite lookup_insert_ne.
    - intros x e b T Hx Hb.
      assert (Hown : ∀ x0, is_thread ρ x0 -> Σs x0 !! b = Some T -> ff x0 b = x ->
        ρ' !! b = Some Barrier ∧ (x = ff (up b) b ∨ x = ff (dn b) b)).
      { intros x0 [e0 He0] HT Hff.
        destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ He0 HT) as [Hb' Hud].
        destruct (rho_barrier b Hb') as (?&?&?&Hbf).
        rewrite rho'_o by done. split; [done|].
        destruct Hud as [<-|<-]; auto. }
      apply rho'_lookup in Hx as [(->&_)|[(->&_)|[(->&[=])|(?&?&?&Hx)]]].
      + rewrite fΣ_i in Hb. destruct (decide (b = n)) as [->|Hbn].
        { split; [apply rho'_n|]. naive_solver. }
        rewrite lookup_insert_ne in Hb by done.
        apply (Hown i i_thread).
        * rewrite HΣi. by apply lookup_union_Some_r.
        * destruct (ff_spec i b) as [[? _]|(_&[? Hs]&_)]; [done|].
          exfalso. eapply map_disjoint_spec; [exact HΣd|exact Hs|exact Hb].
      + rewrite fΣ_j in Hb. destruct (decide (b = n)) as [->|Hbn].
        { split; [apply rho'_n|]. naive_solver. }
        rewrite lookup_insert_ne in Hb by done.
        apply (Hown i i_thread).
        * rewrite HΣi. by apply lookup_union_Some_l.
        * destruct (ff_spec i b) as [[_ Hs]|(_&_&?)]; [|done].
          exfalso. apply Hs; [done|eauto].
      + rewrite fΣ_o in Hb by done.
        assert (Hxt : is_thread ρ x) by (eexists; rewrite lookup_insert_ne; [exact Hx|done]).
        destruct (decide (b = n)) as [->|Hbn].
        { by rewrite (Σs_n x Hxt) in Hb. }
        apply (Hown x Hxt Hb). unfold ff. by rewrite decide_False.
    - intros b Hb. apply rho'_lookup in Hb as [(->&[=])|[(->&[=])|[(->&_)|(?&?&Hbn&Hb)]]].
      + rewrite !decide_True by done.
        destruct Hac as [[-> ->]|[-> ->]].
        * split_and!; [eexists; apply rho'_i|eexists; apply rho'_j|done|].
          exists t1, t2. rewrite fΣ_i, fΣ_j, !lookup_insert_eq. done.
        * split_and!; [eexists; apply rho'_j|eexists; apply rho'_i|done|].
          exists t2, t1. rewrite fΣ_i, fΣ_j, !lookup_insert_eq. done.
      + rewrite !decide_False by done.
        destruct (inv_bar _ _ _ _ _ Hinv b (Hbar b Hb)) as (Hu&Hd&_&s1&s2&Hs1&Hs2).
        split_and!; [by apply ff_thread|by apply ff_thread|by apply HR2|].
        exists s1, s2. split; by apply ff_lookup.
    - intros b b' Hb Hb'.
      apply rho'_lookup in Hb as [(->&[=])|[(->&[=])|[(->&_)|(?&?&Hbn&Hb)]]];
      apply rho'_lookup in Hb' as [(->&[=])|[(->&[=])|[(->&_)|(?&?&Hbn'&Hb')]]]; [done| | |].
      + rewrite decide_True, decide_False by done. intros Heq. exfalso. apply (HR3 b' Hb'). by symmetry.
      + rewrite decide_False, decide_True by done. intros Heq. exfalso. by apply (HR3 b Hb).
      + rewrite !decide_False by done. intros Heq.
        destruct (inv_bar _ _ _ _ _ Hinv b (Hbar b Hb)) as (_&Hd&_).
        destruct (inv_bar _ _ _ _ _ Hinv b' (Hbar b' Hb')) as (_&Hd'&_).
        apply (inv_dn _ _ _ _ _ Hinv); [by apply Hbar|by apply Hbar|].
        by eapply ff_inj.
  Qed.

  Lemma fork_inv : inv ρ'.
  Proof.
    assert (Hfacts : ∀ b, ρf !! b = Some Barrier ->
      r (up b) < r (dn b) ∧ up b ≠ j ∧ dn b ≠ j).
    { intros b Hb. assert (ρ !! b = Some Barrier) as Hb'.
      { rewrite lookup_insert_ne; [done|]. intros ->; congruence. }
      assert (Hnj : ∀ x, is_thread ρ x -> x ≠ j).
      { intros x Hx. by destruct (rho_thread x Hx) as [->|(?&?&?&_)]. }
      destruct (inv_bar _ _ _ _ _ Hinv b Hb') as (Hu&Hd&Hr&_).
      split_and!; [done|by apply Hnj|by apply Hnj]. }
    destruct (classic (∃ p, ρf !! p = Some Barrier ∧ dn p = i ∧ is_Some (Σ1 !! p)))
      as [(p&Hp&Hdp&Hmp)|HnP].
    - eexists _, (λ x, if decide (x = j) then 2 * r i else 2 * r x + 1), _, _.
      apply (fork_generic j i).
      + by right.
      + simpl. rewrite decide_True, decide_False by done. lia.
      + intros b Hb. destruct (Hfacts b Hb) as (Hr&Hu&Hd). simpl.
        revert Hr Hu Hd. generalize (up b) (dn b). intros u d Hr Hu Hd.
        destruct (ff_spec u b) as [[-> _]|(->&_&->)];
        destruct (ff_spec d b) as [[-> _]|(->&_&->)];
        repeat case_decide; subst; lia.
      + intros b Hb. destruct (ff_spec (dn b) b) as [[-> Hs]|(_&_&->)]; [|done].
        intros Hdb. apply Hs; [done|]. rewrite (inv_dn _ _ _ _ _ Hinv b p); [done| | |congruence].
        * rewrite lookup_insert_ne; [done|]. intros ->; congruence.
        * rewrite lookup_insert_ne; [done|]. intros ->; congruence.
    - eexists _, (λ x, if decide (x = j) then 2 * r i + 1 else 2 * r x), _, _.
      apply (fork_generic i j).
      + by left.
      + simpl. repeat case_decide; try congruence; lia.
      + intros b Hb. destruct (Hfacts b Hb) as (Hr&Hu&Hd). simpl.
        assert (Hnm : dn b = i -> ¬is_Some (Σ1 !! b)) by (intros ? ?; apply HnP; eauto).
        revert Hr Hu Hd Hnm. generalize (up b) (dn b). intros u d Hr Hu Hd Hnm.
        destruct (ff_spec u b) as [[-> _]|(->&_&->)];
        destruct (ff_spec d b) as [[-> _]|(->&Hs&->)];
        try (exfalso; by apply Hnm);
        repeat case_decide; subst; lia.
      + intros b Hb. destruct (Hfacts b Hb) as (_&_&Hd).
        destruct (ff_spec (dn b) b) as [[-> _]|(?&?&->)]; [done|].
        exfalso. apply HnP. eauto.
  Qed.
End fork.


Section sync.
  Context (ρf : gmap nat obj) (i j n : nat) (k1 k2 : expr -> expr) (v1 v2 : val).
  Context (Hi : ρf !! i = None) (Hj : ρf !! j = None) (Hn : ρf !! n = None).
  Context (Hij : i ≠ j) (Hin : i ≠ n) (Hjn : j ≠ n).
  Context (Σs : nat -> gmap nat type) (r up dn : nat -> nat).
  Local Notation ρ := (<[i:=Thread (k1 (App (Val (BarrierV n)) (Val v1)))]>
    (<[j:=Thread (k2 (App (Val (BarrierV n)) (Val v2)))]> (<[n:=Barrier]> ρf))).
  Local Notation ρ' := (<[i:=Thread (k1 (Val v2))]> (<[j:=Thread (k2 (Val v1))]> ρf)).
  Context (Hinv : inv_at ρ Σs r up dn) (Hup : up n = i) (Hdn : dn n = j).
  Context (a1 b1 a2 b2 : type) (Σv1 Σr1 Σv2 Σr2 : gmap nat type).
  Context (HΣi : Σs i = <[n:=FunT Lin a1 b1]> (Σv1 ∪ Σr1)) (Hni : (Σv1 ∪ Σr1) !! n = None)
    (Hd1 : Σv1 ##ₘ Σr1) (Hv1 : vtyped Σv1 v1 a1)
    (Hp1 : ∀ v' Σ', vtyped Σ' v' b1 -> Σ' ##ₘ Σr1 -> rtyped ∅ (Σ' ∪ Σr1) (k1 (Val v')) UnitT).
  Context (HΣj : Σs j = <[n:=FunT Lin a2 b2]> (Σv2 ∪ Σr2)) (Hnj : (Σv2 ∪ Σr2) !! n = None)
    (Hd2 : Σv2 ##ₘ Σr2) (Hv2 : vtyped Σv2 v2 a2)
    (Hp2 : ∀ v' Σ', vtyped Σ' v' b2 -> Σ' ##ₘ Σr2 -> rtyped ∅ (Σ' ∪ Σr2) (k2 (Val v')) UnitT).

  Definition gg x b :=
    if decide (x = i) then (if decide (is_Some (Σv1 !! b)) then j else i)
    else if decide (x = j) then (if decide (is_Some (Σv2 !! b)) then i else j) else x.
  Definition gΣ x := if decide (x = i) then Σv2 ∪ Σr1
     else if decide (x = j) then Σv1 ∪ Σr2 else Σs x.

  Lemma gΣ_i : gΣ i = Σv2 ∪ Σr1.
  Proof. unfold gΣ. by rewrite decide_True. Qed.
  Lemma gΣ_j : gΣ j = Σv1 ∪ Σr2.
  Proof. unfold gΣ. rewrite decide_False by congruence. by rewrite decide_True. Qed.
  Lemma gΣ_o x : x ≠ i -> x ≠ j -> gΣ x = Σs x.
  Proof. intros. unfold gΣ. by rewrite !decide_False. Qed.

  Lemma gg_spec x b :
    (gg x b = x ∧ (x = i -> ¬is_Some (Σv1 !! b)) ∧ (x = j -> ¬is_Some (Σv2 !! b))) ∨
    (x = i ∧ is_Some (Σv1 !! b) ∧ gg x b = j) ∨
    (x = j ∧ is_Some (Σv2 !! b) ∧ gg x b = i).
  Proof. unfold gg. repeat case_decide; subst; naive_solver. Qed.

  Lemma s_rho_lookup x o : ρ !! x = Some o ->
    (x = i ∧ o = Thread (k1 (App (Val (BarrierV n)) (Val v1)))) ∨
    (x = j ∧ o = Thread (k2 (App (Val (BarrierV n)) (Val v2)))) ∨
    (x = n ∧ o = Barrier) ∨
    (x ≠ i ∧ x ≠ j ∧ x ≠ n ∧ ρf !! x = Some o).
  Proof. rewrite !lookup_insert_Some. naive_solver. Qed.

  Lemma s_rho'_lookup x o : ρ' !! x = Some o ->
    (x = i ∧ o = Thread (k1 (Val v2))) ∨
    (x = j ∧ o = Thread (k2 (Val v1))) ∨
    (x ≠ i ∧ x ≠ j ∧ ρf !! x = Some o).
  Proof. rewrite !lookup_insert_Some. naive_solver. Qed.

  Lemma s_rho_o x : x ≠ i -> x ≠ j -> x ≠ n -> ρ !! x = ρf !! x.
  Proof. intros. by rewrite !lookup_insert_ne. Qed.
  Lemma s_rho'_o x : x ≠ i -> x ≠ j -> ρ' !! x = ρf !! x.
  Proof. intros. by rewrite !lookup_insert_ne. Qed.
  Lemma s_rho_n : ρ !! n = Some Barrier.
  Proof. rewrite !lookup_insert_ne by done. apply lookup_insert_eq. Qed.
  Lemma s_i_thread : is_thread ρ i.
  Proof. eexists. apply lookup_insert_eq. Qed.
  Lemma s_j_thread : is_thread ρ j.
  Proof. eexists. rewrite lookup_insert_ne by done. apply lookup_insert_eq. Qed.
  Lemma s_i'_thread : is_thread ρ' i.
  Proof. eexists. apply lookup_insert_eq. Qed.
  Lemma s_j'_thread : is_thread ρ' j.
  Proof. eexists. rewrite lookup_insert_ne by done. apply lookup_insert_eq. Qed.

  Lemma s_rank : r i < r j.
  Proof. destruct (inv_bar _ _ _ _ _ Hinv n s_rho_n) as (_&_&Hr&_). by rewrite Hup, Hdn in Hr. Qed.

  Lemma s_types : b1 = a2 ∧ b2 = a1.
  Proof.
    destruct (inv_bar _ _ _ _ _ Hinv n s_rho_n) as (_&_&_&t1&t2&H1&H2).
    rewrite Hup, HΣi, lookup_insert_eq in H1. rewrite Hdn, HΣj, lookup_insert_eq in H2.
    simplify_eq. done.
  Qed.

  Lemma s_barrier_b b : ρ !! b = Some Barrier -> b ≠ n -> b ≠ i ∧ b ≠ j ∧ ρf !! b = Some Barrier.
  Proof.
    intros Hb Hbn. apply s_rho_lookup in Hb as [(_&[=])|[(_&[=])|[(?&_)|(?&?&_&?)]]]; done.
  Qed.

  Lemma s_dn_ne_j b : ρ !! b = Some Barrier -> b ≠ n -> dn b ≠ j.
  Proof.
    intros Hb Hbn Hd. apply Hbn. apply (inv_dn _ _ _ _ _ Hinv); [done|apply s_rho_n|congruence].
  Qed.

  Lemma s_shared b T T' : Σs i !! b = Some T -> Σs j !! b = Some T' -> b = n.
  Proof.
    intros H1 H2. destruct (decide (b = n)) as [|Hbn]; [done|exfalso].
    assert (Hti : ρ !! i = Some (Thread (k1 (App (Val (BarrierV n)) (Val v1))))) by apply lookup_insert_eq.
    assert (Htj : ρ !! j = Some (Thread (k2 (App (Val (BarrierV n)) (Val v2))))).
    { rewrite lookup_insert_ne by done. apply lookup_insert_eq. }
    destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ Hti H1) as [Hb [Hu1|Hd1']];
    destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ Htj H2) as [_ [Hu2|Hd2']].
    - congruence.
    - by apply (s_dn_ne_j b).
    - destruct (inv_bar _ _ _ _ _ Hinv b Hb) as (_&_&Hr&_).
      rewrite <-Hu2, <-Hd1' in Hr. pose proof s_rank. lia.
    - congruence.
  Qed.

  Lemma Σi_lookup b : b ≠ n -> Σs i !! b = (Σv1 ∪ Σr1) !! b.
  Proof. intros. by rewrite HΣi, lookup_insert_ne. Qed.
  Lemma Σj_lookup b : b ≠ n -> Σs j !! b = (Σv2 ∪ Σr2) !! b.
  Proof. intros. by rewrite HΣj, lookup_insert_ne. Qed.

  Lemma s_disj1 : Σv2 ##ₘ Σr1.
  Proof.
    apply map_disjoint_spec. intros b x y H2 H1.
    apply lookup_union_None in Hni as [_ Hn1]. apply lookup_union_None in Hnj as [Hn2 _].
    assert (b ≠ n) as Hbn by congruence.
    apply Hbn. apply (s_shared b y x).
    - rewrite Σi_lookup by done. by apply lookup_union_Some_r.
    - rewrite Σj_lookup by done. by apply lookup_union_Some_l.
  Qed.
  Lemma s_disj2 : Σv1 ##ₘ Σr2.
  Proof.
    apply map_disjoint_spec. intros b x y H1 H2.
    apply lookup_union_None in Hni as [Hn1 _]. apply lookup_union_None in Hnj as [_ Hn2].
    assert (b ≠ n) as Hbn by congruence.
    apply Hbn. apply (s_shared b x y).
    - rewrite Σi_lookup by done. by apply lookup_union_Some_l.
    - rewrite Σj_lookup by done. by apply lookup_union_Some_r.
  Qed.

  Lemma gg_thread x b : is_thread ρ x -> x ≠ n -> is_thread ρ' (gg x b).
  Proof.
    intros [e He] Hxn.
    destruct (gg_spec x b) as [(->&_&_)|[(->&_&->)|(->&_&->)]];
      [|apply s_j'_thread|apply s_i'_thread].
    destruct (decide (x = i)) as [->|?]; [apply s_i'_thread|].
    destruct (decide (x = j)) as [->|?]; [apply s_j'_thread|].
    exists e. rewrite s_rho'_o by done. by rewrite s_rho_o in He.
  Qed.

  Lemma gg_lookup x b T : is_thread ρ x -> b ≠ n -> Σs x !! b = Some T ->
    gΣ (gg x b) !! b = Some T.
  Proof.
    intros Hx Hbn HT.
    destruct (gg_spec x b) as [(->&Hx1&Hx2)|[(->&[T' HT']&->)|(->&[T' HT']&->)]].
    - destruct (decide (x = i)) as [->|?].
      + rewrite gΣ_i. rewrite Σi_lookup in HT by done.
        assert (Σv1 !! b = None) as Hb1 by (destruct (Σv1 !! b) eqn:E; [exfalso; apply Hx1; eauto|done]).
        rewrite lookup_union_r in HT by done. apply lookup_union_Some_r; [apply s_disj1|done].
      + destruct (decide (x = j)) as [->|?].
        * rewrite gΣ_j. rewrite Σj_lookup in HT by done.
          assert (Σv2 !! b = None) as Hb2 by (destruct (Σv2 !! b) eqn:E; [exfalso; apply Hx2; eauto|done]).
          rewrite lookup_union_r in HT by done. apply lookup_union_Some_r; [apply s_disj2|done].
      * by rewrite gΣ_o.
    - rewrite gΣ_j. rewrite Σi_lookup, (lookup_union_Some_l _ _ _ _ HT') in HT by done.
      simplify_eq. by apply lookup_union_Some_l.
    - rewrite gΣ_i. rewrite Σj_lookup, (lookup_union_Some_l _ _ _ _ HT') in HT by done.
      simplify_eq. by apply lookup_union_Some_l.
  Qed.

  Lemma gg_inj x y b b' : x ≠ j -> y ≠ j -> is_thread ρ x -> is_thread ρ y ->
    gg x b = gg y b' -> x = y.
  Proof.
    intros Hxj Hyj _ _.
    destruct (gg_spec x b) as [(->&_&_)|[(->&_&->)|(->&_&->)]]; [|clear Hxj|done];
    (destruct (gg_spec y b') as [(->&_&_)|[(->&_&->)|(->&_&->)]]; [|clear Hyj|done]); try done.
  Qed.

  Lemma sync_generic r' :
    (∀ b, ρf !! b = Some Barrier -> r' (gg (up b) b) < r' (gg (dn b) b)) ->
    inv_at ρ' gΣ r' (λ b, gg (up b) b) (λ b, gg (dn b) b).
  Proof.
    intros HR2. destruct s_types as [Hb1 Hb2].
    assert (Hbar : ∀ b, ρf !! b = Some Barrier -> ρ !! b = Some Barrier ∧ b ≠ n).
    { intros b Hb. split; [|congruence]. rewrite s_rho_o; [done|..]; congruence. }
    constructor.
    - intros x e Hx. apply s_rho'_lookup in Hx as [(->&[= ->])|[(->&[= ->])|(?&?&Hx)]].
      + rewrite gΣ_i. apply Hp1; [by rewrite Hb1|apply s_disj1].
      + rewrite gΣ_j. apply Hp2; [by rewrite Hb2|apply s_disj2].
      + rewrite gΣ_o by done. apply (inv_typed _ _ _ _ _ Hinv x e).
        rewrite s_rho_o; [done..|]. congruence.
    - intros x e b T Hx Hb.
      assert (Hown : ∀ x0, is_thread ρ x0 -> Σs x0 !! b = Some T -> gg x0 b = x -> b ≠ n ->
        ρ' !! b = Some Barrier ∧ (x = gg (up b) b ∨ x = gg (dn b) b)).
      { intros x0 [e0 He0] HT Hgg Hbn.
        destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ He0 HT) as [Hb' Hud].
        destruct (s_barrier_b b Hb' Hbn) as (?&?&Hbf).
        rewrite s_rho'_o by done. split; [done|].
        destruct Hud as [<-|<-]; auto. }
      apply s_rho'_lookup in Hx as [(->&_)|[(->&_)|(?&?&Hx)]].
      + rewrite gΣ_i in Hb. apply (lookup_union_Some _ _ _ _ s_disj1) in Hb as [Hb|Hb].
        * apply lookup_union_None in Hnj as [Hn2 _].
          assert (b ≠ n) by congruence.
          apply (Hown j s_j_thread); [| |done].
          -- rewrite Σj_lookup by done. by apply lookup_union_Some_l.
          -- destruct (gg_spec j b) as [(_&_&Hs)|[(?&_&_)|(_&_&?)]]; [|done|done].
             exfalso. apply Hs; eauto.
        * apply lookup_union_None in Hni as [_ Hn1].
          assert (b ≠ n) by congruence.
          apply (Hown i s_i_thread); [| |done].
          -- rewrite Σi_lookup by done. by apply lookup_union_Some_r.
          -- destruct (gg_spec i b) as [(?&_&_)|[(_&[? Hs]&_)|(?&_&_)]]; [done| |done].
             exfalso. eapply map_disjoint_spec; [exact Hd1|exact Hs|exact Hb].
      + rewrite gΣ_j in Hb. apply (lookup_union_Some _ _ _ _ s_disj2) in Hb as [Hb|Hb].
        * apply lookup_union_None in Hni as [Hn1 _].
          assert (b ≠ n) by congruence.
          apply (Hown i s_i_thread); [| |done].
          -- rewrite Σi_lookup by done. by apply lookup_union_Some_l.
          -- destruct (gg_spec i b) as [(_&Hs&_)|[(_&_&?)|(?&_&_)]]; [|done|done].
             exfalso. apply Hs; eauto.
        * apply lookup_union_None in Hnj as [_ Hn2].
          assert (b ≠ n) by congruence.
          apply (Hown j s_j_thread); [| |done].
          -- rewrite Σj_lookup by done. by apply lookup_union_Some_r.
          -- destruct (gg_spec j b) as [(?&_&_)|[(?&_&_)|(_&[? Hs]&_)]]; [done|done|].
             exfalso. eapply map_disjoint_spec; [exact Hd2|exact Hs|exact Hb].
      + rewrite gΣ_o in Hb by done.
        assert (Hxn : x ≠ n) by congruence.
        assert (Hxt : is_thread ρ x) by (eexists; rewrite s_rho_o; [exact Hx|done..]).
        destruct (decide (b = n)) as [->|Hbn].
        { exfalso. destruct Hxt as [e' He'].
          destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ He' Hb) as [_ [?|?]]; congruence. }
        apply (Hown x Hxt Hb); [|done]. unfold gg. by rewrite !decide_False.
    - intros b Hb. apply s_rho'_lookup in Hb as [(->&[=])|[(->&[=])|(?&?&Hb)]].
      destruct (Hbar b Hb) as [Hb' Hbn].
      destruct (inv_bar _ _ _ _ _ Hinv b Hb') as (Hu&Hd&_&s1&s2&Hs1&Hs2).
      assert (up b ≠ n) by (destruct Hu as [? Hu]; intros Heq; rewrite Heq, s_rho_n in Hu; done).
      assert (dn b ≠ n) by (destruct Hd as [? Hd]; intros Heq; rewrite Heq, s_rho_n in Hd; done).
      split_and!; [by apply gg_thread|by apply gg_thread|by apply HR2|].
      exists s1, s2. split; by apply gg_lookup.
    - intros b b' Hb Hb'.
      apply s_rho'_lookup in Hb as [(->&[=])|[(->&[=])|(?&?&Hb)]].
      apply s_rho'_lookup in Hb' as [(->&[=])|[(->&[=])|(?&?&Hb')]].
      destruct (Hbar b Hb) as [Hbb Hbn], (Hbar b' Hb') as [Hbb' Hbn'].
      intros Heq.
      destruct (inv_bar _ _ _ _ _ Hinv b Hbb) as (_&Hd&_).
      destruct (inv_bar _ _ _ _ _ Hinv b' Hbb') as (_&Hd'&_).
      apply (inv_dn _ _ _ _ _ Hinv); [done|done|].
      eapply gg_inj; [by apply s_dn_ne_j|by apply s_dn_ne_j|done|done|done].
  Qed.

  Lemma sync_inv : inv ρ'.
  Proof.
    pose proof s_rank as Hrij.
    assert (Hfacts : ∀ b, ρf !! b = Some Barrier ->
      r (up b) < r (dn b) ∧ dn b ≠ j ∧ ¬(up b = j ∧ dn b = i)).
    { intros b Hb. assert (Hbn : b ≠ n) by congruence.
      assert (Hb' : ρ !! b = Some Barrier) by (rewrite s_rho_o; [done|..]; congruence).
      destruct (inv_bar _ _ _ _ _ Hinv b Hb') as (Hu&Hd&Hr&s1&s2&Hs1&Hs2).
      split_and!; [done|by apply s_dn_ne_j|].
      intros [Hu' Hd']. apply Hbn. rewrite Hu' in Hs1. rewrite Hd' in Hs2.
      by apply (s_shared b _ _ Hs2 Hs1). }
    destruct (classic (∃ p, ρf !! p = Some Barrier ∧ dn p = i ∧ is_Some (Σv1 !! p)))
      as [(p&Hp&Hdp&Hmp)|HnP].
    - assert (Hrp : r (up p) < r i).
      { destruct (Hfacts p Hp) as (Hr&_&_). by rewrite Hdp in Hr. }
      eexists _, (λ x, if decide (x = j) then 2 * r (up p) + 1 else 2 * r x), _, _.
      apply sync_generic.
      intros b Hb. destruct (Hfacts b Hb) as (Hr&Hd&Hud). simpl.
      assert (Hpb : dn b = i -> is_Some (Σv1 !! b) -> up b = up p).
      { intros Hdb _. f_equal. apply (inv_dn _ _ _ _ _ Hinv).
        - rewrite s_rho_o; [done|..]; congruence.
        - rewrite s_rho_o; [done|..]; congruence.
        - congruence. }
      revert Hr Hd Hud Hpb. generalize (up b) (dn b). intros u d Hr Hd Hud Hpb.
      destruct (gg_spec u b) as [(->&_&_)|[(->&_&->)|(->&_&->)]];
      destruct (gg_spec d b) as [(->&_&_)|[(->&Hm&->)|(->&_&->)]];
      try (specialize (Hpb eq_refl Hm); subst u);
      repeat case_decide; subst; lia.
    - eexists _, (λ x, if decide (x = j) then 0 else 2 * r x + 1), _, _.
      apply sync_generic.
      intros b Hb. destruct (Hfacts b Hb) as (Hr&Hd&Hud). simpl.
      assert (Hnm : dn b = i -> ¬is_Some (Σv1 !! b)) by (intros ? ?; apply HnP; eauto).
      revert Hr Hd Hud Hnm. generalize (up b) (dn b). intros u d Hr Hd Hud Hnm.
      destruct (gg_spec u b) as [(->&_&_)|[(->&_&->)|(->&_&->)]];
      destruct (gg_spec d b) as [(->&_&_)|[(->&Hm&->)|(->&_&->)]];
      try (exfalso; by apply Hnm);
      repeat case_decide; subst; lia.
  Qed.
End sync.


Lemma inv_fork_step (ρf : gmap nat obj) i j n k v :
  ρf !! i = None -> ρf !! j = None -> ρf !! n = None -> i ≠ j -> i ≠ n -> j ≠ n -> ctx k ->
  inv (<[i:=Thread (k (Fork (Val v)))]> ρf) ->
  inv (<[i:=Thread (k (Val (BarrierV n)))]>
    (<[j:=Thread (App (Val v) (Val (BarrierV n)))]> (<[n:=Barrier]> ρf))).
Proof.
  intros Hi Hj Hn Hij Hin Hjn Hk (Σs&r&up&dn&Hinv).
  pose proof (inv_typed _ _ _ _ _ Hinv i _ (lookup_insert_eq _ _ _)) as Ht.
  destruct (fork_typed _ _ _ _ Hk Ht) as (t1&t2&Σ1&Σ2&Hm&Hv&Hp).
  eapply fork_inv; eauto.
Qed.

Lemma inv_sync_step (ρf : gmap nat obj) i j n k1 k2 v1 v2 :
  ρf !! i = None -> ρf !! j = None -> ρf !! n = None -> i ≠ j -> i ≠ n -> j ≠ n ->
  ctx k1 -> ctx k2 ->
  inv (<[i:=Thread (k1 (App (Val (BarrierV n)) (Val v1)))]>
    (<[j:=Thread (k2 (App (Val (BarrierV n)) (Val v2)))]> (<[n:=Barrier]> ρf))) ->
  inv (<[i:=Thread (k1 (Val v2))]> (<[j:=Thread (k2 (Val v1))]> ρf)).
Proof.
  intros Hi Hj Hn Hij Hin Hjn Hk1 Hk2 (Σs&r&up&dn&Hinv).
  assert (Hti : (<[i:=Thread (k1 (App (Val (BarrierV n)) (Val v1)))]>
    (<[j:=Thread (k2 (App (Val (BarrierV n)) (Val v2)))]> (<[n:=Barrier]> ρf))) !! i =
    Some (Thread (k1 (App (Val (BarrierV n)) (Val v1))))) by apply lookup_insert_eq.
  assert (Htj : (<[i:=Thread (k1 (App (Val (BarrierV n)) (Val v1)))]>
    (<[j:=Thread (k2 (App (Val (BarrierV n)) (Val v2)))]> (<[n:=Barrier]> ρf))) !! j =
    Some (Thread (k2 (App (Val (BarrierV n)) (Val v2))))).
  { rewrite lookup_insert_ne by done. apply lookup_insert_eq. }
  pose proof (inv_typed _ _ _ _ _ Hinv _ _ Hti) as Ht1.
  pose proof (inv_typed _ _ _ _ _ Hinv _ _ Htj) as Ht2.
  destruct (blocked_typed _ _ _ _ _ Hk1 Ht1) as (a1&b1&Σv1&Σr1&HΣi&Hni&Hd1&Hv1&Hp1).
  destruct (blocked_typed _ _ _ _ _ Hk2 Ht2) as (a2&b2&Σv2&Σr2&HΣj&Hnj&Hd2&Hv2&Hp2).
  assert (Σs i !! n = Some (FunT Lin a1 b1)) as Hin' by (rewrite HΣi; apply lookup_insert_eq).
  assert (Σs j !! n = Some (FunT Lin a2 b2)) as Hjn' by (rewrite HΣj; apply lookup_insert_eq).
  destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ Hti Hin') as [_ [Hu1|Hd1']];
  destruct (inv_own _ _ _ _ _ Hinv _ _ _ _ Htj Hjn') as [_ [Hu2|Hd2']]; try congruence.
  - eapply sync_inv; eauto.
  - rewrite (insert_insert_ne _ i j) by done.
    rewrite (insert_insert_ne _ i j) in Hinv by done.
    eapply (sync_inv ρf j i n k2 k1 v2 v1); eauto.
Qed.

Lemma inv_step i (ρ ρ' : cfg) : step i ρ ρ' -> inv ρ -> inv ρ'.
Proof.
  intros [ρl ρl' ρf i' Hd Hd' Hl] Hinv. destruct Hl; unfold cfg in *.
  - rewrite <-insert_union_singleton_l in Hinv |- *.
    apply map_disjoint_singleton_l in Hd.
    destruct Hinv as (Σs&r&up&dn&Hinv). exists Σs, r, up, dn.
    eapply inv_pure; [done|exact Hinv|].
    intros Ht. destruct (ctx_typed _ _ _ _ H Ht) as (Σ1&Σ2&t'&[HΣ Hd12]&H1&Hp).
    rewrite HΣ. apply Hp; [done|]. by eapply pure_preservation.
  - rewrite <-insert_union_singleton_l in Hinv. rewrite (left_id_L ∅ (∪)).
    apply map_disjoint_singleton_l in Hd.
    destruct Hinv as (Σs&r&up&dn&Hinv). exists Σs, r, up, dn.
    by eapply inv_exit.
  - rewrite <-insert_union_singleton_l in Hinv.
    rewrite <-!insert_union_l, <-insert_union_singleton_l.
    apply map_disjoint_singleton_l in Hd.
    apply map_disjoint_insert_l in Hd' as [Hi' Hd'].
    apply map_disjoint_insert_l in Hd' as [Hj' Hd'].
    apply map_disjoint_singleton_l in Hd'.
    by apply inv_fork_step.
  - rewrite <-!insert_union_l, <-insert_union_singleton_l in Hinv.
    rewrite <-!insert_union_l, <-insert_union_singleton_l.
    apply map_disjoint_insert_l in Hd as [Hi' Hd].
    apply map_disjoint_insert_l in Hd as [Hj' Hd].
    apply map_disjoint_singleton_l in Hd.
    by apply (inv_sync_step ρf i0 j n k1 k2 v1 v2).
Qed.

Lemma inv_init e : typed ∅ e UnitT -> inv {[0 := Thread e]}.
Proof.
  intros Ht. exists (λ _, ∅), (λ _, 0), (λ _, 0), (λ _, 0). constructor.
  - intros i e0. rewrite lookup_singleton_Some. intros [? Heq]; simplify_eq.
    by apply typed_rtyped.
  - intros i e0 b t _. by rewrite lookup_empty.
  - intros b. rewrite lookup_singleton_Some. by intros [_ ?].
  - intros b b'. rewrite lookup_singleton_Some. by intros [_ ?].
Qed.

Theorem typed_global_progress e ρ :
  typed ∅ e UnitT -> steps {[ 0 := Thread e ]} ρ -> global_progress ρ.
Proof.
  intros Ht Hs. apply inv_progress.
  assert (Hpres : ∀ x y, rtc step' x y -> inv x -> inv y).
  { induction 1 as [|x y z [i Hi] _ IH]; [done|]. intros Hx. apply IH. by eapply inv_step. }
  apply (Hpres _ _ Hs). by apply inv_init.
Qed.


