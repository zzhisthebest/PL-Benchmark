From diris.lambdabar Require Import definitions.
From Stdlib Require Import FunctionalExtensionality.

(* ================= Part 0: definitions (fixed) ================= *)

(* barrier environments: barrier name -> type of the end held *)
Notation benv := (gmap nat type).
Definition bsplit (Δ Δ1 Δ2 : benv) := Δ = Δ1 ∪ Δ2 ∧ Δ1 ##ₘ Δ2.

(* Runtime typing: like [typed], but also types values (including barrier
   ends), tracking the barrier ends owned in the first index. *)
Inductive rtyped : benv -> env -> expr -> type -> Prop :=
  | RVar Γ x t :
    env_var Γ x t ->
    rtyped ∅ Γ (Var x) t
  | RFun Δ Γ Γ' x e t1 t2 l :
    env_bind Γ' x t1 Γ ->
    (l = Unr -> env_unr Γ ∧ Δ = ∅) ->
    rtyped Δ Γ' e t2 ->
    rtyped Δ Γ (Fun x e) (FunT l t1 t2)
  | RApp Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 l :
    env_split Γ Γ1 Γ2 -> bsplit Δ Δ1 Δ2 ->
    rtyped Δ1 Γ1 e1 (FunT l t1 t2) ->
    rtyped Δ2 Γ2 e2 t1 ->
    rtyped Δ Γ (App e1 e2) t2
  | RUnit Γ :
    env_unr Γ ->
    rtyped ∅ Γ Unit UnitT
  | RPair Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 :
    env_split Γ Γ1 Γ2 -> bsplit Δ Δ1 Δ2 ->
    rtyped Δ1 Γ1 e1 t1 ->
    rtyped Δ2 Γ2 e2 t2 ->
    rtyped Δ Γ (Pair e1 e2) (PairT t1 t2)
  | RLetPair Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 t :
    env_split Γ Γ1 Γ2 -> bsplit Δ Δ1 Δ2 ->
    rtyped Δ1 Γ1 e1 (PairT t1 t2) ->
    rtyped Δ2 Γ2 e2 (FunT Lin t1 (FunT Lin t2 t)) ->
    rtyped Δ Γ (LetPair e1 e2) t
  | RSum Δ Γ n (ts : fin n -> type) i e :
    rtyped Δ Γ e (ts i) ->
    rtyped Δ Γ (Sum i e) (SumT n ts)
  | RMatchSum n Δ Δ1 Δ2 Γ Γ1 Γ2 t (ts : fin n -> type) es e :
    env_split Γ Γ1 Γ2 -> bsplit Δ Δ1 Δ2 ->
    (n = 0 -> env_unr Γ2 ∧ Δ2 = ∅) ->
    rtyped Δ1 Γ1 e (SumT n ts) ->
    (∀ i, rtyped Δ2 Γ2 (es i) (FunT Lin (ts i) t)) ->
    rtyped Δ Γ (MatchSum n e es) t
  | RFork Δ Γ e t1 t2 :
    rtyped Δ Γ e (FunT Lin (FunT Lin t2 t1) UnitT) ->
    rtyped Δ Γ (Fork e) (FunT Lin t1 t2)
  (* values *)
  | RValFun Δ Γ x e t1 t2 l :
    env_unr Γ -> (l = Unr -> Δ = ∅) ->
    rtyped Δ (<[x := t1]> ∅) e t2 ->
    rtyped Δ Γ (Val (FunV x e)) (FunT l t1 t2)
  | RValUnit Γ :
    env_unr Γ ->
    rtyped ∅ Γ (Val UnitV) UnitT
  | RValPair Δ Δ1 Δ2 Γ v1 v2 t1 t2 :
    bsplit Δ Δ1 Δ2 ->
    rtyped Δ1 Γ (Val v1) t1 ->
    rtyped Δ2 Γ (Val v2) t2 ->
    rtyped Δ Γ (Val (PairV v1 v2)) (PairT t1 t2)
  | RValSum Δ Γ n (ts : fin n -> type) (i : fin n) v :
    rtyped Δ Γ (Val v) (ts i) ->
    rtyped Δ Γ (Val (SumV i v)) (SumT n ts)
  | RValBarrier Γ n t1 t2 :
    env_unr Γ ->
    rtyped {[ n := FunT Lin t1 t2 ]} Γ (Val (BarrierV n)) (FunT Lin t1 t2).

Definition blocked_on (e : expr) (n : nat) :=
  ∃ k v, ctx k ∧ e = k (App (Val (BarrierV n)) (Val v)).

(* The connectivity graph: barrier name -> (p1, p2, a, b): thread p1 holds the
   end of type FunT Lin a b and thread p2 the end of type FunT Lin b a. *)
Notation edge := (nat * nat * type * type)%type.
Notation graph := (gmap nat edge).

Definition ofe (k : nat) (e : edge) : option type :=
  match e with
  | (p1, p2, a, b) =>
    if decide (k = p1) then Some (FunT Lin a b)
    else if decide (k = p2) then Some (FunT Lin b a) else None
  end.

Definition own (G : graph) (k : nat) : benv := map_imap (λ _ e, ofe k e) G.

Lemma own_lookup G k m : own G k !! m = G !! m ≫= ofe k.
Proof. unfold own. exact (map_lookup_imap (λ (_:nat) e, ofe k e) G m). Qed.

Definition acyclic (G : graph) : Prop :=
  ∀ (S B : gset nat), S ≠ ∅ ->
    (∀ m, m ∈ B -> ∃ p1 p2 a b, G !! m = Some (p1, p2, a, b) ∧ p1 ∈ S ∧ p2 ∈ S) ->
    size B < size S.

Definition holders_in (G : graph) (P : nat -> Prop) : Prop :=
  ∀ m p1 p2 a b, G !! m = Some (p1, p2, a, b) -> P p1 ∧ P p2.

Definition edges_distinct (G : graph) : Prop :=
  ∀ m p1 p2 a b, G !! m = Some (p1, p2, a, b) -> p1 ≠ p2.

(* move the ends of the barriers in M1 from thread i to j, and of those in M2
   from thread j to i *)
Definition rw (M1 M2 : gset nat) (i j m : nat) (e : edge) : edge :=
  match e with
  | (p1, p2, a, b) =>
    let f := λ p, if decide (m ∈ M1 ∧ p = i) then j
                  else if decide (m ∈ M2 ∧ p = j) then i else p in
    (f p1, f p2, a, b)
  end.

Definition rewire (M1 M2 : gset nat) (i j : nat) (G : graph) : graph :=
  map_imap (λ m e, Some (rw M1 M2 i j m e)) G.

Lemma rewire_lookup M1 M2 i j G m :
  rewire M1 M2 i j G !! m = G !! m ≫= (λ e, Some (rw M1 M2 i j m e)).
Proof. unfold rewire. exact (map_lookup_imap (λ m e, Some (rw M1 M2 i j m e)) G m). Qed.


(* BEGIN A1 *)
Lemma typed_embed Γ e t : typed Γ e t -> rtyped ∅ Γ e t.
Proof.
  induction 1.
  - by constructor.
  - econstructor; [eassumption| |eassumption]. intros ->. split; [by auto|done].
  - econstructor; try eassumption.
    split; [by rewrite (left_id_L ∅ (∪))|apply map_disjoint_empty_l].
  - by constructor.
  - econstructor; try eassumption.
    split; [by rewrite (left_id_L ∅ (∪))|apply map_disjoint_empty_l].
  - econstructor; try eassumption.
    split; [by rewrite (left_id_L ∅ (∪))|apply map_disjoint_empty_l].
  - by constructor.
  - econstructor; try eassumption.
    + split; [by rewrite (left_id_L ∅ (∪))|apply map_disjoint_empty_l].
    + intros ->. split; [by auto|done].
  - by constructor.
Qed.

Lemma unr_inv_aux t : unr t -> match t with
  | FunT l _ _ => l = Unr
  | UnitT => True
  | PairT a b => unr a ∧ unr b
  | SumT n ts => ∀ i, unr (ts i)
  end.
Proof. destruct 1; simpl; auto. Qed.

Lemma unr_fun_inv l t1 t2 : unr (FunT l t1 t2) -> l = Unr.
Proof. intros H. exact (unr_inv_aux _ H). Qed.

Lemma unr_pair_inv t1 t2 : unr (PairT t1 t2) -> unr t1 ∧ unr t2.
Proof. intros H. exact (unr_inv_aux _ H). Qed.

Lemma unr_sum_inv n ts : unr (SumT n ts) -> ∀ i, unr (ts i).
Proof. intros H. exact (unr_inv_aux _ H). Qed.

Lemma rtyped_val_env_gen Δ Γ e t : rtyped Δ Γ e t ->
  ∀ v, e = Val v -> ∀ Γ0, env_unr Γ0 -> rtyped Δ Γ0 (Val v) t.
Proof.
  induction 1; intros v' Hv Γ0 HΓ0; try discriminate; injection Hv as Hv; subst.
  - by constructor.
  - by constructor.
  - econstructor; [eassumption| |]; [by eapply IHrtyped1|by eapply IHrtyped2].
  - econstructor. by eapply IHrtyped.
  - by constructor.
Qed.

Lemma rtyped_val_env Δ Γ v t Γ0 : rtyped Δ Γ (Val v) t -> env_unr Γ0 -> rtyped Δ Γ0 (Val v) t.
Proof. intros H HΓ0. by eapply rtyped_val_env_gen. Qed.

Lemma rtyped_val_env_unr_gen Δ Γ e t : rtyped Δ Γ e t -> ∀ v, e = Val v -> env_unr Γ.
Proof.
  induction 1; intros v' Hv; try discriminate; injection Hv as Hv; subst; eauto.
Qed.

Lemma rtyped_val_env_unr Δ Γ v t : rtyped Δ Γ (Val v) t -> env_unr Γ.
Proof. intros H. by eapply rtyped_val_env_unr_gen. Qed.

Lemma rtyped_val_unr_empty_gen Δ Γ e t : rtyped Δ Γ e t ->
  ∀ v, e = Val v -> unr t -> Δ = ∅.
Proof.
  induction 1; intros v' Hv Hu; try discriminate; injection Hv as Hv; subst.
  - apply unr_fun_inv in Hu. by apply H0.
  - done.
  - apply unr_pair_inv in Hu as [Hu1 Hu2].
    destruct H as [-> _]. rewrite (IHrtyped1 _ eq_refl Hu1), (IHrtyped2 _ eq_refl Hu2).
    by rewrite (left_id_L ∅ (∪)).
  - apply (IHrtyped _ eq_refl). apply (unr_sum_inv _ _ Hu).
  - apply unr_fun_inv in Hu. discriminate.
Qed.

Lemma rtyped_val_unr_empty Δ Γ v t : rtyped Δ Γ (Val v) t -> unr t -> Δ = ∅.
Proof. intros H Hu. by eapply rtyped_val_unr_empty_gen. Qed.

Lemma val_unit_empty Δ Γ v : rtyped Δ Γ (Val v) UnitT -> Δ = ∅.
Proof. intros H. eapply rtyped_val_unr_empty; [exact H|constructor]. Qed.
Lemma env_lookup_insert (Γ : env) x t : (<[x:=t]> Γ) !! x = Some t.
Proof. apply lookup_insert_eq. Qed.
Lemma env_lookup_insert_ne (Γ : env) x y t : y ≠ x -> (<[y:=t]> Γ) !! x = Γ !! x.
Proof. intros. by apply lookup_insert_ne. Qed.
Lemma env_lookup_delete (Γ : env) x : delete x Γ !! x = None.
Proof. apply lookup_delete_eq. Qed.
Lemma env_delete_insert_eq (Γ : env) x t : delete x (<[x:=t]> Γ) = delete x Γ.
Proof. apply delete_insert_eq. Qed.
Lemma env_insert_delete_eq (Γ : env) x t : <[x:=t]> (delete x Γ) = <[x:=t]> Γ.
Proof. apply insert_delete_eq. Qed.
Lemma env_delete_insert_ne (Γ : env) x y t : x ≠ y -> delete x (<[y:=t]> Γ) = <[y:=t]> (delete x Γ).
Proof. intros. by apply delete_insert_ne. Qed.
Lemma env_delete_notin (Γ : env) x : Γ !! x = None -> delete x Γ = Γ.
Proof. intros. by apply delete_id. Qed.

Lemma rtyped_subst_val Δ Γ v t : rtyped Δ Γ (Val v) t ->
  ∀ z t1 Δa a, Γ !! z = Some t1 -> rtyped Δa ∅ (Val a) t1 ->
  rtyped (Δ ∪ Δa) (delete z Γ) (Val v) t.
Proof.
  intros H z t1 Δa a Hz Ha.
  assert (Hu : unr t1) by exact (rtyped_val_env_unr _ _ _ _ H z t1 Hz).
  rewrite (rtyped_val_unr_empty _ _ _ _ Ha Hu), (right_id_L ∅ (∪)).
  eapply rtyped_val_env; [exact H|].
  intros y ty Hy. apply lookup_delete_Some in Hy as [_ Hy].
  exact (rtyped_val_env_unr _ _ _ _ H y ty Hy).
Qed.

Lemma env_unr_delete Γ z : env_unr Γ -> env_unr (delete z Γ).
Proof.
  intros H y ty Hy. apply lookup_delete_Some in Hy as [_ Hy]. exact (H _ _ Hy).
Qed.

Lemma rtyped_fv Δ Γ e t : rtyped Δ Γ e t ->
  ∀ z a, Γ !! z = None -> subst z a e = e.
Proof.
  induction 1; intros z a Hz; simpl.
  - destruct H as (Γ0 & -> & _). case_decide; [|done].
    subst. by rewrite env_lookup_insert in Hz.
  - destruct H as [-> _]. case_decide; [done|].
    f_equal. apply IHrtyped. rewrite env_lookup_insert_ne; [done|naive_solver].
  - destruct H as [-> _]. apply lookup_union_None in Hz as [Hz1 Hz2].
    by rewrite (IHrtyped1 z a Hz1), (IHrtyped2 z a Hz2).
  - done.
  - destruct H as [-> _]. apply lookup_union_None in Hz as [Hz1 Hz2].
    by rewrite (IHrtyped1 z a Hz1), (IHrtyped2 z a Hz2).
  - destruct H as [-> _]. apply lookup_union_None in Hz as [Hz1 Hz2].
    by rewrite (IHrtyped1 z a Hz1), (IHrtyped2 z a Hz2).
  - by rewrite (IHrtyped z a Hz).
  - destruct H as [-> _]. apply lookup_union_None in Hz as [Hz1 Hz2].
    rewrite (IHrtyped z a Hz1). f_equal.
    apply functional_extensionality. intros i. unfold compose. exact (H4 i z a Hz2).
  - by rewrite (IHrtyped z a Hz).
  - done.
  - done.
  - done.
  - done.
  - done.
Qed.

Lemma rtyped_notin Δ Γ e t z a : rtyped Δ Γ e t -> Γ !! z = None ->
  rtyped Δ (delete z Γ) (subst z a e) t.
Proof.
  intros H Hz. rewrite (rtyped_fv _ _ _ _ H z a Hz), (env_delete_notin _ _ Hz). exact H.
Qed.

Lemma env_split_delete Γ Γ1 Γ2 z : env_split Γ Γ1 Γ2 ->
  env_split (delete z Γ) (delete z Γ1) (delete z Γ2).
Proof.
  intros [-> Hd]. split; [apply delete_union|].
  intros i t1 t2 H1 H2.
  apply lookup_delete_Some in H1 as [_ H1]. apply lookup_delete_Some in H2 as [_ H2].
  eauto.
Qed.

Lemma bsplit_disj Δ Δ1 Δ2 Δa : bsplit Δ Δ1 Δ2 -> Δ ##ₘ Δa -> Δ1 ##ₘ Δa ∧ Δ2 ##ₘ Δa.
Proof. intros [-> _] H. by apply map_disjoint_union_l. Qed.

Lemma bsplit_l Δ Δ1 Δ2 Δa : bsplit Δ Δ1 Δ2 -> Δ ##ₘ Δa ->
  bsplit (Δ ∪ Δa) (Δ1 ∪ Δa) Δ2.
Proof.
  intros Hb H. destruct (bsplit_disj _ _ _ _ Hb H) as [H1 H2]. destruct Hb as [-> Hd].
  split.
  - rewrite <-!(assoc_L (∪)). f_equal. by apply map_union_comm.
  - apply map_disjoint_union_l. split; [done|by symmetry].
Qed.

Lemma bsplit_r Δ Δ1 Δ2 Δa : bsplit Δ Δ1 Δ2 -> Δ ##ₘ Δa ->
  bsplit (Δ ∪ Δa) Δ1 (Δ2 ∪ Δa).
Proof.
  intros Hb H. destruct (bsplit_disj _ _ _ _ Hb H) as [H1 H2]. destruct Hb as [-> Hd].
  split.
  - by rewrite <-(assoc_L (∪)).
  - apply map_disjoint_union_r. split; done.
Qed.

Lemma split_subst (R1 R2 : benv -> env -> Prop) Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z t1 :
  env_split Γ Γ1 Γ2 -> bsplit Δ Δ1 Δ2 -> Γ !! z = Some t1 ->
  rtyped Δa ∅ (Val a) t1 -> Δ ##ₘ Δa ->
  (Γ1 !! z = Some t1 -> Δ1 ##ₘ Δa -> R1 (Δ1 ∪ Δa) (delete z Γ1)) ->
  (Γ1 !! z = None -> R1 Δ1 (delete z Γ1)) ->
  (Γ2 !! z = Some t1 -> Δ2 ##ₘ Δa -> R2 (Δ2 ∪ Δa) (delete z Γ2)) ->
  (Γ2 !! z = None -> R2 Δ2 (delete z Γ2)) ->
  ∃ Γ1' Γ2' Δ1' Δ2', env_split (delete z Γ) Γ1' Γ2' ∧ bsplit (Δ ∪ Δa) Δ1' Δ2' ∧
    R1 Δ1' Γ1' ∧ R2 Δ2' Γ2'.
Proof.
  intros Hs Hb Hz Ha Hd IH1 N1 IH2 N2.
  destruct (bsplit_disj _ _ _ _ Hb Hd) as [Hd1 Hd2].
  pose proof (env_split_delete _ _ _ z Hs) as Hsd.
  destruct Hs as [HΓ Hdisj]. subst Γ.
  apply lookup_union_Some_raw in Hz as [Hz1 | [Hz1 Hz2]].
  - destruct (Γ2 !! z) as [t2|] eqn:Hz2.
    + destruct (Hdisj _ _ _ Hz1 Hz2) as [Heq Hu]. rewrite <-Heq in Hz2.
      assert (Δa = ∅) by exact (rtyped_val_unr_empty _ _ _ _ Ha Hu). subst Δa.
      exists (delete z Γ1), (delete z Γ2), (Δ1 ∪ ∅), (Δ2 ∪ ∅).
      split; [exact Hsd|]. split.
      * rewrite !(right_id_L ∅ (∪)). exact Hb.
      * split; [exact (IH1 Hz1 (map_disjoint_empty_r _))|exact (IH2 (ltac:(by rewrite Heq)) (map_disjoint_empty_r _))].
    + exists (delete z Γ1), (delete z Γ2), (Δ1 ∪ Δa), Δ2.
      split; [exact Hsd|]. split; [by apply bsplit_l|].
      split; [by apply IH1|by apply N2].
  - exists (delete z Γ1), (delete z Γ2), Δ1, (Δ2 ∪ Δa).
    split; [exact Hsd|]. split; [by apply bsplit_r|].
    split; [by apply N1|by apply IH2].
Qed.

Lemma rtyped_subst Δ Γ e t : rtyped Δ Γ e t ->
  ∀ x t1 Δa a, Γ !! x = Some t1 -> rtyped Δa ∅ (Val a) t1 -> Δ ##ₘ Δa ->
  rtyped (Δ ∪ Δa) (delete x Γ) (subst x a e) t.
Proof.
  induction 1; intros z t1' Δa a Hz Ha Hd.
  - (* Var *)
    destruct H as (Γ0 & -> & HΓ0). simpl. case_decide.
    + subst. rewrite env_lookup_insert in Hz. injection Hz as <-.
      rewrite (left_id_L ∅ (∪)).
      eapply rtyped_val_env; [exact Ha|].
      rewrite env_delete_insert_eq. by apply env_unr_delete.
    + rewrite env_lookup_insert_ne in Hz; [|done].
      assert (Hu : unr t1') by exact (HΓ0 _ _ Hz).
      rewrite (rtyped_val_unr_empty _ _ _ _ Ha Hu), (left_id_L ∅ (∪)).
      constructor. exists (delete z Γ0). split.
      * by rewrite env_delete_insert_ne.
      * by apply env_unr_delete.
  - (* Fun *)
    destruct H as [-> Hb]. simpl. case_decide as Hzx.
    + subst z.
      assert (Hu : unr t1') by exact (Hb _ Hz).
      assert (Δa = ∅) by exact (rtyped_val_unr_empty _ _ _ _ Ha Hu). subst Δa.
      rewrite (right_id_L ∅ (∪)).
      econstructor.
      * split; [by rewrite env_insert_delete_eq|].
        intros t' Ht'. by rewrite env_lookup_delete in Ht'.
      * intros Hl. destruct (H0 Hl) as [HΓ ->]. split; [by apply env_unr_delete|done].
      * exact H1.
    + assert (Hz' : <[x := t1]> Γ !! z = Some t1').
      { rewrite env_lookup_insert_ne; [exact Hz|]. by intros Heq; apply Hzx. }
      pose proof (IHrtyped z t1' Δa a Hz' Ha Hd) as IH.
      rewrite env_delete_insert_ne in IH; [|done].
      econstructor.
      * split; [done|].
        intros t' Ht'. apply lookup_delete_Some in Ht' as [_ Ht']. exact (Hb _ Ht').
      * intros Hl. destruct (H0 Hl) as [HΓ ->].
        assert (Hu : unr t1') by exact (HΓ _ _ Hz).
        rewrite (rtyped_val_unr_empty _ _ _ _ Ha Hu), (right_id_L ∅ (∪)).
        split; [by apply env_unr_delete|done].
      * exact IH.
  - (* App *)
    simpl.
    destruct (split_subst (λ Δ' Γ', rtyped Δ' Γ' (subst z a e1) (FunT l t1 t2))
      (λ Δ' Γ', rtyped Δ' Γ' (subst z a e2) t1) Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z t1' H H0 Hz Ha Hd
      (λ Hz1 Hd1, IHrtyped1 z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H1 Hz1)
      (λ Hz1 Hd1, IHrtyped2 z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H2 Hz1))
      as (Γ1' & Γ2' & Δ1' & Δ2' & Hs & Hb & R1 & R2).
    econstructor; eassumption.
  - (* Unit *)
    simpl.
    assert (Hu : unr t1') by exact (H _ _ Hz).
    rewrite (rtyped_val_unr_empty _ _ _ _ Ha Hu), (right_id_L ∅ (∪)).
    constructor. by apply env_unr_delete.
  - (* Pair *)
    simpl.
    destruct (split_subst (λ Δ' Γ', rtyped Δ' Γ' (subst z a e1) t1)
      (λ Δ' Γ', rtyped Δ' Γ' (subst z a e2) t2) Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z t1' H H0 Hz Ha Hd
      (λ Hz1 Hd1, IHrtyped1 z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H1 Hz1)
      (λ Hz1 Hd1, IHrtyped2 z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H2 Hz1))
      as (Γ1' & Γ2' & Δ1' & Δ2' & Hs & Hb & R1 & R2).
    econstructor; eassumption.
  - (* LetPair *)
    simpl.
    destruct (split_subst (λ Δ' Γ', rtyped Δ' Γ' (subst z a e1) (PairT t1 t2))
      (λ Δ' Γ', rtyped Δ' Γ' (subst z a e2) (FunT Lin t1 (FunT Lin t2 t))) Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z t1' H H0 Hz Ha Hd
      (λ Hz1 Hd1, IHrtyped1 z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H1 Hz1)
      (λ Hz1 Hd1, IHrtyped2 z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H2 Hz1))
      as (Γ1' & Γ2' & Δ1' & Δ2' & Hs & Hb & R1 & R2).
    econstructor; eassumption.
  - (* Sum *)
    simpl. constructor. exact (IHrtyped z t1' Δa a Hz Ha Hd).
  - (* MatchSum *)
    simpl.
    assert (IH2' : Γ2 !! z = Some t1' -> (n = 0 -> env_unr (delete z Γ2) ∧ Δ2 ∪ Δa = ∅)).
    { intros Hz1 Hn. destruct (H1 Hn) as [HΓ2 ->].
      assert (Hu : unr t1') by exact (HΓ2 _ _ Hz1).
      rewrite (rtyped_val_unr_empty _ _ _ _ Ha Hu), (left_id_L ∅ (∪)).
      split; [by apply env_unr_delete|done]. }
    assert (N2' : Γ2 !! z = None -> (n = 0 -> env_unr (delete z Γ2) ∧ Δ2 = ∅)).
    { intros Hz1 Hn. destruct (H1 Hn) as [HΓ2 ->]. split; [|done].
      by rewrite (env_delete_notin _ _ Hz1). }
    destruct (split_subst (λ Δ' Γ', rtyped Δ' Γ' (subst z a e) (SumT n ts))
      (λ Δ' Γ', (n = 0 -> env_unr Γ' ∧ Δ' = ∅) ∧
        ∀ i, rtyped Δ' Γ' (subst z a (es i)) (FunT Lin (ts i) t))
      Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z t1' H H0 Hz Ha Hd
      (λ Hz1 Hd1, IHrtyped z t1' Δa a Hz1 Ha Hd1)
      (λ Hz1, rtyped_notin _ _ _ _ z a H2 Hz1)
      (λ Hz1 Hd1, conj (IH2' Hz1) (λ i, H4 i z t1' Δa a Hz1 Ha Hd1))
      (λ Hz1, conj (N2' Hz1) (λ i, rtyped_notin _ _ _ _ z a (H3 i) Hz1)))
      as (Γ1' & Γ2' & Δ1' & Δ2' & Hs & Hb & R1 & [R2a R2b]).
    econstructor; eassumption.
  - (* Fork *)
    simpl. constructor. exact (IHrtyped z t1' Δa a Hz Ha Hd).
  - eapply rtyped_subst_val; [|exact Hz|exact Ha]. econstructor; eassumption.
  - eapply rtyped_subst_val; [|exact Hz|exact Ha]. econstructor; eassumption.
  - eapply rtyped_subst_val; [|exact Hz|exact Ha]. econstructor; eassumption.
  - eapply rtyped_subst_val; [|exact Hz|exact Ha]. econstructor; eassumption.
  - eapply rtyped_subst_val; [|exact Hz|exact Ha]. econstructor; eassumption.
Qed.

Lemma subst_closed Δ x t1 e t Δa a :
  rtyped Δ (<[x := t1]> ∅) e t -> rtyped Δa ∅ (Val a) t1 -> Δ ##ₘ Δa ->
  rtyped (Δ ∪ Δa) ∅ (subst x a e) t.
Proof.
  intros H Ha Hd.
  assert (Hx : (<[x := t1]> (∅ : env)) !! x = Some t1) by apply env_lookup_insert.
  pose proof (rtyped_subst _ _ _ _ H x t1 Δa a Hx Ha Hd) as H'.
  rewrite env_delete_insert_eq in H'.
  assert (E : delete x (∅ : env) = ∅) by apply delete_empty.
  by rewrite E in H'.
Qed.
(* END A1 *)
(* BEGIN A2 *)
Lemma map_union_empty_inv (A : Type) (m1 m2 : gmap nat A) : m1 ∪ m2 = ∅ -> m1 = ∅ ∧ m2 = ∅.
Proof.
  intros Hm. split; apply map_empty; intros i; apply (f_equal (.!! i)) in Hm;
    rewrite lookup_empty, lookup_union_None in Hm; tauto.
Qed.

Lemma smap_union_empty_inv (A : Type) (m1 m2 : gmap string A) : m1 ∪ m2 = ∅ -> m1 = ∅ ∧ m2 = ∅.
Proof.
  intros Hm. split; apply map_empty; intros i; apply (f_equal (.!! i)) in Hm;
    rewrite lookup_empty, lookup_union_None in Hm; tauto.
Qed.

Lemma env_split_empty Γ1 Γ2 : env_split ∅ Γ1 Γ2 -> Γ1 = ∅ ∧ Γ2 = ∅.
Proof. intros [H _]. apply smap_union_empty_inv. done. Qed.

Lemma env_split_empty_refl : env_split ∅ ∅ ∅.
Proof.
  split; [symmetry; apply (left_id_L (∅:env) (∪))|]. intros i t1 t2 H. simplify_map_eq.
Qed.

Lemma bsplit_comm Δ Δ1 Δ2 : bsplit Δ Δ1 Δ2 -> bsplit Δ Δ2 Δ1.
Proof.
  intros [-> H]. split; [by apply map_union_comm | by symmetry].
Qed.

(* match-based inversion lemmas (avoid dependent inversion) *)
Definition inv_fun (Δ : benv) (e : expr) (t : type) : Prop :=
  match e, t with
  | Val v, FunT _ _ _ => (∃ x b, v = FunV x b) ∨ (∃ n, v = BarrierV n ∧ n ∈ dom Δ)
  | _, _ => True
  end.

Lemma rtyped_inv_fun Δ Γ e t : rtyped Δ Γ e t -> inv_fun Δ e t.
Proof.
  destruct 1; cbn; try exact I.
  - left. eauto.
  - right. eexists. split; [done|]. apply elem_of_dom. eexists. apply (lookup_singleton_eq (M:=gmap nat)).
Qed.

Definition inv_pair (Δ : benv) (Γ : env) (e : expr) (t : type) : Prop :=
  match e, t with
  | Val v, PairT t1 t2 => ∃ v1 v2 Δ1 Δ2, v = PairV v1 v2 ∧ bsplit Δ Δ1 Δ2 ∧
      rtyped Δ1 Γ (Val v1) t1 ∧ rtyped Δ2 Γ (Val v2) t2
  | _, _ => True
  end.

Lemma rtyped_inv_pair Δ Γ e t : rtyped Δ Γ e t -> inv_pair Δ Γ e t.
Proof.
  destruct 1; cbn; try exact I.
  eauto 10.
Qed.

Definition inv_sum (Δ : benv) (Γ : env) (e : expr) (t : type) : Prop :=
  match e, t with
  | Val v, SumT n ts => ∃ j v', v = SumV j v' ∧ ∃ i : fin n, j = fin_to_nat i ∧
      rtyped Δ Γ (Val v') (ts i)
  | _, _ => True
  end.

Lemma rtyped_inv_sum Δ Γ e t : rtyped Δ Γ e t -> inv_sum Δ Γ e t.
Proof.
  destruct 1; cbn; try exact I.
  eexists _, _. split; [done|]. eexists. split; [done|]. done.
Qed.

Definition inv_matchsum (Δ : benv) (Γ : env) (e : expr) (t : type) : Prop :=
  match e with
  | MatchSum n e1 es => ∃ Δ1 Δ2 Γ1 Γ2 (ts : fin n -> type),
      env_split Γ Γ1 Γ2 ∧ bsplit Δ Δ1 Δ2 ∧ rtyped Δ1 Γ1 e1 (SumT n ts) ∧
      (∀ i, rtyped Δ2 Γ2 (es i) (FunT Lin (ts i) t))
  | _ => True
  end.

Lemma rtyped_inv_matchsum Δ Γ e t : rtyped Δ Γ e t -> inv_matchsum Δ Γ e t.
Proof.
  destruct 1; cbn; try exact I.
  eauto 10.
Qed.

Lemma env_unr_empty : env_unr (∅ : env).
Proof. intros x t H. by simplify_map_eq. Qed.


Lemma pure_preserve Δ e e' t : rtyped Δ ∅ e t -> pure_step e e' -> rtyped Δ ∅ e' t.
Proof.
  intros H Hs. destruct Hs.
  - inversion H; subst.
    match goal with H2 : env_bind _ _ _ _ |- _ => destruct H2 as [-> _] end.
    apply RValFun; [apply env_unr_empty| |done].
    intros ->. by destruct (H5 eq_refl).
  - inversion H; subst.
    destruct (env_split_empty _ _ H2) as [-> ->].
    match goal with Hb : bsplit _ _ _ |- _ => destruct Hb as [-> ?] end.
    inversion H6; subst.
    eapply subst_closed; eauto.
  - inversion H; subst. apply RValUnit, env_unr_empty.
  - inversion H; subst.
    destruct (env_split_empty _ _ H2) as [-> ->].
    eapply RValPair; eauto.
  - inversion H; subst.
    destruct (env_split_empty _ _ H2) as [-> ->].
    pose proof (rtyped_inv_pair _ _ _ _ H6) as Hp. cbn in Hp.
    destruct Hp as (w1 & w2 & Δa & Δb & Hw & Hb & Ha1 & Ha2).
    injection Hw as <- <-.
    destruct H3 as [-> Hd1]. destruct Hb as [-> Hd2].
    assert (Δ2 ##ₘ Δa) as Hd3.
    { symmetry. eapply map_disjoint_weaken_l; [exact Hd1|]. apply map_union_subseteq_l. }
    assert (Δ2 ##ₘ Δb) as Hd4.
    { symmetry. eapply map_disjoint_weaken_l; [exact Hd1|]. apply map_union_subseteq_r; done. }
    eapply (RApp _ (Δ2 ∪ Δa) Δb ∅ ∅ ∅); [apply env_split_empty_refl| | |done].
    + split; [|apply map_disjoint_union_l_2; [done|]; done].
      rewrite (map_union_comm (Δa ∪ Δb) Δ2 Hd1), map_union_assoc. done.
    + eapply (RApp _ Δ2 Δa ∅ ∅ ∅); [apply env_split_empty_refl| | |done].
      * split; done.
      * done.
  - inversion H; subst. apply RValSum; done.
  - pose proof (rtyped_inv_matchsum _ _ _ _ H) as Hm. cbn in Hm.
    destruct Hm as (Δ1 & Δ2 & Γ1 & Γ2 & ts & Hs & Hb & He & Hes).
    destruct (env_split_empty _ _ Hs) as [-> ->].
    pose proof (rtyped_inv_sum _ _ _ _ He) as Hp. cbn in Hp.
    destruct Hp as (j & v' & Hj & i' & Hi & Hv). injection Hj as <- <-.
    apply (inj fin_to_nat) in Hi. subst i'.
    apply bsplit_comm in Hb.
    eapply RApp; [apply env_split_empty_refl|exact Hb|apply Hes|exact Hv].
Qed.

Definition nonval (Δ : benv) (e : expr) : Prop :=
  (∃ k e1 e2, ctx k ∧ e = k e1 ∧ pure_step e1 e2) ∨
  (∃ k v, ctx k ∧ e = k (Fork (Val v))) ∨
  (∃ n, n ∈ dom Δ ∧ blocked_on e n).

Lemma nonval_pure Δ e e' : pure_step e e' -> nonval Δ e.
Proof. intros. left. exists id, e, e'. split_and!; [constructor|done|done]. Qed.

Lemma nonval_wrap Δ Δ' k1 e : ctx1 k1 -> dom Δ' ⊆ dom Δ -> nonval Δ' e -> nonval Δ (k1 e).
Proof.
  intros H1 Hd [(k&e1&e2&Hk&->&Hs)|[(k&v&Hk&->)|(n&Hn&k&v&Hk&->)]].
  - left. exists (k1 ∘ k), e1, e2. split_and!; [by apply Ctx_comp|done|done].
  - right; left. exists (k1 ∘ k), v. split_and!; [by apply Ctx_comp|done].
  - right; right. exists n. split; [by apply Hd|].
    exists (k1 ∘ k), v. split_and!; [by apply Ctx_comp|done].
Qed.

Lemma dom_union_l_sub (Δ1 Δ2 : gmap nat type) : dom Δ1 ⊆ dom (Δ1 ∪ Δ2).
Proof. rewrite dom_union_L. set_solver. Qed.
Lemma dom_union_r_sub (Δ1 Δ2 : gmap nat type) : dom Δ2 ⊆ dom (Δ1 ∪ Δ2).
Proof. rewrite dom_union_L. set_solver. Qed.

Lemma progress_aux Δ Γ e t : rtyped Δ Γ e t -> Γ = ∅ -> (∃ v, e = Val v) ∨ nonval Δ e.
Proof.
  induction 1; intros ->.
  - destruct H as (Γ' & H & _). exfalso. symmetry in H. by apply insert_non_empty in H.
  - right. eapply nonval_pure. constructor.
  - destruct (env_split_empty _ _ H) as [-> ->].
    destruct H0 as [-> Hd].
    specialize (IHrtyped1 eq_refl). specialize (IHrtyped2 eq_refl).
    right.
    destruct IHrtyped2 as [[a ->]|N2].
    + destruct IHrtyped1 as [[v ->]|N1].
      * pose proof (rtyped_inv_fun _ _ _ _ H1) as Hf. cbn in Hf.
        destruct Hf as [(x&b&->)|(n&->&Hn)].
        -- eapply nonval_pure. constructor.
        -- right; right. exists n. split; [by apply dom_union_l_sub|].
           exists id, a. split; [constructor|done].
      * eapply (nonval_wrap _ Δ1 (λ x, App x (Val a))); [constructor|apply dom_union_l_sub|done].
    + eapply (nonval_wrap _ Δ2 (λ x, App e1 x)); [constructor|apply dom_union_r_sub|done].
  - right. eapply nonval_pure. constructor.
  - destruct (env_split_empty _ _ H) as [-> ->].
    destruct H0 as [-> Hd].
    specialize (IHrtyped1 eq_refl). specialize (IHrtyped2 eq_refl).
    right.
    destruct IHrtyped2 as [[a ->]|N2].
    + destruct IHrtyped1 as [[v ->]|N1].
      * eapply nonval_pure. constructor.
      * eapply (nonval_wrap _ Δ1 (λ x, Pair x (Val a))); [constructor|apply dom_union_l_sub|done].
    + eapply (nonval_wrap _ Δ2 (λ x, Pair e1 x)); [constructor|apply dom_union_r_sub|done].
  - destruct (env_split_empty _ _ H) as [-> ->].
    destruct H0 as [-> Hd].
    specialize (IHrtyped1 eq_refl).
    right.
    destruct IHrtyped1 as [[v ->]|N1].
    + pose proof (rtyped_inv_pair _ _ _ _ H1) as Hp. cbn in Hp.
      destruct Hp as (v1 & v2 & ? & ? & -> & _).
      eapply nonval_pure. constructor.
    + eapply (nonval_wrap _ Δ1 (λ x, LetPair x e2)); [constructor|apply dom_union_l_sub|done].
  - specialize (IHrtyped eq_refl). right.
    destruct IHrtyped as [[v ->]|N].
    + eapply nonval_pure. constructor.
    + eapply (nonval_wrap _ Δ (λ x, Sum i x)); [constructor|done|done].
  - destruct (env_split_empty _ _ H) as [-> ->].
    destruct H0 as [-> Hd].
    specialize (IHrtyped eq_refl). right.
    destruct IHrtyped as [[v ->]|N].
    + pose proof (rtyped_inv_sum _ _ _ _ H2) as Hp. cbn in Hp.
      destruct Hp as (j & v' & -> & i & -> & _).
      eapply nonval_pure. constructor.
    + eapply (nonval_wrap _ Δ1 (λ x, MatchSum n x es)); [constructor|apply dom_union_l_sub|done].
  - specialize (IHrtyped eq_refl). right.
    destruct IHrtyped as [[v ->]|N].
    + right; left. exists id, v. split; [constructor|done].
    + eapply (nonval_wrap _ Δ (λ x, Fork x)); [constructor|done|done].
  - left. eauto.
  - left. eauto.
  - left. eauto.
  - left. eauto.
  - left. eauto.
Qed.

Lemma thread_progress Δ e t : rtyped Δ ∅ e t ->
  (∃ v, e = Val v) ∨
  (∃ k e1 e2, ctx k ∧ e = k e1 ∧ pure_step e1 e2) ∨
  (∃ k v, ctx k ∧ e = k (Fork (Val v))) ∨
  (∃ n, n ∈ dom Δ ∧ blocked_on e n).
Proof. intros H. exact (progress_aux _ _ _ _ H eq_refl). Qed.
(* END A2 *)
(* BEGIN A3 *)
Lemma bsplit_comm3 Δ Δ1 Δ2 : bsplit Δ Δ1 Δ2 -> bsplit Δ Δ2 Δ1.
Proof.
  intros [-> Hd]. split; [by apply map_union_comm|by symmetry].
Qed.

Lemma benv_union_empty (Δ : benv) : Δ ∪ ∅ = Δ.
Proof. exact (right_id_L ∅ union Δ). Qed.

Lemma bsplit_empty_r (Δ : benv) : bsplit Δ Δ ∅.
Proof. split; [by rewrite benv_union_empty|apply map_disjoint_empty_r]. Qed.

Lemma benv_assoc (A B C : gmap nat type) : A ∪ (B ∪ C) = A ∪ B ∪ C.
Proof. apply map_union_assoc. Qed.

Lemma env_split_empty3 Γ1 Γ2 : env_split ∅ Γ1 Γ2 -> Γ1 = ∅ ∧ Γ2 = ∅.
Proof.
  intros [H _]. symmetry in H. unfold env in *. assert (Γ1 = ∅) by (eapply map_positive_l; eauto). split; [done|]. apply map_empty; intros i. apply (f_equal (λ m, m !! i)) in H. cbv beta in H. rewrite lookup_union in H. rewrite lookup_empty in H. destruct (Γ1 !! i); destruct (Γ2 !! i); done.
Qed.

Lemma env_split_empty_intro : env_split ∅ ∅ ∅.
Proof.
  split; first by (unfold env; symmetry; apply (map_empty_union ∅)).
  intros i t1 t2 H. unfold env in H. rewrite lookup_empty in H. done.
Qed.

Lemma env_unr_empty3 : env_unr ∅.
Proof. intros x t H. unfold env in H. rewrite lookup_empty in H. done. Qed.

Definition inv_App Δ Γ e t : Prop :=
  match e with
  | App e1 e2 => ∃ Δ1 Δ2 Γ1 Γ2 t1 l, env_split Γ Γ1 Γ2 ∧ bsplit Δ Δ1 Δ2 ∧
      rtyped Δ1 Γ1 e1 (FunT l t1 t) ∧ rtyped Δ2 Γ2 e2 t1
  | _ => True
  end.
Lemma rtyped_inv_App Δ Γ e t : rtyped Δ Γ e t -> inv_App Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_,_,_,_,_. repeat (first [eassumption|split]).
Qed.

Definition inv_Pair Δ Γ e t : Prop :=
  match e with
  | Pair e1 e2 => ∃ Δ1 Δ2 Γ1 Γ2 t1 t2, env_split Γ Γ1 Γ2 ∧ bsplit Δ Δ1 Δ2 ∧
      t = PairT t1 t2 ∧ rtyped Δ1 Γ1 e1 t1 ∧ rtyped Δ2 Γ2 e2 t2
  | _ => True
  end.
Lemma rtyped_inv_Pair Δ Γ e t : rtyped Δ Γ e t -> inv_Pair Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_,_,_,_,_. repeat (first [eassumption|split]).
Qed.

Definition inv_LetPair Δ Γ e t : Prop :=
  match e with
  | LetPair e1 e2 => ∃ Δ1 Δ2 Γ1 Γ2 t1 t2, env_split Γ Γ1 Γ2 ∧ bsplit Δ Δ1 Δ2 ∧
      rtyped Δ1 Γ1 e1 (PairT t1 t2) ∧ rtyped Δ2 Γ2 e2 (FunT Lin t1 (FunT Lin t2 t))
  | _ => True
  end.
Lemma rtyped_inv_LetPair Δ Γ e t : rtyped Δ Γ e t -> inv_LetPair Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_,_,_,_,_. repeat (first [eassumption|split]).
Qed.

Definition inv_Sum Δ Γ e t : Prop :=
  match e with
  | Sum j e0 => ∃ n (ts : fin n -> type) (i : fin n), j = fin_to_nat i ∧
      t = SumT n ts ∧ rtyped Δ Γ e0 (ts i)
  | _ => True
  end.
Lemma rtyped_inv_Sum Δ Γ e t : rtyped Δ Γ e t -> inv_Sum Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_,_. repeat (first [eassumption|split]).
Qed.

Definition inv_MatchSum Δ Γ e t : Prop :=
  match e with
  | MatchSum n e0 es => ∃ Δ1 Δ2 Γ1 Γ2 (ts : fin n -> type),
      env_split Γ Γ1 Γ2 ∧ bsplit Δ Δ1 Δ2 ∧ (n = 0 -> env_unr Γ2 ∧ Δ2 = ∅) ∧
      rtyped Δ1 Γ1 e0 (SumT n ts) ∧ (∀ i, rtyped Δ2 Γ2 (es i) (FunT Lin (ts i) t))
  | _ => True
  end.
Lemma rtyped_inv_MatchSum Δ Γ e t : rtyped Δ Γ e t -> inv_MatchSum Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_,_,_,_. repeat (first [eassumption|split]).
Qed.

Definition inv_Fork Δ Γ e t : Prop :=
  match e with
  | Fork e0 => ∃ t1 t2, t = FunT Lin t1 t2 ∧
      rtyped Δ Γ e0 (FunT Lin (FunT Lin t2 t1) UnitT)
  | _ => True
  end.
Lemma rtyped_inv_Fork Δ Γ e t : rtyped Δ Γ e t -> inv_Fork Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_. repeat (first [eassumption|split]).
Qed.

Definition inv_Bar (Δ : benv) Γ e t : Prop :=
  match e with
  | Val (BarrierV n) => ∃ a b, t = FunT Lin a b ∧ Δ = {[ n := FunT Lin a b ]} ∧ env_unr Γ
  | _ => True
  end.
Lemma rtyped_inv_Bar Δ Γ e t : rtyped Δ Γ e t -> inv_Bar Δ Γ e t.
Proof.
  destruct 1; try exact I.
  eexists _,_. repeat (first [eassumption|split]).
Qed.

Definition ctx_goal (k : expr -> expr) e Δ t : Prop :=
  ∃ Δ1 Δ2 t', bsplit Δ Δ1 Δ2 ∧ rtyped Δ1 ∅ e t' ∧
    ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped Δ1' ∅ e' t' -> rtyped (Δ1' ∪ Δ2) ∅ (k e') t.

Lemma ctx1_typed k e Δ t : ctx1 k -> rtyped Δ ∅ (k e) t -> ctx_goal k e Δ t.
Proof.
  intros Hk H. destruct Hk; simpl in H.
  - (* App_l *)
    apply rtyped_inv_App in H as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & l & Hs & Hb & H1 & H2); simpl in *.
    apply env_split_empty3 in Hs as [-> ->].
    exists Δ1, Δ2, (FunT l t1 t). split_and!; [done|done|].
    intros e' Δ1' Hd Ht. eapply RApp; [apply env_split_empty_intro| |exact Ht|exact H2].
    done.
  - (* App_r *)
    apply rtyped_inv_App in H as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & l & Hs & Hb & H1 & H2); simpl in *.
    apply env_split_empty3 in Hs as [-> ->].
    exists Δ2, Δ1, t1. split_and!; [by apply bsplit_comm3|done|].
    intros e' Δ1' Hd Ht. eapply RApp; [apply env_split_empty_intro| |exact H1|exact Ht].
    apply bsplit_comm3. split; [done|by symmetry].
  - (* Pair_l *)
    apply rtyped_inv_Pair in H as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & Hs & Hb & -> & H1 & H2); simpl in *.
    apply env_split_empty3 in Hs as [-> ->].
    exists Δ1, Δ2, t1. split_and!; [done|done|].
    intros e' Δ1' Hd Ht. eapply RPair; [apply env_split_empty_intro| |exact Ht|exact H2].
    done.
  - (* Pair_r *)
    apply rtyped_inv_Pair in H as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & Hs & Hb & -> & H1 & H2); simpl in *.
    apply env_split_empty3 in Hs as [-> ->].
    exists Δ2, Δ1, t2. split_and!; [by apply bsplit_comm3|done|].
    intros e' Δ1' Hd Ht. eapply RPair; [apply env_split_empty_intro| |exact H1|exact Ht].
    apply bsplit_comm3. split; [done|by symmetry].
  - (* LetPair *)
    apply rtyped_inv_LetPair in H as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & Hs & Hb & H1 & H2); simpl in *.
    apply env_split_empty3 in Hs as [-> ->].
    exists Δ1, Δ2, (PairT t1 t2). split_and!; [done|done|].
    intros e' Δ1' Hd Ht. eapply RLetPair; [apply env_split_empty_intro| |exact Ht|exact H2].
    done.
  - (* Sum *)
    apply rtyped_inv_Sum in H as (n & ts & i0 & -> & -> & H); simpl in *.
    exists Δ, ∅, (ts i0). split_and!; [|done|].
    + apply bsplit_empty_r.
    + intros e' Δ1' Hd Ht. rewrite benv_union_empty. by apply RSum.
  - (* MatchSum *)
    apply rtyped_inv_MatchSum in H as (Δ1 & Δ2 & Γ1 & Γ2 & ts & Hs & Hb & Hn & H1 & H2); simpl in *.
    apply env_split_empty3 in Hs as [-> ->].
    exists Δ1, Δ2, (SumT n ts). split_and!; [done|done|].
    intros e' Δ1' Hd Ht. eapply RMatchSum; [apply env_split_empty_intro| |exact Hn|exact Ht|exact H2].
    done.
  - (* Fork *)
    apply rtyped_inv_Fork in H as (t1 & t2 & -> & H); simpl in *.
    exists Δ, ∅, (FunT Lin (FunT Lin t2 t1) UnitT). split_and!; [|done|].
    + apply bsplit_empty_r.
    + intros e' Δ1' Hd Ht. rewrite benv_union_empty. by apply RFork.
Qed.

Lemma ctx_typed k e Δ t : ctx k -> rtyped Δ ∅ (k e) t ->
  ∃ Δ1 Δ2 t', bsplit Δ Δ1 Δ2 ∧ rtyped Δ1 ∅ e t' ∧
    ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped Δ1' ∅ e' t' -> rtyped (Δ1' ∪ Δ2) ∅ (k e') t.
Proof.
  intros Hk. revert e Δ t. induction Hk as [|k1 k2 Hk1 Hk2 IH]; intros e Δ t H.
  - exists Δ, ∅, t. split_and!; [|done|].
    + apply bsplit_empty_r.
    + intros e' Δ1' Hd Ht. rewrite benv_union_empty. exact Ht.
  - apply (ctx1_typed k1 (k2 e) Δ t Hk1) in H as (Δ1 & Δ2 & t' & Hs1 & Ht1 & Hp1).
    apply IH in Ht1 as (Δ11 & Δ12 & t'' & Hs2 & Ht2 & Hp2).
    destruct Hs1 as [-> Hd1]. destruct Hs2 as [-> Hd2].
    apply map_disjoint_union_l in Hd1 as [Hd1a Hd1b].
    exists Δ11, (Δ12 ∪ Δ2), t''. split_and!.
    + split; [by rewrite benv_assoc|]. apply map_disjoint_union_r. done.
    + done.
    + intros e' Δ1' Hd Ht. apply map_disjoint_union_r in Hd as [Hda Hdb].
      pose proof (Hp2 e' Δ1' Hda Ht) as H2.
      assert (Hdd : Δ1' ∪ Δ12 ##ₘ Δ2) by (apply map_disjoint_union_l; done).
      pose proof (Hp1 _ _ Hdd H2) as H3.
      rewrite benv_assoc. exact H3.
Qed.

Lemma ctx_pure_preserve k e e' Δ t : ctx k -> rtyped Δ ∅ (k e) t -> pure_step e e' ->
  rtyped Δ ∅ (k e') t.
Proof.
  intros Hk H Hs. apply (ctx_typed k e Δ t Hk) in H as (Δ1 & Δ2 & t' & [-> Hd] & Ht & Hp).
  apply Hp; [done|]. eapply pure_preserve; eauto.
Qed.

Lemma fork_decomp k v Δ : ctx k -> rtyped Δ ∅ (k (Fork (Val v))) UnitT ->
  ∃ Δc Δv t1 t2, bsplit Δ Δc Δv ∧
    rtyped Δv ∅ (Val v) (FunT Lin (FunT Lin t2 t1) UnitT) ∧
    ∀ n, n ∉ dom Δ ->
      rtyped ({[ n := FunT Lin t1 t2 ]} ∪ Δc) ∅ (k (Val (BarrierV n))) UnitT ∧
      rtyped (Δv ∪ {[ n := FunT Lin t2 t1 ]}) ∅ (App (Val v) (Val (BarrierV n))) UnitT.
Proof.
  intros Hk H. apply (ctx_typed k _ Δ UnitT Hk) in H as (Δ1 & Δ2 & t' & Hs & Ht & Hp).
  apply rtyped_inv_Fork in Ht as (t1 & t2 & -> & Ht); simpl in *.
  exists Δ2, Δ1, t1, t2. split_and!; [by apply bsplit_comm3|done|].
  intros n Hn. destruct Hs as [He Hd]. apply not_elem_of_dom in Hn.
  assert (Hn' : (Δ1 ∪ Δ2 : gmap nat type) !! n = None) by (rewrite <- He; exact Hn).
  apply lookup_union_None in Hn' as [H1 H2].
  split.
  - apply Hp.
    + by apply map_disjoint_singleton_l.
    + apply RValBarrier. apply env_unr_empty3.
  - eapply RApp; [apply env_split_empty_intro| | exact Ht|].
    + split; [done|]. by apply map_disjoint_singleton_r.
    + apply RValBarrier. apply env_unr_empty3.
Qed.

Lemma sync_decomp k v n Δ : ctx k ->
  rtyped Δ ∅ (k (App (Val (BarrierV n)) (Val v))) UnitT ->
  ∃ Δc Δv a b, Δ = Δc ∪ ({[ n := FunT Lin a b ]} ∪ Δv) ∧
    Δc ##ₘ ({[ n := FunT Lin a b ]} ∪ Δv) ∧ {[ n := FunT Lin a b ]} ##ₘ Δv ∧
    rtyped Δv ∅ (Val v) a ∧
    ∀ Δ' v', Δ' ##ₘ Δc -> rtyped Δ' ∅ (Val v') b -> rtyped (Δ' ∪ Δc) ∅ (k (Val v')) UnitT.
Proof.
  intros Hk H. apply (ctx_typed k _ Δ UnitT Hk) in H as (Δ1 & Δ2 & t' & Hs & Ht & Hp).
  apply bsplit_comm3 in Hs as [Hs Hd].
  apply rtyped_inv_App in Ht as (Δa & Δb & Γ1 & Γ2 & t1 & l & Hs1 & [Hb Hdb] & H1 & H2); simpl in *.
  apply env_split_empty3 in Hs1 as [-> ->].
  apply rtyped_inv_Bar in H1 as (a & b & Heq & Ha & _). subst Δa Δ1.
  injection Heq as Hl Ha1 Hb1. subst.
  eexists Δ2, Δb, _, _. split_and!; [done|done|done|done|].
  intros Δ' v' Hd' Ht'. apply Hp; done.
Qed.
(* END A3 *)
(* BEGIN A4 *)
Lemma size_ins_le (x : nat) (X : gset nat) : size ({[ x ]} ∪ X) ≤ size X + 1.
Proof.
  rewrite size_union_alt, size_singleton.
  assert (size (X ∖ {[ x ]}) ≤ size X) by (apply subseteq_size; set_solver).
  lia.
Qed.

Lemma size_ins_notin (x : nat) (X : gset nat) : x ∉ X -> size ({[ x ]} ∪ X) = size X + 1.
Proof.
  intros. rewrite size_union; [|set_solver]. rewrite size_singleton. lia.
Qed.

Lemma acyclic_empty : acyclic ∅.
Proof.
  intros S B HS HB.
  destruct (decide (B = ∅)) as [->|Hne].
  - rewrite size_empty. apply Nat.neq_0_lt_0. intros H0. apply HS.
    apply size_empty_inv in H0. set_solver.
  - exfalso. apply set_choose_L in Hne as [m Hm].
    destruct (HB m Hm) as (p1&p2&a&b&H&_). by simplify_map_eq.
Qed.

Lemma own_lookup' (G : graph) k m :
  own G k !! m = (G !! m : option (nat * nat * type * type)) ≫= (λ e : nat * nat * type * type, ofe k e).
Proof. exact (own_lookup G k m). Qed.

Lemma rewire_lookup' M1 M2 i j (G : graph) m :
  rewire M1 M2 i j G !! m =
  (G !! m : option (nat * nat * type * type)) ≫= (λ e : nat * nat * type * type, Some (rw M1 M2 i j m e)).
Proof. exact (rewire_lookup M1 M2 i j G m). Qed.

Lemma benv_lookup_union (A B : benv) m : (A ∪ B) !! m = A !! m ∪ B !! m.
Proof. apply lookup_union. Qed.

Lemma benv_lookup_empty m : (∅ : benv) !! m = None.
Proof. apply lookup_empty. Qed.

Lemma benv_lookup_singleton n (t : type) : ({[ n := t ]} : benv) !! n = Some t.
Proof. apply lookup_singleton_eq. Qed.

Lemma benv_lookup_singleton_ne n m (t : type) : m ≠ n -> ({[ n := t ]} : benv) !! m = None.
Proof. intros. apply lookup_singleton_ne. congruence. Qed.

Lemma opt_union_None_l (o : option type) : None ∪ o = o.
Proof. destruct o; reflexivity. Qed.

Lemma opt_union_None_r (o : option type) : o ∪ None = o.
Proof. destruct o; reflexivity. Qed.

Lemma opt_union_None (o1 o2 : option type) : o1 ∪ o2 = None -> o1 = None ∧ o2 = None.
Proof. destruct o1, o2; simpl; intros H; try done; discriminate H. Qed.

Lemma own_Some (G : graph) k m (e : nat * nat * type * type) :
  G !! m = Some e -> own G k !! m = ofe k e.
Proof. intros H. exact (eq_trans (own_lookup G k m) (f_equal (λ o, o ≫= ofe k) H)). Qed.

Lemma own_None (G : graph) k m : G !! m = None -> own G k !! m = None.
Proof. intros H. exact (eq_trans (own_lookup G k m) (f_equal (λ o, o ≫= ofe k) H)). Qed.

Lemma rewire_Some' M1 M2 i j (G : graph) m (e : nat * nat * type * type) :
  G !! m = Some e -> rewire M1 M2 i j G !! m = Some (rw M1 M2 i j m e).
Proof.
  intros H. exact (eq_trans (rewire_lookup M1 M2 i j G m)
    (f_equal (λ o, o ≫= (λ e, Some (rw M1 M2 i j m e))) H)).
Qed.

Lemma rewire_None' M1 M2 i j (G : graph) m :
  G !! m = None -> rewire M1 M2 i j G !! m = None.
Proof.
  intros H. exact (eq_trans (rewire_lookup M1 M2 i j G m)
    (f_equal (λ o, o ≫= (λ e, Some (rw M1 M2 i j m e))) H)).
Qed.

Lemma ofe_some k p1 p2 a b : ofe k (p1, p2, a, b) ≠ None ↔ k = p1 ∨ k = p2.
Proof. unfold ofe. repeat case_decide; naive_solver. Qed.

Lemma ofe_none k p1 p2 a b : ofe k (p1, p2, a, b) = None ↔ k ≠ p1 ∧ k ≠ p2.
Proof. unfold ofe. repeat case_decide; naive_solver. Qed.

Lemma ofe_rw_other M1 M2 i j m k e : k ≠ i -> k ≠ j ->
  ofe k (rw M1 M2 i j m e) = ofe k e.
Proof.
  intros Hi Hj. destruct e as [[[p1 p2] a] b]. unfold ofe, rw. simpl.
  repeat case_decide; subst; try naive_solver.
Qed.

Lemma ofe_rw_1 M1 M2 i j m e t : i ≠ j -> m ∈ M1 ->
  ofe i e = Some t -> ofe j e = None ->
  ofe i (rw M1 M2 i j m e) = None ∧ ofe j (rw M1 M2 i j m e) = Some t.
Proof.
  intros Hij Hm. destruct e as [[[p1 p2] a] b]. unfold ofe, rw. simpl.
  repeat case_decide; subst; try naive_solver.
Qed.

Lemma ofe_rw_2 M1 M2 i j m e t : i ≠ j -> m ∈ M2 ->
  ofe j e = Some t -> ofe i e = None ->
  ofe j (rw M1 M2 i j m e) = None ∧ ofe i (rw M1 M2 i j m e) = Some t.
Proof.
  intros Hij Hm. destruct e as [[[p1 p2] a] b]. unfold ofe, rw. simpl.
  repeat case_decide; subst; try naive_solver.
Qed.

Lemma rw_id M1 M2 i j m e : m ∉ M1 -> m ∉ M2 -> rw M1 M2 i j m e = e.
Proof.
  intros H1 H2. destruct e as [[[p1 p2] a] b]. unfold rw. simpl.
  repeat case_decide; subst; try naive_solver.
Qed.

Lemma rw_hold M1 M2 i j m p1 p2 a b q1 q2 a' b' :
  rw M1 M2 i j m (p1, p2, a, b) = (q1, q2, a', b') ->
  a' = a ∧ b' = b ∧
  (q1 = p1 ∨ (p1 = i ∧ q1 = j) ∨ (p1 = j ∧ q1 = i)) ∧
  (q2 = p2 ∨ (p2 = i ∧ q2 = j) ∨ (p2 = j ∧ q2 = i)).
Proof.
  unfold rw. intros H. simplify_eq. split_and!; try done; repeat case_decide; naive_solver.
Qed.

Lemma rw_distinct M1 M2 i j m p1 p2 a b q1 q2 a' b' : i ≠ j -> p1 ≠ p2 ->
  ¬ ((p1 = i ∨ p2 = i) ∧ (p1 = j ∨ p2 = j)) ->
  rw M1 M2 i j m (p1, p2, a, b) = (q1, q2, a', b') -> q1 ≠ q2.
Proof.
  unfold rw. intros Hij Hp Hn H. simplify_eq. repeat case_decide; naive_solver.
Qed.

Lemma rewire_Some M1 M2 i j (G : graph) m (e' : nat * nat * type * type) :
  rewire M1 M2 i j G !! m = Some e' ->
  ∃ e : nat * nat * type * type, G !! m = Some e ∧ e' = rw M1 M2 i j m e.
Proof.
  rewrite rewire_lookup'. destruct (G !! m : option (nat * nat * type * type)) as [e|]; simpl; [|done].
  intros H. simplify_eq. eauto.
Qed.

Lemma rewire_None M1 M2 i j (G : graph) m :
  rewire M1 M2 i j G !! m = None <-> G !! m = None.
Proof.
  rewrite rewire_lookup'. destruct (G !! m); simpl; naive_solver.
Qed.

Lemma graph_fork G i j n t1 t2 Δc Δv :
  acyclic G -> edges_distinct G -> i ≠ j -> G !! n = None -> own G j = ∅ ->
  own G i = Δc ∪ Δv -> Δc ##ₘ Δv ->
  let G' := <[ n := (i, j, t1, t2) ]> (rewire (dom Δv) ∅ i j G) in
  own G' i = {[ n := FunT Lin t1 t2 ]} ∪ Δc ∧
  own G' j = Δv ∪ {[ n := FunT Lin t2 t1 ]} ∧
  (∀ k, k ≠ i -> k ≠ j -> own G' k = own G k) ∧
  acyclic G' ∧
  (∀ m, is_Some (G' !! m) <-> is_Some (G !! m) ∨ m = n) ∧
  (∀ P, P i -> P j -> holders_in G P -> holders_in G' P) ∧
  edges_distinct G'.
Proof.
  intros Hac Hed Hij Hn Hj Hi Hdis G'.
  assert (Hd : ∀ m, Δc !! m = None ∨ Δv !! m = None).
  { intros m. by apply map_disjoint_alt. }
  assert (Him : ∀ m, own G i !! m = Δc !! m ∪ Δv !! m).
  { intros m. rewrite Hi. apply benv_lookup_union. }
  assert (Hmj : ∀ m, own G j !! m = None).
  { intros m. rewrite Hj. apply benv_lookup_empty. }
  assert (Hjn : ∀ m p1 p2 a b, G !! m = Some (p1, p2, a, b) -> p1 ≠ j ∧ p2 ≠ j).
  { intros m p1 p2 a b H. pose proof (Hmj m) as E. rewrite (own_Some _ _ _ _ H) in E.
    apply ofe_none in E. naive_solver. }
  assert (Hn' : G' !! n = Some (i, j, t1, t2)) by apply lookup_insert_eq.
  assert (Hne : ∀ m, m ≠ n -> G' !! m = (rewire (dom Δv) ∅ i j G) !! m).
  { intros m Hm. apply lookup_insert_ne. congruence. }
  assert (Hnc : Δc !! n = None ∧ Δv !! n = None).
  { pose proof (Him n) as E. rewrite (own_None _ _ _ Hn) in E. symmetry in E.
    by apply opt_union_None in E. }
  destruct Hnc as [Hnc Hnv].
  assert (Hown_i : own G' i = {[ n := FunT Lin t1 t2 ]} ∪ Δc).
  { apply map_eq. intros m. rewrite benv_lookup_union.
    destruct (decide (m = n)) as [->|Hmn].
    - rewrite (own_Some _ _ _ _ Hn'), benv_lookup_singleton, Hnc. simpl. unfold ofe. case_decide; [done|congruence].
    - rewrite benv_lookup_singleton_ne by done. rewrite opt_union_None_l.
      destruct (G !! m) as [e|] eqn:HG.
      + pose proof (rewire_Some' (dom Δv) ∅ i j _ _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_Some _ _ _ _ HG'). 
        pose proof (Him m) as E. rewrite (own_Some _ _ _ _ HG) in E.
        pose proof (Hmj m) as Ej. rewrite (own_Some _ _ _ _ HG) in Ej.
        destruct (Δv !! m) as [t|] eqn:Hv.
        * destruct (Hd m) as [Hc|]; [|congruence]. rewrite Hc, opt_union_None_l in E.
          rewrite Hc.
          destruct (ofe_rw_1 (dom Δv) ∅ i j m e t Hij ltac:(by eapply elem_of_dom_2) E Ej) as [-> _].
          done.
        * apply not_elem_of_dom in Hv as Hv'. rewrite rw_id by set_solver.
          rewrite opt_union_None_r in E. exact E.
      + pose proof (rewire_None' (dom Δv) ∅ i j _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_None _ _ _ HG').
        pose proof (Him m) as E. rewrite (own_None _ _ _ HG) in E.
        symmetry in E. apply opt_union_None in E as [-> _]. done. }
  assert (Hown_j : own G' j = Δv ∪ {[ n := FunT Lin t2 t1 ]}).
  { apply map_eq. intros m. rewrite benv_lookup_union.
    destruct (decide (m = n)) as [->|Hmn].
    - rewrite (own_Some _ _ _ _ Hn'), Hnv, benv_lookup_singleton, opt_union_None_l. simpl. unfold ofe.
      case_decide; [congruence|]. case_decide; [done|congruence].
    - rewrite benv_lookup_singleton_ne by done. rewrite opt_union_None_r.
      destruct (G !! m) as [e|] eqn:HG.
      + pose proof (rewire_Some' (dom Δv) ∅ i j _ _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_Some _ _ _ _ HG').
        pose proof (Him m) as E. rewrite (own_Some _ _ _ _ HG) in E.
        pose proof (Hmj m) as Ej. rewrite (own_Some _ _ _ _ HG) in Ej.
        destruct (Δv !! m) as [t|] eqn:Hv.
        * destruct (Hd m) as [Hc|]; [|congruence]. rewrite Hc, opt_union_None_l in E.
          destruct (ofe_rw_1 (dom Δv) ∅ i j m e t Hij ltac:(by eapply elem_of_dom_2) E Ej) as [_ ->].
          done.
        * apply not_elem_of_dom in Hv as Hv'. rewrite rw_id by set_solver. done.
      + pose proof (rewire_None' (dom Δv) ∅ i j _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_None _ _ _ HG').
        pose proof (Him m) as E. rewrite (own_None _ _ _ HG) in E.
        symmetry in E. apply opt_union_None in E as [_ ->]. done. }
  assert (Hown_k : ∀ k, k ≠ i -> k ≠ j -> own G' k = own G k).
  { intros k Hki Hkj. apply map_eq. intros m.
    destruct (decide (m = n)) as [->|Hmn].
    - rewrite (own_Some _ _ _ _ Hn'), (own_None _ _ _ Hn). unfold ofe. case_decide; [congruence|]. case_decide; [congruence|done].
    - destruct (G !! m) as [e|] eqn:HG.
      + pose proof (rewire_Some' (dom Δv) ∅ i j _ _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_Some _ _ _ _ HG'), (own_Some _ _ _ _ HG). by apply ofe_rw_other.
      + pose proof (rewire_None' (dom Δv) ∅ i j _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_None _ _ _ HG'), (own_None _ _ _ HG). done. }
  assert (Hdist : edges_distinct G').
  { intros m p1 p2 a b H. destruct (decide (m = n)) as [->|Hmn].
    - rewrite Hn' in H. simplify_eq. done.
    - rewrite Hne in H by done. apply rewire_Some in H as (e & HG & He).
      destruct e as [[[q1 q2] a'] b'].
      pose proof (Hed _ _ _ _ _ HG) as Hq. pose proof (Hjn _ _ _ _ _ HG) as Hq'.
      eapply rw_distinct; [exact Hij|exact Hq| |by symmetry; exact He]. naive_solver. }
  split_and!; [exact Hown_i|exact Hown_j|exact Hown_k| | | | exact Hdist].
  - (* acyclic *)
    intros S' B' HS' HB'.
    assert (Hmain : ∀ S : gset nat, S ≠ ∅ -> (∀ q, q ∈ S' -> q ≠ j -> q ∈ S) ->
        (j ∈ S' -> i ∈ S) -> size (B' ∖ {[ n ]}) < size S).
    { intros S HS Hq1 Hq2. apply Hac; [done|]. intros m Hm.
      apply elem_of_difference in Hm as [Hm Hmn]. apply not_elem_of_singleton in Hmn.
      destruct (HB' m Hm) as (p1&p2&a&b&HG'&Hp1&Hp2).
      rewrite Hne in HG' by done. apply rewire_Some in HG' as (e & HG & He).
      destruct e as [[[q1 q2] a'] b'].
      destruct (Hjn _ _ _ _ _ HG) as [Hq1j Hq2j].
      destruct (rw_hold _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym He)) as (->&->&H1&H2).
      exists q1, q2, a', b'. split_and!; [done| |].
      + destruct H1 as [->|[[-> ->]|[-> ->]]]; try done.
        * apply Hq1; [done|]. done.
        * apply Hq2; done.
      + destruct H2 as [->|[[-> ->]|[-> ->]]]; try done.
        * apply Hq1; [done|]. done.
        * apply Hq2; done. }
    assert (HnB : n ∈ B' -> i ∈ S' ∧ j ∈ S').
    { intros Hnb. destruct (HB' n Hnb) as (p1&p2&a&b&H&H1&H2). rewrite Hn' in H.
      by simplify_eq. }
    assert (HBle : size B' ≤ size (B' ∖ {[ n ]}) + 1).
    { transitivity (size ({[ n ]} ∪ (B' ∖ {[ n ]}))); [|apply size_ins_le].
      apply subseteq_size. intros x Hx. destruct (decide (x = n)); set_solver. }
    assert (HBeq : n ∉ B' -> B' ∖ {[ n ]} = B') by (intros; set_solver).
    destruct (decide (j ∈ S')) as [Hj'|Hj'].
    + assert (Hs1 : 1 ≤ size S').
      { rewrite <-(size_singleton j : size ({[ j ]} : gset nat) = 1). apply subseteq_size. set_solver. }
      assert (Hsd : size (S' ∖ {[ j ]}) = size S' - 1).
      { rewrite size_difference by set_solver. rewrite size_singleton. done. }
      destruct (decide (i ∈ S')) as [Hi'|Hi'].
      * assert (Hlt := Hmain (S' ∖ {[ j ]}) ltac:(set_solver) ltac:(set_solver) ltac:(set_solver)).
        lia.
      * assert (HnB' : n ∉ B') by (intros H; apply HnB in H; tauto).
        rewrite (HBeq HnB') in *.
        assert (Hnotin : i ∉ S' ∖ {[ j ]}) by set_solver.
        assert (Hlt := Hmain ({[ i ]} ∪ (S' ∖ {[ j ]})) ltac:(set_solver) ltac:(set_solver) ltac:(set_solver)).
        rewrite (size_ins_notin _ _ Hnotin) in Hlt. lia.
    + assert (HnB' : n ∉ B') by (intros H; apply HnB in H; tauto).
      rewrite (HBeq HnB') in *.
      apply (Hmain S' HS'); [done|intros; contradiction].
  - intros m. destruct (decide (m = n)) as [->|Hmn].
    + split; [intros _; by right|intros _; exists (i, j, t1, t2); exact Hn'].
    + rewrite Hne by done. 
      destruct (G !! m) as [e|] eqn:HG.
      * rewrite (rewire_Some' _ _ _ _ _ _ _ HG). split; intros _; [left; by eexists|by eexists].
      * rewrite (rewire_None' _ _ _ _ _ _ HG). split; [intros [? ?]; done|]. intros [[? ?]|?]; done.
  - intros P Pi Pj HP m p1 p2 a b H. destruct (decide (m = n)) as [->|Hmn].
    + rewrite Hn' in H. simplify_eq. done.
    + rewrite Hne in H by done. apply rewire_Some in H as (e & HG & He).
      destruct e as [[[q1 q2] a'] b'].
      destruct (HP _ _ _ _ _ HG) as [Pq1 Pq2].
      destruct (rw_hold _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym He)) as (->&->&H1&H2).
      split; [destruct H1 as [->|[[-> ->]|[-> ->]]]|destruct H2 as [->|[[-> ->]|[-> ->]]]]; done.
Qed.

Lemma dom_iff_some (X : benv) m : m ∈ dom X <-> X !! m ≠ None.
Proof.
  destruct (X !! m) as [t|] eqn:E; split.
  - intros _ H. done.
  - intros _. by eapply elem_of_dom_2.
  - intros H. apply not_elem_of_dom in E. done.
  - intros H. exfalso. apply H. done.
Qed.

Lemma sync_key M1 M2 i j m e (c1 v1 c2 v2 : option type) : i ≠ j ->
  ofe i e = c1 ∪ v1 -> ofe j e = c2 ∪ v2 ->
  (c1 = None ∨ v1 = None) -> (c2 = None ∨ v2 = None) ->
  (ofe i e = None ∨ ofe j e = None) ->
  (m ∈ M1 <-> v1 ≠ None) -> (m ∈ M2 <-> v2 ≠ None) ->
  ofe i (rw M1 M2 i j m e) = v2 ∪ c1 ∧ ofe j (rw M1 M2 i j m e) = v1 ∪ c2.
Proof.
  intros Hij Ei Ej Hc1 Hc2 Hb H1 H2.
  destruct v1 as [t|].
  - assert (Hm : m ∈ M1) by (apply H1; done).
    destruct Hc1 as [->|]; [|done]. simpl in Ei. 
    assert (Ej' : ofe j e = None) by (destruct Hb as [Hb|Hb]; [rewrite Hb in Ei; done|done]).
    rewrite Ej' in Ej. symmetry in Ej. apply opt_union_None in Ej as [-> ->].
    destruct (ofe_rw_1 M1 M2 i j m e t Hij Hm Ei Ej') as [-> ->]. done.
  - destruct v2 as [t|].
    + assert (Hm : m ∈ M2) by (apply H2; done).
      destruct Hc2 as [->|]; [|done]. simpl in Ej.
      assert (Ei' : ofe i e = None) by (destruct Hb as [Hb|Hb]; [done|rewrite Hb in Ej; done]).
      rewrite Ei' in Ei. symmetry in Ei. apply opt_union_None in Ei as [-> _].
      destruct (ofe_rw_2 M1 M2 i j m e t Hij Hm Ej Ei') as [-> ->]. done.
    + rewrite rw_id.
      * rewrite Ei, Ej. split; [rewrite opt_union_None_r, opt_union_None_l|rewrite opt_union_None_r, opt_union_None_l]; done.
      * intros H. apply H1 in H. done.
      * intros H. apply H2 in H. done.
Qed.

Lemma graph_sync G i j n a b Δc1 Δc2 Δv1 Δv2 :
  acyclic G -> edges_distinct G -> i ≠ j -> G !! n = Some (i, j, a, b) ->
  own G i = Δc1 ∪ ({[ n := FunT Lin a b ]} ∪ Δv1) ->
  Δc1 ##ₘ ({[ n := FunT Lin a b ]} ∪ Δv1) -> {[ n := FunT Lin a b ]} ##ₘ Δv1 ->
  own G j = Δc2 ∪ ({[ n := FunT Lin b a ]} ∪ Δv2) ->
  Δc2 ##ₘ ({[ n := FunT Lin b a ]} ∪ Δv2) -> {[ n := FunT Lin b a ]} ##ₘ Δv2 ->
  let G' := delete n (rewire (dom Δv1) (dom Δv2) i j G) in
  Δv2 ##ₘ Δc1 ∧ Δv1 ##ₘ Δc2 ∧
  own G' i = Δv2 ∪ Δc1 ∧
  own G' j = Δv1 ∪ Δc2 ∧
  (∀ k, k ≠ i -> k ≠ j -> own G' k = own G k) ∧
  acyclic G' ∧ G' !! n = None ∧
  (∀ m, m ≠ n -> (is_Some (G' !! m) <-> is_Some (G !! m))) ∧
  (∀ P, P i -> P j -> holders_in G P -> holders_in G' P) ∧
  edges_distinct G'.
Proof.
  intros Hac Hed Hij Hn Hi Hdi Hdi1 Hj Hdj Hdj1 G'.
  assert (Hnn : G' !! n = None) by apply lookup_delete_eq.
  assert (Hne : ∀ m, m ≠ n -> G' !! m = (rewire (dom Δv1) (dom Δv2) i j G) !! m).
  { intros m Hm. apply lookup_delete_ne. congruence. }
  rewrite map_disjoint_alt in Hdi, Hdi1, Hdj, Hdj1.
  assert (Hnc : Δc1 !! n = None ∧ Δv1 !! n = None ∧ Δc2 !! n = None ∧ Δv2 !! n = None).
  { pose proof (Hdi n) as H1. pose proof (Hdi1 n) as H2. pose proof (Hdj n) as H3. pose proof (Hdj1 n) as H4.
    rewrite benv_lookup_union, benv_lookup_singleton in H1, H3.
    rewrite benv_lookup_singleton in H2, H4.
    simpl in H1, H3. 
    destruct H1 as [H1|H1]; [|destruct (Δv1 !! n); discriminate]. destruct H3 as [H3|H3]; [|destruct (Δv2 !! n); discriminate].
    destruct H2 as [H2|H2]; [discriminate|]. destruct H4 as [H4|H4]; [discriminate|]. done. }
  destruct Hnc as (Hc1n & Hv1n & Hc2n & Hv2n).
  assert (HiL : ∀ m, m ≠ n -> own G i !! m = Δc1 !! m ∪ Δv1 !! m).
  { intros m Hm. rewrite Hi, benv_lookup_union, benv_lookup_union, benv_lookup_singleton_ne by done.
    rewrite opt_union_None_l. reflexivity. }
  assert (HjL : ∀ m, m ≠ n -> own G j !! m = Δc2 !! m ∪ Δv2 !! m).
  { intros m Hm. rewrite Hj, benv_lookup_union, benv_lookup_union, benv_lookup_singleton_ne by done.
    rewrite opt_union_None_l. reflexivity. }
  assert (Hc1 : ∀ m, m ≠ n -> Δc1 !! m = None ∨ Δv1 !! m = None).
  { intros m Hm. destruct (Hdi m) as [H|H]; [by left|right].
    rewrite benv_lookup_union, benv_lookup_singleton_ne, opt_union_None_l in H by done. done. }
  assert (Hc2 : ∀ m, m ≠ n -> Δc2 !! m = None ∨ Δv2 !! m = None).
  { intros m Hm. destruct (Hdj m) as [H|H]; [by left|right].
    rewrite benv_lookup_union, benv_lookup_singleton_ne, opt_union_None_l in H by done. done. }
  (* no other barrier is held by both i and j *)
  assert (Hnb : ∀ m e, m ≠ n -> G !! m = Some e -> ofe i e = None ∨ ofe j e = None).
  { intros m e Hmn HG.
    destruct (ofe i e) eqn:E1; [|by left]. destruct (ofe j e) eqn:E2; [|by right]. exfalso.
    destruct e as [[[q1 q2] a'] b'].
    assert (Hi' : i = q1 ∨ i = q2) by (apply (proj1 (ofe_some i q1 q2 a' b')); rewrite E1; done).
    assert (Hj' : j = q1 ∨ j = q2) by (apply (proj1 (ofe_some j q1 q2 a' b')); rewrite E2; done).
    pose proof (Hed _ _ _ _ _ HG) as Hq.
    assert (Hlt : size ({[ n ]} ∪ {[ m ]} : gset nat) < size ({[ i ]} ∪ {[ j ]} : gset nat)).
    { apply Hac; [set_solver|]. intros x Hx.
      apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx; subst x.
      - exists i, j, a, b. split_and!; [done|set_solver|set_solver].
      - exists q1, q2, a', b'. split_and!; [done| |]; rewrite elem_of_union, !elem_of_singleton; naive_solver. }
    rewrite size_ins_notin in Hlt by set_solver.
    rewrite size_ins_notin in Hlt by set_solver.
    rewrite !size_singleton in Hlt. lia. }
  assert (Hkey : ∀ m e, m ≠ n -> G !! m = Some e ->
    ofe i (rw (dom Δv1) (dom Δv2) i j m e) = Δv2 !! m ∪ Δc1 !! m ∧
    ofe j (rw (dom Δv1) (dom Δv2) i j m e) = Δv1 !! m ∪ Δc2 !! m).
  { intros m e Hmn HG. apply sync_key; [done| | | by apply Hc1| by apply Hc2| by eapply Hnb| |].
    - rewrite <-HiL by done. symmetry. apply own_Some, HG.
    - rewrite <-HjL by done. symmetry. apply own_Some, HG.
    - apply dom_iff_some.
    - apply dom_iff_some. }
  assert (HD1 : Δv2 ##ₘ Δc1).
  { rewrite map_disjoint_alt. intros m.
    destruct (decide (m = n)) as [->|Hmn]; [by left|].
    destruct (Δv2 !! m) as [t|] eqn:E2; [|by left]. right.
    destruct (Δc1 !! m) as [t1|] eqn:E1; [exfalso|done].
    destruct (G !! m) as [e|] eqn:HG.
    - destruct (Hnb m e Hmn HG) as [H|H].
      + pose proof (HiL m Hmn) as H'. rewrite (own_Some _ _ _ _ HG), H, E1 in H'. simpl in H'. destruct (Δv1 !! m); done.
      + pose proof (HjL m Hmn) as H'. rewrite (own_Some _ _ _ _ HG), H, E2 in H'.
        destruct (Δc2 !! m); done.
    - pose proof (HiL m Hmn) as H'. rewrite (own_None _ _ _ HG), E1 in H'. simpl in H'. destruct (Δv1 !! m); done. }
  assert (HD2 : Δv1 ##ₘ Δc2).
  { rewrite map_disjoint_alt. intros m.
    destruct (decide (m = n)) as [->|Hmn]; [by left|].
    destruct (Δv1 !! m) as [t|] eqn:E2; [|by left]. right.
    destruct (Δc2 !! m) as [t1|] eqn:E1; [exfalso|done].
    destruct (G !! m) as [e|] eqn:HG.
    - destruct (Hnb m e Hmn HG) as [H|H].
      + pose proof (HiL m Hmn) as H'. rewrite (own_Some _ _ _ _ HG), H, E2 in H'.
        destruct (Δc1 !! m); done.
      + pose proof (HjL m Hmn) as H'. rewrite (own_Some _ _ _ _ HG), H, E1 in H'. simpl in H'. destruct (Δv2 !! m); done.
    - pose proof (HjL m Hmn) as H'. rewrite (own_None _ _ _ HG), E1 in H'. simpl in H'. destruct (Δv2 !! m); done. }
  assert (Hown_i : own G' i = Δv2 ∪ Δc1).
  { apply map_eq. intros m. rewrite benv_lookup_union.
    destruct (decide (m = n)) as [->|Hmn].
    - rewrite own_lookup, Hnn, Hv2n, Hc1n. done.
    - destruct (G !! m) as [e|] eqn:HG.
      + pose proof (rewire_Some' (dom Δv1) (dom Δv2) i j _ _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_Some _ _ _ _ HG'). apply Hkey; done.
      + pose proof (rewire_None' (dom Δv1) (dom Δv2) i j _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_None _ _ _ HG').
        pose proof (HiL m Hmn) as E. rewrite (own_None _ _ _ HG) in E.
        pose proof (HjL m Hmn) as E'. rewrite (own_None _ _ _ HG) in E'.
        symmetry in E, E'. apply opt_union_None in E as [E1 E2]. apply opt_union_None in E' as [E3 E4].
        rewrite E1, E4. done. }
  assert (Hown_j : own G' j = Δv1 ∪ Δc2).
  { apply map_eq. intros m. rewrite benv_lookup_union.
    destruct (decide (m = n)) as [->|Hmn].
    - rewrite own_lookup, Hnn, Hv1n, Hc2n. done.
    - destruct (G !! m) as [e|] eqn:HG.
      + pose proof (rewire_Some' (dom Δv1) (dom Δv2) i j _ _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_Some _ _ _ _ HG'). apply Hkey; done.
      + pose proof (rewire_None' (dom Δv1) (dom Δv2) i j _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_None _ _ _ HG').
        pose proof (HiL m Hmn) as E. rewrite (own_None _ _ _ HG) in E.
        pose proof (HjL m Hmn) as E'. rewrite (own_None _ _ _ HG) in E'.
        symmetry in E, E'. apply opt_union_None in E as [E1 E2]. apply opt_union_None in E' as [E3 E4].
        rewrite E2, E3. done. }
  assert (Hown_k : ∀ k, k ≠ i -> k ≠ j -> own G' k = own G k).
  { intros k Hki Hkj. apply map_eq. intros m.
    destruct (decide (m = n)) as [->|Hmn].
    - etrans; [exact (own_None G' k n Hnn)|]. symmetry. etrans; [exact (own_Some G k n _ Hn)|].
      unfold ofe. case_decide; [congruence|]. case_decide; [congruence|done].
    - destruct (G !! m) as [e|] eqn:HG.
      + pose proof (rewire_Some' (dom Δv1) (dom Δv2) i j _ _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_Some _ _ _ _ HG'), (own_Some _ _ _ _ HG). by apply ofe_rw_other.
      + pose proof (rewire_None' (dom Δv1) (dom Δv2) i j _ _ HG) as HG'. rewrite <-Hne in HG' by done.
        rewrite (own_None _ _ _ HG'), (own_None _ _ _ HG). done. }
  assert (Hdist : edges_distinct G').
  { intros m p1 p2 a' b' H. destruct (decide (m = n)) as [->|Hmn].
    - exfalso. pose proof (eq_trans (eq_sym H) Hnn) as E. discriminate E.
    - rewrite Hne in H by done. apply rewire_Some in H as (e & HG & He).
      destruct e as [[[q1 q2] a''] b''].
      pose proof (Hed _ _ _ _ _ HG) as Hq. destruct (Hnb m _ Hmn HG) as [E|E].
      + eapply rw_distinct; [exact Hij|exact Hq| |by symmetry; exact He].
        intros [Hx _]. apply ofe_none in E. naive_solver.
      + eapply rw_distinct; [exact Hij|exact Hq| |by symmetry; exact He].
        intros [_ Hx]. apply ofe_none in E. naive_solver. }
  assert (Hmain : ∀ S' B' : gset nat, (∀ m, m ∈ B' -> ∃ p1 p2 a b, G' !! m = Some (p1, p2, a, b) ∧ p1 ∈ S' ∧ p2 ∈ S') ->
    ∀ S : gset nat, (∀ q, q ∈ S' -> q ∈ S) -> ((i ∈ S' ∨ j ∈ S') -> i ∈ S ∧ j ∈ S) ->
    ∀ m, m ∈ B' -> ∃ q1 q2 a b, G !! m = Some (q1, q2, a, b) ∧ q1 ∈ S ∧ q2 ∈ S).
  { intros S' B' HB' S Hq Hij' m Hm.
    destruct (HB' m Hm) as (p1&p2&a'&b'&HG'&Hp1&Hp2).
    destruct (decide (m = n)) as [->|Hmn]; [exfalso; pose proof (eq_trans (eq_sym HG') Hnn) as E; discriminate E|].
    rewrite Hne in HG' by done. apply rewire_Some in HG' as (e & HG & He).
    destruct e as [[[q1 q2] a''] b''].
    destruct (rw_hold _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym He)) as (->&->&H1&H2).
    exists q1, q2, a'', b''. split_and!; [done| |].
    - destruct H1 as [->|[[-> ->]|[-> ->]]]; [by apply Hq| |]; apply Hij'; auto.
    - destruct H2 as [->|[[-> ->]|[-> ->]]]; [by apply Hq| |]; apply Hij'; auto. }
  split_and!; [exact HD1|exact HD2|exact Hown_i|exact Hown_j|exact Hown_k| | exact Hnn| | | exact Hdist].
  - (* acyclic *)
    intros S' B' HS' HB'.
    assert (HnB' : n ∉ B').
    { intros Hnb'. destruct (HB' n Hnb') as (p1&p2&a'&b'&H&_). pose proof (eq_trans (eq_sym H) Hnn) as E. discriminate E. }
    destruct (decide (i ∈ S' ∨ j ∈ S')) as [Hs|Hs].
    + assert (Hlt : size ({[ n ]} ∪ B') < size ({[ i ]} ∪ ({[ j ]} ∪ S'))).
      { apply Hac; [set_solver|]. intros m Hm.
        apply elem_of_union in Hm as [Hm|Hm].
        - apply elem_of_singleton in Hm. subst m. exists i, j, a, b. split_and!; [done|set_solver|set_solver].
        - eapply (Hmain S' B' HB' ({[ i ]} ∪ ({[ j ]} ∪ S'))); [|intros _; set_solver|done].
          intros q Hq. set_solver. }
      rewrite (size_ins_notin n B' HnB') in Hlt.
      assert (size ({[ i ]} ∪ ({[ j ]} ∪ S')) ≤ size S' + 1).
      { destruct Hs as [Hs|Hs].
        - assert (({[ i ]} ∪ ({[ j ]} ∪ S')) = ({[ j ]} ∪ S')) as -> by set_solver. apply size_ins_le.
        - assert (({[ i ]} ∪ ({[ j ]} ∪ S')) = ({[ i ]} ∪ S')) as -> by set_solver. apply size_ins_le. }
      lia.
    + apply Hac; [done|]. eapply (Hmain S' B' HB' S'); [done|]. intros H. exfalso. apply Hs. done.
  - intros m Hm. rewrite Hne by done.
    destruct (G !! m) as [e|] eqn:HG.
    + rewrite (rewire_Some' _ _ _ _ _ _ _ HG). split; intros _; by eexists.
    + rewrite (rewire_None' _ _ _ _ _ _ HG). split; intros [? ?]; done.
  - intros P Pi Pj HP m p1 p2 a' b' H. destruct (decide (m = n)) as [->|Hmn].
    + exfalso. pose proof (eq_trans (eq_sym H) Hnn) as E. discriminate E.
    + rewrite Hne in H by done. apply rewire_Some in H as (e & HG & He).
      destruct e as [[[q1 q2] a''] b''].
      destruct (HP _ _ _ _ _ HG) as [Pq1 Pq2].
      destruct (rw_hold _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym He)) as (->&->&H1&H2).
      split; [destruct H1 as [->|[[-> ->]|[-> ->]]]|destruct H2 as [->|[[-> ->]|[-> ->]]]]; done.
Qed.

Lemma deadlock_counting (G : graph) (T : gset nat) (Q : nat -> nat -> Prop) :
  acyclic G -> T ≠ ∅ -> holders_in G (λ p, p ∈ T) ->
  (∀ k, k ∈ T -> ∃ m p1 p2 a b, G !! m = Some (p1, p2, a, b) ∧ Q k m) ->
  (∀ k k' m, k ∈ T -> k' ∈ T -> k ≠ k' -> Q k m -> Q k' m -> False) -> False.
Proof.
  intros Hac HT Hh Hex Hq.
  assert (Hclaim : ∀ S0 : gset nat, S0 ⊆ T -> ∃ B0 : gset nat, size B0 = size S0 ∧
    ∀ m, m ∈ B0 -> (∃ k0, k0 ∈ S0 ∧ Q k0 m) ∧ ∃ p1 p2 a b, G !! m = Some (p1, p2, a, b)).
  { intros S0. induction S0 as [|k S0 Hk IH] using set_ind_L; intros Hsub.
    - exists ∅. split; [done|]. intros m Hm. set_solver.
    - destruct (IH ltac:(set_solver)) as (B0 & Hsz & HB0).
      destruct (Hex k ltac:(set_solver)) as (m&p1&p2&a&b&Hm&Hqk).
      destruct (decide (m ∈ B0)) as [Hin|Hnin].
      + exfalso. destruct (HB0 m Hin) as [(k0&Hk0&Hqk0)_].
        eapply (Hq k k0 m); [set_solver|set_solver|set_solver| |]; done.
      + exists ({[ m ]} ∪ B0). split.
        * rewrite (size_ins_notin m B0 Hnin), (size_ins_notin k S0 Hk). lia.
        * intros m' Hm'. apply elem_of_union in Hm' as [Hm'|Hm'].
          -- apply elem_of_singleton in Hm'. subst m'. split.
             ++ exists k. split; [set_solver|done].
             ++ eauto.
          -- destruct (HB0 m' Hm') as [(k0&Hk0&Hqk0) Hed]. split; [|done].
             exists k0. split; [set_solver|done]. }
  destruct (Hclaim T ltac:(set_solver)) as (B0&Hsz&HB0).
  assert (size B0 < size T).
  { apply Hac; [done|]. intros m Hm.
    destruct (HB0 m Hm) as [_ (p1&p2&a&b&Hed)].
    destruct (Hh _ _ _ _ _ Hed). eauto 10. }
  lia.
Qed.
(* END A4 *)

(* ================= Glue: configuration invariant ================= *)

Notation config := (gmap nat obj).

Lemma step_cases (ρ ρ' : config) i : step i ρ ρ' ->
  (∃ k e e', ctx k ∧ pure_step e e' ∧ ρ !! i = Some (Thread (k e)) ∧
     ρ' = <[ i := Thread (k e') ]> ρ) ∨
  (∃ v, ρ !! i = Some (Thread (Val v)) ∧ ρ' = delete i ρ) ∨
  (∃ j n k v, i ≠ j ∧ i ≠ n ∧ j ≠ n ∧ ctx k ∧
     ρ !! i = Some (Thread (k (Fork (Val v)))) ∧ ρ !! j = None ∧ ρ !! n = None ∧
     ρ' = <[ i := Thread (k (Val (BarrierV n))) ]>
          (<[ j := Thread (App (Val v) (Val (BarrierV n))) ]> (<[ n := Barrier ]> ρ))) ∨
  (∃ j' j k1 k2 v1 v2, j' ≠ j ∧ j' ≠ i ∧ j ≠ i ∧ ctx k1 ∧ ctx k2 ∧
     (* index i is the barrier; j' and j the two threads *)
     ρ !! j' = Some (Thread (k1 (App (Val (BarrierV i)) (Val v1)))) ∧
     ρ !! j = Some (Thread (k2 (App (Val (BarrierV i)) (Val v2)))) ∧
     ρ !! i = Some Barrier ∧
     ρ' = <[ j' := Thread (k1 (Val v2)) ]> (<[ j := Thread (k2 (Val v1)) ]> (delete i ρ))).
Proof.
  intros Hs. destruct Hs as [ρ ρ' ρf i Hd Hd' Hl].
  destruct Hl as [i k e e' Hk Hp | i v | i j n k v Hij Hin Hjn Hk | i j n k1 k2 v1 v2 Hij Hin Hjn Hk1 Hk2].
  all: unfold cfg in *.
  - left. exists k, e, e'. repeat split; try done.
    + apply lookup_union_Some_l. apply lookup_singleton_eq.
    + rewrite <- !insert_union_singleton_l.
      by rewrite insert_insert_eq.
  - right; left. exists v. split.
    + apply lookup_union_Some_l. apply lookup_singleton_eq.
    + rewrite <- insert_union_singleton_l. apply map_disjoint_singleton_l in Hd.
      rewrite delete_insert_eq, (delete_id ρf i Hd). apply map_eq; intros x; rewrite lookup_union_r; [done|apply lookup_empty].
  - right; right; left. exists j, n, k, v.
    apply map_disjoint_singleton_l in Hd.
    rewrite !map_disjoint_insert_l in Hd'. rewrite map_disjoint_singleton_l in Hd'.
    destruct Hd' as (Hi & Hj & Hn).
    repeat split; try done.
    + apply lookup_union_Some_l. apply lookup_singleton_eq.
    + rewrite lookup_union_r; [done|]. by simplify_map_eq.
    + rewrite lookup_union_r; [done|]. by simplify_map_eq.
    + rewrite <- !insert_union_singleton_l.
      rewrite <- !insert_union_l. rewrite <- insert_union_singleton_l.
      apply map_eq; intros x.
      destruct (decide (x = i)); destruct (decide (x = j)); destruct (decide (x = n));
        simplify_map_eq; done.
  - right; right; right. exists i, j, k1, k2, v1, v2.
    rewrite !map_disjoint_insert_l in Hd. rewrite map_disjoint_singleton_l in Hd.
    destruct Hd as (Hdi & Hdj & Hdn).
    repeat split; try done.
    + apply lookup_union_Some_l. by simplify_map_eq.
    + apply lookup_union_Some_l. by simplify_map_eq.
    + apply lookup_union_Some_l. by simplify_map_eq.
    + rewrite <- !insert_union_l. rewrite <- !insert_union_singleton_l.
      apply map_eq; intros x.
      destruct (decide (x = i)); destruct (decide (x = j)); destruct (decide (x = n));
        simplify_map_eq; done.
Qed.


Lemma bdisj (Δ1 Δ2 : benv) i x y : Δ1 ##ₘ Δ2 -> Δ1 !! i = Some x -> Δ2 !! i = Some y -> False.
Proof. intros H H1 H2. revert H. rewrite map_disjoint_spec. intros H. eauto. Qed.

Lemma benv_lookup_empty_g (m : nat) : (∅ : benv) !! m = None.
Proof. apply lookup_empty. Qed.
Definition thread_at (ρ : config) (k : nat) := ∃ e, ρ !! k = Some (Thread e).

Record inv (ρ : config) (G : graph) : Prop := {
  inv_thr : ∀ k e, ρ !! k = Some (Thread e) -> rtyped (own G k) ∅ e UnitT;
  inv_bar : ∀ m, ρ !! m = Some Barrier <-> is_Some (G !! m);
  inv_dist : edges_distinct G;
  inv_hold : holders_in G (thread_at ρ);
  inv_acyc : acyclic G }.

Lemma own_empty_graph k : own ∅ k = ∅.
Proof. apply map_eq. intros m. rewrite own_lookup. by rewrite lookup_empty. Qed.

Lemma inv_init e : typed ∅ e UnitT -> inv {[ 0 := Thread e ]} ∅.
Proof.
  intros Ht. constructor.
  - intros k e0 Hk. rewrite own_empty_graph.
    destruct (decide (k = 0)) as [->|Hne]; simplify_map_eq.
    + by apply typed_embed.
  - intros m. rewrite lookup_empty. split.
    + intros H. exfalso. by destruct (decide (m = 0)); simplify_map_eq.
    + intros [? ?]. done.
  - intros m p1 p2 a b H. by rewrite lookup_empty in H.
  - intros m p1 p2 a b H. by rewrite lookup_empty in H.
  - apply acyclic_empty.
Qed.

Lemma inv_pure ρ G i k e e' :
  inv ρ G -> ctx k -> pure_step e e' -> ρ !! i = Some (Thread (k e)) ->
  inv (<[ i := Thread (k e') ]> ρ) G.
Proof.
  intros Hinv Hk Hp Hi. constructor.
  - intros x e0 Hx. destruct (decide (x = i)) as [->|Hne].
    + simplify_map_eq. eapply ctx_pure_preserve; [done| |done].
      by eapply inv_thr.
    + simplify_map_eq. by eapply inv_thr.
  - intros m. destruct (decide (m = i)) as [->|Hne].
    + simplify_map_eq. rewrite <- (inv_bar _ _ Hinv). simplify_map_eq. split; [done|]. done.
    + simplify_map_eq. by apply (inv_bar _ _ Hinv).
  - apply Hinv.
  - intros m p1 p2 a b H. destruct (inv_hold _ _ Hinv _ _ _ _ _ H) as [[e1 H1] [e2 H2]].
    split.
    + unfold thread_at. destruct (decide (p1 = i)) as [->|?]; [exists (k e'); by simplify_map_eq | exists e1; by simplify_map_eq].
    + unfold thread_at. destruct (decide (p2 = i)) as [->|?]; [exists (k e'); by simplify_map_eq | exists e2; by simplify_map_eq].
  - apply Hinv.
Qed.

Lemma inv_exit ρ G i v :
  inv ρ G -> ρ !! i = Some (Thread (Val v)) -> inv (delete i ρ) G.
Proof.
  intros Hinv Hi.
  assert (Hown : own G i = ∅).
  { eapply val_unit_empty, (inv_thr _ _ Hinv _ _ Hi). }
  assert (Hnoh : ∀ m p1 p2 a b, G !! m = Some (p1, p2, a, b) -> p1 ≠ i ∧ p2 ≠ i).
  { intros m p1 p2 a b H.
    pose proof (own_lookup G i m) as Hol. rewrite H in Hol. simpl in Hol.
    rewrite Hown, benv_lookup_empty_g in Hol.
    destruct (decide (i = p1)); [done|]. destruct (decide (i = p2)); [done|].
    split; congruence. }
  constructor.
  - intros x e0 Hx. destruct (decide (x = i)) as [->|Hne]; [by simplify_map_eq|].
    simplify_map_eq. by eapply inv_thr.
  - intros m. destruct (decide (m = i)) as [->|Hne].
    + simplify_map_eq. split; [done|]. intros Hs.
      apply (inv_bar _ _ Hinv) in Hs. congruence.
    + simplify_map_eq. by apply (inv_bar _ _ Hinv).
  - apply Hinv.
  - intros m p1 p2 a b H. destruct (inv_hold _ _ Hinv _ _ _ _ _ H) as [[e1 H1] [e2 H2]].
    destruct (Hnoh _ _ _ _ _ H) as [Hn1 Hn2].
    split; unfold thread_at; [exists e1| exists e2]; simplify_map_eq; done.
  - apply Hinv.
Qed.


Lemma benv_notin_dom (Δ : benv) n : Δ !! n = None -> n ∉ dom Δ.
Proof. intros H. apply not_elem_of_dom. exact H. Qed.
Lemma own_nothread G (ρ : config) j :
  holders_in G (thread_at ρ) -> ρ !! j = None -> own G j = ∅.
Proof.
  intros Hh Hj. apply map_eq. intros m. rewrite own_lookup, benv_lookup_empty_g.
  destruct (G !! m) as [[[[p1 p2] a] b]|] eqn:Hm; [|done]. simpl.
  destruct (Hh _ _ _ _ _ Hm) as [[e1 H1] [e2 H2]].
  destruct (decide (j = p1)) as [->|?]; [by simplify_map_eq|].
  destruct (decide (j = p2)) as [->|?]; [by simplify_map_eq|]. done.
Qed.

Lemma inv_fork ρ G i j n k v :
  inv ρ G -> i ≠ j -> i ≠ n -> j ≠ n -> ctx k ->
  ρ !! i = Some (Thread (k (Fork (Val v)))) -> ρ !! j = None -> ρ !! n = None ->
  ∃ G', inv (<[ i := Thread (k (Val (BarrierV n))) ]>
              (<[ j := Thread (App (Val v) (Val (BarrierV n))) ]> (<[ n := Barrier ]> ρ))) G'.
Proof.
  intros Hinv Hij Hin Hjn Hk Hi Hj Hn.
  pose proof (inv_thr _ _ Hinv _ _ Hi) as Hty.
  destruct (fork_decomp _ _ _ Hk Hty) as (Δc & Δv & t1 & t2 & [Hown Hdisj] & Hv & Hplug).
  assert (HGn : G !! n = None).
  { destruct (G !! n) eqn:E; [|done]. exfalso.
    assert (Hs : is_Some (G !! n)) by (rewrite E; eauto).
    apply (inv_bar _ _ Hinv) in Hs. congruence. }
  assert (Hnd : n ∉ dom (own G i)).
  { apply benv_notin_dom. rewrite own_lookup, HGn. done. }
  pose proof (own_nothread _ _ _ (inv_hold _ _ Hinv) Hj) as Hownj.
  pose proof (graph_fork G i j n t1 t2 Δc Δv (inv_acyc _ _ Hinv) (inv_dist _ _ Hinv)
    Hij HGn Hownj Hown Hdisj) as Hg.
  cbv zeta in Hg. destruct Hg as (Hi' & Hj' & Hk' & Hac & Hkeys & Hhold & Hdist).
  destruct (Hplug n Hnd) as [Hp1 Hp2].
  exists (<[ n := (i, j, t1, t2) ]> (rewire (dom Δv) ∅ i j G)).
  assert (Hthr : ∀ p, thread_at ρ p -> thread_at (<[ i := Thread (k (Val (BarrierV n))) ]>
              (<[ j := Thread (App (Val v) (Val (BarrierV n))) ]> (<[ n := Barrier ]> ρ))) p).
  { intros p [e He]. destruct (decide (p = i)) as [->|?].
    - eexists. by simplify_map_eq.
    - assert (p ≠ j) by (intros ->; congruence). assert (p ≠ n) by (intros ->; congruence).
      exists e. by simplify_map_eq. }
  constructor.
  - intros x e0 Hx. destruct (decide (x = i)) as [->|Hxi].
    + simplify_map_eq. by rewrite Hi'.
    + destruct (decide (x = j)) as [->|Hxj].
      * simplify_map_eq. by rewrite Hj'.
      * destruct (decide (x = n)) as [->|Hxn]; [by simplify_map_eq|].
        simplify_map_eq. rewrite (Hk' x Hxi Hxj). by eapply inv_thr.
  - intros m. rewrite Hkeys. destruct (decide (m = i)) as [->|Hmi].
    + simplify_map_eq. split; [done|]. intros [Hs|Hs].
      * apply (inv_bar _ _ Hinv) in Hs. congruence.
      * congruence.
    + destruct (decide (m = j)) as [->|Hmj].
      * simplify_map_eq. split; [done|]. intros [Hs|Hs].
        -- apply (inv_bar _ _ Hinv) in Hs. congruence.
        -- congruence.
      * destruct (decide (m = n)) as [->|Hmn].
        -- simplify_map_eq. split; [|done]. intros _. by right.
        -- simplify_map_eq. rewrite (inv_bar _ _ Hinv). split; [by left|].
           intros [?|?]; done.
  - done.
  - apply Hhold.
    + eexists. by simplify_map_eq.
    + eexists. by simplify_map_eq.
    + intros m p1 p2 a b H. destruct (inv_hold _ _ Hinv _ _ _ _ _ H) as [h1 h2].
      split; by apply Hthr.
  - done.
Qed.

Lemma sync_holds ρ G i n k v :
  inv ρ G -> ctx k -> ρ !! i = Some (Thread (k (App (Val (BarrierV n)) (Val v)))) ->
  ∃ t, own G i !! n = Some t.
Proof.
  intros Hinv Hk Hi. pose proof (inv_thr _ _ Hinv _ _ Hi) as Hty.
  destruct (sync_decomp _ _ _ _ Hk Hty) as (Δc & Δv & a & b & Hown & Hd1 & Hd2 & Hv & Hplug).
  exists (FunT Lin a b). rewrite Hown.
  apply lookup_union_Some_r.
  - destruct (Δc !! n) eqn:E; [|done]. exfalso.
    exact (bdisj _ _ _ _ _ Hd1 E (lookup_union_Some_l _ _ _ _ (lookup_singleton_eq _ _))).
  - apply lookup_union_Some_l. apply lookup_singleton_eq.
Qed.

Lemma lookup_decomp (Δc Δv : benv) n t :
  Δc ##ₘ ({[ n := t ]} ∪ Δv) -> (Δc ∪ ({[ n := t ]} ∪ Δv)) !! n = Some t.
Proof.
  intros Hd. apply lookup_union_Some_r.
  - destruct (Δc !! n) eqn:E; [|done]. exfalso.
    exact (bdisj _ _ _ _ _ Hd E (lookup_union_Some_l _ _ _ _ (lookup_singleton_eq _ _))).
  - apply lookup_union_Some_l. apply lookup_singleton_eq.
Qed.

Lemma inv_sync_or ρ G i j n k1 k2 v1 v2 a b :
  inv ρ G -> i ≠ j -> i ≠ n -> j ≠ n -> ctx k1 -> ctx k2 ->
  ρ !! i = Some (Thread (k1 (App (Val (BarrierV n)) (Val v1)))) ->
  ρ !! j = Some (Thread (k2 (App (Val (BarrierV n)) (Val v2)))) ->
  ρ !! n = Some Barrier -> G !! n = Some (i, j, a, b) ->
  ∃ G', inv (<[ i := Thread (k1 (Val v2)) ]> (<[ j := Thread (k2 (Val v1)) ]> (delete n ρ))) G'.
Proof.
  intros Hinv Hij Hin Hjn Hk1 Hk2 Hi Hj Hn HGn.
  pose proof (inv_thr _ _ Hinv _ _ Hi) as Ti. pose proof (inv_thr _ _ Hinv _ _ Hj) as Tj.
  destruct (sync_decomp _ _ _ _ Hk1 Ti) as (Δc1 & Δv1 & a1 & b1 & Hown1 & Hd11 & Hd12 & Hv1 & Hplug1).
  destruct (sync_decomp _ _ _ _ Hk2 Tj) as (Δc2 & Δv2 & a2 & b2 & Hown2 & Hd21 & Hd22 & Hv2 & Hplug2).
  assert (Ht1 : own G i !! n = Some (FunT Lin a b)).
  { rewrite own_lookup, HGn. simpl. destruct (decide (i = i)); done. }
  assert (Ht2 : own G j !! n = Some (FunT Lin b a)).
  { rewrite own_lookup, HGn. simpl. destruct (decide (j = i)); [done|].
    destruct (decide (j = j)); done. }
  rewrite Hown1, (lookup_decomp _ _ _ _ Hd11) in Ht1.
  rewrite Hown2, (lookup_decomp _ _ _ _ Hd21) in Ht2.
  injection Ht1 as <- <-. injection Ht2 as <- <-.
  pose proof (graph_sync G i j n _ _ Δc1 Δc2 Δv1 Δv2 (inv_acyc _ _ Hinv) (inv_dist _ _ Hinv)
    Hij HGn Hown1 Hd11 Hd12 Hown2 Hd21 Hd22) as Hg.
  cbv zeta in Hg. destruct Hg as (D1 & D2 & Hi' & Hj' & Hk' & Hac & Hgn & Hkeys & Hhold & Hdist).
  exists (delete n (rewire (dom Δv1) (dom Δv2) i j G)).
  assert (Hkeys' : ∀ m, m ≠ n -> (is_Some (rewire (dom Δv1) (dom Δv2) i j G !! m) <-> is_Some (G !! m))).
  { intros m Hm. rewrite <- (Hkeys m Hm). by rewrite lookup_delete_ne; [|done]. }
  pose proof (Hplug1 Δv2 v2 D1 Hv2) as Tni.
  pose proof (Hplug2 Δv1 v1 D2 Hv1) as Tnj.
  assert (Hthr : ∀ p, thread_at ρ p -> thread_at (<[ i := Thread (k1 (Val v2)) ]>
              (<[ j := Thread (k2 (Val v1)) ]> (delete n ρ))) p).
  { intros p [e He]. destruct (decide (p = i)) as [->|?].
    - eexists. by simplify_map_eq.
    - destruct (decide (p = j)) as [->|?].
      + eexists. by simplify_map_eq.
      + assert (p ≠ n) by (intros ->; congruence).
        exists e. by simplify_map_eq. }
  constructor.
  - intros x e0 Hx. destruct (decide (x = i)) as [->|Hxi].
    + simplify_map_eq. by rewrite Hi'.
    + destruct (decide (x = j)) as [->|Hxj].
      * simplify_map_eq. by rewrite Hj'.
      * destruct (decide (x = n)) as [->|Hxn]; [by simplify_map_eq|].
        simplify_map_eq. rewrite (Hk' x Hxi Hxj). by eapply inv_thr.
  - intros m. destruct (decide (m = i)) as [->|Hmi].
    + simplify_map_eq. split; [done|]. intros Hs. rewrite (Hkeys' i Hin) in Hs.
      apply (inv_bar _ _ Hinv) in Hs. congruence.
    + destruct (decide (m = j)) as [->|Hmj].
      * simplify_map_eq. split; [done|]. intros Hs. rewrite (Hkeys' j Hjn) in Hs.
        apply (inv_bar _ _ Hinv) in Hs. congruence.
      * destruct (decide (m = n)) as [->|Hmn].
        -- split; [intros H0; by simplify_map_eq|]. intros Hs. rewrite Hgn in Hs. by destruct Hs.
        -- simplify_map_eq. rewrite (Hkeys' m Hmn). by apply (inv_bar _ _ Hinv).
  - done.
  - apply Hhold.
    + eexists. by simplify_map_eq.
    + eexists. by simplify_map_eq.
    + intros m p1 p2 a0 b0 H. destruct (inv_hold _ _ Hinv _ _ _ _ _ H) as [h1 h2].
      split; by apply Hthr.
  - done.
Qed.

Lemma holder_cases G x n p1 p2 a b t :
  G !! n = Some (p1, p2, a, b) -> own G x !! n = Some t -> x = p1 ∨ x = p2.
Proof.
  intros HG Ht. rewrite own_lookup, HG in Ht. simpl in Ht.
  destruct (decide (x = p1)); [by left|]. destruct (decide (x = p2)); [by right|]. done.
Qed.

Lemma inv_sync ρ G i j n k1 k2 v1 v2 :
  inv ρ G -> i ≠ j -> i ≠ n -> j ≠ n -> ctx k1 -> ctx k2 ->
  ρ !! i = Some (Thread (k1 (App (Val (BarrierV n)) (Val v1)))) ->
  ρ !! j = Some (Thread (k2 (App (Val (BarrierV n)) (Val v2)))) ->
  ρ !! n = Some Barrier ->
  ∃ G', inv (<[ i := Thread (k1 (Val v2)) ]> (<[ j := Thread (k2 (Val v1)) ]> (delete n ρ))) G'.
Proof.
  intros Hinv Hij Hin Hjn Hk1 Hk2 Hi Hj Hn.
  assert (Hs : is_Some (G !! n)) by (apply (inv_bar _ _ Hinv); done).
  destruct Hs as [[[[p1 p2] a] b] HG].
  destruct (sync_holds _ _ _ _ _ _ Hinv Hk1 Hi) as [ti Hti].
  destruct (sync_holds _ _ _ _ _ _ Hinv Hk2 Hj) as [tj Htj].
  destruct (holder_cases _ _ _ _ _ _ _ _ HG Hti) as [E1|E1];
  destruct (holder_cases _ _ _ _ _ _ _ _ HG Htj) as [E2|E2].
  - exfalso. apply Hij. congruence.
  - rewrite <- E1, <- E2 in HG. by eapply inv_sync_or.
  - rewrite <- E1, <- E2 in HG.
    destruct (inv_sync_or ρ G j i n k2 k1 v2 v1 a b Hinv (not_eq_sym Hij) Hjn Hin Hk2 Hk1 Hj Hi Hn HG)
      as [G' HG'].
    exists G'. by rewrite (insert_insert_ne _ _ _ _ _ Hij).
  - exfalso. apply Hij. congruence.
Qed.

Lemma inv_step ρ ρ' G i : inv ρ G -> step i ρ ρ' -> ∃ G', inv ρ' G'.
Proof.
  intros Hinv Hs. apply step_cases in Hs as [H|[H|[H|H]]].
  - destruct H as (k&e&e'&Hk&Hp&Hi&->). exists G. by eapply inv_pure.
  - destruct H as (v&Hi&->). exists G. by eapply inv_exit.
  - destruct H as (j&n&k&v&Hij&Hin&Hjn&Hk&Hi&Hj&Hn&->). by eapply inv_fork.
  - destruct H as (j'&j&k1&k2&v1&v2&?&?&?&Hk1&Hk2&H1&H2&Hb&->).
    by eapply inv_sync.
Qed.

Lemma inv_steps ρ0 ρ G0 : rtc step' ρ0 ρ -> inv ρ0 G0 -> ∃ G, inv ρ G.
Proof.
  intros Hr. revert G0. induction Hr as [|x y z [i Hs] Hr IH]; intros G0 Hinv.
  - by exists G0.
  - destruct (inv_step _ _ _ _ Hinv Hs) as [G1 HG1]. by apply IH in HG1.
Qed.

(* constructing steps *)

Lemma step_frame (ρ ρl ρl' ρf : config) i :
  ρ = ρl ∪ ρf -> ρl ##ₘ ρf -> ρl' ##ₘ ρf -> local_step i ρl ρl' -> step i ρ (ρl' ∪ ρf).
Proof. intros -> ? ? ?. by constructor. Qed.

Lemma step_pure (ρ : config) i k e e' :
  ctx k -> pure_step e e' -> ρ !! i = Some (Thread (k e)) -> ∃ ρ', step i ρ ρ'.
Proof.
  intros Hk Hp Hi. eexists. eapply (step_frame _ {[ i := Thread (k e) ]} {[ i := Thread (k e') ]} (delete i ρ)).
  - apply map_eq. intros x. rewrite <- insert_union_singleton_l.
    destruct (decide (x = i)); by simplify_map_eq.
  - apply map_disjoint_singleton_l. apply lookup_delete_eq.
  - apply map_disjoint_singleton_l. apply lookup_delete_eq.
  - by constructor.
Qed.

Lemma step_exit (ρ : config) i v :
  ρ !! i = Some (Thread (Val v)) -> ∃ ρ', step i ρ ρ'.
Proof.
  intros Hi. eexists. eapply (step_frame _ {[ i := Thread (Val v) ]} ∅ (delete i ρ)).
  - apply map_eq. intros x. rewrite <- insert_union_singleton_l.
    destruct (decide (x = i)); by simplify_map_eq.
  - apply map_disjoint_singleton_l. apply lookup_delete_eq.
  - apply map_disjoint_empty_l.
  - by constructor.
Qed.

Lemma step_fork (ρ : config) i k v :
  ctx k -> ρ !! i = Some (Thread (k (Fork (Val v)))) -> ∃ ρ', step i ρ ρ'.
Proof.
  intros Hk Hi.
  destruct (exist_fresh (dom ρ)) as [j Hj].
  destruct (exist_fresh (dom ρ ∪ {[ j ]})) as [n Hn].
  apply not_elem_of_dom in Hj. apply not_elem_of_union in Hn as [Hn Hnj].
  apply not_elem_of_dom in Hn. apply not_elem_of_singleton in Hnj.
  assert (Hij : i ≠ j) by (intros ->; congruence).
  assert (Hin : i ≠ n) by (intros ->; congruence).
  eexists. eapply (step_frame _ {[ i := Thread (k (Fork (Val v))) ]}
    {[ i := Thread (k (Val (BarrierV n))); j := Thread (App (Val v) (Val (BarrierV n)));
       n := Barrier ]} (delete i ρ)).
  - apply map_eq. intros x. rewrite <- insert_union_singleton_l.
    destruct (decide (x = i)); by simplify_map_eq.
  - apply map_disjoint_singleton_l. apply lookup_delete_eq.
  - rewrite !map_disjoint_insert_l. rewrite map_disjoint_singleton_l.
    repeat split; simplify_map_eq; done.
  - by apply Fork_step.
Qed.

Lemma step_sync (ρ : config) i j n k1 k2 v1 v2 :
  i ≠ j -> i ≠ n -> j ≠ n -> ctx k1 -> ctx k2 ->
  ρ !! i = Some (Thread (k1 (App (Val (BarrierV n)) (Val v1)))) ->
  ρ !! j = Some (Thread (k2 (App (Val (BarrierV n)) (Val v2)))) ->
  ρ !! n = Some Barrier -> ∃ ρ', step n ρ ρ'.
Proof.
  intros Hij Hin Hjn Hk1 Hk2 Hi Hj Hn.
  eexists. eapply (step_frame _
    {[ i := Thread (k1 (App (Val (BarrierV n)) (Val v1)));
       j := Thread (k2 (App (Val (BarrierV n)) (Val v2))); n := Barrier ]}
    {[ i := Thread (k1 (Val v2)); j := Thread (k2 (Val v1)) ]}
    (delete i (delete j (delete n ρ)))).
  - apply map_eq. intros x. rewrite <- !insert_union_l. rewrite <- !insert_union_singleton_l.
    destruct (decide (x = i)); destruct (decide (x = j)); destruct (decide (x = n));
      simplify_map_eq; done.
  - rewrite !map_disjoint_insert_l. rewrite map_disjoint_singleton_l.
    repeat split; simplify_map_eq; done.
  - rewrite !map_disjoint_insert_l. rewrite map_disjoint_singleton_l.
    repeat split; simplify_map_eq; done.
  - by apply Sync_step.
Qed.
From Stdlib Require Import Classical_Prop.

Lemma thread_set_mem (ρ : config) k :
  k ∈ dom (map_imap (λ (_:nat) (o:obj), match o with Thread _ => Some () | Barrier => None end) ρ)
  <-> thread_at ρ k.
Proof.
  rewrite elem_of_dom. unfold is_Some, thread_at.
  rewrite (map_lookup_imap (λ (_:nat) (o:obj), match o with Thread _ => Some () | Barrier => None end) ρ k).
  split.
  - intros [x Hx]. destruct (ρ !! k) as [o|]; [|done]. destruct o; simpl in Hx; [by eexists|done].
  - intros [e He]. rewrite He. simpl. by eexists.
Qed.

Lemma inv_progress (ρ : config) G : inv ρ G -> global_progress ρ.
Proof.
  intros Hinv. unfold global_progress.
  destruct (classic (∃ i, can_step ρ i)) as [Hc|Hc]; [by right|left].
  assert (Hnothr : ∀ k, ¬ thread_at ρ k).
  { intros k0 Hk0.
    set (T := dom (map_imap (λ (_:nat) (o:obj),
      match o with Thread _ => Some () | Barrier => None end) ρ)).
    assert (HT : ∀ k, k ∈ T <-> thread_at ρ k) by (intros k; apply thread_set_mem).
    apply (deadlock_counting G T (λ k m, ∃ e, ρ !! k = Some (Thread e) ∧ blocked_on e m)).
    - exact (inv_acyc _ _ Hinv).
    - intros Hemp. assert (k0 ∈ T) by (apply HT; done). set_solver.
    - intros m p1 p2 a b H. destruct (inv_hold _ _ Hinv _ _ _ _ _ H) as [h1 h2].
      split; apply HT; done.
    - intros k Hk. apply HT in Hk as [e He]. pose proof (inv_thr _ _ Hinv _ _ He) as Hty.
      destruct (thread_progress _ _ _ Hty) as [[v ->]|[(k1&e1&e2&Hk1&->&Hp)|[(k1&v&Hk1&->)|(n&Hn&Hb)]]].
      + exfalso. apply Hc. exists k. by apply step_exit with v.
      + exfalso. apply Hc. exists k. by eapply step_pure.
      + exfalso. apply Hc. exists k. by eapply step_fork.
      + apply elem_of_dom in Hn as [t Ht]. rewrite own_lookup in Ht.
        destruct (G !! n) as [[[[p1 p2] a] b]|] eqn:HG; [|done].
        exists n, p1, p2, a, b. split; [done|]. by exists e.
    - intros k k' m Hk Hk' Hne [e [He Hb]] [e' [He' Hb']].
      destruct Hb as (k1 & v1 & Hk1 & ->). destruct Hb' as (k2 & v2 & Hk2 & ->).
      destruct (sync_holds _ _ _ _ _ _ Hinv Hk1 He) as [t Ht].
      rewrite own_lookup in Ht.
      assert (Hs : is_Some (G !! m)) by (destruct (G !! m); [by eexists|done]).
      apply (inv_bar _ _ Hinv) in Hs.
      assert (Hkm : k ≠ m) by (intros ->; congruence).
      assert (Hkm' : k' ≠ m) by (intros ->; congruence).
      apply Hc. exists m. exact (step_sync ρ k k' m k1 k2 v1 v2 Hne Hkm Hkm' Hk1 Hk2 He He' Hs). }
  intros i. unfold inactive. destruct (ρ !! i) as [o|] eqn:E; [|done]. exfalso. destruct o as [e|].
  - apply (Hnothr i). by exists e.
  - assert (Hs : is_Some (G !! i)) by (apply (inv_bar _ _ Hinv); done).
    destruct Hs as [[[[p1 p2] a] b] HG].
    destruct (inv_hold _ _ Hinv _ _ _ _ _ HG) as [h1 h2]. exact (Hnothr _ h1).
Qed.

Theorem typed_global_progress e ρ :
  typed ∅ e UnitT -> steps {[ 0 := Thread e ]} ρ -> global_progress ρ.
Proof.
  intros Ht Hs. pose proof (inv_init e Ht) as Hi.
  destruct (inv_steps _ _ _ Hs Hi) as [G HG]. by eapply inv_progress.
Qed.
