From cgraphs.multiparty Require Import definitions.

From cgraphs.multiparty Require Import langdef.

From Stdlib Require Import Classical_Prop Classical_Pred_Type.
From Stdlib Require Strings.String.
From Stdlib Require Import FunctionalExtensionality.

(* Proof of deadlock freedom and full reachability for Multiparty GV.

   Overview:
   - M_E1: equivalence lemmas for coinductive (session) types and relabelling.
   - M_G:  a small theory of acyclic graphs whose edges are indexed by keys
           (edge k connects its owner vertex g !! k with tgt k), including the
           lemmas used for preservation (moving/adding/removing edges) and the
           "two-cycle" lemma used for deadlock freedom.
   - M_R*: a runtime type system [rtyped]/[vtyped] that tracks ownership of
           channel endpoints, with substitution, evaluation contexts,
           preservation for pure steps and single-thread progress.
   - M_H:  heap lemmas.
   - M_I*: the global invariant [inv] (ownership map, typed buffers, acyclic
           ownership graph) and its preservation by every step.
   - M_F:  deadlock freedom and full reachability from the invariant. *)

Module M_E1.

(* ===================== Part 1: equivalence on types ===================== *)

Lemma type_refl : ∀ t : type, t ≡ t.
Proof.
  cofix IH. intros t. destruct t.
  - constructor.
  - constructor.
  - constructor.
  - constructor; apply IH.
  - constructor; apply IH.
  - constructor. intro i. apply IH.
  - constructor; apply IH.
  - constructor; apply IH.
  - constructor. revert s. cofix IH2. intros s. destruct s.
    + constructor; intro i. apply IH. apply IH2.
    + constructor; intro i. apply IH. apply IH2.
    + constructor.
Qed.

Lemma type_sym : ∀ t1 t2 : type, t1 ≡ t2 → t2 ≡ t1.
Proof.
  cofix IH. intros t1 t2 H. destruct H.
  - constructor.
  - constructor.
  - constructor.
  - constructor; apply IH; done.
  - constructor; apply IH; done.
  - constructor. intro i. apply IH, H.
  - constructor; apply IH; done.
  - constructor; apply IH; done.
  - constructor. revert s1 s2 H. cofix IH2. intros s1 s2 H. destruct H.
    + constructor.
    + constructor; intro i. apply IH, H. apply IH2, H0.
    + constructor; intro i. apply IH, H. apply IH2, H0.
Qed.

Ltac simpl_existT := repeat match goal with
  | H : existT _ _ = existT _ _ |- _ =>
    apply Eqdep_dec.inj_pair2_eq_dec in H; [|intros ??; apply (decide (_ = _))]
  end.
Ltac inv_eq H := inversion H; simplify_eq; simpl_existT; simplify_eq.

Lemma type_trans : ∀ t1 t2 t3 : type, t1 ≡ t2 → t2 ≡ t3 → t1 ≡ t3.
Proof.
  cofix IH. intros t1 t2 t3 H1 H2. destruct H1; inv_eq H2.
  - constructor.
  - constructor.
  - constructor.
  - constructor; eapply IH; eauto.
  - constructor; eapply IH; eauto.
  - constructor. intro i. eapply IH; eauto.
  - constructor; eapply IH; eauto.
  - constructor; eapply IH; eauto.
  - constructor. clear H2. revert s1 s2 s3 H H1. cofix IH2. intros s1 s2 s3 H1 H2.
    destruct H1; inv_eq H2.
    + constructor.
    + constructor; intro i. eapply IH; eauto. eapply IH2; eauto.
    + constructor; intro i. eapply IH; eauto. eapply IH2; eauto.
Qed.

Global Instance type_equivalence : Equivalence (≡@{type}).
Proof. split. intro. apply type_refl. intros ??. apply type_sym. intros ???. apply type_trans. Qed.

Section st.
  Context `{Equiv T} `{!Equivalence (≡@{T})}.

  Lemma st_refl : ∀ s : session_type' T, s ≡ s.
  Proof.
    cofix IH. intros s. destruct s.
    + constructor; intro i. done. apply IH.
    + constructor; intro i. done. apply IH.
    + constructor.
  Qed.
  Lemma st_sym : ∀ s1 s2 : session_type' T, s1 ≡ s2 → s2 ≡ s1.
  Proof.
    cofix IH. intros s1 s2 H1. destruct H1.
    + constructor.
    + constructor; intro i. symmetry. apply H0. apply IH, H1.
    + constructor; intro i. symmetry. apply H0. apply IH, H1.
  Qed.
  Lemma st_trans : ∀ s1 s2 s3 : session_type' T, s1 ≡ s2 → s2 ≡ s3 → s1 ≡ s3.
  Proof.
    cofix IH. intros s1 s2 s3 H1 H2. destruct H1; inv_eq H2.
    + constructor.
    + constructor; intro i. etrans; eauto. eapply IH; eauto.
    + constructor; intro i. etrans; eauto. eapply IH; eauto.
  Qed.
  Global Instance st_equivalence : Equivalence (≡@{session_type' T}).
  Proof. split. intro. apply st_refl. intros ??. apply st_sym. intros ???. apply st_trans. Qed.
End st.

Global Instance finvec_equivalence `{Equiv T} `{!Equivalence (≡@{T})} n :
  Equivalence (≡@{fin n -> T}).
Proof. split. intros ??. done. intros x y H1 i. symmetry. apply H1. intros x y z H1 H2 i. etrans; [apply H1|apply H2]. Qed.

Lemma send_equiv_inv {T} `{Equiv T} n p (t : fin n -> T) f s :
  SendT n p t f ≡ s -> ∃ t' f', s = SendT n p t' f' ∧ t ≡ t' ∧ f ≡ f'.
Proof. intros HH. inv_eq HH. eauto. Qed.
Lemma recv_equiv_inv {T} `{Equiv T} n p (t : fin n -> T) f s :
  RecvT n p t f ≡ s -> ∃ t' f', s = RecvT n p t' f' ∧ t ≡ t' ∧ f ≡ f'.
Proof. intros HH. inv_eq HH. eauto. Qed.
Lemma end_equiv_inv {T} `{Equiv T} (s : session_type' T) :
  EndT ≡ s -> s = EndT.
Proof. intros HH. inv_eq HH. eauto. Qed.
Lemma send_equiv_inv' {T} `{Equiv T} n p (t : fin n -> T) f s :
  s ≡ SendT n p t f -> ∃ t' f', s = SendT n p t' f' ∧ t' ≡ t ∧ f' ≡ f.
Proof. intros HH. inv_eq HH. eauto. Qed.
Lemma recv_equiv_inv' {T} `{Equiv T} n p (t : fin n -> T) f s :
  s ≡ RecvT n p t f -> ∃ t' f', s = RecvT n p t' f' ∧ t' ≡ t ∧ f' ≡ f.
Proof. intros HH. inv_eq HH. eauto. Qed.
Lemma end_equiv_inv' {T} `{Equiv T} (s : session_type' T) :
  s ≡ EndT -> s = EndT.
Proof. intros HH. inv_eq HH. eauto. Qed.

(* relabelT *)
Definition st_frob {T} (s : session_type' T) : session_type' T :=
  match s with
  | SendT n p t f => SendT n p t f
  | RecvT n p t f => RecvT n p t f
  | EndT => EndT
  end.
Lemma st_frob_eq {T} (s : session_type' T) : s = st_frob s.
Proof. destruct s; done. Qed.

Lemma relabelT_unfold π σ : relabelT π σ =
  match σ with
  | SendT n p ts σs => SendT n (π p) ts (relabelT π ∘ σs)
  | RecvT n p ts σs => RecvT n (π p) ts (relabelT π ∘ σs)
  | EndT => EndT
  end.
Proof. rewrite (st_frob_eq (relabelT π σ)). destruct σ; done. Qed.

Lemma relabelT_proper π : ∀ σ1 σ2, σ1 ≡ σ2 -> relabelT π σ1 ≡ relabelT π σ2.
Proof.
  cofix IH. intros σ1 σ2 H. rewrite (relabelT_unfold π σ1), (relabelT_unfold π σ2).
  destruct H; constructor; try done; intro i; apply IH; apply H0.
Qed.

Lemma relabelT_compose π1 π2 : ∀ σ, relabelT π2 (relabelT π1 σ) ≡ relabelT (π2 ∘ π1) σ.
Proof.
  cofix IH. intros σ. rewrite (relabelT_unfold π1 σ), (relabelT_unfold (π2 ∘ π1) σ).
  destruct σ; rewrite relabelT_unfold; constructor; try done; intro i; apply IH.
Qed.

Lemma relabelT_id : ∀ σ, relabelT id σ ≡ σ.
Proof.
  cofix IH. intros σ. rewrite (relabelT_unfold id σ).
  destruct σ; constructor; try done; intro i; apply IH.
Qed.

(* unrestricted *)
Lemma unrestricted_equiv : ∀ t1 t2, unrestricted t1 -> t1 ≡ t2 -> unrestricted t2.
Proof.
  cofix IH. intros t1 t2 H1 H2. destruct H1; inv_eq H2; constructor; eauto.
Qed.

Lemma type_equiv_inv_FunT t1 t2 t : FunT t1 t2 ≡ t -> ∃ t1' t2', t = FunT t1' t2' ∧ t1 ≡ t1' ∧ t2 ≡ t2'.
Proof. intros HH; inv_eq HH; eauto. Qed.
End M_E1.
Import M_E1.

Module M_G.

(* ===================== Part 2: acyclic graphs ===================== *)
Section graph.
  Context `{Countable K} {V : Type} `{EqDecision V}.
  Context (tgt : K -> V).

  Definition adj (g : gmap K V) (x y : V) : Prop :=
    ∃ k z, g !! k = Some z ∧ ((z = x ∧ tgt k = y) ∨ (z = y ∧ tgt k = x)).
  Definition conn g := rtc (adj g).
  Definition acyclic (g : gmap K V) : Prop :=
    ∀ k z, g !! k = Some z -> ¬ conn (delete k g) z (tgt k).

  Lemma adj_mono g1 g2 x y : g1 ⊆ g2 -> adj g1 x y -> adj g2 x y.
  Proof.
    intros Hs (k & z & Hk & Hc). exists k, z. split; [|done].
    eapply lookup_weaken; eauto.
  Qed.
  Lemma conn_mono g1 g2 x y : g1 ⊆ g2 -> conn g1 x y -> conn g2 x y.
  Proof.
    intros Hs Hc. induction Hc; [constructor|]. econstructor; [|done]. eapply adj_mono; eauto.
  Qed.
  Lemma conn_sym g x y : conn g x y -> conn g y x.
  Proof.
    intros Hc. induction Hc as [|a b c Hab Hbc IH]; [constructor|]. eapply rtc_r; [done|].
    destruct Hab as (k&z&?&[[]|[]]); exists k,z; eauto.
  Qed.
  Lemma conn_edge g k z : g !! k = Some z -> conn g z (tgt k).
  Proof. intros. apply rtc_once. exists k,z. eauto. Qed.
  Lemma conn_edge' g k z : g !! k = Some z -> conn g (tgt k) z.
  Proof. intros. apply rtc_once. exists k,z. eauto. Qed.
  Lemma conn_trans g x y z : conn g x y -> conn g y z -> conn g x z.
  Proof. intros. etrans; eauto. Qed.

  Lemma acyclic_empty : acyclic ∅.
  Proof. intros k z Hk. rewrite lookup_empty in Hk. done. Qed.

  Lemma acyclic_delete g k : acyclic g -> acyclic (delete k g).
  Proof.
    intros Ha k' z Hk' Hc. destruct (decide (k = k')) as [->|Hne].
    { rewrite lookup_delete_eq in Hk'. done. }
    rewrite lookup_delete_ne in Hk'; [|done].
    eapply (Ha k' z Hk'). eapply conn_mono; [|done].
    rewrite delete_delete. apply delete_subseteq.
  Qed.

  Lemma conn_insert_decomp g k z a b :
    conn (<[k:=z]> g) a b ->
    conn g a b ∨ ((conn g a z ∨ conn g a (tgt k)) ∧ (conn g z b ∨ conn g (tgt k) b)).
  Proof.
    intros Hc. induction Hc as [a|a a1 b Hadj Hc IH].
    { left. constructor. }
    destruct Hadj as (k'&z'&Hk'&Hcase).
    destruct (decide (k = k')) as [<-|Hne].
    - rewrite lookup_insert_eq in Hk'. simplify_eq.
      right. split.
      + destruct Hcase as [[-> _]|[_ <-]]; [left|right]; constructor.
      + destruct Hcase as [[_ <-]|[-> _]]; destruct IH as [IH|[_ IH]]; eauto.
    - rewrite lookup_insert_ne in Hk'; [|done].
      assert (adj g a a1) as Ha by (exists k',z'; eauto).
      destruct IH as [IH|[[IH|IH] IH2]].
      + left. econstructor; eauto.
      + right. split; [left; econstructor; eauto|done].
      + right. split; [right; econstructor; eauto|done].
  Qed.

  Lemma acyclic_insert g k z :
    acyclic g -> g !! k = None -> ¬ conn g z (tgt k) -> acyclic (<[k:=z]> g).
  Proof.
    intros Ha Hk Hnc k' z' Hk' Hc.
    destruct (decide (k = k')) as [<-|Hne].
    - rewrite lookup_insert_eq in Hk'. simplify_eq.
      rewrite delete_insert_id in Hc; [|done]. done.
    - rewrite lookup_insert_ne in Hk'; [|done].
      rewrite delete_insert_ne in Hc; [|done].
      apply conn_insert_decomp in Hc.
      pose proof (Ha k' z' Hk') as Hnc'.
      assert (∀ x y, conn (delete k' g) x y -> conn g x y) as Hm.
      { intros. eapply conn_mono; [|done]. apply delete_subseteq. }
      pose proof (conn_edge g k' z' Hk') as He.
      destruct Hc as [Hc|[[H1|H1] [H2|H2]]].
      + done.
      + apply Hnc'. eapply conn_trans; [apply H1|done].
      + apply Hnc. apply Hm in H1. apply Hm in H2.
        eapply conn_trans; [apply conn_sym, H1|]. eapply conn_trans; [apply He|]. apply conn_sym, H2.
      + apply Hnc. apply Hm in H1. apply Hm in H2.
        eapply conn_trans; [apply H2|]. eapply conn_trans; [apply conn_sym, He|]. done.
      + apply Hnc'. eapply conn_trans; [apply H1|done].
  Qed.

  Lemma acyclic_move1 g k x y :
    acyclic g -> g !! k = Some x -> conn (delete k g) x y -> acyclic (<[k:=y]> g).
  Proof.
    intros Ha Hk Hc. rewrite <- insert_delete_eq.
    apply acyclic_insert.
    - by apply acyclic_delete.
    - apply lookup_delete_eq.
    - intros Hc'. eapply (Ha k x Hk). eapply conn_trans; eauto.
  Qed.

  Lemma acyclic_move g g0 x (D : list K) (F : K -> V) g' :
    acyclic g -> g0 ⊆ g ->
    (∀ k, k ∈ D -> g0 !! k = None ∧ g !! k = Some x ∧ conn g0 x (F k)) ->
    (∀ k, g' !! k = if decide (k ∈ D) then Some (F k) else g !! k) ->
    acyclic g'.
  Proof.
    intros Ha Hs. revert g'. induction D as [|k D IH]; intros g' HD Hg'.
    - assert (g' = g) as ->; [|done]. apply map_eq. intros k. rewrite Hg'.
      rewrite decide_False; [done|]. set_solver.
    - set (g'' := map_imap (λ k' v, if decide (k' ∈ D) then Some (F k') else Some v) g).
      assert (∀ k', g'' !! k' = if decide (k' ∈ D) then Some (F k') else g !! k') as Hg''.
      { intros k'. subst g''. rewrite map_lookup_imap.
        destruct (g !! k') eqn:E; simpl.
        - destruct (decide (k' ∈ D)); done.
        - destruct (decide (k' ∈ D)) as [Hin|]; [|done].
          destruct (HD k' ltac:(set_solver)) as (_&HH&_). congruence. }
      assert (acyclic g'') as Ha''.
      { apply IH; [|done]. intros k' Hk'. apply HD. set_solver. }
      destruct (decide (k ∈ D)) as [Hin|Hnin].
      + assert (g' = g'') as ->; [|done]. apply map_eq. intros k'. rewrite Hg', Hg''.
        destruct (decide (k' ∈ k :: D)), (decide (k' ∈ D)); try done; set_solver.
      + assert (g' = <[k := F k]> g'') as ->.
        { apply map_eq. intros k'. rewrite Hg'. destruct (decide (k = k')) as [<-|Hne].
          - rewrite lookup_insert_eq. rewrite decide_True; set_solver.
          - rewrite lookup_insert_ne; [|done]. rewrite Hg''.
            destruct (decide (k' ∈ k :: D)), (decide (k' ∈ D)); try done; set_solver. }
        destruct (HD k ltac:(set_solver)) as (Hk0&Hkg&Hc).
        eapply acyclic_move1; [done| |].
        * rewrite Hg''. rewrite decide_False; done.
        * eapply conn_mono; [|done]. apply map_subseteq_spec. intros k' v Hv.
          assert (k' ≠ k) by congruence.
          rewrite lookup_delete_ne; [|done]. rewrite Hg''.
          destruct (decide (k' ∈ D)) as [Hin|].
          { destruct (HD k' ltac:(set_solver)) as (HH&_). congruence. }
          eapply lookup_weaken; eauto.
  Qed.

  Lemma acyclic_parallel g k1 k2 z1 z2 :
    acyclic g -> g !! k1 = Some z1 -> g !! k2 = Some z2 ->
    ((z1 = z2 ∧ tgt k1 = tgt k2) ∨ (z1 = tgt k2 ∧ tgt k1 = z2)) -> k1 = k2.
  Proof.
    intros Ha H1 H2 Hc. destruct (decide (k1 = k2)); [done|]. exfalso.
    apply (Ha k1 z1 H1). apply rtc_once. exists k2, z2.
    rewrite lookup_delete_ne; [|done]. split; [done|].
    destruct Hc as [[-> ->]|[-> ->]]; eauto.
  Qed.

  Lemma acyclic_no_self g k z : acyclic g -> g !! k = Some z -> z ≠ tgt k.
  Proof. intros Ha Hk ->. apply (Ha k (tgt k) Hk). constructor. Qed.

  (* isolated vertex *)
  Definition isolated (g : gmap K V) (v : V) :=
    ∀ k z, g !! k = Some z -> z ≠ v ∧ tgt k ≠ v.

  Lemma conn_isolated g v x : isolated g v -> conn g x v -> x = v.
  Proof.
    intros Hi Hc. apply conn_sym in Hc. inversion Hc as [|a0 b0 c0 Hadj Hrest]; [done|]. subst.
    destruct Hadj as (k0&z0&Hk&[[]|[]]); subst; apply Hi in Hk; naive_solver.
  Qed.

  Lemma acyclic_insert_isolated g k z :
    acyclic g -> g !! k = None -> (isolated g z ∨ isolated g (tgt k)) -> z ≠ tgt k ->
    acyclic (<[k:=z]> g).
  Proof.
    intros Ha Hk Hi Hne. apply acyclic_insert; [done|done|].
    intros Hc. destruct Hi as [Hi|Hi].
    - apply conn_sym in Hc. apply conn_isolated in Hc; [|done]. congruence.
    - apply conn_isolated in Hc; [|done]. congruence.
  Qed.

  (* The 2-cycle lemma *)
  Fixpoint iter (f : V -> V) (n : nat) (x : V) : V :=
    match n with 0 => x | S n => f (iter f n x) end.

  Lemma iter_add f n m x : iter f (n + m) x = iter f n (iter f m x).
  Proof. induction n; simpl; congruence. Qed.

  Lemma min_exists (P : nat -> Prop) n : P n -> ∃ m, P m ∧ ∀ m', P m' -> m ≤ m'.
  Proof.
    revert P. induction n as [n IH] using lt_wf_ind. intros P HP.
    destruct (classic (∃ m, m < n ∧ P m)) as [(m&Hm&HPm)|Hno].
    - apply (IH m Hm P HPm).
    - exists n. split; [done|]. intros m' HP'. destruct (decide (n ≤ m')); [done|].
      exfalso. apply Hno. exists m'. split; [lia|done].
  Qed.

  Lemma two_cycle (g : gmap K V) (s : list V) (f : V -> V) :
    acyclic g -> s ≠ [] ->
    (∀ x, x ∈ s -> f x ∈ s ∧ f x ≠ x ∧ adj g x (f x)) ->
    ∃ x, x ∈ s ∧ f (f x) = x.
  Proof.
    intros Ha Hs Hf.
    destruct (classic (∃ x, x ∈ s ∧ f (f x) = x)) as [?|Hno]; [done|exfalso].
    destruct s as [|x0 s']; [done|]. set (s := x0 :: s'). assert (x0 ∈ s) as Hx0 by set_solver.
    assert (∀ n x, x ∈ s -> iter f n x ∈ s) as Hiter.
    { intros n x Hx. induction n; simpl; [done|]. apply Hf; done. }
    (* pigeonhole *)
    set (l := (λ n, iter f n x0) <$> seq 0 (S (length s))).
    assert (¬ NoDup l) as Hnd.
    { intros Hnd. assert (length l ≤ length s) as Hlen.
      { apply NoDup_incl_length; [by apply NoDup_ListNoDup|]. intros y Hy.
        apply list_elem_of_In in Hy. apply list_elem_of_In.
        apply list_elem_of_fmap in Hy as (n&->&_). apply Hiter; done. }
      subst l. rewrite length_fmap, length_seq in Hlen. lia. }
    rewrite NoDup_alt in Hnd.
    assert (∃ i j, i < j ∧ iter f i x0 = iter f j x0) as (i&j&Hij&Heq).
    { apply NNPP. intros Hno2. apply Hnd. intros i j y Hi Hj.
      subst l. apply list_lookup_fmap_Some in Hi as (a&->&Ha1).
      apply list_lookup_fmap_Some in Hj as (b&Hb2&Hb1).
      apply lookup_seq in Ha1 as [-> _]. apply lookup_seq in Hb1 as [-> _].
      destruct (lt_eq_lt_dec i j) as [[|]|]; [|done|]; exfalso; apply Hno2; eauto. }
    set (y := iter f i x0).
    assert (y ∈ s) as Hy by (apply Hiter; done).
    assert (iter f (j - i) y = y) as Hper.
    { subst y. rewrite <- iter_add. replace (j - i + i) with j by lia. done. }
    clearbody y.
    destruct (min_exists (λ k, 0 < k ∧ iter f k y = y) (j - i)) as (k&[Hk0 Hk]&Hmin).
    { split; [lia|done]. }
    assert (Hdist : ∀ a b, a < b -> b < k -> iter f a y ≠ iter f b y).
    { intros a b Hab Hbk He. 
      assert (iter f (k - b + a) y = y) as HH.
      { rewrite iter_add, He, <- iter_add. replace (k - b + b) with k by lia. done. }
      assert (k ≤ k - b + a) by (apply Hmin; split; [lia|done]). lia. }
    assert (k ≠ 1) as Hk1.
    { intros ->. simpl in Hk. apply (Hf y Hy). done. }
    assert (k ≠ 2) as Hk2.
    { intros ->. simpl in Hk. apply Hno. eauto. }
    (* edge between y0 and y1 *)
    destruct (Hf y Hy) as (_&_&(e&ze&He&Hecase)).
    apply (Ha e ze He).
    assert (∀ m, m < k -> adj (delete e g) (iter f m y) (iter f (S m) y) ∨ m = 0) as Hadj.
    { intros m Hm. destruct m as [|m]; [by right|left].
      assert (iter f (S m) y ∈ s) as Hs' by (apply Hiter; done).
      destruct (Hf _ Hs') as (_&_&(e'&z'&He'&Hc')).
      exists e', z'. split; [|done].
      rewrite lookup_delete_ne; [done|]. intros <-. simplify_eq.
      simpl in Hc'.
      assert (Hy1 : iter f 1 y = f y) by done.
      assert (Hcase : (y = iter f (S m) y) ∨ (f y = iter f (S m) y)).
      { destruct Hecase as [[Hz1 Ht1]|[Hz1 Ht1]]; destruct Hc' as [[Hz2 Ht2]|[Hz2 Ht2]]; [left|right|right|left]. all: simpl in *; congruence. }

      destruct Hcase as [Hc|Hc].
      - apply (Hdist 0 (S m)); [lia|lia|]. simpl. done.
      - destruct (decide (S m = 1)) as [Hm1|Hm1].
        + injection Hm1 as ->. simpl in *.
          destruct (Hf y Hy) as (_&Hfy&_).
          destruct Hecase as [[Hz1 Ht1]|[Hz1 Ht1]]; destruct Hc' as [[Hz2 Ht2]|[Hz2 Ht2]];
            simpl in *; try congruence; apply Hno; exists y; split; try done; congruence.
        + apply (Hdist 1 (S m)); [lia|lia|]. simpl. done. }
    assert (∀ m, 1 ≤ m ≤ k -> conn (delete e g) (iter f m y) (iter f k y)) as Hconn.
    { intros m Hm. induction (k - m) as [|d IHd] eqn:Ed in m, Hm |- *.
      - replace m with k by lia. constructor.
      - econstructor.
        + destruct (Hadj m ltac:(lia)) as [?|?]; [done|lia].
        + apply IHd; lia. }
    rewrite Hk in Hconn.
    destruct Hecase as [[Hz Ht]|[Hz Ht]]; rewrite Hz, Ht.
    - apply conn_sym. apply (Hconn 1). lia.
    - apply (Hconn 1). lia.
  Qed.



  Lemma acyclic_add_leaves (g S : gmap K V) :
    acyclic g ->
    (∀ k v, S !! k = Some v -> g !! k = None ∧ isolated g v ∧ v ≠ tgt k ∧
       (∀ k' v', S !! k' = Some v' -> k' ≠ k -> v' ≠ v ∧ tgt k' ≠ v)) ->
    acyclic (S ∪ g).
  Proof.
    intros Ha. induction S as [|k v S Hk IH] using map_ind; intros HS.
    { rewrite map_empty_union. done. }
    rewrite <- insert_union_l. apply acyclic_insert_isolated.
    - apply IH. intros k' v' Hk'. assert (k' ≠ k) by congruence.
      destruct (HS k' v') as (?&?&?&Hd); [rewrite lookup_insert_ne; done|].
      split; [done|]. split; [done|]. split; [done|]. intros k'' v'' Hk'' Hne.
      apply Hd; [|done]. rewrite lookup_insert_ne; [done|congruence].
    - apply lookup_union_None. split; [done|]. apply (HS k v). apply lookup_insert_eq.
    - left. intros k' z Hk'. apply lookup_union_Some_raw in Hk' as [Hk'|[_ Hk']].
      + assert (k' ≠ k) by congruence.
        destruct (HS k v) as (_&_&_&Hd); [apply lookup_insert_eq|].
        destruct (Hd k' z); [rewrite lookup_insert_ne; done|done|]. done.
      + destruct (HS k v) as (_&Hi&_); [apply lookup_insert_eq|]. apply Hi in Hk'. done.
    - destruct (HS k v) as (_&_&?&_); [apply lookup_insert_eq|]. done.
  Qed.

End graph.
End M_G.
Import M_G.

Module M_R1.

(* ===================== Part 3: runtime typing ===================== *)

Notation linT := (gmap (session * participant) session_type).

Definition fsplit (n : nat) (Δ : linT) (fΔ : fin n -> linT) :=
  (∀ p q, p ≠ q -> fΔ p ##ₘ fΔ q) ∧ (∀ k σ, Δ !! k = Some σ ↔ ∃ p, fΔ p !! k = Some σ).

Inductive vtyped : linT -> val -> type -> Prop :=
  | UnitV_typed Δ t : Δ = ∅ -> t ≡ UnitT -> vtyped Δ UnitV t
  | NatV_typed Δ n t : Δ = ∅ -> t ≡ NatT -> vtyped Δ (NatV n) t
  | PairV_typed Δ1 Δ2 v1 v2 t1 t2 t : Δ1 ##ₘ Δ2 -> vtyped Δ1 v1 t1 -> vtyped Δ2 v2 t2 ->
      t ≡ PairT t1 t2 -> vtyped (Δ1 ∪ Δ2) (PairV v1 v2) t
  | InjNV_typed Δ n f (i : fin n) v t : vtyped Δ v (f i) -> t ≡ SumNT n f ->
      vtyped Δ (InjNV (fin_to_nat i) v) t
  | FunV_typed Δ x e t1 t2 t : rtyped {[x := t1]} Δ e t2 -> t ≡ FunT t1 t2 ->
      vtyped Δ (FunV x e) t
  | UFunV_typed x e t1 t2 t : rtyped {[x := t1]} ∅ e t2 -> t ≡ UFunT t1 t2 ->
      vtyped ∅ (UFunV x e) t
  | ChanV_typed c p π σ σo t : σo ≡ relabelT π σ -> t ≡ ChanT σ ->
      vtyped {[(c,p) := σo]} (ChanV (c,p) π) t
with rtyped : envT -> linT -> expr -> type -> Prop :=
  | Val_rtyped Γ Δ v t : Γunrestricted Γ -> vtyped Δ v t -> rtyped Γ Δ (Val v) t
  | Var_rtyped Γ x t t' : Γ !! x = None -> Γunrestricted Γ -> t ≡ t' ->
      rtyped (Γ ∪ {[x := t]}) ∅ (Var x) t'
  | Pair_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 t1 t2 t : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      rtyped Γ1 Δ1 e1 t1 -> rtyped Γ2 Δ2 e2 t2 -> t ≡ PairT t1 t2 ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (Pair e1 e2) t
  | App_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 t1 t2 : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      rtyped Γ1 Δ1 e1 (FunT t1 t2) -> rtyped Γ2 Δ2 e2 t1 ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (App e1 e2) t2
  | UApp_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 t1 t2 : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      rtyped Γ1 Δ1 e1 (UFunT t1 t2) -> rtyped Γ2 Δ2 e2 t1 ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (UApp e1 e2) t2
  | Lam_rtyped Γ Δ x e t1 t2 t : Γ !! x = None ->
      rtyped (Γ ∪ {[x := t1]}) Δ e t2 -> t ≡ FunT t1 t2 ->
      rtyped Γ Δ (Lam x e) t
  | ULam_rtyped Γ x e t1 t2 t : Γ !! x = None -> Γunrestricted Γ ->
      rtyped (Γ ∪ {[x := t1]}) ∅ e t2 -> t ≡ UFunT t1 t2 ->
      rtyped Γ ∅ (ULam x e) t
  | Send_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 n tt r p i t : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      rtyped Γ1 Δ1 e1 (ChanT (SendT n p tt r)) -> rtyped Γ2 Δ2 e2 (tt i) ->
      t ≡ ChanT (r i) ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (Send p e1 (fin_to_nat i) e2) t
  | Recv_rtyped Γ Δ e n tt r p t :
      rtyped Γ Δ e (ChanT (RecvT n p tt r)) ->
      t ≡ SumNT n (λ i, PairT (ChanT (r i)) (tt i)) ->
      rtyped Γ Δ (Recv p e) t
  | Let_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 t1 t2 x : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      Γ2 !! x = None ->
      rtyped Γ1 Δ1 e1 t1 -> rtyped (Γ2 ∪ {[x := t1]}) Δ2 e2 t2 ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (Let x e1 e2) t2
  | LetUnit_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 t : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      rtyped Γ1 Δ1 e1 UnitT -> rtyped Γ2 Δ2 e2 t ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (LetUnit e1 e2) t
  | LetProd_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 t11 t12 t2 x1 x2 : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      x1 ≠ x2 -> Γ2 !! x1 = None -> Γ2 !! x2 = None ->
      rtyped Γ1 Δ1 e1 (PairT t11 t12) ->
      rtyped (Γ2 ∪ {[ x1 := t11 ]} ∪ {[ x2 := t12 ]}) Δ2 e2 t2 ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (LetProd x1 x2 e1 e2) t2
  | MatchVoid_rtyped Γ Δ e t : rtyped Γ Δ e VoidT -> rtyped Γ Δ (MatchVoid e) t
  | MatchSum_rtyped Γ1 Γ2 Δ1 Δ2 e1 eL eR tL tR t x : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      Γ2 !! x = None ->
      rtyped Γ1 Δ1 e1 (SumT tL tR) ->
      rtyped (Γ2 ∪ {[ x := tL ]}) Δ2 eL t ->
      rtyped (Γ2 ∪ {[ x := tR ]}) Δ2 eR t ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (MatchSum e1 x eL eR) t
  | InjN_rtyped Γ Δ n f i e t : rtyped Γ Δ e (f i) -> t ≡ SumNT n f ->
      rtyped Γ Δ (InjN (fin_to_nat i) e) t
  | MatchSumN_rtyped n Γ1 Γ2 Δ1 Δ2 t (f : fin n -> type) fc e : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      (n = 0 -> Γ2 = ∅ ∧ Δ2 = ∅) ->
      rtyped Γ1 Δ1 e (SumNT n f) ->
      (∀ i, rtyped Γ2 Δ2 (fc i) (FunT (f i) t)) ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (MatchSumN n e fc) t
  | If_rtyped Γ1 Γ2 Δ1 Δ2 e1 e2 e3 t : disj Γ1 Γ2 -> Δ1 ##ₘ Δ2 ->
      rtyped Γ1 Δ1 e1 NatT -> rtyped Γ2 Δ2 e2 t -> rtyped Γ2 Δ2 e3 t ->
      rtyped (Γ1 ∪ Γ2) (Δ1 ∪ Δ2) (If e1 e2 e3) t
  | Spawn_rtyped n Γ (fΓ : fin n -> envT) Δ fΔ (f : fin n -> expr) (σs : fin (S n) -> session_type) t :
      consistent (S n) σs -> disj_union n Γ fΓ -> fsplit n Δ fΔ ->
      (∀ p, rtyped (fΓ p) (fΔ p) (f p) (FunT (ChanT (σs (FS p))) UnitT)) ->
      t ≡ ChanT (σs 0%fin) ->
      rtyped Γ Δ (Spawn n f) t
  | Close_rtyped Γ Δ e t : rtyped Γ Δ e (ChanT EndT) -> t ≡ UnitT -> rtyped Γ Δ (Close e) t
  | Relabel_rtyped Γ Δ π e σ t : rtyped Γ Δ e (ChanT (relabelT π σ)) -> t ≡ ChanT σ ->
      rtyped Γ Δ (Relabel π e) t.

Lemma vtyped_iso Δ v t t' : vtyped Δ v t -> t ≡ t' -> vtyped Δ v t'.
Proof.
  intros Hv Ht. destruct Hv; econstructor; eauto; rewrite <- Ht; done.
Qed.

Local Hint Extern 1 (FunT _ _ ≡ FunT _ _) => constructor; [reflexivity|assumption] : core.
Local Hint Extern 1 (UFunT _ _ ≡ UFunT _ _) => constructor; [reflexivity|assumption] : core.
Local Hint Resolve vtyped_iso : core.

Lemma rtyped_iso Γ Δ e t : rtyped Γ Δ e t -> ∀ t', t ≡ t' -> rtyped Γ Δ e t'.
Proof.
  induction 1; intros T' Ht; try (econstructor; eauto; rewrite <- Ht; done).
  all: econstructor; eauto.
Qed.

Lemma union_empty_linT : (∅ : linT) = ∅ ∪ ∅.
Proof. apply map_eq. intros i. rewrite lookup_union, lookup_empty. done. Qed.

Local Hint Extern 1 (_ ≡ _) => reflexivity : core.
Local Hint Extern 1 (_ ##ₘ _) => apply map_disjoint_empty_l : core.
Local Hint Constructors vtyped : core.

Lemma fsplit_empty n : fsplit n ∅ (λ _, ∅).
Proof.
  split.
  + intros. apply map_disjoint_empty_l.
  + intros k σ. rewrite lookup_empty. split; [done|]. intros [p Hp]. simpl in Hp. simplify_map_eq.
Qed.
Local Hint Resolve fsplit_empty : core.

Lemma rt_eu Γ e t : rtyped Γ (∅ ∪ ∅) e t -> rtyped Γ ∅ e t.
Proof. rewrite <- union_empty_linT. done. Qed.

Lemma typed_rtyped Γ e t : typed Γ e t -> rtyped Γ ∅ e t.
Proof.
  induction 1; try (econstructor; eauto; fail); try (apply rt_eu; econstructor; eauto; fail).
  - eapply rtyped_iso; eauto.
Qed.

Lemma lin_union_empty_r (m : linT) : m ∪ ∅ = m.
Proof. apply map_eq. intros i. rewrite lookup_union, lookup_empty. destruct (m !! i); done. Qed.
Lemma lin_union_empty_l (m : linT) : ∅ ∪ m = m.
Proof. apply map_eq. intros i. rewrite lookup_union, lookup_empty. destruct (m !! i); done. Qed.
Lemma env_union_empty_r (m : envT) : m ∪ ∅ = m.
Proof. apply map_eq. intros i. rewrite lookup_union, lookup_empty. destruct (m !! i); done. Qed.
Lemma lin_assoc (m1 m2 m3 : linT) : m1 ∪ (m2 ∪ m3) = m1 ∪ m2 ∪ m3.
Proof. apply map_eq. intros i. rewrite !lookup_union. destruct (m1 !! i), (m2 !! i), (m3 !! i); done. Qed.
End M_R1.
Import M_R1.

Module M_R2.

Lemma vtyped_unrestricted Δ v t : vtyped Δ v t -> unrestricted t -> Δ = ∅.
Proof.
  induction 1; intros Hu; try done.
  - eapply unrestricted_equiv in Hu; [|done]. inv_eq Hu.
    rewrite IHvtyped1, IHvtyped2; [|done|done]. apply map_eq. intros i. rewrite lookup_union, lookup_empty. done.
  - eapply unrestricted_equiv in Hu; [|done]. inv_eq Hu. eauto.
  - eapply unrestricted_equiv in Hu; [|done]. inv_eq Hu.
  - eapply unrestricted_equiv in Hu; [|done]. inv_eq Hu.
Qed.

Definition substP (x : String.string) (v : val) (Γ : envT) (Δv : linT) :=
  (Γ !! x = None ∧ Δv = ∅) ∨ (∃ tx, Γ !! x = Some tx ∧ vtyped Δv v tx).

Lemma substP_unr (x : String.string) (v : val) Γ Δv : Γunrestricted Γ -> substP x v Γ Δv -> Δv = ∅.
Proof.
  intros Hu [[_ ->]|(tx&Hx&Hv)]; [done|]. eapply vtyped_unrestricted; eauto.
Qed.

Lemma lookup_union_disj_cases (Γ1 Γ2 : envT) x t :
  (Γ1 ∪ Γ2) !! x = Some t ->
  (Γ1 !! x = Some t ∧ Γ2 !! x = None) ∨ (Γ1 !! x = Some t ∧ ∃ t2, Γ2 !! x = Some t2) ∨
  (Γ1 !! x = None ∧ Γ2 !! x = Some t).
Proof.
  rewrite lookup_union_Some_raw. intros [H|[H1 H2]]; [|eauto].
  destruct (Γ2 !! x) eqn:E; eauto.
Qed.

Lemma substP_split (x : String.string) (v : val) Γ1 Γ2 Δv : disj Γ1 Γ2 -> substP x v (Γ1 ∪ Γ2) Δv ->
  ∃ Δv1 Δv2, Δv = Δv1 ∪ Δv2 ∧ Δv1 ##ₘ Δv2 ∧ substP x v Γ1 Δv1 ∧ substP x v Γ2 Δv2.
Proof.
  intros Hd [[Hn ->]|(tx&Hx&Hv)].
  - apply lookup_union_None in Hn as [Hn1 Hn2]. exists ∅, ∅.
    split; [apply union_empty_linT|]. split; [apply map_disjoint_empty_l|].
    split; left; done.
  - apply lookup_union_disj_cases in Hx as [[H1 H2]|[[H1 (t2&H2)]|[H1 H2]]].
    + exists Δv, ∅. split; [by rewrite lin_union_empty_r|]. split; [apply map_disjoint_empty_r|].
      split; [right; eauto|left; done].
    + destruct (Hd x tx t2 H1 H2) as [Heq Hu].
      assert (Δv = ∅) as -> by (eapply vtyped_unrestricted; eauto).
      exists ∅, ∅. split; [apply union_empty_linT|]. split; [apply map_disjoint_empty_l|].
      split; right; eauto. eexists; split; [done|]. eapply vtyped_iso; eauto.
    + exists ∅, Δv. split; [by rewrite lin_union_empty_l|]. split; [apply map_disjoint_empty_l|].
      split; [left; done|right; eauto].
Qed.

Lemma disj_delete x Γ1 Γ2 : disj Γ1 Γ2 -> disj (delete x Γ1) (delete x Γ2).
Proof.
  intros Hd i t1 t2 H1 H2. rewrite lookup_delete in H1, H2.
  destruct (decide (x = i)); [done|]. eauto.
Qed.

Lemma unr_delete x Γ : Γunrestricted Γ -> Γunrestricted (delete x Γ).
Proof.
  intros Hu i t H. rewrite lookup_delete in H. destruct (decide (x = i)); [done|]. eauto.
Qed.

Lemma delete_union_singleton_ne x y t (Γ : envT) : x ≠ y ->
  delete x (Γ ∪ {[y := t]}) = delete x Γ ∪ {[y := t]}.
Proof.
  intros Hne. rewrite delete_union. f_equal. apply delete_singleton_ne. done.
Qed.

Lemma delete_union_singleton_eq x t (Γ : envT) : Γ !! x = None ->
  delete x (Γ ∪ {[x := t]}) = Γ.
Proof.
  intros Hn. rewrite delete_union, delete_singleton_eq, env_union_empty_r. apply delete_id. done.
Qed.

Lemma lookup_delete_None x y (Γ : envT) : Γ !! y = None -> delete x Γ !! y = None.
Proof. intros H. rewrite lookup_delete. destruct (decide (x = y)); done. Qed.

Lemma substP_bind (x y : String.string) t (v : val) Γ Δv : x ≠ y -> substP x v Γ Δv -> substP x v (Γ ∪ {[y := t]}) Δv.
Proof.
  intros Hne [[Hn ->]|(tx&Hx&Hv)].
  - left. split; [|done]. apply lookup_union_None. split; [done|]. rewrite lookup_singleton.
    rewrite decide_False; done.
  - right. exists tx. split; [|done]. apply lookup_union_Some_raw. left. done.
Qed.

Lemma substP_none (x : String.string) (v : val) Γ Δv : substP x v Γ Δv -> Γ !! x = None -> Δv = ∅.
Proof. intros [[_ ->]|(tx&Hx&_)] Hn; congruence. Qed.

Lemma union_shuffle (Δ1 Δ2 Δv1 Δv2 : linT) :
  Δ1 ##ₘ Δ2 -> (Δ1 ∪ Δ2) ##ₘ (Δv1 ∪ Δv2) -> Δv1 ##ₘ Δv2 ->
  (Δ1 ∪ Δ2) ∪ (Δv1 ∪ Δv2) = (Δ1 ∪ Δv1) ∪ (Δ2 ∪ Δv2) ∧
  (Δ1 ∪ Δv1) ##ₘ (Δ2 ∪ Δv2) ∧ Δ1 ##ₘ Δv1 ∧ Δ2 ##ₘ Δv2.
Proof.
  intros H1 H2 H3. split; [|split; [solve_map_disjoint|split; solve_map_disjoint]].
  rewrite <- !(assoc_L (∪) Δ1). f_equal. rewrite !(assoc_L (∪)). f_equal. apply map_union_comm. solve_map_disjoint.
Qed.

Lemma fsplit_union n Δ fΔ Δv fΔv :
  fsplit n Δ fΔ -> fsplit n Δv fΔv -> Δ ##ₘ Δv ->
  fsplit n (Δ ∪ Δv) (λ p, fΔ p ∪ fΔv p).
Proof.
  intros [Hd1 Hu1] [Hd2 Hu2] Hd. split.
  - intros p q Hpq. simpl. apply map_disjoint_union_l. split; apply map_disjoint_union_r; split.
    + by apply Hd1.
    + apply map_disjoint_spec. intros i x y Hx Hy.
      assert (Δ !! i = Some x) by (apply Hu1; eauto). assert (Δv !! i = Some y) by (apply Hu2; eauto).
      eapply map_disjoint_spec; eauto.
    + apply map_disjoint_spec. intros i x y Hx Hy.
      assert (Δv !! i = Some x) by (apply Hu2; eauto). assert (Δ !! i = Some y) by (apply Hu1; eauto).
      eapply map_disjoint_spec; eauto.
    + by apply Hd2.
  - intros k σ. rewrite lookup_union_Some by done. rewrite Hu1, Hu2. split.
    + intros [[p Hp]|[p Hp]]; exists p; simpl; rewrite lookup_union_Some_raw.
      * left. done.
      * right. split; [|done]. destruct (fΔ p !! k) eqn:E; [|done].
        exfalso. assert (Δ !! k = Some s) by (apply Hu1; eauto).
        assert (Δv !! k = Some σ) by (apply Hu2; eauto). eapply map_disjoint_spec; eauto.
    + intros [p Hp]. simpl in Hp. rewrite lookup_union_Some_raw in Hp.
      destruct Hp as [Hp|[_ Hp]]; [left|right]; eauto.
Qed.

Lemma fsplit_subst (x : String.string) (v : val) (n : nat) Γ fΓ Δv :
  disj_union n Γ fΓ -> substP x v Γ Δv ->
  ∃ fΔv, fsplit n Δv fΔv ∧ ∀ p, substP x v (fΓ p) (fΔv p).
Proof.
  intros Hdu [[Hn ->]|(tx&Hx&Hv)].
  - exists (λ _, ∅). split; [apply fsplit_empty|]. intros p. left. split; [|done].
    destruct (fΓ p !! x) as [t|] eqn:E; [|done]. exfalso.
    assert (fΓ p !! x ≡ Some t) as HH by (rewrite E; done).
    apply (du_left _ _ _ Hdu) in HH. rewrite Hn in HH. inversion HH.
  - assert (Γ !! x ≡ Some tx) as HH by (rewrite Hx; done).
    apply (du_right _ _ _ Hdu) in HH as [p0 Hp0].
    destruct (fΓ p0 !! x) as [t0|] eqn:E0; inversion Hp0 as [? ? Ht0|]; subst.
    destruct (classic (unrestricted tx)) as [Hu|Hnu].
    + assert (Δv = ∅) as -> by (eapply vtyped_unrestricted; eauto).
      exists (λ _, ∅). split; [apply fsplit_empty|]. intros p.
      destruct (fΓ p !! x) as [t|] eqn:E; [right|left; done].
      exists t. split; [done|].
      assert (fΓ p !! x ≡ Some t) as HH by (rewrite E; done).
      apply (du_left _ _ _ Hdu) in HH. rewrite Hx in HH. inversion HH; subst.
      eapply vtyped_iso; eauto.
    + exists (λ p, if decide (p = p0) then Δv else ∅). split.
      * split.
        -- intros p q Hpq. simpl. destruct (decide (p = p0)), (decide (q = p0)); subst; try done;
           try apply map_disjoint_empty_l; apply map_disjoint_empty_r.
        -- intros k σ. split.
           ++ intros Hk. exists p0. simpl. rewrite decide_True; done.
           ++ intros [p Hp]. simpl in Hp. destruct (decide (p = p0)); [done|].
              rewrite lookup_empty in Hp. done.
      * intros p. simpl. destruct (decide (p = p0)) as [->|Hne].
        -- right. exists t0. split; [done|]. eapply vtyped_iso; eauto.
        -- left. split; [|done]. destruct (fΓ p !! x) as [t|] eqn:E; [|done]. exfalso.
           destruct (du_disj _ _ _ Hdu p0 p ltac:(congruence) x t0 t E0 E) as [Heq Hu'].
           apply Hnu. eapply unrestricted_equiv; eauto.
Qed.

Lemma disj_union_delete (x : String.string) (n : nat) Γ fΓ :
  disj_union n Γ fΓ -> disj_union n (delete x Γ) (λ p, delete x (fΓ p)).
Proof.
  intros Hdu. split.
  - intros p q Hpq. apply disj_delete. eapply du_disj; eauto.
  - intros p y t H. simpl in H. rewrite lookup_delete in H |- *.
    destruct (decide (x = y)); [done|]. eapply du_left; eauto.
  - intros y t H. rewrite lookup_delete in H. destruct (decide (x = y)); [inversion H|].
    apply (du_right _ _ _ Hdu) in H as [p Hp]. exists p. simpl. rewrite lookup_delete.
    rewrite decide_False; done.
Qed.

Ltac split_subst Hd HP :=
  let Δv1 := fresh "Δv1" in let Δv2 := fresh "Δv2" in
  let HP1 := fresh "HP1" in let HP2 := fresh "HP2" in let Hdv := fresh "Hdv" in
  destruct (substP_split _ _ _ _ _ Hd HP) as (Δv1&Δv2&->&Hdv&HP1&HP2);
  rewrite delete_union.

Ltac shuffle :=
  match goal with
  | |- rtyped _ ((?Δ1 ∪ ?Δ2) ∪ (?Δv1 ∪ ?Δv2)) _ _ =>
    let E := fresh in let D1 := fresh in let D2 := fresh in let D3 := fresh in
    destruct (union_shuffle Δ1 Δ2 Δv1 Δv2) as (E&D1&D2&D3);
    [done|done|done|rewrite E]
  end.

Lemma fsplit_disj n Δ fΔ Δv fΔv p :
  fsplit n Δ fΔ -> fsplit n Δv fΔv -> Δ ##ₘ Δv -> fΔ p ##ₘ fΔv p.
Proof.
  intros [_ Hu1] [_ Hu2] Hd. apply map_disjoint_spec. intros i x y Hx Hy.
  assert (Δ !! i = Some x) by (apply Hu1; eauto). assert (Δv !! i = Some y) by (apply Hu2; eauto).
  eapply map_disjoint_spec; eauto.
Qed.

Lemma subst_rtyped Γ Δ e t : rtyped Γ Δ e t -> ∀ x v Δv,
  substP x v Γ Δv -> Δ ##ₘ Δv -> rtyped (delete x Γ) (Δ ∪ Δv) (subst x v e) t.
Proof.
  induction 1; intros y w Δv HP Hdisj; simpl.
  - (* Val *)
    assert (Δv = ∅) as -> by (eapply substP_unr; eauto). rewrite lin_union_empty_r.
    constructor; [by apply unr_delete|done].
  - (* Var *)
    destruct (decide (y = x)) as [->|Hne].
    + destruct HP as [[Hn _]|(tx&Hx&Hv)].
      { rewrite lookup_union_None, lookup_singleton_eq in Hn. naive_solver. }
      rewrite lookup_union_Some_raw, H, lookup_singleton_eq in Hx. destruct Hx as [Hx|[_ Hx]]; [done|].
      simplify_eq. rewrite delete_union_singleton_eq by done. rewrite lin_union_empty_l.
      constructor; [done|]. eapply vtyped_iso; eauto.
    + assert (Δv = ∅) as ->.
      { destruct HP as [[_ ?]|(tx&Hx&Hv)]; [done|].
        rewrite lookup_union_Some_raw, lookup_singleton, decide_False in Hx by done.
        destruct Hx as [Hx|[_ Hx]]; [|done]. eapply vtyped_unrestricted; eauto. }
      rewrite lin_union_empty_r. rewrite delete_union_singleton_ne by done.
      constructor; eauto using lookup_delete_None, unr_delete.
  - (* Pair *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete.
  - split_subst H HP. shuffle. econstructor; eauto using disj_delete.
  - split_subst H HP. shuffle. econstructor; eauto using disj_delete.
  - (* Lam *)
    destruct (decide (y = x)) as [->|Hne].
    + destruct HP as [[_ ->]|(tx&Hx&_)]; [|congruence].
      rewrite lin_union_empty_r, delete_id by done. econstructor; eauto.
    + econstructor; eauto using lookup_delete_None.
      rewrite <- delete_union_singleton_ne by done. apply IHrtyped; [|done].
      apply substP_bind; done.
  - (* ULam *)
    assert (Δv = ∅) as -> by (eapply substP_unr; eauto). rewrite lin_union_empty_r.
    destruct (decide (y = x)) as [->|Hne].
    + rewrite delete_id by done. econstructor; eauto.
    + econstructor; eauto using lookup_delete_None, unr_delete.
      rewrite <- delete_union_singleton_ne by done.
      rewrite <- (lin_union_empty_r ∅). apply IHrtyped; [|apply map_disjoint_empty_l].
      apply substP_bind; done.
  - (* Send *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete.
  - (* Recv *)
    econstructor; eauto.
  - (* Let *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete, lookup_delete_None.
    destruct (decide (y = x)) as [->|Hne].
    + assert (Δv2 = ∅) as -> by (eapply substP_none; eauto).
      rewrite lin_union_empty_r, (delete_id Γ2) by done. done.
    + rewrite <- delete_union_singleton_ne by done. apply IHrtyped2; [|done].
      apply substP_bind; done.
  - (* LetUnit *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete.
  - (* LetProd *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete, lookup_delete_None.
    destruct (decide (y = x1 ∨ y = x2)) as [Hor|Hnor].
    + assert (Δv2 = ∅) as ->.
      { destruct Hor as [->| ->]; eapply substP_none; eauto. }
      rewrite lin_union_empty_r. destruct HP2 as [[Hn _]|(tx&Hx&_)]; [|destruct Hor as [->| ->]; congruence].
      rewrite (delete_id Γ2) by done. done.
    + rewrite <- !delete_union_singleton_ne by naive_solver. apply IHrtyped2; [|done].
      apply substP_bind; [naive_solver|]. apply substP_bind; [naive_solver|]. done.
  - (* MatchVoid *)
    econstructor; eauto.
  - (* MatchSum *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete, lookup_delete_None.
    + destruct (decide (y = x)) as [->|Hne].
      * assert (Δv2 = ∅) as -> by (eapply substP_none; eauto).
        rewrite lin_union_empty_r, (delete_id Γ2) by done. done.
      * rewrite <- delete_union_singleton_ne by done. apply IHrtyped2; [|done].
        apply substP_bind; done.
    + destruct (decide (y = x)) as [->|Hne].
      * assert (Δv2 = ∅) as -> by (eapply substP_none; eauto).
        rewrite lin_union_empty_r, (delete_id Γ2) by done. done.
      * rewrite <- delete_union_singleton_ne by done. apply IHrtyped3; [|done].
        apply substP_bind; done.
  - (* InjN *)
    econstructor; eauto.
  - (* MatchSumN *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete.
    intros ->. destruct (H1 eq_refl) as [-> ->].
    assert (Δv2 = ∅) as -> by (eapply substP_none; eauto; apply lookup_empty).
    rewrite delete_empty, lin_union_empty_r. done.
  - (* If *)
    split_subst H HP. shuffle. econstructor; eauto using disj_delete.
  - (* Spawn *)
    destruct (fsplit_subst _ _ _ _ _ _ H0 HP) as (fΔv&Hfs&HPs).
    econstructor; [done|apply disj_union_delete; done|apply fsplit_union; eauto| |done].
    intros p. apply H3; [done|]. eapply fsplit_disj; eauto.
  - (* Close *)
    econstructor; eauto.
  - (* Relabel *)
    econstructor; eauto.
Qed.
End M_R2.
Import M_R2.

Module M_R3.

Lemma env_union_empty_inv (Γ1 Γ2 : envT) : ∅ = Γ1 ∪ Γ2 -> Γ1 = ∅ ∧ Γ2 = ∅.
Proof.
  intros H. symmetry in H. split; [eapply map_positive_l; eauto|].
  apply map_positive_l in H as H'. subst. rewrite map_empty_union in H. done.
Qed.

Lemma env_eu : (∅ : envT) = ∅ ∪ ∅.
Proof. apply map_eq. intros i. rewrite lookup_union, lookup_empty. done. Qed.

Lemma rt_env_eu Δ e t : rtyped (∅ ∪ ∅) Δ e t -> rtyped ∅ Δ e t.
Proof. rewrite <- env_eu. done. Qed.

Lemma disj_empty : disj ∅ ∅.
Proof. intros i t1 t2 H. rewrite lookup_empty in H. done. Qed.

Lemma unr_empty : Γunrestricted ∅.
Proof. intros i t H. rewrite lookup_empty in H. done. Qed.

Lemma disj_union_empty n fΓ : disj_union n ∅ fΓ -> ∀ p, fΓ p = ∅.
Proof.
  intros Hdu p. apply map_eq. intros x. rewrite lookup_empty.
  destruct (fΓ p !! x) as [t|] eqn:E; [|done]. exfalso.
  assert (fΓ p !! x ≡ Some t) as HH by (rewrite E; done).
  apply (du_left _ _ _ Hdu) in HH. rewrite lookup_empty in HH. inversion HH.
Qed.

Lemma disj_union_empty' n : disj_union n ∅ (λ _, ∅).
Proof.
  split.
  - intros. apply disj_empty.
  - intros p x t H. rewrite lookup_empty in H. inversion H.
  - intros x t H. rewrite lookup_empty in H. inversion H.
Qed.

Local Hint Resolve disj_empty unr_empty disj_union_empty' : core.

Definition ctx_typed_concl k e Δ t :=
  ∃ Δ1 Δ2 t', Δ = Δ1 ∪ Δ2 ∧ Δ1 ##ₘ Δ2 ∧ rtyped ∅ Δ1 e t' ∧
    ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped ∅ Δ1' e' t' -> rtyped ∅ (Δ1' ∪ Δ2) (k e') t.

Ltac inv_rt H := inversion H; simpl_existT; subst;
  repeat match goal with
  | H : ∅ = _ ∪ _ |- _ => apply env_union_empty_inv in H as [? ?]; subst
  | H : _ ∪ _ = ∅ |- _ => symmetry in H; apply env_union_empty_inv in H as [? ?]; subst
  end.

Lemma ctx1_typed k e Δ t : ctx1 k -> rtyped ∅ Δ (k e) t -> ctx_typed_concl k e Δ t.
Proof.
  intros Hk Ht. destruct Hk.
  all: try (inv_rt Ht;
    eexists _, _, _; split; [done|]; split; [done|]; split; [eauto|];
    intros e' Δ1' Hd Ht'; apply rt_env_eu; econstructor; eauto; fail).
  all: try (inv_rt Ht;
    eexists _, _, _; split; [apply map_union_comm; done|]; split; [solve_map_disjoint|]; split; [eauto|];
    intros e' Δ1' Hd Ht'; rewrite map_union_comm by solve_map_disjoint;
    apply rt_env_eu; econstructor; eauto; solve_map_disjoint; fail).
  all: try (inv_rt Ht;
    eexists _, ∅, _; split; [rewrite lin_union_empty_r; done|]; split; [apply map_disjoint_empty_r|]; split; [eauto|];
    intros e' Δ1' Hd Ht'; rewrite lin_union_empty_r; econstructor; eauto; fail).
  - inversion Ht.
  - (* Spawn *)
    inv_rt Ht. rename H2 into Hdu, H3 into Hfs, H6 into H5. pose proof (disj_union_empty _ _ Hdu) as Hf.
    destruct Hfs as [Hd Hu].
    assert (Hp := H5 p). simpl in Hp. rewrite decide_True in Hp by done. rewrite Hf in Hp.
    assert (fΔ p ⊆ Δ) as Hsub.
    { apply map_subseteq_spec. intros i x Hx. apply Hu. eauto. }
    exists (fΔ p), (Δ ∖ fΔ p), (FunT (ChanT (σs (FS p))) UnitT). split; [symmetry; apply map_difference_union; done|].
    split; [apply map_disjoint_difference_r1; done|]. split; [apply Hp|].
    intros e' Δ1' Hdisj Ht'.
    eapply (Spawn_rtyped _ _ _ _ (λ q, if decide (p = q) then Δ1' else fΔ q)); eauto.
    + split.
      * intros q1 q2 Hq. destruct (decide (p = q1)), (decide (p = q2)); subst; try done.
        -- apply map_disjoint_spec. intros i x y Hx Hy.
           assert (Δ !! i = Some y) by (apply Hu; eauto).
           eapply map_disjoint_spec; [apply Hdisj|apply Hx|].
           apply lookup_difference_Some. split; [done|].
           destruct (fΔ q1 !! i) eqn:E; [|done]. exfalso. eapply map_disjoint_spec; [apply (Hd q1 q2)|..]; eauto.
        -- apply map_disjoint_spec. intros i x y Hx Hy.
           assert (Δ !! i = Some x) by (apply Hu; eauto).
           eapply map_disjoint_spec; [apply Hdisj|apply Hy|].
           apply lookup_difference_Some. split; [done|].
           destruct (fΔ q2 !! i) eqn:E; [|done]. exfalso. eapply map_disjoint_spec; [apply (Hd q2 q1)|..]; eauto.
        -- apply Hd. done.
      * intros i σ. rewrite lookup_union_Some by done. rewrite lookup_difference_Some. split.
        -- intros [Hi|[Hi Hn]].
           ++ exists p. rewrite decide_True; done.
           ++ apply Hu in Hi as [q Hq]. exists q. destruct (decide (p = q)); subst; [congruence|done].
        -- intros [q Hq]. destruct (decide (p = q)); subst; [by left|right].
           split; [apply Hu; eauto|]. destruct (fΔ p !! i) eqn:E; [|done]. exfalso.
           eapply map_disjoint_spec; [apply (Hd q p)|..]; eauto.
    + intros q. destruct (decide (p = q)); subst; rewrite Hf; [done|]. specialize (H5 q). simpl in H5.
      rewrite decide_False in H5 by done. rewrite Hf in H5. done.
Qed.

Lemma ctx_typed k e Δ t : ctx k -> rtyped ∅ Δ (k e) t -> ctx_typed_concl k e Δ t.
Proof.
  intros Hk. revert Δ t. induction Hk as [|k1 k2 Hk1 Hk2 IH]; intros Δ t Ht.
  - exists Δ, ∅, t. split; [by rewrite lin_union_empty_r|]. split; [apply map_disjoint_empty_r|].
    split; [done|]. intros e' Δ1' _ Ht'. rewrite lin_union_empty_r. done.
  - destruct (ctx1_typed k1 (k2 e) Δ t Hk1 Ht) as (Δa&Δb&ta&->&Hab&Hta&Hplug).
    destruct (IH Δa ta Hta) as (Δc&Δd&tc&->&Hcd&Htc&Hplug2).
    exists Δc, (Δd ∪ Δb), tc. split; [by rewrite lin_assoc|]. split; [solve_map_disjoint|].
    split; [done|]. intros e' Δ1' Hd Ht'.
    rewrite lin_assoc. apply Hplug; [solve_map_disjoint|]. apply Hplug2; [solve_map_disjoint|done].
Qed.
(* Canonical forms *)
Ltac canon_tac :=
  match goal with
  | H : ?t ≡ _, H' : ?t ≡ _ |- _ =>
    let HH := fresh in assert (HH := transitivity (symmetry H) H'); inversion HH; fail
  end.

Lemma canon_FunT Δ v t t1 t2 : vtyped Δ v t -> t ≡ FunT t1 t2 -> ∃ x e, v = FunV x e.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; canon_tac. Qed.
Lemma canon_UFunT Δ v t t1 t2 : vtyped Δ v t -> t ≡ UFunT t1 t2 -> ∃ x e, v = UFunV x e.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; canon_tac. Qed.
Lemma canon_PairT Δ v t t1 t2 : vtyped Δ v t -> t ≡ PairT t1 t2 -> ∃ v1 v2, v = PairV v1 v2.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; canon_tac. Qed.
Lemma canon_UnitT Δ v t : vtyped Δ v t -> t ≡ UnitT -> v = UnitV.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; canon_tac. Qed.
Lemma canon_NatT Δ v t : vtyped Δ v t -> t ≡ NatT -> ∃ n, v = NatV n.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; canon_tac. Qed.
Lemma canon_VoidT Δ v t : vtyped Δ v t -> t ≡ VoidT -> False.
Proof. intros Hv Ht. destruct Hv; eauto; canon_tac. Qed.
Lemma canon_SumT Δ v t t1 t2 : vtyped Δ v t -> t ≡ SumT t1 t2 -> False.
Proof. intros Hv Ht. destruct Hv; eauto; canon_tac. Qed.
Lemma canon_ChanT Δ v t σ : vtyped Δ v t -> t ≡ ChanT σ -> ∃ c p π, v = ChanV (c,p) π.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; canon_tac. Qed.
Lemma canon_SumNT Δ v t n f : vtyped Δ v t -> t ≡ SumNT n f -> ∃ (i : fin n) v', v = InjNV (fin_to_nat i) v'.
Proof.
  intros Hv Ht. destruct Hv; try (exfalso; canon_tac).
  assert (HH := transitivity (symmetry H) Ht). inv_eq HH. eauto.
Qed.

Lemma env_union_empty_l (m : envT) : ∅ ∪ m = m.
Proof. apply map_eq. intros i. rewrite lookup_union, lookup_empty. destruct (m !! i); done. Qed.

Lemma vtyped_val_inv Γ Δ v t : rtyped Γ Δ (Val v) t -> vtyped Δ v t.
Proof. intros H. inversion H. done. Qed.

Ltac val_inv := repeat match goal with H : rtyped _ _ (Val _) _ |- _ => apply vtyped_val_inv in H end.

Lemma FunV_inv Δ x e t : vtyped Δ (FunV x e) t -> ∃ t1 t2, rtyped {[x:=t1]} Δ e t2 ∧ t ≡ FunT t1 t2.
Proof. intros H. inv_eq H. eauto. Qed.
Lemma UFunV_inv Δ x e t : vtyped Δ (UFunV x e) t -> ∃ t1 t2, rtyped {[x:=t1]} ∅ e t2 ∧ t ≡ UFunT t1 t2 ∧ Δ = ∅.
Proof. intros H. inv_eq H. eauto. Qed.
Lemma PairV_inv Δ v1 v2 t : vtyped Δ (PairV v1 v2) t ->
  ∃ Δ1 Δ2 t1 t2, Δ = Δ1 ∪ Δ2 ∧ Δ1 ##ₘ Δ2 ∧ vtyped Δ1 v1 t1 ∧ vtyped Δ2 v2 t2 ∧ t ≡ PairT t1 t2.
Proof. intros H. inv_eq H. eauto 10. Qed.
Lemma UnitV_inv Δ t : vtyped Δ UnitV t -> Δ = ∅.
Proof. intros H. inv_eq H. eauto. Qed.
Lemma NatV_inv Δ n t : vtyped Δ (NatV n) t -> Δ = ∅.
Proof. intros H. inv_eq H. eauto. Qed.
Lemma ChanV_inv Δ c p π t : vtyped Δ (ChanV (c,p) π) t ->
  ∃ σ σo, Δ = {[(c,p) := σo]} ∧ σo ≡ relabelT π σ ∧ t ≡ ChanT σ.
Proof. intros H. inv_eq H. eauto. Qed.
Lemma InjNV_inv Δ n f j v : vtyped Δ (InjNV j v) (SumNT n f) ->
  ∃ (i : fin n), j = fin_to_nat i ∧ vtyped Δ v (f i).
Proof.
  intros H. inversion H as [| | | ? n' f' i' v' t' Hv' Hteq Heqi| | |]; subst.
  inv_eq Hteq. eexists; split; [done|]. eapply vtyped_iso; eauto. symmetry. done.
Qed.

Lemma subst_closed x t1 Δ1 e t2 Δ2 v : rtyped {[x := t1]} Δ1 e t2 -> vtyped Δ2 v t1 -> Δ1 ##ₘ Δ2 ->
  rtyped ∅ (Δ1 ∪ Δ2) (subst x v e) t2.
Proof.
  intros He Hv Hd. assert ((∅ : envT) = delete x {[x := t1]}) as -> by (by rewrite delete_singleton_eq).
  apply subst_rtyped; [done| |done]. right. eexists. split; [apply lookup_singleton_eq|]. done.
Qed.

Lemma pure_step_rtyped e e' Δ t : pure_step e e' -> rtyped ∅ Δ e t -> rtyped ∅ Δ e' t.
Proof.
  intros Hs Ht. destruct Hs; inv_rt Ht; val_inv; try rewrite <- env_eu.
  - constructor; [done|]. econstructor; eauto.
  - match goal with H : vtyped _ (FunV _ _) _ |- _ => apply FunV_inv in H as (t1'&t2'&Hb&Heq) end.
    apply type_equiv_inv_FunT in Heq as (?&?&?&?&?). simplify_eq.
    eapply rtyped_iso; [|symmetry; eassumption].
    eapply subst_closed; eauto. eapply vtyped_iso; eauto.
  - match goal with H : vtyped _ (UFunV _ _) _ |- _ => apply UFunV_inv in H as (t1'&t2'&Hb&Heq&->) end.
    inv_eq Heq. rewrite lin_union_empty_l, <- (lin_union_empty_l Δ2).
    eapply rtyped_iso; [|symmetry; eassumption].
    eapply subst_closed; eauto. eapply vtyped_iso; eauto.
  - constructor; [done|]. econstructor; [|done]. rewrite env_union_empty_l in *. done.
  - constructor; [done|]. econstructor; [|done]. rewrite env_union_empty_l in *. done.
  - match goal with H : vtyped _ (NatV _) _ |- _ => apply NatV_inv in H as -> end.
    rewrite lin_union_empty_l. done.
  - match goal with H : vtyped _ (NatV _) _ |- _ => apply NatV_inv in H as -> end.
    rewrite lin_union_empty_l. done.
  - exfalso. eapply canon_SumT; eauto.
  - constructor; [done|]. econstructor; eauto.
  - match goal with H : vtyped _ (InjNV _ _) _ |- _ => apply InjNV_inv in H as (i'&Hi&Hv) end.
    apply fin_to_nat_inj in Hi. subst.
    rewrite map_union_comm by done. apply rt_env_eu. econstructor; eauto.
    all: try solve_map_disjoint. constructor; [done|]. done.
  - rewrite env_union_empty_l in *. rewrite map_union_comm by done.
    eapply subst_closed; eauto.
  - match goal with H : vtyped _ UnitV _ |- _ => apply UnitV_inv in H as -> end.
    rewrite lin_union_empty_l. done.
  - match goal with H : vtyped _ (PairV _ _) _ |- _ =>
      apply PairV_inv in H as (Δa&Δb&ta&tb&->&Hab&Ha&Hb&Heq) end.
    inv_eq Heq.
    match goal with H : rtyped (_ ∪ _ ∪ _) _ e _ |- _ => rename H into He end.
    assert (rtyped {[x1 := t11]} (Δ2 ∪ Δb) (subst x2 v2 e) t) as He2.
    { assert ({[x1 := t11]} = delete x2 (∅ ∪ {[x1 := t11]} ∪ {[x2 := t12]}) :> envT) as Heq'.
      { rewrite env_union_empty_l, delete_union, delete_singleton_eq, env_union_empty_r.
        rewrite delete_singleton_ne; done. }
      rewrite Heq'. apply subst_rtyped; [done| |solve_map_disjoint].
      right. exists t12. split.
      - rewrite lookup_union_Some_raw. right. rewrite lookup_union_None, lookup_empty, lookup_singleton.
        rewrite decide_False by done. split; [done|]. apply lookup_singleton_eq.
      - eapply vtyped_iso; eauto. }
    assert (Δa ∪ Δb ∪ Δ2 = (Δ2 ∪ Δb) ∪ Δa) as ->.
    { rewrite (map_union_comm _ Δa) by solve_map_disjoint. rewrite <- lin_assoc. f_equal.
      apply map_union_comm. solve_map_disjoint. }
    eapply subst_closed; eauto; [eapply vtyped_iso; eauto; symmetry; done|solve_map_disjoint].
  - match goal with H : vtyped _ (ChanV _ _) _ |- _ => apply ChanV_inv in H as (σ'&σo&->&Ho&Heq) end.
    constructor; [done|]. econstructor; [|done].
    rewrite Ho. inv_eq Heq. etrans; [apply relabelT_proper; done|].
    apply relabelT_compose.
Qed.
End M_R3.
Import M_R3.

Module M_R4.

(* fin_union *)
Lemma elem_of_big_union `{Countable A} (S : gset (gset A)) x :
  x ∈ big_union S ↔ ∃ X, X ∈ S ∧ x ∈ X.
Proof.
  unfold big_union. apply (set_fold_ind_L (λ r S, x ∈ r ↔ ∃ X, X ∈ S ∧ x ∈ X)).
  - split; [set_solver|]. intros (X&HX&_). set_solver.
  - intros Y S' r HY IH. rewrite elem_of_union, IH. split.
    + intros [Hx|(X&HX&Hx)]; [exists Y; set_solver|exists X; set_solver].
    + intros (X&HX&Hx). apply elem_of_union in HX as [HX|HX]; [left; set_solver|right; eauto].
Qed.

Lemma elem_of_fin_list {A} n (g : fin n -> A) x : x ∈ fin_list n g ↔ ∃ i, x = g i.
Proof.
  unfold fin_list. rewrite elem_of_vlookup. split.
  - intros [i Hi]. rewrite lookup_fun_to_vec in Hi. eauto.
  - intros [i ->]. exists i. rewrite lookup_fun_to_vec. done.
Qed.

Lemma elem_of_fin_union `{Countable A} n (g : fin n -> gset A) x :
  x ∈ fin_union n g ↔ ∃ i, x ∈ g i.
Proof.
  unfold fin_union, fin_gset. rewrite elem_of_big_union. split.
  - intros (X&HX&Hx). apply elem_of_list_to_set in HX. apply elem_of_fin_list in HX as [i ->]. eauto.
  - intros [i Hi]. exists (g i). split; [|done]. apply elem_of_list_to_set, elem_of_fin_list. eauto.
Qed.

Scheme vtyped_mut := Induction for vtyped Sort Prop
  with rtyped_mut := Induction for rtyped Sort Prop.

Lemma lin_union_lookup (Δ1 Δ2 : linT) k σ : (Δ1 ∪ Δ2) !! k = Some σ -> Δ1 !! k = Some σ ∨ Δ2 !! k = Some σ.
Proof. rewrite lookup_union_Some_raw. naive_solver. Qed.

Ltac refs_tac :=
  first [ match goal with IH : ∀ c p σ, ?Δ !! (c,p) = Some σ -> _ ∈ _, H : ?Δ !! (_,_) = Some _ |- _ =>
            eapply IH; exact H end
        | apply elem_of_union_l; refs_tac
        | apply elem_of_union_r; refs_tac ].

Lemma typed_refs :
  (∀ Δ v t, vtyped Δ v t -> ∀ c p σ, Δ !! (c,p) = Some σ -> Chan c ∈ val_refs v) ∧
  (∀ Γ Δ e t, rtyped Γ Δ e t -> ∀ c p σ, Δ !! (c,p) = Some σ -> Chan c ∈ expr_refs e).
Proof.
  split; [apply (vtyped_mut (λ Δ v t _, ∀ c p σ, Δ !! (c,p) = Some σ -> Chan c ∈ val_refs v)
                            (λ Γ Δ e t _, ∀ c p σ, Δ !! (c,p) = Some σ -> Chan c ∈ expr_refs e))
        |apply (rtyped_mut (λ Δ v t _, ∀ c p σ, Δ !! (c,p) = Some σ -> Chan c ∈ val_refs v)
                            (λ Γ Δ e t _, ∀ c p σ, Δ !! (c,p) = Some σ -> Chan c ∈ expr_refs e))].
  all: intros; simpl;
    repeat match goal with
    | H : (_ ∪ _) !! _ = Some _ |- _ => apply lin_union_lookup in H as [?|?]
    | H : ∅ !! _ = Some _ |- _ => rewrite lookup_empty in H; discriminate
    | H : ?Δ !! _ = Some _, H' : ?Δ = ∅ |- _ => rewrite H', lookup_empty in H; discriminate
    end;
    try refs_tac.
  all: try (match goal with H : {[ _ := _ ]} !! _ = Some _ |- _ =>
         rewrite lookup_singleton in H; destruct (decide _) as [Heq|]; [|discriminate]; simplify_eq; set_solver end).
  all: try (apply elem_of_union_r, elem_of_fin_union;
    match goal with
    | H : ?Δ !! _ = Some _, IH : ∀ i, ∀ c p σ, ?Δ !! (c,p) = Some σ -> _ |- _ =>
      destruct n as [|n]; [match goal with Hn : 0 = 0 -> _ |- _ => destruct (Hn eq_refl) as [_ ->]; rewrite lookup_empty in H; discriminate end|];
      exists 0%fin; simpl; eapply IH; eauto
    end).
  all: try (apply elem_of_fin_union;
    match goal with
    | Hf : fsplit _ ?Δ _, H : ?Δ !! _ = Some _ |- _ =>
      destruct Hf as [_ Hf]; apply Hf in H as [p0 Hp0]; exists p0; simpl; eauto
    end).
Qed.

Inductive redex : expr -> Prop :=
  | R_pure e e' : pure_step e e' -> redex e
  | R_send p c q π i y : redex (Send p (Val (ChanV (c,q) π)) i (Val y))
  | R_recv p c q π : redex (Recv p (Val (ChanV (c,q) π)))
  | R_close c q π : redex (Close (Val (ChanV (c,q) π)))
  | R_spawn n f fv : (∀ p, f p = Val (fv p)) -> redex (Spawn n f).

Definition can_red e := ∃ k e0, ctx k ∧ e = k e0 ∧ redex e0.

Lemma red_lift k1 e : ctx1 k1 -> can_red e -> can_red (k1 e).
Proof.
  intros H1 (k&e0&Hk&->&Hr). exists (λ x, k1 (k x)), e0. split; [constructor; done|]. done.
Qed.

Lemma red_here e : redex e -> can_red e.
Proof. intros. exists (λ x, x), e. split; [constructor|]. done. Qed.

Lemma red_pure e e' : pure_step e e' -> can_red e.
Proof. intros. apply red_here. econstructor. done. Qed.

Definition is_val e := ∃ v, e = Val v.

Ltac prog_bin IH1 IH2 C1 C2 :=
  destruct IH1 as [[v1 ->]|Hr1]; [|apply (red_lift C1); [constructor|done]];
  destruct IH2 as [[v2 ->]|Hr2]; [|apply (red_lift (C2 v1)); [constructor|done]].

Lemma progress_expr Γ Δ e t : rtyped Γ Δ e t -> Γ = ∅ -> is_val e ∨ can_red e.
Proof.
  induction 1; intros HΓ; try subst Γ;
    repeat match goal with
    | H : _ ∪ _ = ∅ |- _ => symmetry in H; apply env_union_empty_inv in H as [? ?]; subst
    end.
  - left. eexists. done.
  - exfalso. match goal with H : {[?x := ?t]} = ∅ |- _ => assert (HH := f_equal (lookup x) H) end.
    rewrite lookup_singleton_eq, lookup_empty in HH. discriminate.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ x, Pair x e2)); [constructor|done]]. destruct (IHrtyped2 eq_refl) as [[v2 ->]|Hr2]; [|apply (red_lift (λ x, Pair (Val v1) x)); [constructor|done]].
    apply red_pure with (e' := Val (PairV v1 v2)). constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ x, App x e2)); [constructor|done]]. destruct (IHrtyped2 eq_refl) as [[v2 ->]|Hr2]; [|apply (red_lift (λ x, App (Val v1) x)); [constructor|done]].
    apply vtyped_val_inv in H1. destruct (canon_FunT _ _ _ _ _ H1 ltac:(reflexivity)) as (x&e&->).
    eapply red_pure. constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ x, UApp x e2)); [constructor|done]]. destruct (IHrtyped2 eq_refl) as [[v2 ->]|Hr2]; [|apply (red_lift (λ x, UApp (Val v1) x)); [constructor|done]].
    apply vtyped_val_inv in H1. destruct (canon_UFunT _ _ _ _ _ H1 ltac:(reflexivity)) as (x&e&->).
    eapply red_pure. constructor.
  - right. eapply red_pure. constructor.
  - right. eapply red_pure. constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ x, Send p x (fin_to_nat i) e2)); [constructor|done]]. destruct (IHrtyped2 eq_refl) as [[v2 ->]|Hr2]; [|apply (red_lift (λ x, Send p (Val v1) (fin_to_nat i) x)); [constructor|done]].
    apply vtyped_val_inv in H1. destruct (canon_ChanT _ _ _ _ H1 ltac:(reflexivity)) as (c&q&π&->).
    apply red_here. constructor.
  - right. destruct (IHrtyped eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ x, Recv p x)); [constructor|done]].
    apply vtyped_val_inv in H. destruct (canon_ChanT _ _ _ _ H ltac:(reflexivity)) as (c&q&π&->).
    apply red_here. constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, Let x y e2)); [constructor|done]].
    eapply red_pure. constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, LetUnit y e2)); [constructor|done]].
    apply vtyped_val_inv in H1. rewrite (canon_UnitT _ _ _ H1 ltac:(reflexivity)).
    eapply red_pure. constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, LetProd x1 x2 y e2)); [constructor|done]].
    apply vtyped_val_inv in H4. destruct (canon_PairT _ _ _ _ _ H4 ltac:(reflexivity)) as (w1&w2&->).
    eapply red_pure. constructor.
  - right. destruct (IHrtyped eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, MatchVoid y)); [constructor|done]].
    apply vtyped_val_inv in H. exfalso. eapply canon_VoidT; eauto.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, MatchSum y x eL eR)); [constructor|done]].
    apply vtyped_val_inv in H2. exfalso. eapply canon_SumT; eauto.
  - right. destruct (IHrtyped eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, InjN (fin_to_nat i) y)); [constructor|done]].
    eapply red_pure. constructor.
  - right. destruct (IHrtyped eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, MatchSumN n y fc)); [constructor|done]].
    apply vtyped_val_inv in H2. destruct (canon_SumNT _ _ _ _ _ H2 ltac:(reflexivity)) as (i&w&->).
    eapply red_pure. constructor.
  - right. destruct (IHrtyped1 eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, If y e2 e3)); [constructor|done]].
    apply vtyped_val_inv in H1. destruct (canon_NatT _ _ _ H1 ltac:(reflexivity)) as (m&->).
    destruct m; eapply red_pure; constructor; done.
  - right. subst. pose proof (disj_union_empty _ _ H0) as Hf.
    destruct (classic (∀ p, is_val (f p))) as [Hall|Hnall].
    + apply red_here. apply (R_spawn _ _ (λ p, match f p with Val v => v | _ => UnitV end)).
      intros p. destruct (Hall p) as [v Hv]. rewrite Hv. done.
    + apply not_all_ex_not in Hnall as [p Hp].
      destruct (H3 p (Hf p)) as [Hv|Hr]; [done|].
      assert (Spawn n f = (λ x, Spawn n (λ q, if decide (p = q) then x else f q)) (f p)) as ->.
      { simpl. f_equal. extensionality q. destruct (decide (p = q)); subst; done. }
      apply (red_lift (λ x, Spawn n (λ q, if decide (p = q) then x else f q))); [constructor|done].
  - right. destruct (IHrtyped eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, Close y)); [constructor|done]].
    apply vtyped_val_inv in H. destruct (canon_ChanT _ _ _ _ H ltac:(reflexivity)) as (c&q&π&->).
    apply red_here. constructor.
  - right. destruct (IHrtyped eq_refl) as [[v1 ->]|Hr1]; [|apply (red_lift (λ y, Relabel π y)); [constructor|done]].
    apply vtyped_val_inv in H. destruct (canon_ChanT _ _ _ _ H ltac:(reflexivity)) as (c&q&π'&->).
    eapply red_pure. constructor.
Qed.
End M_R4.
Import M_R4.

Module M_H.

(* ===================== Part 4: heap lemmas ===================== *)

Lemma gmap_slice_lookup {A} (h : gmap (nat * nat) A) c q : gmap_slice h c !! q = h !! (c,q).
Proof.
  unfold gmap_slice. rewrite <- lookup_map_curry.
  destruct (map_curry h !! c); simpl; [done|]. apply lookup_empty.
Qed.

Lemma gmap_unslice_lookup {A} (m : gmap nat A) (c c' q : nat) :
  gmap_unslice m c !! (c',q) = if decide (c = c') then m !! q else None.
Proof.
  unfold gmap_unslice. change (map_kmap (λ y : nat, (c, y)) m) with (kmap (M2:=gmap (nat*nat)) (λ y : nat, (c, y)) m).
  destruct (decide (c = c')) as [<-|Hne].
  - apply (lookup_kmap (λ y : nat, (c, y))).
  - apply lookup_kmap_None. { intros ?? HH. simplify_eq. done. } intros i HH. simplify_eq.
Qed.

Lemma list_to_mapi'_lookup {A} (xs : list A) s k :
  list_to_mapi' xs s !! k = if decide (s ≤ k) then xs !! (k - s) else None.
Proof.
  revert s. induction xs as [|x xs IH]; intros s; simpl.
  - rewrite lookup_empty. destruct (decide _); done.
  - rewrite lookup_insert. destruct (decide (s = k)) as [<-|Hne].
    + rewrite decide_True by lia. replace (s - s) with 0 by lia. done.
    + rewrite IH. destruct (decide (S s ≤ k)), (decide (s ≤ k)); try lia; try done.
      replace (k - s) with (S (k - S s)) by lia. done.
Qed.

Lemma fin_list_lookup {A} n (g : fin n -> A) k :
  fin_list n g !! k = match decide (k < n) with left H => Some (g (nat_to_fin H)) | right _ => None end.
Proof.
  unfold fin_list. destruct (decide (k < n)) as [H|H].
  - apply vlookup_lookup'. exists H. rewrite lookup_fun_to_vec. done.
  - apply lookup_ge_None_2. rewrite length_vec_to_list. lia.
Qed.

Lemma fin_gmap_lookup {A} n (g : fin n -> A) k :
  fin_gmap n g !! k = match decide (k < n) with left H => Some (g (nat_to_fin H)) | right _ => None end.
Proof.
  unfold fin_gmap. simpl. unfold list_to_mapi. rewrite list_to_mapi'_lookup.
  rewrite decide_True by lia. replace (k - 0) with k by lia. apply fin_list_lookup.
Qed.

Lemma fin_gmap_lookup_fin {A} n (g : fin n -> A) (j : fin n) :
  fin_gmap n g !! (fin_to_nat j) = Some (g j).
Proof.
  rewrite fin_gmap_lookup. destruct (decide _) as [H|H].
  - rewrite nat_to_fin_to_nat. done.
  - pose proof (fin_to_nat_lt j). lia.
Qed.

Lemma fin_gmap_lookup_Some {A} n (g : fin n -> A) k x :
  fin_gmap n g !! k = Some x -> ∃ j : fin n, k = fin_to_nat j ∧ x = g j.
Proof.
  rewrite fin_gmap_lookup. destruct (decide _) as [H|H]; [|done]. intros HH. simplify_eq.
  exists (nat_to_fin H). rewrite fin_to_nat_to_fin. done.
Qed.

Lemma fin_gmap_lookup_None {A} n (g : fin n -> A) k :
  fin_gmap n g !! k = None <-> n ≤ k.
Proof.
  rewrite fin_gmap_lookup. destruct (decide _) as [H|H]; split; intros; try done; lia.
Qed.

Lemma init_chans_lookup {A} n q :
  (init_chans n : bufsT participant participant A) !! q =
    if decide (q < n) then Some (fin_gmap n (λ _, [])) else None.
Proof.
  unfold init_chans. rewrite fin_gmap_lookup. destruct (decide (q < n)); done.
Qed.

Lemma init_chans_inner_lookup {A} n p :
  (fin_gmap n (λ _, []) : gmap participant (list A)) !! p = if decide (p < n) then Some [] else None.
Proof. rewrite fin_gmap_lookup. destruct (decide (p < n)); done. Qed.

(* push / pop *)
Lemma push_lookup `{Countable B} {V} (p : participant) (k : B) (x : V) (h : bufsT participant B V) (k' : B) :
  push p k x h !! k' = if decide (k = k') then alter (λ buf, buf ++ [x]) p <$> h !! k else h !! k'.
Proof. unfold push. rewrite lookup_alter. done. Qed.

Lemma pop_Some `{Countable B} {V} (p : participant) (k : B) (h : bufsT participant B V) x h' :
  pop p k h = Some (x, h') <->
  ∃ bs buf, h !! k = Some bs ∧ bs !! p = Some (x :: buf) ∧ h' = <[k := <[p := buf]> bs]> h.
Proof.
  unfold pop. split.
  - destruct (h !! k) as [bs|]; [|done]. destruct (bs !! p) as [[|y buf]|] eqn:E; try done.
    intros HH. simplify_eq. eauto.
  - intros (bs&buf&->&->&->). done.
Qed.

Lemma pop_None `{Countable B} {V} (p : participant) (k : B) (h : bufsT participant B V) :
  pop p k h = None <-> ∀ bs, h !! k = Some bs -> ∀ x buf, bs !! p ≠ Some (x :: buf).
Proof.
  unfold pop. split.
  - destruct (h !! k) as [bs|]; [|naive_solver]. intros Hp bs' HH. simplify_eq.
    destruct (bs' !! p) as [[|y buf]|]; naive_solver.
  - intros HH. destruct (h !! k) as [bs|]; [|done]. specialize (HH bs eq_refl).
    destruct (bs !! p) as [[|y buf]|]; naive_solver.
Qed.

Lemma pop_Some' {V} (p : participant) (q : participant) (h : bufsT participant participant V) x h' :
  pop p q h = Some (x, h') <->
  ∃ bs buf, h !! q = Some bs ∧ bs !! p = Some (x :: buf) ∧ h' = <[q := <[p := buf]> bs]> h.
Proof.
  unfold pop. split.
  - destruct (h !! q) as [bs|]; [|done]. destruct (bs !! p) as [[|y buf]|] eqn:E; try done.
    intros HH. simplify_eq. eauto.
  - intros (bs&buf&->&->&->). done.
Qed.

(* refs *)
Lemma elem_of_map_union `{Countable K} `{Countable A} {V} (f : V -> gset A) (m : gmap K V) k v x :
  m !! k = Some v -> x ∈ f v -> x ∈ map_union f m.
Proof.
  unfold map_union. revert k v. induction m as [|k0 v0 m Hk0 IH] using map_ind; intros k v Hk Hx.
  { rewrite lookup_empty in Hk. done. }
  rewrite map_fold_insert_L; [| |done].
  - rewrite lookup_insert in Hk. destruct (decide (k0 = k)) as [<-|Hne].
    + simplify_eq. set_solver.
    + apply elem_of_union_r. eapply IH; eauto.
  - intros. set_solver.
Qed.

Lemma elem_of_buf_refs (buf : list entryT) m i v x :
  buf !! m = Some (i,v) -> x ∈ val_refs v -> x ∈ buf_refs buf.
Proof.
  revert m. induction buf as [|[i' v'] buf IH]; intros m Hm Hx; [done|].
  destruct m as [|m]; simpl in *.
  - simplify_eq. set_solver.
  - apply elem_of_union_r. eapply IH; eauto.
Qed.

Lemma push_is_Some `{Countable B} {V} (p : participant) (k : B) (x : V) (h : bufsT participant B V) (k' : B) :
  is_Some (push p k x h !! k') <-> is_Some (h !! k').
Proof.
  rewrite push_lookup. destruct (decide (k = k')) as [<-|]; [|done].
  destruct (h !! k); simpl; split; intros []; eauto; done.
Qed.
End M_H.
Import M_H.

Module M_I1.

(* ===================== Part 5: the invariant ===================== *)

Inductive owner := OThread (i : nat) | OMsg (c : session) (q : participant) (p : participant) (m : nat).

Global Instance owner_eqdec : EqDecision owner.
Proof. solve_decision. Defined.

Definition obj_of (o : owner) : object :=
  match o with OThread i => Thread i | OMsg c _ _ _ => Chan c end.

Definition tgt (k : (session * participant)) : object := Chan k.1.

Notation ownT := (gmap (session * participant) (owner * session_type)).
Notation hT := (gmap (session * participant) (gmap participant (list (nat * val)))).
Notation BT := (bufsT participant participant sentryT).
Notation stT := (gmap participant session_type).

Definition Δ_of (own : ownT) (o : owner) : linT :=
  omap (λ x, if decide (x.1 = o) then Some x.2 else None) own.

Definition ograph (own : ownT) : gmap (session * participant) object := (λ x, obj_of x.1) <$> own.

Definition msg_at (h : hT) (c : session) (q p : participant) (m : nat) : option (nat * val) :=
  match h !! (c,q) with Some bs => match bs !! p with Some l => l !! m | None => None end | None => None end.

Definition owner_valid (es : list expr) (h : hT) (o : owner) :=
  match o with
  | OThread i => is_Some (es !! i)
  | OMsg c q p m => is_Some (msg_at h c q p m)
  end.

Definition entries_typed (own : ownT) (c : session) (q p : participant)
    (l : list (nat * val)) (l' : list sentryT) :=
  length l = length l' ∧
  ∀ m i v i' t, l !! m = Some (i,v) -> l' !! m = Some (i',t) ->
    i = i' ∧ vtyped (Δ_of own (OMsg c q p m)) v t.

Definition opt_rel {A B} (R : A -> B -> Prop) (x : option A) (y : option B) :=
  match x, y with
  | Some a, Some b => R a b
  | None, None => True
  | _, _ => False
  end.

Definition chan_rel (own : ownT) (c : session) (h : hT) (B : BT) :=
  ∀ q, opt_rel (λ bs bs', ∀ p, opt_rel (entries_typed own c q p) (bs !! p) (bs' !! p))
               (h !! (c,q)) (B !! q).

Definition types_rel (own : ownT) (c : session) (σs : stT) :=
  ∀ q, opt_rel (λ σ x, σ ≡ x.2) (σs !! q) (own !! (c,q)).

Record inv_own (es : list expr) (h : hT) (own : ownT) : Prop := {
  inv_dom k : is_Some (own !! k) <-> is_Some (h !! k);
  inv_thr i e : es !! i = Some e -> rtyped ∅ (Δ_of own (OThread i)) e UnitT;
  inv_valid k o σ : own !! k = Some (o, σ) -> owner_valid es h o;
  inv_chan c : ∃ (B : BT) (σs : stT), sbufs_typed B σs ∧ chan_rel own c h B ∧ types_rel own c σs;
  inv_acyc : acyclic tgt (ograph own)
}.

Definition inv es h := ∃ own, inv_own es h own.

(* basic lemmas *)
Lemma Δ_of_lookup own o k σ : Δ_of own o !! k = Some σ <-> own !! k = Some (o, σ).
Proof.
  unfold Δ_of. rewrite lookup_omap. destruct (own !! k) as [[o' σ']|]; simpl.
  - destruct (decide (o' = o)); split; intros; simplify_eq; done.
  - split; done.
Qed.

Lemma Δ_of_lookup_None own o k : Δ_of own o !! k = None <-> ∀ σ, own !! k ≠ Some (o, σ).
Proof.
  split.
  - intros H σ H'. apply Δ_of_lookup in H'. congruence.
  - intros H. destruct (Δ_of own o !! k) eqn:E; [|done]. apply Δ_of_lookup in E. exfalso. eapply H; eauto.
Qed.

Lemma Δ_of_ext own own' o : (∀ k σ, own !! k = Some (o,σ) <-> own' !! k = Some (o,σ)) -> Δ_of own o = Δ_of own' o.
Proof.
  intros H. apply map_eq. intros k. destruct (Δ_of own o !! k) eqn:E.
  - apply Δ_of_lookup in E. symmetry. apply Δ_of_lookup. apply H. done.
  - symmetry. apply Δ_of_lookup_None. intros σ Hσ. apply H in Hσ. apply Δ_of_lookup in Hσ. congruence.
Qed.

Lemma ograph_lookup own k : ograph own !! k = (λ x, obj_of x.1) <$> own !! k.
Proof. unfold ograph. rewrite lookup_fmap. done. Qed.

Lemma ograph_delete own k : ograph (delete k own) = delete k (ograph own).
Proof. unfold ograph. rewrite fmap_delete. done. Qed.

Definition relabel_own (F : (session * participant) -> owner -> owner) (own : ownT) : ownT :=
  map_imap (λ k x, Some (F k x.1, x.2)) own.

Lemma relabel_own_lookup F own k :
  relabel_own F own !! k = (λ x, (F k x.1, x.2)) <$> own !! k.
Proof. unfold relabel_own. rewrite map_lookup_imap. destruct (own !! k); done. Qed.

Lemma opt_rel_mono {A B} (R1 R2 : A -> B -> Prop) x y :
  (∀ a b, R1 a b -> R2 a b) -> opt_rel R1 x y -> opt_rel R2 x y.
Proof. destruct x, y; simpl; eauto. Qed.

(* ------------ initial state ------------ *)
Lemma sbufs_typed_empty : sbufs_typed ∅ ∅.
Proof.
  constructor.
  - intros n p q ts ss i H. rewrite lookup_empty in H. done.
  - intros ???????? H. rewrite lookup_empty in H. done.
  - intros p H. rewrite lookup_empty in H. done.
  - left. done.
  - rewrite !dom_empty_L. done.
Qed.

Lemma inv_init e : typed ∅ e UnitT -> inv [e] ∅.
Proof.
  intros Ht. exists ∅. split.
  - intros k. rewrite !lookup_empty. split; intros []; done.
  - intros i e' Hi. destruct i as [|i]; [|done]. simpl in Hi. simplify_eq.
    assert (Δ_of ∅ (OThread 0) = ∅) as -> by (unfold Δ_of; apply omap_empty).
    apply typed_rtyped. done.
  - intros k o σ H. rewrite lookup_empty in H. done.
  - intros c. exists ∅, ∅. split; [apply sbufs_typed_empty|]. split.
    + intros q. rewrite !lookup_empty. done.
    + intros q. rewrite !lookup_empty. done.
  - unfold ograph. rewrite fmap_empty. apply acyclic_empty.
Qed.

Ltac norm := repeat (progress (try unfold sentryT in *; try unfold entryT in *; try unfold endpoint in *;
  try unfold session in *; try unfold participant in *; try unfold heap in *)).
End M_I1.
Import M_I1.

Module M_I2.

Lemma es_upd_lookup (es : list expr) ti e e' j : es !! ti = Some e ->
  <[ti := e']> es !! j = if decide (ti = j) then Some e' else es !! j.
Proof.
  intros He. rewrite list_lookup_insert. destruct (decide (ti = j)) as [<-|Hne].
  - rewrite decide_True; [done|]. split; [done|]. apply lookup_lt_Some in He. done.
  - rewrite decide_False; [done|]. naive_solver.
Qed.

Lemma Δ_of_delete own k o : Δ_of (delete k own) o = delete k (Δ_of own o).
Proof. unfold Δ_of. apply omap_delete. Qed.

Lemma Δ_of_delete_other own k o o' σ : own !! k = Some (o', σ) -> o ≠ o' ->
  Δ_of (delete k own) o = Δ_of own o.
Proof.
  intros Hk Hne. rewrite Δ_of_delete. apply delete_id. apply Δ_of_lookup_None.
  intros σ' H. congruence.
Qed.

Lemma entries_typed_ext own own' c q p l l' :
  (∀ m, Δ_of own (OMsg c q p m) = Δ_of own' (OMsg c q p m)) ->
  entries_typed own c q p l l' -> entries_typed own' c q p l l'.
Proof.
  intros Hext [Hlen Ht]. split; [done|]. intros m i v i' t H1 H2.
  rewrite <- Hext. eauto.
Qed.

Lemma chan_rel_ext own own' c h h' B :
  (∀ q, h !! (c,q) = h' !! (c,q)) ->
  (∀ q p m, Δ_of own (OMsg c q p m) = Δ_of own' (OMsg c q p m)) ->
  chan_rel own c h B -> chan_rel own' c h' B.
Proof.
  intros Hh Hext Hr q. rewrite <- Hh. eapply opt_rel_mono; [|apply Hr].
  intros bs bs' Hp p. eapply opt_rel_mono; [|apply Hp]. intros. eapply entries_typed_ext; eauto.
Qed.

Lemma types_rel_ext own own' c σs :
  (∀ q, snd <$> own !! (c,q) = snd <$> own' !! (c,q)) ->
  types_rel own c σs -> types_rel own' c σs.
Proof.
  intros Hext Hr q. specialize (Hr q). specialize (Hext q).
  destruct (σs !! q), (own !! (c,q)) as [[]|], (own' !! (c,q)) as [[]|]; simpl in *; simplify_eq; done.
Qed.

Lemma owned_by_ti (own : ownT) (ti : nat) (Δ1 Δ2 : linT) (HΔ : Δ_of own (OThread ti) = Δ1 ∪ Δ2) kk σ :
  Δ1 !! kk = Some σ -> own !! kk = Some (OThread ti, σ).
Proof.
  intros H. apply Δ_of_lookup. rewrite HΔ. apply lookup_union_Some_raw. left. done.
Qed.

Lemma pres_pure (es : list expr) (h : hT) (own : ownT) (ti : nat) (k : expr -> expr) (e0 : expr)
  (Δ1 Δ2 : linT) (t' : type)
  (Hinv : inv_own es h own) (Hti : es !! ti = Some (k e0)) (Hk : ctx k)
  (HΔ : Δ_of own (OThread ti) = Δ1 ∪ Δ2) (HΔd : Δ1 ##ₘ Δ2) (Ht0 : rtyped ∅ Δ1 e0 t')
  (Hplug : ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped ∅ Δ1' e' t' -> rtyped ∅ (Δ1' ∪ Δ2) (k e') UnitT) e0' : pure_step e0 e0' -> inv (<[ti := k e0']> es ++ []) h.
Proof.
  intros Hs. rewrite app_nil_r. exists own. destruct Hinv as [Hdom Hthr Hval Hchan Hacyc]. split; eauto.
  - intros j e Hj. rewrite (es_upd_lookup _ _ _ _ _ Hti) in Hj. destruct (decide (ti = j)) as [<-|Hne]; eauto.
    simplify_eq. rewrite HΔ. apply Hplug; [done|]. eapply pure_step_rtyped; eauto.
  - intros kk o σ Hkk. apply Hval in Hkk. destruct o; simpl in *; [|done].
    rewrite (es_upd_lookup _ _ _ _ _ Hti). destruct (decide _); done.
Qed.

Lemma pres_close (es : list expr) (h : hT) (own : ownT) (ti : nat) (k : expr -> expr) (e0 : expr)
  (Δ1 Δ2 : linT) (t' : type)
  (Hinv : inv_own es h own) (Hti : es !! ti = Some (k e0)) (Hk : ctx k)
  (HΔ : Δ_of own (OThread ti) = Δ1 ∪ Δ2) (HΔd : Δ1 ##ₘ Δ2) (Ht0 : rtyped ∅ Δ1 e0 t')
  (Hplug : ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped ∅ Δ1' e' t' -> rtyped ∅ (Δ1' ∪ Δ2) (k e') UnitT) c p π :
  e0 = Close (Val (ChanV (c,p) π)) -> inv (<[ti := k (Val UnitV)]> es ++ []) (delete (c,p) h).
Proof.
  intros ->. rewrite app_nil_r.
  inversion Ht0; subst. match goal with H : rtyped _ _ (Val _) _ |- _ => apply vtyped_val_inv, ChanV_inv in H as (σ&σo&->&Hσo&Hσ) end.
  inv_eq Hσ. repeat match goal with H : EndT ≡ _ |- _ => apply end_equiv_inv in H; subst end.
  rewrite relabelT_unfold in Hσo. simpl in Hσo.
  assert (own !! (c,p) = Some (OThread ti, σo)) as Hown by (eapply owned_by_ti; [done|apply lookup_singleton_eq]).
  destruct (inv_chan _ _ _ Hinv c) as (B&σs&Hsb&Hcr&Htr).
  assert (σs !! p = Some EndT) as Hσs.
  { specialize (Htr p). rewrite Hown in Htr. destruct (σs !! p) as [σ'|]; [|done]. simpl in Htr.
    f_equal. apply end_equiv_inv'. etrans; [apply Htr|apply Hσo]. }
  destruct (sbufs_typed_end _ _ Hsb p Hσs) as [Hbe Hsb'].
  (* buffers of p in h are empty *)
  assert (Hemp : ∀ p' m, msg_at h c p p' m = None).
  { intros p' m. unfold msg_at. specialize (Hcr p).
    destruct (h !! (c,p)) as [bs|], (B !! p) as [bs'|] eqn:EB; try done.
    specialize (Hcr p'). destruct (bs !! p') as [l|], (bs' !! p') as [l'|] eqn:El; try done.
    destruct Hcr as [Hlen _]. rewrite (Hbe bs' EB p' l' El) in Hlen. destruct l; [|done].
    apply lookup_nil. }
  exists (delete (c,p) own). destruct Hinv as [Hdom Hthr Hval Hchan Hacyc]. split.
  - intros kk. destruct (decide (kk = (c,p))) as [->|Hne]; [rewrite (lookup_delete_eq own), (lookup_delete_eq h); split; intros [x Hx]; inversion Hx|]. rewrite (lookup_delete_ne own), (lookup_delete_ne h) by congruence. apply Hdom.
  - intros j e Hj. rewrite (es_upd_lookup _ _ _ _ _ Hti) in Hj. destruct (decide (ti = j)) as [<-|Hne].
    + simplify_eq. rewrite Δ_of_delete, HΔ. rewrite delete_union, delete_singleton_eq, lin_union_empty_l.
      rewrite delete_id; [|by eapply map_disjoint_Some_l; [done|apply lookup_singleton_eq]].
      rewrite <- (lin_union_empty_l Δ2). apply Hplug; [apply map_disjoint_empty_l|].
      constructor; [apply unr_empty|]. constructor; [done|]. done.
    + rewrite (Δ_of_delete_other _ _ _ _ _ Hown); [eauto|congruence].
  - intros kk o σ' Hkk. destruct (decide (kk = (c,p))) as [->|Hkkne]; [rewrite (lookup_delete_eq own) in Hkk; done|]. rewrite (lookup_delete_ne own) in Hkk by congruence.
    apply Hval in Hkk. destruct o as [j|c' q' p' m]; simpl in *.
    + rewrite (es_upd_lookup _ _ _ _ _ Hti). destruct (decide _); done.
    + unfold msg_at in *. rewrite (lookup_delete h). destruct (decide ((c,p) = (c',q'))) as [HH|]; [|done].
      simplify_eq. specialize (Hemp p' m). unfold msg_at in Hemp. rewrite Hemp in Hkk. destruct Hkk; done.
  - intros c'. destruct (decide (c = c')) as [<-|Hne].
    + exists (delete p B), (delete p σs). split; [done|]. split.
      * intros q. destruct (decide (q = p)) as [->|Hqp].
        { rewrite (lookup_delete_eq h), (lookup_delete_eq B). done. }
        rewrite (lookup_delete_ne h), (lookup_delete_ne B) by congruence.
        eapply opt_rel_mono; [|apply Hcr]. intros bs bs' Hp p'. eapply opt_rel_mono; [|apply Hp].
        intros. eapply entries_typed_ext; [|done]. intros m. symmetry.
        eapply Δ_of_delete_other; eauto.
      * intros q. destruct (decide (q = p)) as [->|Hqp].
        { rewrite (lookup_delete_eq own), (lookup_delete_eq σs). done. }
        rewrite (lookup_delete_ne own), (lookup_delete_ne σs) by congruence. apply Htr.
    + destruct (Hchan c') as (B'&σs'&Hsb2&Hcr2&Htr2). exists B', σs'. split; [done|]. split.
      * eapply chan_rel_ext; [| |done].
        { intros q. rewrite (lookup_delete_ne h); [done|]. congruence. }
        intros q p' m. symmetry. eapply Δ_of_delete_other; eauto.
      * eapply types_rel_ext; [|done]. intros q. rewrite (lookup_delete_ne own); [done|]. congruence.
  - rewrite ograph_delete. apply acyclic_delete. done.
Qed.
End M_I2.
Import M_I2.

Module M_I3.

Lemma Send_inv Δ q e1 i e2 t : rtyped ∅ Δ (Send q e1 i e2) t ->
  ∃ Δa Δb n tt r (j : fin n), Δ = Δa ∪ Δb ∧ Δa ##ₘ Δb ∧
    rtyped ∅ Δa e1 (ChanT (SendT n q tt r)) ∧ rtyped ∅ Δb e2 (tt j) ∧ i = fin_to_nat j ∧ t ≡ ChanT (r j).
Proof. intros H. inv_rt H. eauto 20. Qed.

Lemma Recv_inv Δ p e t : rtyped ∅ Δ (Recv p e) t ->
  ∃ n tt r, rtyped ∅ Δ e (ChanT (RecvT n p tt r)) ∧ t ≡ SumNT n (λ i, PairT (ChanT (r i)) (tt i)).
Proof. intros H. inv_rt H. eauto 20. Qed.

Lemma Δ_of_lookup_eq own o kk : Δ_of own o !! kk =
  match own !! kk with Some x => if decide (x.1 = o) then Some x.2 else None | None => None end.
Proof. unfold Δ_of. rewrite lookup_omap. destruct (own !! kk); done. Qed.

Lemma Δ_of_unchanged own own' o (S : (session * participant) -> Prop) :
  (∀ kk, ¬ S kk -> own' !! kk = own !! kk) ->
  (∀ kk, S kk -> (∀ x, own !! kk = Some x -> x.1 ≠ o) ∧ (∀ x, own' !! kk = Some x -> x.1 ≠ o)) ->
  Δ_of own' o = Δ_of own o.
Proof.
  intros H1 H2. apply map_eq. intros kk. rewrite !Δ_of_lookup_eq.
  destruct (classic (S kk)) as [HS|HS].
  - destruct (H2 kk HS) as [Ha Hb].
    destruct (own' !! kk) as [x|] eqn:E1; [rewrite decide_False by (apply Hb; done)|];
    (destruct (own !! kk) as [x'|] eqn:E2; [rewrite decide_False by (apply Ha; done)|]); done.
  - rewrite H1; done.
Qed.

Lemma msg_at_push (h : hT) p c q x c' q' p' m e :
  msg_at h c' q' p' m = Some e -> msg_at (push p (c,q) x h) c' q' p' m = Some e.
Proof.
  unfold msg_at. rewrite push_lookup. destruct (decide ((c,q) = (c',q'))) as [HH|]; [|done].
  simplify_eq. destruct (h !! (c',q')) as [bs|]; [|done]. simpl.
  rewrite lookup_alter. destruct (decide (p = p')) as [<-|]; [|done].
  destruct (bs !! p) as [l|]; [|done]. simpl. intros Hm. rewrite lookup_app_l; [done|].
  apply lookup_lt_Some in Hm. done.
Qed.

Lemma ograph_ext own own' : (∀ kk, (λ x, obj_of x.1) <$> own' !! kk = (λ x, obj_of x.1) <$> own !! kk) ->
  ograph own' = ograph own.
Proof. intros H. apply map_eq. intros kk. rewrite !ograph_lookup. done. Qed.

Lemma acyclic_move_own own own' x (D : list (session * participant)) (F : (session * participant) -> object) kd :
  acyclic tgt (ograph own) ->
  kd ∉ D ->
  (∀ kk, kk ∈ D -> ∃ y, own !! kk = Some y ∧ obj_of y.1 = x) ->
  ((∃ y, own !! kd = Some y ∧ obj_of y.1 = x ∧ (∀ kk, kk ∈ D -> F kk = tgt kd)) ∨
   (∃ y, own !! kd = Some y ∧ tgt kd = x ∧ (∀ kk, kk ∈ D -> F kk = obj_of y.1))) ->
  (∀ kk, (λ y, obj_of y.1) <$> own' !! kk = if decide (kk ∈ D) then Some (F kk) else (λ y, obj_of y.1) <$> own !! kk) ->
  acyclic tgt (ograph own').
Proof.
  intros Ha HkD HD Hkd Hown'.
  destruct Hkd as [(y&Hy&Hyx&HF)|(y&Hy&Hyx&HF)].
  - eapply (acyclic_move tgt (ograph own) {[kd := x]} x D F); [done| | |].
    + apply map_subseteq_spec. intros k' v. rewrite lookup_singleton. destruct (decide _); [|done].
      intros HH. simplify_eq. rewrite ograph_lookup, Hy. simpl. congruence.
    + intros kk Hkk. split; [rewrite lookup_singleton; rewrite decide_False; [done|]; set_solver|].
      split.
      * destruct (HD kk Hkk) as (z&Hz&Hzx). rewrite ograph_lookup, Hz. simpl. congruence.
      * rewrite HF by done. apply conn_edge. apply lookup_singleton_eq.
    + intros kk. rewrite ograph_lookup, Hown'. rewrite ograph_lookup. done.
  - eapply (acyclic_move tgt (ograph own) {[kd := obj_of y.1]} x D F); [done| | |].
    + apply map_subseteq_spec. intros k' v. rewrite lookup_singleton. destruct (decide _); [|done].
      intros HH. simplify_eq. rewrite ograph_lookup, Hy. done.
    + intros kk Hkk. split; [rewrite lookup_singleton; rewrite decide_False; [done|]; set_solver|].
      split.
      * destruct (HD kk Hkk) as (z&Hz&Hzx). rewrite ograph_lookup, Hz. simpl. congruence.
      * rewrite HF by done. rewrite <- Hyx. apply conn_edge'. apply lookup_singleton_eq.
    + intros kk. rewrite ograph_lookup, Hown'. rewrite ograph_lookup. done.
Qed.

Lemma lookup_union_l' (m1 m2 : linT) kk σ : m1 !! kk = Some σ -> (m1 ∪ m2) !! kk = Some σ.
Proof. intros H. apply lookup_union_Some_raw. left. done. Qed.
Lemma lookup_union_r' (m1 m2 : linT) kk σ : m1 ##ₘ m2 -> m2 !! kk = Some σ -> (m1 ∪ m2) !! kk = Some σ.
Proof. intros Hd H. apply lookup_union_Some_raw. right. split; [|done]. eapply map_disjoint_Some_r; eauto. Qed.

Lemma pres_send (es : list expr) (h : hT) (own : ownT) (ti : nat) (k : expr -> expr) (e0 : expr)
  (Δ1 Δ2 : linT) (t' : type)
  (Hinv : inv_own es h own) (Hti : es !! ti = Some (k e0)) (Hk : ctx k)
  (HΔ : Δ_of own (OThread ti) = Δ1 ∪ Δ2) (HΔd : Δ1 ##ₘ Δ2) (Ht0 : rtyped ∅ Δ1 e0 t')
  (Hplug : ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped ∅ Δ1' e' t' -> rtyped ∅ (Δ1' ∪ Δ2) (k e') UnitT)
  q c p π i y :
  e0 = Send q (Val (ChanV (c,p) π)) i (Val y) ->
  inv (<[ti := k (Val (ChanV (c,p) π))]> es ++ []) (push p (c, π q) (i,y) h).
Proof.
  intros ->. rewrite app_nil_r.
  apply Send_inv in Ht0 as (Δa&Δb&n&tt&r&j&->&Hab&Hta&Htb&->&Ht').
  apply vtyped_val_inv, ChanV_inv in Hta as (σ&σo&->&Hσo&Hσ).
  apply vtyped_val_inv in Htb.
  inv_eq Hσ. match goal with H : SendT _ _ _ _ ≡ _ |- _ => apply send_equiv_inv in H as (tt2&r2&->&Htt2&Hr2) end.
  rewrite relabelT_unfold in Hσo.
  assert (own !! (c,p) = Some (OThread ti, σo)) as Hown.
  { eapply owned_by_ti; [done|]. apply lookup_union_l'. apply lookup_singleton_eq. }
  assert (HbO : ∀ kk σ', Δb !! kk = Some σ' -> own !! kk = Some (OThread ti, σ')).
  { intros kk σ' H. eapply owned_by_ti; [done|]. apply lookup_union_r'; done. }
  assert (Δb !! (c,p) = None) as Hbcp.
  { eapply map_disjoint_Some_l; [done|]. apply lookup_singleton_eq. }
  assert (H2b : Δ2 ##ₘ Δb) by solve_map_disjoint.
  assert (H2cp : Δ2 !! (c,p) = None).
  { eapply map_disjoint_Some_l; [done|]. apply lookup_union_l'. apply lookup_singleton_eq. }
  destruct Hinv as [Hdom Hthr Hval Hchan Hacyc].
  destruct (Hchan c) as (B&σs&Hsb&Hcr&Htr).
  assert (∃ tt3 r3, σs !! p = Some (SendT n (π q) tt3 r3) ∧ tt3 ≡ tt2 ∧ r3 ≡ relabelT π ∘ r2)
    as (tt3&r3&Hσs&Htt3&Hr3).
  { specialize (Htr p). rewrite Hown in Htr. destruct (σs !! p) as [σ'|]; [|done]. simpl in Htr.
    assert (σ' ≡ SendT n (π q) tt2 (relabelT π ∘ r2)) as HH by (etrans; eauto).
    apply send_equiv_inv' in HH as (tt3&r3&->&?&?). eauto. }
  destruct (sbufs_typed_send _ _ Hsb n p (π q) tt3 r3 j Hσs) as [Hpres Hsb'].
  unfold is_present in Hpres.
  destruct (B !! (π q)) as [bs'|] eqn:EB; [|done].
  destruct (bs' !! p) as [l'|] eqn:El'; [|done].
  pose proof (Hcr (π q)) as Hcrq. rewrite EB in Hcrq.
  destruct (h !! (c, π q)) as [bs|] eqn:Eh; [|done]. simpl in Hcrq.
  pose proof (Hcrq p) as Hcrqp. rewrite El' in Hcrqp.
  destruct (bs !! p) as [l|] eqn:El; [|done]. simpl in Hcrqp.
  assert (Hlen2 : length l = @length (nat * type) l') by (destruct Hcrqp; done).
  set (m := length l).
  set (own' := <[(c,p) := (OThread ti, r3 j)]>
     (relabel_own (λ kk o, if decide (is_Some (Δb !! kk)) then OMsg c (π q) p m else o) own)).
  assert (Hown'1 : own' !! (c,p) = Some (OThread ti, r3 j)) by apply lookup_insert_eq.
  assert (Hown'2 : ∀ kk σ', Δb !! kk = Some σ' -> own' !! kk = Some (OMsg c (π q) p m, σ')).
  { intros kk σ' Hkk. subst own'. rewrite lookup_insert_ne; [|intros HH; rewrite <- HH in Hkk; congruence].
    rewrite relabel_own_lookup, (HbO _ _ Hkk). simpl. rewrite decide_True by eauto. done. }
  assert (Hown'3 : ∀ kk, kk ≠ (c,p) -> Δb !! kk = None -> own' !! kk = own !! kk).
  { intros kk Hne Hkk. subst own'. rewrite lookup_insert_ne by congruence.
    rewrite relabel_own_lookup. destruct (own !! kk) as [[o σ']|]; [|done]. simpl.
    rewrite decide_False; [done|]. rewrite Hkk. intros []; done. }
  assert (Hnomsg : ∀ kk σ', own !! kk ≠ Some (OMsg c (π q) p m, σ')).
  { intros kk σ' HH. apply Hval in HH. simpl in HH. unfold msg_at in HH. rewrite Eh, El in HH.
    rewrite lookup_ge_None_2 in HH; [|unfold m in *; lia]. destruct HH; done. }
  (* Δ_of for other owners is unchanged *)
  assert (Hother : ∀ o, o ≠ OThread ti -> o ≠ OMsg c (π q) p m -> Δ_of own' o = Δ_of own o).
  { intros o Ho1 Ho2. apply (Δ_of_unchanged _ _ _ (λ kk, kk = (c,p) ∨ is_Some (Δb !! kk))).
    - intros kk Hkk. apply Hown'3; [naive_solver|]. destruct (Δb !! kk) eqn:E; [|done]. exfalso; eauto.
    - intros kk [->|[σ' Hσ']].
      + split; intros x Hx; [rewrite Hown in Hx|rewrite Hown'1 in Hx]; simplify_eq; done.
      + split; intros x Hx; [rewrite (HbO _ _ Hσ') in Hx|rewrite (Hown'2 _ _ Hσ') in Hx]; simplify_eq; done. }
  assert (HΔti : Δ_of own' (OThread ti) = {[(c,p) := r3 j]} ∪ Δ2).
  { apply map_eq. intros kk. rewrite Δ_of_lookup_eq.
    destruct (decide (kk = (c,p))) as [->|Hne].
    { rewrite Hown'1. simpl. try (rewrite decide_True by done). symmetry. apply lookup_union_l'. apply lookup_singleton_eq. }
    destruct (Δb !! kk) as [σ'|] eqn:Eb.
    { rewrite (Hown'2 _ _ Eb). simpl. try (rewrite decide_False by done). symmetry.
      apply lookup_union_None. rewrite lookup_singleton_ne by congruence. split; [done|].
      eapply map_disjoint_Some_r; [|done]. done. }
    rewrite Hown'3 by done. rewrite <- Δ_of_lookup_eq. rewrite HΔ.
    rewrite !lookup_union. rewrite !lookup_singleton_ne by congruence. rewrite Eb.
    destruct (Δ2 !! kk); done. }
  assert (HΔmsg : Δ_of own' (OMsg c (π q) p m) = Δb).
  { apply map_eq. intros kk. rewrite Δ_of_lookup_eq.
    destruct (decide (kk = (c,p))) as [->|Hne].
    { rewrite Hown'1. simpl. try (rewrite decide_False by done). done. }
    destruct (Δb !! kk) as [σ'|] eqn:Eb.
    { rewrite (Hown'2 _ _ Eb). simpl. try (rewrite decide_True by done). done. }
    rewrite Hown'3 by done. destruct (own !! kk) as [[o σ']|] eqn:E; [|done]. simpl.
    destruct (decide (o = OMsg c (π q) p m)) as [->|]; [|done]. exfalso. eapply Hnomsg; eauto. }
  exists own'. split.
  - (* dom *)
    intros kk. rewrite push_is_Some. rewrite <- Hdom.
    destruct (decide (kk = (c,p))) as [->|Hne].
    { rewrite Hown'1, Hown. split; eauto. }
    destruct (Δb !! kk) as [σ'|] eqn:Eb.
    { rewrite (Hown'2 _ _ Eb), (HbO _ _ Eb). split; eauto. }
    rewrite Hown'3 by done. done.
  - (* threads *)
    intros j' e Hj. rewrite (es_upd_lookup _ _ _ _ _ Hti) in Hj.
    destruct (decide (ti = j')) as [<-|Hne].
    + simplify_eq. rewrite HΔti. apply Hplug; [solve_map_disjoint|].
      constructor; [apply unr_empty|]. apply (ChanV_typed c p π (r j)); [|done].
      rewrite (Hr3 j). simpl. apply relabelT_proper. symmetry. apply Hr2.
    + rewrite Hother; [eauto|congruence|done].
  - (* valid *)
    intros kk o σ' Hkk.
    destruct (decide (kk = (c,p))) as [->|Hne].
    { rewrite Hown'1 in Hkk. simplify_eq. simpl. rewrite (es_upd_lookup _ _ _ _ _ Hti).
      rewrite decide_True; eauto. }
    destruct (Δb !! kk) as [σ''|] eqn:Eb.
    { rewrite (Hown'2 _ _ Eb) in Hkk. simplify_eq. simpl. unfold msg_at.
      rewrite push_lookup, decide_True by done. rewrite Eh. simpl.
      rewrite lookup_alter, decide_True by done. rewrite El. simpl.
      rewrite lookup_app_r by (unfold m in *; lia). replace (m - length l) with 0 by (unfold m in *; lia). eauto. }
    rewrite Hown'3 in Hkk by done. apply Hval in Hkk. destruct o as [j'|c' q' p' m']; simpl in *.
    + rewrite (es_upd_lookup _ _ _ _ _ Hti). destruct (decide _); eauto.
    + destruct Hkk as [x Hx]. eapply msg_at_push in Hx. eauto.
  - (* channels *)
    intros c'. destruct (decide (c = c')) as [<-|Hne].
    + exists (push p (π q) (fin_to_nat j, tt3 j) B), (<[p := r3 j]> σs). split; [done|]. split.
      * intros q'. rewrite push_lookup. rewrite push_lookup.
        destruct (decide ((c, π q) = (c, q'))) as [HH|HH].
        -- simplify_eq. rewrite decide_True by done. rewrite Eh, EB. simpl. intros p'.
           rewrite !lookup_alter. destruct (decide (p = p')) as [<-|Hpp].
           ++ rewrite El, El'. simpl. destruct Hcrqp as [Hlen Hent]. split.
              { rewrite !length_app. simpl. lia. }
              intros m' i1 v1 i2 t2 Hm1 Hm2.
              destruct (decide (m' < m)) as [Hlt|Hge].
              { rewrite lookup_app_l in Hm1 by (unfold m in *; lia). rewrite lookup_app_l in Hm2 by (unfold m in *; lia).
                destruct (Hent m' i1 v1 i2 t2 Hm1 Hm2) as [? ?]. split; [done|].
                rewrite Hother; [done|done|]. intros HH. simplify_eq. lia. }
              rewrite lookup_app_r in Hm1 by (unfold m in *; lia). rewrite lookup_app_r in Hm2 by (unfold m in *; lia).
              assert (m' = m) as -> by (apply lookup_lt_Some in Hm1; simpl in Hm1; unfold m in *; lia).
              replace (m - length l) with 0 in Hm1 by (unfold m in *; lia).
              replace (m - @length (nat * type) l') with 0 in Hm2 by (unfold m in *; lia).
              simpl in Hm1, Hm2. simplify_eq. split; [done|]. rewrite HΔmsg.
              eapply vtyped_iso; [done|]. rewrite (Htt3 j). apply (Htt2 j).
           ++ specialize (Hcrq p'). destruct (bs !! p'), (bs' !! p'); simpl in *; try done.
              eapply entries_typed_ext; [|done]. intros m'. symmetry. apply Hother; [done|].
              try (intros HH; simplify_eq; done).
        -- rewrite decide_False by congruence.
           eapply opt_rel_mono; [|apply Hcr]. intros bs1 bs1' Hp p'. eapply opt_rel_mono; [|apply Hp].
           intros. eapply entries_typed_ext; [|done]. intros m'. symmetry. apply Hother; [done|].
           try (intros HH2; simplify_eq; done).
      * intros q'. destruct (decide (q' = p)) as [->|Hqp].
        { rewrite lookup_insert_eq, Hown'1. simpl. done. }
        rewrite lookup_insert_ne by congruence. specialize (Htr q').
        destruct (decide (Δb !! (c,q') = None)) as [Eb|Eb].
        { rewrite Hown'3 by (try done; congruence). done. }
        destruct (Δb !! (c,q')) as [σ''|] eqn:Eb'; [|done].
        rewrite (Hown'2 _ _ Eb'). rewrite (HbO _ _ Eb') in Htr. done.
    + destruct (Hchan c') as (B'&σs'&Hsb2&Hcr2&Htr2). exists B', σs'. split; [done|]. split.
      * eapply chan_rel_ext; [| |done].
        { intros q'. rewrite push_lookup. rewrite decide_False; [done|]. congruence. }
        intros q' p' m'. symmetry. apply Hother; [done|]. try (intros HH; simplify_eq; done).
      * eapply types_rel_ext; [|done]. intros q'.
        destruct (Δb !! (c',q')) as [σ''|] eqn:Eb'.
        { rewrite (Hown'2 _ _ Eb'), (HbO _ _ Eb'). done. }
        rewrite Hown'3; [done| |done]. congruence.
  - (* acyclic *)
    eapply (acyclic_move_own own own' (Thread ti) (elements (dom Δb)) (λ _, Chan c) (c,p)); [done| | | |].
    + rewrite elem_of_elements, elem_of_dom. rewrite Hbcp. intros []; done.
    + intros kk Hkk. apply elem_of_elements, elem_of_dom in Hkk as [σ' Hσ']. eexists; split; [apply HbO; eauto|]. done.
    + left. eexists. split; [apply Hown|]. split; [done|]. intros. done.
    + intros kk. destruct (decide (kk ∈ elements (dom Δb))) as [Hin|Hnin].
      * apply elem_of_elements, elem_of_dom in Hin as [σ' Hσ']. rewrite (Hown'2 _ _ Hσ'). done.
      * assert (Δb !! kk = None) as Eb.
        { destruct (Δb !! kk) eqn:E; [|done]. exfalso. apply Hnin. apply elem_of_elements, elem_of_dom. eauto. }
        destruct (decide (kk = (c,p))) as [->|Hne].
        { rewrite Hown'1, Hown. done. }
        rewrite Hown'3 by done. done.
Qed.
End M_I3.
Import M_I3.

Module M_I4.

Definition shift_owner (c : session) (q p : participant) (ti : nat) (o : owner) : owner :=
  match o with
  | OMsg c' q' p' m' =>
    if decide (c' = c ∧ q' = q ∧ p' = p) then
      match m' with 0 => OThread ti | S m'' => OMsg c' q' p' m'' end
    else o
  | _ => o
  end.

Lemma shift_owner_0 c q p ti : shift_owner c q p ti (OMsg c q p 0) = OThread ti.
Proof. unfold shift_owner. rewrite decide_True by done. done. Qed.

Lemma obj_of_shift c q p ti o : o ≠ OMsg c q p 0 -> obj_of (shift_owner c q p ti o) = obj_of o.
Proof.
  intros Hne. destruct o as [|c' q' p' m']; simpl; [done|].
  destruct (decide _) as [(->&->&->)|]; [|done]. destruct m'; [done|]. done.
Qed.

Lemma pres_recv (es : list expr) (h : hT) (own : ownT) (ti : nat) (k : expr -> expr) (e0 : expr)
  (Δ1 Δ2 : linT) (t' : type)
  (Hinv : inv_own es h own) (Hti : es !! ti = Some (k e0)) (Hk : ctx k)
  (HΔ : Δ_of own (OThread ti) = Δ1 ∪ Δ2) (HΔd : Δ1 ##ₘ Δ2) (Ht0 : rtyped ∅ Δ1 e0 t')
  (Hplug : ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped ∅ Δ1' e' t' -> rtyped ∅ (Δ1' ∪ Δ2) (k e') UnitT)
  (p0 : participant) (c : session) (q : participant) (π : participant -> participant) (i : nat) (y : val) (h' : hT) :
  e0 = Recv p0 (Val (ChanV (c,q) π)) ->
  pop (π p0) (c,q) h = Some ((i,y), h') ->
  inv (<[ti := k (Val (InjNV i (PairV (ChanV (c,q) π) y)))]> es ++ []) h'.
Proof.
  intros -> Hpop. rewrite app_nil_r.
  apply Recv_inv in Ht0 as (n&tt&r&Hta&Ht').
  apply vtyped_val_inv, ChanV_inv in Hta as (σ&σo&->&Hσo&Hσ).
  inv_eq Hσ. match goal with H : RecvT _ _ _ _ ≡ _ |- _ => apply recv_equiv_inv in H as (tt2&r2&->&Htt2&Hr2) end.
  rewrite relabelT_unfold in Hσo.
  assert (own !! (c,q) = Some (OThread ti, σo)) as Hown.
  { eapply owned_by_ti; [done|]. apply lookup_singleton_eq. }
  assert (H2cq : Δ2 !! (c,q) = None).
  { eapply map_disjoint_Some_l; [done|]. apply lookup_singleton_eq. }
  destruct Hinv as [Hdom Hthr Hval Hchan Hacyc].
  destruct (Hchan c) as (B&σs&Hsb&Hcr&Htr).
  assert (∃ tt3 r3, σs !! q = Some (RecvT n (π p0) tt3 r3) ∧ tt3 ≡ tt2 ∧ r3 ≡ relabelT π ∘ r2)
    as (tt3&r3&Hσs&Htt3&Hr3).
  { specialize (Htr q). rewrite Hown in Htr. destruct (σs !! q) as [σ'|]; [|done]. simpl in Htr.
    assert (σ' ≡ RecvT n (π p0) tt2 (relabelT π ∘ r2)) as HH by (etrans; eauto).
    apply recv_equiv_inv' in HH as (tt3&r3&->&?&?). eauto. }
  apply pop_Some in Hpop as (bs&l&Eh&El&->).
  pose proof (Hcr q) as Hcrq. rewrite Eh in Hcrq.
  destruct (B !! q) as [bs'|] eqn:EB; [|done]. simpl in Hcrq.
  pose proof (Hcrq (π p0)) as Hcrqp. rewrite El in Hcrqp.
  destruct (bs' !! (π p0)) as [l''|] eqn:El''; [|done]. simpl in Hcrqp.
  destruct Hcrqp as [Hlen Hent].
  destruct l'' as [|[i' tm] l']; [simpl in Hlen; lia|].
  destruct (Hent 0 i y i' tm eq_refl eq_refl) as [<- Hy].
  assert (Hlen2 : length l = @length (nat * type) l') by (simpl in Hlen; injection Hlen as Hlen'; exact Hlen').
  assert (pop (π p0) q B = Some ((i, tm), <[q := <[π p0 := l']> bs']> B)) as HpopB.
  { apply pop_Some'. eauto. }
  destruct (sbufs_typed_recv _ _ Hsb _ n (π p0) q tm i tt3 r3 Hσs HpopB) as (j'&->&->&Hsb').
  set (Δm := Δ_of own (OMsg c q (π p0) 0)).
  set (own' := <[(c,q) := (OThread ti, r3 j')]> (relabel_own (λ _ o, shift_owner c q (π p0) ti o) own)).
  assert (Hown'1 : own' !! (c,q) = Some (OThread ti, r3 j')) by apply lookup_insert_eq.
  assert (Hown'2 : ∀ kk, kk ≠ (c,q) -> own' !! kk = (λ x, (shift_owner c q (π p0) ti x.1, x.2)) <$> own !! kk).
  { intros kk Hne. subst own'. rewrite lookup_insert_ne by congruence. apply relabel_own_lookup. }
  assert (HmO : ∀ kk σ', Δm !! kk = Some σ' -> own !! kk = Some (OMsg c q (π p0) 0, σ')).
  { intros kk σ' H. apply Δ_of_lookup. done. }
  assert (Hmcq : Δm !! (c,q) = None).
  { apply Δ_of_lookup_None. intros σ' HH. congruence. }
  assert (H2m : Δ2 ##ₘ Δm).
  { apply map_disjoint_spec. intros kk x1 x2 H1 H2. apply HmO in H2.
    assert (own !! kk = Some (OThread ti, x1)) by (eapply owned_by_ti; [rewrite map_union_comm in HΔ; [apply HΔ|done]|done]).
    congruence. }
  (* Δ_of for unrelated owners *)
  assert (Hother : ∀ o, o ≠ OThread ti -> (∀ m, o ≠ OMsg c q (π p0) m) -> Δ_of own' o = Δ_of own o).
  { intros o Ho1 Ho2. apply (Δ_of_unchanged _ _ _ (λ kk, kk = (c,q) ∨ ∃ m σ', own !! kk = Some (OMsg c q (π p0) m, σ'))).
    - intros kk Hkk. rewrite Hown'2 by naive_solver. destruct (own !! kk) as [[o' σ']|] eqn:E; [|done]. simpl.
      destruct o' as [|c' q' p' m']; [done|]. simpl. destruct (decide _) as [(->&->&->)|]; [|done].
      exfalso. apply Hkk. eauto.
    - intros kk [->|(m&σ'&Hm)].
      + split; intros x Hx; [rewrite Hown in Hx|rewrite Hown'1 in Hx]; simplify_eq; done.
      + split; intros x Hx.
        * rewrite Hm in Hx. simplify_eq. simpl. intros HH. apply (Ho2 m). done.
        * rewrite Hown'2 in Hx by congruence. rewrite Hm in Hx. simpl in Hx. injection Hx as <-. simpl.
          rewrite decide_True by done. destruct m; [done|]. intros HH. apply (Ho2 m). done. }
  assert (Hshift : ∀ m, Δ_of own' (OMsg c q (π p0) m) = Δ_of own (OMsg c q (π p0) (S m))).
  { intros m. apply map_eq. intros kk. rewrite !Δ_of_lookup_eq.
    destruct (decide (kk = (c,q))) as [->|Hne].
    { rewrite Hown'1, Hown. simpl. done. }
    rewrite Hown'2 by done. destruct (own !! kk) as [[o' σ']|]; [|done]. simpl.
    destruct o' as [j|c' q' p' m']; simpl.
    { try (destruct (decide _)); done. }
    destruct (decide (c' = c ∧ q' = q ∧ p' = π p0)) as [(->&->&->)|Hn].
    - destruct m' as [|m']; simpl.
      + repeat case_decide; simplify_eq; done.
      + repeat case_decide; simplify_eq; done.
    - repeat case_decide; simplify_eq; try done; naive_solver. }
  assert (HΔti : Δ_of own' (OThread ti) = ({[(c,q) := r3 j']} ∪ Δm) ∪ Δ2).
  { apply map_eq. intros kk. rewrite Δ_of_lookup_eq.
    destruct (decide (kk = (c,q))) as [->|Hne].
    { rewrite Hown'1. simpl. rewrite decide_True by done. symmetry.
      apply lookup_union_l'. apply lookup_union_l'. apply lookup_singleton_eq. }
    rewrite Hown'2 by done. rewrite !lookup_union. rewrite lookup_singleton_ne by congruence.
    destruct (own !! kk) as [[o' σ']|] eqn:E; simpl.
    - destruct (decide (o' = OMsg c q (π p0) 0)) as [->|Ho'].
      + rewrite shift_owner_0. rewrite decide_True by done. simpl. assert (Δm !! kk = Some σ') as -> by (apply Δ_of_lookup; done).
        assert (Δ2 !! kk = None) as -> by (eapply map_disjoint_Some_r; [apply H2m|]; apply Δ_of_lookup; done).
        done.
      + assert (Δm !! kk = None) as ->.
        { apply Δ_of_lookup_None. intros σ'' HH. congruence. }
        assert (shift_owner c q (π p0) ti o' = OThread ti <-> o' = OThread ti) as Hiff.
        { destruct o' as [|c' q' p' m']; simpl; [done|]. destruct (decide _) as [(->&->&->)|]; [|done].
          destruct m'; [done|]. split; intros; simplify_eq. }
        destruct (decide (shift_owner c q (π p0) ti o' = OThread ti)) as [Hs|Hs].
        * apply Hiff in Hs. subst o'. assert (Δ_of own (OThread ti) !! kk = Some σ') as HH by (apply Δ_of_lookup; done).
          rewrite HΔ, lookup_union, lookup_singleton_ne in HH by congruence. simpl.
          destruct (Δ2 !! kk); simpl in HH; simplify_eq; done.
        * assert (o' ≠ OThread ti) as Ho2 by naive_solver.
          assert (Δ2 !! kk = None) as ->; [|done].
          destruct (Δ2 !! kk) eqn:E2; [|done]. exfalso.
          assert (Δ_of own (OThread ti) !! kk = Some s) as HH by (rewrite HΔ; apply lookup_union_r'; done).
          apply Δ_of_lookup in HH. congruence.
    - assert (Δm !! kk = None) as -> by (apply Δ_of_lookup_None; intros ? HH; congruence).
      assert (Δ2 !! kk = None) as ->; [|done].
      destruct (Δ2 !! kk) eqn:E2; [|done]. exfalso.
      assert (Δ_of own (OThread ti) !! kk = Some s) as HH by (rewrite HΔ; apply lookup_union_r'; done).
      apply Δ_of_lookup in HH. congruence. }
  assert (Hm_cq : {[(c,q) := r3 j']} ##ₘ Δm).
  { apply map_disjoint_spec. intros kk x1 x2 H1 H2. rewrite lookup_singleton in H1.
    destruct (decide _) as [<-|]; [|done]. congruence. }
  exists own'. split.
  - (* dom *)
    intros kk. assert (is_Some (h !! kk) <-> is_Some (<[(c, q):=<[π p0:=l]> bs]> h !! kk)) as <-.
    { rewrite lookup_insert. destruct (decide _) as [<-|]; [|done]. rewrite Eh. split; eauto. }
    rewrite <- Hdom. destruct (decide (kk = (c,q))) as [->|Hne].
    { rewrite Hown'1, Hown. split; eauto. }
    rewrite Hown'2 by done. destruct (own !! kk); simpl; split; intros []; eauto; done.
  - (* threads *)
    intros j e Hj. rewrite (es_upd_lookup _ _ _ _ _ Hti) in Hj.
    destruct (decide (ti = j)) as [<-|Hne].
    + simplify_eq. rewrite HΔti. apply Hplug; [solve_map_disjoint|].
      constructor; [apply unr_empty|].
      eapply (InjNV_typed _ n (λ j, PairT (ChanT (r j)) (tt j)) j'); [|done].
      econstructor; [done| | |reflexivity].
      * apply (ChanV_typed c q π (r j')); [|reflexivity].
        rewrite (Hr3 j'). simpl. apply relabelT_proper. symmetry. apply Hr2.
      * eapply vtyped_iso; [apply Hy|]. rewrite (Htt3 j'). symmetry. apply (Htt2 j').
    + rewrite Hother; [eauto|congruence|done].
  - (* valid *)
    intros kk o σ' Hkk.
    destruct (decide (kk = (c,q))) as [->|Hne].
    { rewrite Hown'1 in Hkk. simplify_eq. simpl. rewrite (es_upd_lookup _ _ _ _ _ Hti).
      rewrite decide_True; eauto. }
    rewrite Hown'2 in Hkk by done. destruct (own !! kk) as [[o0 σ0]|] eqn:E; [|done]. simpl in Hkk. simplify_eq.
    pose proof (Hval _ _ _ E) as Hv0.
    destruct o0 as [j|c' q' p' m']; simpl in *.
    + rewrite (es_upd_lookup _ _ _ _ _ Hti). destruct (decide _); eauto.
    + destruct (decide (c' = c ∧ q' = q ∧ p' = π p0)) as [(->&->&->)|Hn].
      * destruct m' as [|m']; simpl.
        -- rewrite (es_upd_lookup _ _ _ _ _ Hti). rewrite decide_True; eauto.
        -- unfold msg_at in *. rewrite Eh, El in Hv0. simpl in Hv0.
           rewrite lookup_insert_eq, lookup_insert_eq. done.
      * simpl. unfold msg_at in *. rewrite lookup_insert.
        destruct (decide ((c,q) = (c',q'))) as [HH|HH]; [|done]. simplify_eq.
        rewrite Eh in Hv0. rewrite lookup_insert. destruct (decide (π p0 = p')) as [<-|]; [naive_solver|done].
  - (* channels *)
    intros c'. destruct (decide (c = c')) as [<-|Hne].
    + exists (<[q := <[π p0 := l']> bs']> B), (<[q := r3 j']> σs). split; [done|]. split.
      * intros q'. rewrite !lookup_insert. destruct (decide ((c,q) = (c,q'))) as [HH|HH].
        -- simplify_eq. rewrite decide_True by done. simpl. intros p'.
           rewrite !lookup_insert. destruct (decide (π p0 = p')) as [<-|Hpp].
           ++ try (rewrite decide_True by done). simpl. split; [exact Hlen2|].
              intros m i1 v1 i2 t2 Hm1 Hm2. rewrite Hshift.
              apply (Hent (S m)); done.
           ++ try (rewrite decide_False by done). specialize (Hcrq p'). destruct (bs !! p'), (bs' !! p'); simpl in *; try done.
              eapply entries_typed_ext; [|done]. intros m'. symmetry. apply Hother; [done|].
              try (intros m'' HH; simplify_eq; done).
        -- rewrite decide_False by congruence.
           eapply opt_rel_mono; [|apply Hcr]. intros bs1 bs1' Hp p'. eapply opt_rel_mono; [|apply Hp].
           intros. eapply entries_typed_ext; [|done]. intros m'. symmetry. apply Hother; [done|].
           try (intros m'' HH2; simplify_eq; done).
      * intros q'. destruct (decide (q' = q)) as [->|Hqq].
        { rewrite lookup_insert_eq, Hown'1. simpl. done. }
        rewrite lookup_insert_ne by congruence. specialize (Htr q').
        rewrite Hown'2 by congruence. destruct (σs !! q'), (own !! (c,q')); done.
    + destruct (Hchan c') as (B'&σs'&Hsb2&Hcr2&Htr2). exists B', σs'. split; [done|]. split.
      * eapply chan_rel_ext; [| |done].
        { intros q'. rewrite lookup_insert. rewrite decide_False; [done|]. congruence. }
        intros q' p' m'. symmetry. apply Hother; [done|]. try (intros m'' HH; simplify_eq; done).
      * eapply types_rel_ext; [|done]. intros q'.
        rewrite Hown'2 by congruence. destruct (own !! (c',q')); done.
  - (* acyclic *)
    eapply (acyclic_move_own own own' (Chan c) (elements (dom Δm)) (λ _, Thread ti) (c,q)); [done| | | |].
    + rewrite elem_of_elements, elem_of_dom. rewrite Hmcq. intros []; done.
    + intros kk Hkk. apply elem_of_elements, elem_of_dom in Hkk as [σ' Hσ']. eexists; split; [apply HmO; eauto|]. done.
    + right. eexists. split; [apply Hown|]. split; [done|]. intros. done.
    + intros kk. destruct (decide (kk ∈ elements (dom Δm))) as [Hin|Hnin].
      * apply elem_of_elements, elem_of_dom in Hin as [σ' Hσ'].
        assert (kk ≠ (c,q)) by (intros ->; congruence).
        rewrite Hown'2 by done. rewrite (HmO _ _ Hσ'). simpl. rewrite decide_True by done. done.
      * assert (Δm !! kk = None) as Em.
        { destruct (Δm !! kk) eqn:E; [|done]. exfalso. apply Hnin. apply elem_of_elements, elem_of_dom. eauto. }
        destruct (decide (kk = (c,q))) as [->|Hne].
        { rewrite Hown'1, Hown. done. }
        rewrite Hown'2 by done. destruct (own !! kk) as [[o0 σ0]|] eqn:E; [|done]. simpl.
        rewrite obj_of_shift; [done|]. intros ->. apply Δ_of_lookup in E. unfold Δm in Em. congruence.
Qed.
End M_I4.
Import M_I4.

Module M_I5.

Definition jof (n : nat) (fΔ : fin n -> linT) (kk : session * participant) : option (fin n) :=
  match list_find (λ j, is_Some (fΔ j !! kk)) (enum (fin n)) with
  | Some (_, j) => Some j
  | None => None
  end.

Lemma jof_Some n fΔ kk j : jof n fΔ kk = Some j -> is_Some (fΔ j !! kk).
Proof.
  unfold jof. destruct (list_find _ _) as [[i j']|] eqn:E; [|done]. intros HH. simplify_eq.
  apply list_find_Some in E as (_&HP&_). done.
Qed.

Lemma jof_spec n fΔ kk j σ : (∀ p q, p ≠ q -> fΔ p ##ₘ fΔ q) -> fΔ j !! kk = Some σ -> jof n fΔ kk = Some j.
Proof.
  intros Hd Hj. destruct (jof n fΔ kk) as [j'|] eqn:E.
  - apply jof_Some in E as [σ' Hσ']. destruct (decide (j = j')) as [->|Hne]; [done|].
    exfalso. eapply map_disjoint_spec; [apply (Hd j j' Hne)|..]; eauto.
  - unfold jof in E. destruct (list_find _ _) as [[i j']|] eqn:E'; [done|].
    exfalso. destruct (list_find_elem_of (λ j, is_Some (fΔ j !! kk)) (enum (fin n)) j) as [x Hx].
    + apply elem_of_enum.
    + eauto.
    + congruence.
Qed.

Definition newT (ti L : nat) (q : nat) : owner :=
  match q with 0 => OThread ti | S j => OThread (L + j) end.

Lemma init_threads_lookup c n fv m :
  init_threads c n fv !! m = match decide (m < n) with
    | left H => Some (App (Val (fv (nat_to_fin H))) (Val (ChanV (c, S m) id)))
    | right _ => None end.
Proof.
  unfold init_threads. rewrite fin_list_lookup. destruct (decide (m < n)); [|done].
  rewrite fin_to_nat_to_fin. done.
Qed.

Lemma pres_spawn (es : list expr) (h : hT) (own : ownT) (ti : nat) (k : expr -> expr) (e0 : expr)
  (Δ1 Δ2 : linT) (t' : type)
  (Hinv : inv_own es h own) (Hti : es !! ti = Some (k e0)) (Hk : ctx k)
  (HΔ : Δ_of own (OThread ti) = Δ1 ∪ Δ2) (HΔd : Δ1 ##ₘ Δ2) (Ht0 : rtyped ∅ Δ1 e0 t')
  (Hplug : ∀ e' Δ1', Δ1' ##ₘ Δ2 -> rtyped ∅ Δ1' e' t' -> rtyped ∅ (Δ1' ∪ Δ2) (k e') UnitT)
  (n : nat) (f : fin n -> expr) (fv : fin n -> val) (c : session) :
  e0 = Spawn n f ->
  (∀ p, h !! (c,p) = None) ->
  (∀ p, f p = Val (fv p)) ->
  inv (<[ti := k (Val (ChanV (c,0) id))]> es ++ init_threads c n fv)
      (gmap_unslice (init_chans (S n)) c ∪ h).
Proof.
  intros -> Hfresh Hfv.
  inversion Ht0 as [ | | | | | | | | | | | | | | | | | n' Γ fΓ Δ fΔ f' σs t0 Hcons Hdu Hfs Hfp Ht' | | ]; subst.
  simpl_existT. subst.
  pose proof (disj_union_empty _ _ Hdu) as HfΓ.
  assert (Hfvt : ∀ j, vtyped (fΔ j) (fv j) (FunT (ChanT (σs (FS j))) UnitT)).
  { intros j. specialize (Hfp j). rewrite HfΓ, Hfv in Hfp. apply vtyped_val_inv in Hfp. done. }
  destruct Hfs as [HfΔd HfΔu].
  destruct Hinv as [Hdom Hthr Hval Hchan Hacyc].
  remember (length es) as L eqn:HL.
  assert (HtiL : ti < L) by (apply lookup_lt_Some in Hti; lia).
  assert (Hfo : ∀ q, own !! (c,q) = None).
  { intros q. destruct (own !! (c,q)) eqn:E; [|done]. exfalso.
    assert (is_Some (h !! (c,q))) as [? HH] by (apply Hdom; eauto). rewrite Hfresh in HH. done. }
  assert (Hfm : ∀ kk σ q p m, own !! kk ≠ Some (OMsg c q p m, σ)).
  { intros kk σ q p m HH. apply Hval in HH. simpl in HH. unfold msg_at in HH. rewrite Hfresh in HH.
    destruct HH; done. }
  assert (Hft : ∀ kk σ j, own !! kk = Some (OThread j, σ) -> j < L).
  { intros kk σ j HH. apply Hval in HH. simpl in HH. destruct HH as [? HH]. apply lookup_lt_Some in HH. lia. }
  assert (H1O : ∀ kk σ, Δ1 !! kk = Some σ -> own !! kk = Some (OThread ti, σ)).
  { intros kk σ HH. eapply owned_by_ti; [done|done]. }
  set (F := λ (kk : session * participant) (o : owner),
         match jof n fΔ kk with Some j => OThread (L + fin_to_nat j) | None => o end).
  set (new := gmap_unslice (fin_gmap (S n) (λ q, (newT ti L (fin_to_nat q), σs q))) c : ownT).
  set (own' := new ∪ relabel_own F own).
  assert (Hnew_c : ∀ q, own' !! (c,q) = (λ x, (newT ti L q, x)) <$> fin_gmap (S n) σs !! q).
  { intros q. subst own'. rewrite lookup_union. subst new. rewrite gmap_unslice_lookup, decide_True by done.
    rewrite relabel_own_lookup, Hfo. rewrite !fin_gmap_lookup. destruct (decide _) as [Hq|]; [|done].
    simpl. rewrite fin_to_nat_to_fin. done. }
  assert (Hnew_o : ∀ kk, kk.1 ≠ c -> own' !! kk = (λ x, (F kk x.1, x.2)) <$> own !! kk).
  { intros [c' q] Hc. subst own'. rewrite lookup_union. subst new. rewrite gmap_unslice_lookup, decide_False by done.
    rewrite relabel_own_lookup. simpl. destruct (own !! (c',q)); done. }
  assert (HfΔ1 : ∀ j kk σ, fΔ j !! kk = Some σ -> Δ1 !! kk = Some σ).
  { intros j kk σ H. apply HfΔu. eauto. }
  assert (Hjof_None : ∀ kk, jof n fΔ kk = None -> Δ1 !! kk = None).
  { intros kk Hj. destruct (Δ1 !! kk) eqn:E; [|done]. apply HfΔu in E as [j Hj'].
    rewrite (jof_spec _ _ _ _ _ HfΔd Hj') in Hj. done. }
  assert (H1c : ∀ q, Δ1 !! (c,q) = None).
  { intros q. destruct (Δ1 !! (c,q)) eqn:E; [|done]. apply H1O in E. rewrite Hfo in E. done. }
  assert (H2O : ∀ kk σ, Δ2 !! kk = Some σ -> own !! kk = Some (OThread ti, σ)).
  { intros kk σ HH. apply Δ_of_lookup. rewrite HΔ. apply lookup_union_r'; done. }
  assert (H2c : ∀ q, Δ2 !! (c,q) = None).
  { intros q. destruct (Δ2 !! (c,q)) eqn:E; [|done]. apply H2O in E. rewrite Hfo in E. done. }
  assert (HF_ne : ∀ kk o, F kk o = OThread ti -> o = OThread ti ∧ jof n fΔ kk = None).
  { intros kk o. subst F. simpl. destruct (jof n fΔ kk); [intros HH; simplify_eq; lia|done]. }
  assert (Hnt0 : newT ti L 0 = OThread ti) by done.
  assert (HntS : ∀ j, newT ti L (S j) = OThread (L + j)) by done.
  assert (Hσ0 : ∀ H : 0 < S n, σs (nat_to_fin H) = σs 0%fin) by done.
  assert (HσS : ∀ (j : fin n) (H : S j < S n), σs (nat_to_fin H) = σs (FS j)).
  { intros j H. simpl. f_equal. f_equal. apply nat_to_fin_to_nat. }
  assert (HΔti : Δ_of own' (OThread ti) = {[(c,0) := σs 0%fin]} ∪ Δ2).
  { apply map_eq. intros [c' q]. rewrite Δ_of_lookup_eq. destruct (decide (c' = c)) as [->|Hc].
    - rewrite Hnew_c, lookup_union, (H2c q). rewrite fin_gmap_lookup.
      destruct (decide (q < S n)) as [Hq|Hq]; simpl.
      + destruct q as [|q].
        * rewrite decide_True by done. rewrite lookup_singleton_eq. done.
        * rewrite decide_False by (simpl; intros HH; simplify_eq; lia).
          rewrite lookup_singleton_ne by congruence. done.
      + rewrite lookup_singleton_ne; [done|]. intros HH. simplify_eq. lia.
    - rewrite Hnew_o by done. rewrite lookup_union, lookup_singleton_ne by congruence.
      destruct (own !! (c',q)) as [[o σ]|] eqn:E; simpl.
      + destruct (decide (F (c',q) o = OThread ti)) as [HH|HH].
        * apply HF_ne in HH as [-> Hj]. apply Hjof_None in Hj.
          assert (Δ_of own (OThread ti) !! (c',q) = Some σ) as HH by (apply Δ_of_lookup; done).
          rewrite HΔ, lookup_union, Hj in HH. simpl. destruct (Δ2 !! (c',q)); simpl in *; done.
        * destruct (Δ2 !! (c',q)) eqn:E2; [|done]. exfalso. pose proof (H2O _ _ E2) as E2'. rewrite E in E2'. simplify_eq.
          apply HH. subst F. simpl. destruct (jof n fΔ (c',q)) as [j|] eqn:Ej; [|done].
          exfalso. apply jof_Some in Ej as [σ' Hσ']. apply HfΔ1 in Hσ'.
          assert (Δ2 !! (c',q) = None) as HN by (eapply map_disjoint_Some_l; [apply HΔd|apply Hσ']). congruence.
      + destruct (Δ2 !! (c',q)) eqn:E2; [|done]. apply H2O in E2. congruence. }
  assert (HΔnew : ∀ j : fin n, Δ_of own' (OThread (L + fin_to_nat j)) = fΔ j ∪ {[(c, S (fin_to_nat j)) := σs (FS j)]}).
  { intros j. apply map_eq. intros [c' q]. rewrite Δ_of_lookup_eq. destruct (decide (c' = c)) as [->|Hc].
    - rewrite Hnew_c, lookup_union.
      assert (fΔ j !! (c,q) = None) as ->.
      { destruct (fΔ j !! (c,q)) eqn:E; [|done]. apply HfΔ1 in E. rewrite H1c in E. done. }
      rewrite fin_gmap_lookup. destruct (decide (q < S n)) as [Hq|Hq]; simpl.
      + destruct q as [|q].
        * rewrite decide_False by (simpl; intros HH; simplify_eq; lia).
          rewrite lookup_singleton_ne by congruence. done.
        * destruct (decide (q = fin_to_nat j)) as [->|Hqj].
          -- rewrite decide_True by done. rewrite lookup_singleton_eq. rewrite HσS. done.
          -- rewrite decide_False by (simpl; intros HH; simplify_eq; lia).
             rewrite lookup_singleton_ne by congruence. done.
      + rewrite lookup_singleton_ne; [done|]. intros HH. simplify_eq. pose proof (fin_to_nat_lt j). lia.
    - rewrite Hnew_o by done. rewrite lookup_union, (lookup_singleton_ne _ (c',q)) by congruence.
      destruct (own !! (c',q)) as [[o σ]|] eqn:E; simpl.
      + subst F. simpl. destruct (jof n fΔ (c',q)) as [j'|] eqn:Ej.
        * destruct (decide (j' = j)) as [->|Hjj].
          -- rewrite decide_True by done. apply jof_Some in Ej as [σ' Hσ'].
             rewrite Hσ'. pose proof (HfΔ1 _ _ _ Hσ') as HH. apply H1O in HH. rewrite E in HH. simplify_eq. done.
          -- rewrite decide_False by (intros HH; simplify_eq; apply Hjj; apply fin_to_nat_inj; lia).
             destruct (fΔ j !! (c',q)) eqn:E'; [|done]. apply (jof_spec _ _ _ _ _ HfΔd) in E'. congruence.
        * destruct (decide (o = OThread (L + fin_to_nat j))) as [->|]; [apply Hft in E; lia|].
          destruct (fΔ j !! (c',q)) eqn:E'; [|done]. apply (jof_spec _ _ _ _ _ HfΔd) in E'. congruence.
      + destruct (fΔ j !! (c',q)) eqn:E'; [|done]. apply HfΔ1, H1O in E'. congruence. }
  assert (Hother : ∀ o, o ≠ OThread ti -> (∀ j, j < n -> o ≠ OThread (L + j)) -> Δ_of own' o = Δ_of own o).
  { intros o Ho1 Ho2. apply (Δ_of_unchanged _ _ _ (λ kk, kk.1 = c ∨ is_Some (Δ1 !! kk))).
    - intros [c' q] Hkk. rewrite Hnew_o by naive_solver. destruct (own !! (c',q)) as [[o' σ']|]; [|done]. simpl.
      subst F. simpl. destruct (jof n fΔ (c',q)) as [j|] eqn:Ej; [|done].
      exfalso. apply Hkk. right. apply jof_Some in Ej as [σ'' Hσ'']. eauto.
    - intros [c' q] [Hkk|[σ' Hσ']]; try simpl in Hkk.
      + subst c'. split; intros x Hx; [rewrite Hfo in Hx; done|].
        rewrite Hnew_c in Hx. rewrite fin_gmap_lookup in Hx. destruct (decide (q < S n)); [|done].
        simpl in Hx. simplify_eq. simpl. destruct q; [simpl; intros HH; congruence|]. simpl. intros HH. apply (Ho2 q); [lia|]. congruence.
      + assert (c' ≠ c) by (intros ->; rewrite H1c in Hσ'; done).
        split; intros x Hx.
        * rewrite (H1O _ _ Hσ') in Hx. simplify_eq. done.
        * rewrite Hnew_o in Hx by done. rewrite (H1O _ _ Hσ') in Hx. simpl in Hx. simplify_eq. simpl.
          subst F. simpl. destruct (jof n fΔ (c',q)) as [j|] eqn:Ej.
          -- intros HH. apply (Ho2 (fin_to_nat j)); [apply fin_to_nat_lt|]. congruence.
          -- apply Hjof_None in Ej. congruence. }
  assert (Hh'c : ∀ q, (gmap_unslice (init_chans (S n)) c ∪ h) !! (c,q) =
                      (init_chans (S n) : bufsT participant participant (nat * val)) !! q).
  { intros q. rewrite lookup_union, gmap_unslice_lookup, decide_True, Hfresh by done.
    rewrite !init_chans_lookup. destruct (decide (q < S n)); done. }
  assert (Hh'o : ∀ c' q, c' ≠ c -> (gmap_unslice (init_chans (S n)) c ∪ h) !! (c',q) = h !! (c',q)).
  { intros c' q Hc. rewrite lookup_union, gmap_unslice_lookup, decide_False by congruence.
    destruct (h !! (c',q)); done. }
  assert (HlenL : length (<[ti:=k (Val (ChanV (c, 0) id))]> es) = L) by (rewrite length_insert; lia).
  exists own'. split.
  - (* dom *)
    intros [c' q]. destruct (decide (c' = c)) as [->|Hc].
    + rewrite Hnew_c, Hh'c, init_chans_lookup, fin_gmap_lookup.
      destruct (decide (q < S n)); simpl; [|split; intros []; done].
      split; eauto.
    + rewrite Hnew_o, Hh'o by done. rewrite <- Hdom. destruct (own !! (c',q)); simpl; split; intros []; eauto; done.
  - (* threads *)
    intros j e Hj. destruct (decide (j < L)) as [HjL|HjL].
    + rewrite lookup_app_l in Hj by lia. rewrite (es_upd_lookup _ _ _ _ _ Hti) in Hj.
      destruct (decide (ti = j)) as [<-|Hne].
      * simplify_eq. rewrite HΔti. apply Hplug.
        { apply map_disjoint_spec. intros kk x1 x2 H1 H2. rewrite lookup_singleton in H1.
          destruct (decide _) as [<-|]; [|done]. rewrite H2c in H2. done. }
        constructor; [apply unr_empty|]. apply (ChanV_typed c 0 id (σs 0%fin)); [|done].
        symmetry. apply relabelT_id.
      * rewrite Hother; [eauto|congruence|]. intros m Hm HH. injection HH. lia.
    + rewrite lookup_app_r in Hj by lia. rewrite HlenL in Hj. rewrite init_threads_lookup in Hj.
      destruct (decide (j - L < n)) as [Hm|Hm]; [|done]. injection Hj as <-.
      set (jf := nat_to_fin Hm). assert (Hjf : fin_to_nat jf = j - L) by (subst jf; apply fin_to_nat_to_fin).
      replace (OThread j) with (OThread (L + fin_to_nat jf)) by (f_equal; lia).
      replace (S (j - L)) with (S (fin_to_nat jf)) by lia.
      rewrite HΔnew.
      apply rt_env_eu. eapply App_rtyped.
      * apply disj_empty.
      * apply map_disjoint_spec. intros kk x1 x2 H1 H2. rewrite lookup_singleton in H2.
        destruct (decide _) as [<-|]; [|done]. apply HfΔ1 in H1. rewrite H1c in H1. done.
      * constructor; [apply unr_empty|]. apply Hfvt.
      * constructor; [apply unr_empty|]. apply (ChanV_typed c _ id (σs (FS jf))); [|reflexivity].
        symmetry. apply relabelT_id.
  - (* valid *)
    intros [c' q] o σ Hkk. destruct (decide (c' = c)) as [->|Hc].
    + rewrite Hnew_c, fin_gmap_lookup in Hkk. destruct (decide (q < S n)) as [Hq|Hq]; [|done].
      simpl in Hkk. injection Hkk as <- _. destruct q as [|m]; simpl.
      * rewrite lookup_app_l by lia. rewrite (es_upd_lookup _ _ _ _ _ Hti). rewrite decide_True; eauto.
      * rewrite lookup_app_r by lia. rewrite HlenL. replace (L + m - L) with m by lia.
        rewrite init_threads_lookup. destruct (decide (m < n)); [eauto|lia].
    + rewrite Hnew_o in Hkk by done. destruct (own !! (c',q)) as [[o0 σ0]|] eqn:E; [|done].
      simpl in Hkk. injection Hkk as <- _. subst F. simpl.
      destruct (jof n fΔ (c',q)) as [j|] eqn:Ej; simpl.
      * rewrite lookup_app_r by lia. rewrite HlenL. replace (L + fin_to_nat j - L) with (fin_to_nat j) by lia.
        rewrite init_threads_lookup. destruct (decide (fin_to_nat j < n)) as [|Hn]; [eauto|].
        pose proof (fin_to_nat_lt j). lia.
      * pose proof (Hval _ _ _ E) as Hv. destruct o0 as [j|c'' q'' p'' m]; simpl in *.
        -- destruct Hv as [x Hx]. pose proof (lookup_lt_Some _ _ _ Hx) as Hlt.
           rewrite lookup_app_l by lia. rewrite (es_upd_lookup _ _ _ _ _ Hti). destruct (decide _); eauto.
        -- assert (c'' ≠ c) as Hc'' by (intros ->; eapply Hfm; eauto).
           unfold msg_at in *. rewrite Hh'o by done. done.
  - (* channels *)
    intros c'. destruct (decide (c' = c)) as [->|Hc].
    + exists (init_chans (S n)), (fin_gmap (S n) σs). split; [exact Hcons|]. split.
      * intros q. rewrite Hh'c. rewrite !init_chans_lookup. destruct (decide (q < S n)); simpl; [|done].
        intros p. rewrite !init_chans_inner_lookup. destruct (decide (p < S n)); simpl; [|done].
        split; [done|]. intros m ?????. rewrite lookup_nil. done.
      * intros q. rewrite Hnew_c. rewrite !fin_gmap_lookup. destruct (decide (q < S n)); simpl; [reflexivity|done].
    + destruct (Hchan c') as (B'&σs'&Hsb2&Hcr2&Htr2). exists B', σs'. split; [done|]. split.
      * eapply chan_rel_ext; [| |done].
        { intros q. rewrite Hh'o by done. done. }
        intros q p' m'. symmetry. apply Hother; [done|]. intros ???. done.
      * eapply types_rel_ext; [|done]. intros q. rewrite Hnew_o by done. destruct (own !! (c',q)); done.
  - (* acyclic *)
    assert (Hg0v : ∀ kk z, ograph own !! kk = Some z -> kk.1 ≠ c ∧ (z = Chan kk.1 -> False) ∧
                            (∀ c'', z = Chan c'' -> c'' ≠ c) ∧ (∀ j, z = Thread j -> j < L)).
    { intros [c' q] z Hz. simpl. rewrite ograph_lookup in Hz. destruct (own !! (c',q)) as [[o σ]|] eqn:E; [|done].
      simpl in Hz. injection Hz as <-.
      split; [intros ->; rewrite Hfo in E; done|].
      split; [|split].
      - intros HH. destruct o; simpl in HH; [done|]. injection HH as ->.
        apply (acyclic_no_self tgt (ograph own) (c',q) (Chan c') Hacyc); [|done]. rewrite ograph_lookup, E. done.
      - intros c'' HH. destruct o; simpl in HH; [done|]. injection HH as ->. intros ->. eapply Hfm; eauto.
      - intros j HH. destruct o; simpl in HH; [|done]. injection HH as ->. eapply Hft; eauto. }
    set (g1 := <[(c,0) := Thread ti]> (ograph own)).
    assert (Ha1 : acyclic tgt g1).
    { apply acyclic_insert_isolated; [done| |right|done].
      - rewrite ograph_lookup, Hfo. done.
      - intros kk z Hz. destruct (Hg0v kk z Hz) as (Hk1&_&Hz2&_). split.
        + intros ->. eapply Hz2; done.
        + unfold tgt. simpl. intros HH. simplify_eq. }
    set (Snew := ograph (delete (c,0) new)).
    assert (HSnew : ∀ kk v, Snew !! kk = Some v -> ∃ j, j < n ∧ kk = (c, S j) ∧ v = Thread (L + j)).
    { intros [c' q] v Hv. subst Snew. rewrite ograph_lookup in Hv.
      destruct (decide ((c,0) = (c',q))) as [HH|HH].
      { simplify_eq. rewrite lookup_delete_eq in Hv. done. }
      rewrite lookup_delete_ne in Hv by done. subst new. rewrite gmap_unslice_lookup in Hv.
      case_decide as Hcc; [subst c'|done]. rewrite fin_gmap_lookup in Hv.
      case_decide; [|done]. simpl in Hv. simplify_eq.
      destruct q as [|j]; [done|]. exists j. split; [lia|]. rewrite fin_to_nat_to_fin. done. }
    assert (Ha2 : acyclic tgt (Snew ∪ g1)).
    { apply acyclic_add_leaves; [done|]. intros kk v Hkv. destruct (HSnew kk v Hkv) as (j&Hj&->&->).
      split; [|split; [|split]].
      - subst g1. rewrite lookup_insert_ne by congruence. rewrite ograph_lookup, Hfo. done.
      - intros kk' z Hz. subst g1. rewrite lookup_insert in Hz. destruct (decide _) as [<-|Hne].
        + simplify_eq. split; [intros HH; simplify_eq; lia|]. unfold tgt. simpl. done.
        + destruct (Hg0v kk' z Hz) as (_&_&_&Hz4). split.
          * intros ->. specialize (Hz4 (L + j) eq_refl). lia.
          * unfold tgt. done.
      - unfold tgt. done.
      - intros k' v' Hk' Hne. destruct (HSnew k' v' Hk') as (j'&Hj'&->&->). split.
        + intros HH. simplify_eq. apply Hne. f_equal. f_equal. lia.
        + unfold tgt. done. }
    set (D := elements (dom Δ1)).
    set (F' := λ kk, match jof n fΔ kk with Some j => Thread (L + fin_to_nat j) | None => Thread ti end).
    eapply (acyclic_move tgt (Snew ∪ g1) (ograph new) (Thread ti) D F'); [done| | |].
    + apply map_subseteq_spec. intros [c' q] v Hv. rewrite ograph_lookup in Hv.
      subst new. rewrite gmap_unslice_lookup in Hv. case_decide as Hcc; [subst c'|done].
      destruct q as [|q].
      * apply lookup_union_Some_raw. right. split.
        { subst Snew. rewrite ograph_lookup, lookup_delete_eq. done. }
        subst g1. rewrite lookup_insert_eq. rewrite fin_gmap_lookup in Hv.
        destruct (decide (0 < S n)); [|lia]. simpl in Hv. simplify_eq. done.
      * apply lookup_union_Some_raw. left. subst Snew. rewrite ograph_lookup, lookup_delete_ne by congruence.
        rewrite gmap_unslice_lookup, decide_True by done. done.
    + intros kk Hkk. subst D. apply elem_of_elements, elem_of_dom in Hkk as [σ Hσ].
      assert (kk.1 ≠ c) as Hkc by (destruct kk; simpl; intros ->; rewrite H1c in Hσ; done).
      split; [|split].
      * rewrite ograph_lookup. subst new. destruct kk as [c' q]. rewrite gmap_unslice_lookup, decide_False by (simpl in *; congruence). done.
      * apply lookup_union_Some_raw. right. split.
        { subst Snew. destruct kk as [c' q]. rewrite ograph_lookup, lookup_delete_ne by (simpl in *; congruence).
          subst new. rewrite gmap_unslice_lookup, decide_False by (simpl in *; congruence). done. }
        subst g1. rewrite lookup_insert_ne by (destruct kk; simpl in *; congruence).
        rewrite ograph_lookup, (H1O _ _ Hσ). done.
      * subst F'. simpl. apply HfΔu in Hσ as [j Hj]. rewrite (jof_spec _ _ _ _ _ HfΔd Hj).
        eapply conn_trans.
        -- apply (conn_edge tgt (ograph new) (c,0)). rewrite ograph_lookup. subst new.
           rewrite gmap_unslice_lookup, decide_True by done. rewrite fin_gmap_lookup.
           case_decide; [done|lia].
        -- replace (tgt (c,0)) with (tgt (c, S (fin_to_nat j))) by done.
           apply (conn_edge' tgt (ograph new) (c, S (fin_to_nat j))). rewrite ograph_lookup. subst new.
           rewrite gmap_unslice_lookup, decide_True by done. rewrite fin_gmap_lookup.
           case_decide as Hn; [simpl; rewrite fin_to_nat_to_fin; done|]. pose proof (fin_to_nat_lt j). lia.
    + intros [c' q]. destruct (decide ((c',q) ∈ D)) as [Hin|Hnin].
      * subst D. apply elem_of_elements, elem_of_dom in Hin as [σ Hσ].
        assert (c' ≠ c) as Hkc by (intros ->; rewrite H1c in Hσ; done).
        rewrite ograph_lookup, Hnew_o by done. rewrite (H1O _ _ Hσ). simpl.
        subst F F'. simpl. destruct (jof n fΔ (c',q)) as [j|] eqn:Ej; [done|].
        apply Hjof_None in Ej. congruence.
      * rewrite ograph_lookup. destruct (decide (c' = c)) as [->|Hc].
        -- rewrite Hnew_c. destruct q as [|q].
           ++ rewrite fin_gmap_lookup. case_decide; [|lia]. simpl. symmetry. apply lookup_union_Some_raw. right. split.
              { subst Snew. rewrite ograph_lookup, lookup_delete_eq. done. }
              subst g1. rewrite lookup_insert_eq. done.
           ++ rewrite lookup_union. subst Snew. rewrite ograph_lookup, lookup_delete_ne by congruence.
              subst new. rewrite gmap_unslice_lookup, decide_True by done.
              subst g1. rewrite lookup_insert_ne by congruence. rewrite ograph_lookup, Hfo.
              rewrite !fin_gmap_lookup. destruct (decide (S q < S n)); simpl; [|done].
              rewrite fin_to_nat_to_fin. done.
        -- rewrite Hnew_o by done. rewrite lookup_union. subst Snew. rewrite ograph_lookup, lookup_delete_ne by congruence.
           subst new. rewrite gmap_unslice_lookup, decide_False by congruence. simpl.
           subst g1. rewrite lookup_insert_ne by congruence. rewrite ograph_lookup.
           destruct (own !! (c',q)) as [[o σ]|] eqn:E; simpl; [|done].
           subst F. simpl. destruct (jof n fΔ (c',q)) as [j|] eqn:Ej; [|done].
           exfalso. apply Hnin. subst D. apply elem_of_elements, elem_of_dom.
           apply jof_Some in Ej as [σ' Hσ']. apply HfΔ1 in Hσ'. eauto.
Qed.
End M_I5.
Import M_I5.

Module M_I6.

Lemma inv_step es h es' h' : inv es h -> step es h es' h' -> inv es' h'.
Proof.
  intros [own Hinv] [ti Hs]. destruct Hs as [e e' h0 h0' ti ts es0 Hcs Hlook].
  destruct Hcs as [k e0 h1 e0' h1' ts' Hk Hhs].
  pose proof (inv_thr _ _ _ Hinv ti _ Hlook) as Ht.
  destruct (ctx_typed k e0 _ _ Hk Ht) as (Δ1&Δ2&t'&HΔ&HΔd&Ht0&Hplug).
  destruct Hhs.
  - eapply pres_pure; eauto.
  - eapply pres_send; eauto.
  - eapply pres_recv; eauto.
  - eapply pres_close; eauto.
  - eapply pres_spawn; eauto.
Qed.

Lemma inv_steps es h es' h' : inv es h -> steps es h es' h' -> inv es' h'.
Proof.
  intros Hinv Hs. induction Hs; [|done]. apply IHHs. eapply inv_step; eauto.
Qed.
End M_I6.
Import M_I6.

Module M_F.

Lemma fresh_session (h : hT) : ∃ c : session, ∀ p : participant, h !! (c,p) = None.
Proof.
  pose (S := (set_map fst (dom h) : gset nat)).
  exists (fresh S). intros p. destruct (h !! (fresh S, p)) eqn:E; [|done]. exfalso.
  apply (is_fresh S). apply elem_of_map. exists (fresh S, p). split; [done|].
  apply elem_of_dom. eauto.
Qed.
Lemma can_step_head (es : list expr) (h : hT) (i : nat) (k : expr -> expr) (e0 e0' : expr) (h' : hT) (ts : list expr) :
  es !! i = Some (k e0) -> ctx k -> head_step e0 h e0' h' ts -> can_stepi i es h.
Proof.
  intros Hi Hk Hh. eexists _, _. econstructor; [|done]. econstructor; done.
Qed.

Lemma thread_progress (es : list expr) (h : hT) (own : ownT) (i : nat) (e : expr) :
  inv_own es h own -> es !! i = Some e -> e ≠ Val UnitV ->
  can_stepi i es h ∨
  ∃ k p c q π σo n tt r, ctx k ∧ e = k (Recv p (Val (ChanV (c,q) π))) ∧
    own !! (c,q) = Some (OThread i, σo) ∧ σo ≡ RecvT n (π p) tt r ∧
    is_Some (h !! (c,q)) ∧ pop (π p) (c,q) h = None.
Proof.
  intros Hinv Hi Hne. pose proof (inv_thr _ _ _ Hinv i e Hi) as Ht.
  destruct (progress_expr _ _ _ _ Ht eq_refl) as [[v ->]|(k&e0&Hk&->&Hr)].
  { apply vtyped_val_inv in Ht. apply canon_UnitT in Ht; [|reflexivity]. subst. done. }
  destruct Hr as [e0 e0' Hp|p c q π i' y|p c q π|c q π|n f fv Hf].
  - left. eapply can_step_head; eauto. constructor. done.
  - left. eapply can_step_head; eauto. apply Send_step.
  - destruct (pop (π p) (c,q) h) as [[[i' y] h']|] eqn:Ep.
    + left. eapply can_step_head; eauto. eapply Recv_step. done.
    + right. destruct (ctx_typed k _ _ _ Hk Ht) as (Δ1&Δ2&t'&HΔ&HΔd&Ht0&_).
      apply Recv_inv in Ht0 as (n&tt&r&Hta&_).
      apply vtyped_val_inv, ChanV_inv in Hta as (σ&σo&->&Hσo&Hσ).
      inv_eq Hσ. match goal with H : RecvT _ _ _ _ ≡ _ |- _ => apply recv_equiv_inv in H as (tt2&r2&->&_&_) end.
      rewrite relabelT_unfold in Hσo.
      assert (own !! (c,q) = Some (OThread i, σo)) as Hown.
      { eapply owned_by_ti; [done|]. apply lookup_singleton_eq. }
      eexists k, p, c, q, π, σo, n, tt2, (relabelT π ∘ r2). split; [done|]. split; [done|].
      split; [done|]. split; [done|]. split; [|done].
      apply (inv_dom _ _ _ Hinv). rewrite Hown. eauto.
  - left. eapply can_step_head; eauto. apply Close_step.
  - left. destruct (fresh_session h) as [c Hc]. eapply can_step_head; eauto. eapply Spawn_step; eauto.
Qed.

Definition chan_prog (own : ownT) (h : hT) (c : session) (q : participant) :=
  ∃ (B : BT) (σs : stT) σ x, chan_rel own c h B ∧ σs !! q = Some σ ∧ own !! (c,q) = Some x ∧ σ ≡ x.2 ∧
    match σ with RecvT n p _ _ => ∃ y B', pop p q B = Some (y, B') | _ => True end.

Lemma chan_pop_rel (own : ownT) (c : session) (h : hT) (B : BT) (p q : participant) (y : sentryT) (B' : BT) :
  chan_rel own c h B -> pop p q B = Some (y, B') -> ∃ e h', pop p (c,q) h = Some (e, h').
Proof.
  intros Hcr Hp. apply pop_Some' in Hp as (bs'&buf&EB&El&_).
  specialize (Hcr q). rewrite EB in Hcr. destruct (h !! (c,q)) as [bs|] eqn:Eh; [|done].
  simpl in Hcr. specialize (Hcr p). rewrite El in Hcr. destruct (bs !! p) as [l|] eqn:El2; [|done].
  destruct Hcr as [Hlen _]. destruct l as [|e l]; [simpl in Hlen; lia|].
  eexists _, _. apply pop_Some. eauto.
Qed.

Lemma chan_prog_contra (own : ownT) (h : hT) (c : session) (q : participant) (i : nat) (σo : session_type) n (p : participant) tt r :
  chan_prog own h c q -> own !! (c,q) = Some (OThread i, σo) -> σo ≡ RecvT n p tt r ->
  pop p (c,q) h = None -> False.
Proof.
  intros (B&σs&σ&x&Hcr&Hσ&Hx&Heq&Hm) Hown Hσo Hpop. rewrite Hown in Hx. simplify_eq. simpl in Heq.
  assert (σ ≡ RecvT n p tt r) as HH by (etrans; eauto).
  apply recv_equiv_inv' in HH as (?&?&->&_&_). destruct Hm as (y&B'&Hp).
  destruct (chan_pop_rel _ _ _ _ _ _ _ _ Hcr Hp) as (e&h'&He). congruence.
Qed.

Lemma chan_has_prog (es : list expr) (h : hT) (own : ownT) (c : session) (p0 : participant) :
  inv_own es h own -> is_Some (h !! (c,p0)) -> ∃ q, chan_prog own h c q.
Proof.
  intros Hinv [bs Hbs]. destruct (inv_chan _ _ _ Hinv c) as (B&σs&Hsb&Hcr&Htr).
  destruct (sbufs_typed_progress _ _ Hsb) as [HB|(q&σ&Hσ&Hm)].
  { exfalso. specialize (Hcr p0). rewrite Hbs in Hcr. destruct (B !! p0) eqn:E; [|done].
    rewrite HB, lookup_empty in E. done. }
  exists q. pose proof (Htr q) as Htrq. rewrite Hσ in Htrq.
  destruct (own !! (c,q)) as [x|] eqn:Ex; [|done]. simpl in Htrq.
  exists B, σs, σ, x. eauto 10.
Qed.

Lemma holder_refs (es : list expr) (h : hT) (own : ownT) (c : session) (q : participant) (o : owner) (σ : session_type) :
  inv_own es h own -> own !! (c,q) = Some (o, σ) -> Chan c ∈ obj_refs es h (obj_of o).
Proof.
  intros Hinv Hown. pose proof (inv_valid _ _ _ Hinv _ _ _ Hown) as Hv.
  assert (Δ_of own o !! (c,q) = Some σ) as HΔ by (apply Δ_of_lookup; done).
  destruct o as [j|d q' p' m]; simpl in *.
  - destruct Hv as [e He]. rewrite He. simpl. eapply (proj2 typed_refs); eauto.
    apply (inv_thr _ _ _ Hinv). done.
  - destruct Hv as [[i v] Hm]. unfold msg_at in Hm.
    destruct (h !! (d,q')) as [bs|] eqn:Eh; [|done].
    destruct (bs !! p') as [l|] eqn:El; [|done].
    destruct (inv_chan _ _ _ Hinv d) as (B&σs&Hsb&Hcr&Htr).
    specialize (Hcr q'). rewrite Eh in Hcr. destruct (B !! q') as [bs'|]; [|done]. simpl in Hcr.
    specialize (Hcr p'). rewrite El in Hcr. destruct (bs' !! p') as [l'|]; [|done]. simpl in Hcr.
    destruct Hcr as [Hlen Hent].
    destruct (l' !! m) as [[i' t]|] eqn:El'.
    2:{ apply lookup_ge_None_1 in El'. apply lookup_lt_Some in Hm. lia. }
    destruct (Hent m i v i' t Hm El') as [_ Hvt].
    unfold bufs_refs. eapply elem_of_map_union; [rewrite gmap_slice_lookup; apply Eh|].
    eapply elem_of_map_union; [apply El|].
    eapply elem_of_buf_refs; [apply Hm|]. eapply (proj1 typed_refs); eauto.
Qed.

Lemma finite_choice (l : list object) (P : object -> object -> Prop) :
  (∀ x, x ∈ l -> ∃ y, P x y) -> ∃ f, ∀ x, x ∈ l -> P x (f x).
Proof.
  induction l as [|a l IH]; intros Hl.
  - exists (λ x, x). intros x Hx. inversion Hx.
  - destruct IH as [f Hf]. { intros x Hx. apply Hl. set_solver. }
    destruct (Hl a ltac:(set_solver)) as [ya Hya].
    exists (λ x, if decide (x = a) then ya else f x). intros x Hx.
    destruct (decide (x = a)) as [->|Hne]; [done|]. apply Hf. set_solver.
Qed.

Definition succ (own : ownT) (h : hT) (s : gset object) (x y : object) :=
  y ∈ s ∧ y ≠ x ∧ ∃ kk o σ, own !! kk = Some (o, σ) ∧
    ((x = obj_of o ∧ y = tgt kk ∧ ∃ i n p tt r, o = OThread i ∧ σ ≡ RecvT n p tt r ∧ pop p kk h = None) ∨
     (x = tgt kk ∧ y = obj_of o ∧ chan_prog own h kk.1 kk.2)).

Lemma inv_deadlock_free (es : list expr) (h : hT) : inv es h -> deadlock_free es h.
Proof.
  intros [own Hinv] s Hdl.
  assert (Hsucc : ∀ x, x ∈ elements s -> ∃ y, succ own h s x y).
  { intros x Hx. apply elem_of_elements in Hx. pose proof (dl_active _ _ _ Hdl x Hx) as Hact.
    destruct x as [i|c].
    - destruct Hact as (e&He&Hne).
      destruct (thread_progress _ _ _ _ _ Hinv He Hne) as [Hst|(k&p&c&q&π&σo&n&tt&r&Hk&->&Hown&Hσo&Hsome&Hpop)].
      { exfalso. eapply (dl_threadb _ _ _ Hdl); eauto. }
      assert (Chan c ∈ s) as Hc.
      { eapply (dl_threadw _ _ _ Hdl i c Hx). exists p, q, k, π. eauto 10. }
      exists (Chan c). split; [done|]. split; [done|].
      exists (c,q), (OThread i), σo. split; [done|]. left. split; [done|]. split; [done|].
      exists i, n, (π p), tt, r. eauto.
    - destruct Hact as [p0 Hp0].
      destruct (chan_has_prog _ _ _ _ _ Hinv Hp0) as [q Hq].
      destruct Hq as (B&σs&σ&[o σ']&Hcr&Hσ&Hown&Heq&Hm).
      exists (obj_of o). split.
      { eapply (dl_chan _ _ _ Hdl c); [done|]. eapply holder_refs; eauto. }
      split.
      { intros HH. eapply (acyclic_no_self tgt (ograph own) (c,q) (obj_of o) (inv_acyc _ _ _ Hinv)).
        - rewrite ograph_lookup, Hown. done.
        - rewrite HH. done. }
      exists (c,q), o, σ'. split; [done|]. right. split; [done|]. split; [done|].
      exists B, σs, σ, (o,σ'). eauto 10. }
  destruct (finite_choice _ _ Hsucc) as [f Hf].
  destruct (two_cycle tgt (ograph own) (elements s) f (inv_acyc _ _ _ Hinv)) as (x&Hx&Hffx).
  { intros HH. apply (dl_nonempty _ _ _ Hdl). apply set_eq. intros x. split; [|set_solver].
    intros Hx. apply elem_of_elements in Hx. rewrite HH in Hx. inversion Hx. }
  { intros x Hx. destruct (Hf x Hx) as (Hy&Hne&kk&o&σ&Hown&Hcase).
    split; [apply elem_of_elements; done|]. split; [done|].
    exists kk, (obj_of o). split; [rewrite ograph_lookup, Hown; done|].
    destruct Hcase as [(->&->&_)|(->&->&_)]; [left|right]; done. }
  destruct (Hf x Hx) as (Hy1&Hne1&kk1&o1&σ1&Hown1&Hc1).
  assert (Hfx : f x ∈ elements s) by (apply elem_of_elements; done).
  destruct (Hf (f x) Hfx) as (Hy2&Hne2&kk2&o2&σ2&Hown2&Hc2). rewrite Hffx in Hc2.
  pose proof (inv_acyc _ _ _ Hinv) as Hacyc.
  assert (Hg1 : ograph own !! kk1 = Some (obj_of o1)) by (rewrite ograph_lookup, Hown1; done).
  assert (Hg2 : ograph own !! kk2 = Some (obj_of o2)) by (rewrite ograph_lookup, Hown2; done).
  destruct Hc1 as [(Hx1&Hy1'&i1&n1&p1&tt1&r1&->&Hσ1&Hpop1)|(Hx1&Hy1'&Hp1)];
  destruct Hc2 as [(Hx2&Hy2'&i2&n2&p2&tt2&r2&->&Hσ2&Hpop2)|(Hx2&Hy2'&Hp2)].
  - simpl in *. rewrite Hx2 in Hy1'. unfold tgt in Hy1'. done.
  - assert (kk1 = kk2) as <-.
    { eapply (acyclic_parallel tgt (ograph own)); eauto. left. split; congruence. }
    rewrite Hown1 in Hown2. simplify_eq.
    destruct kk1 as [c q]. eapply chan_prog_contra; eauto.
  - assert (kk1 = kk2) as <-.
    { eapply (acyclic_parallel tgt (ograph own)); eauto. left. split; congruence. }
    rewrite Hown1 in Hown2. simplify_eq.
    destruct kk1 as [c q]. eapply chan_prog_contra; eauto.
  - assert (kk1 = kk2) as <-.
    { eapply (acyclic_parallel tgt (ograph own)); eauto. right. split; congruence. }
    apply Hne1. congruence.
Qed.

Lemma exists_filter_set (l : list object) (P : object -> Prop) :
  ∃ X : gset object, ∀ y, y ∈ X <-> y ∈ l ∧ P y.
Proof.
  induction l as [|a l [X HX]].
  - exists ∅. intros y. split; [set_solver|]. intros [Hy _]. inversion Hy.
  - destruct (classic (P a)) as [Ha|Ha].
    + exists ({[a]} ∪ X). intros y. rewrite elem_of_union, elem_of_singleton, HX, elem_of_cons.
      split; [intros [->|[??]]; eauto|]. intros [[->|?] ?]; eauto.
    + exists X. intros y. rewrite HX, elem_of_cons. split; [intros [??]; eauto|].
      intros [[->|?] ?]; [done|eauto].
Qed.

Lemma map_union_nonempty `{Countable K} `{Countable A} {V} (f : V -> gset A) (m : gmap K V) x :
  x ∈ map_union f m -> ∃ k v, m !! k = Some v.
Proof.
  intros Hx. destruct (classic (∃ k v, m !! k = Some v)) as [?|Hno]; [done|exfalso].
  assert (m = ∅) as ->.
  { apply map_empty. intros k. destruct (m !! k) eqn:E; [|done]. exfalso. eauto. }
  unfold map_union in Hx. rewrite map_fold_empty in Hx. set_solver.
Qed.

Lemma refs_active (es : list expr) (h : hT) (x : object) (c : session) : Chan c ∈ obj_refs es h x -> active es h x.
Proof.
  destruct x as [j|d]; simpl.
  - destruct (es !! j) as [e|]; simpl; [|set_solver]. intros Hc. exists e. split; [done|].
    intros ->. simpl in Hc. set_solver.
  - intros Hc. unfold bufs_refs in Hc. apply map_union_nonempty in Hc as (q&bs&Hq).
    exists q. rewrite gmap_slice_lookup in Hq. eexists. exact Hq.
Qed.

Lemma deadlock_free_fully_reachable (es : list expr) (h : hT) : deadlock_free es h -> fully_reachable es h.
Proof.
  intros Hdf x Hact. apply NNPP. intros Hnr.
  set (L := (Thread <$> seq 0 (length es)) ++ ((λ k : session * participant, Chan k.1) <$> elements (dom h))).
  assert (HL : ∀ y, active es h y -> y ∈ L).
  { intros [j|d] Hy; subst L; apply elem_of_app.
    - left. destruct Hy as (e&He&_). apply list_elem_of_fmap. exists j. split; [done|].
      apply elem_of_seq. apply lookup_lt_Some in He. lia.
    - right. destruct Hy as [q Hq]. apply list_elem_of_fmap. exists (d,q). split; [done|].
      apply elem_of_elements, elem_of_dom. done. }
  destruct (exists_filter_set L (λ y, active es h y ∧ ¬ reachable es h y)) as [X HX].
  apply (Hdf X). split.
  - intros HX0. assert (x ∈ X) as Hx by (apply HX; eauto). set_solver.
  - intros y Hy. apply HX in Hy. naive_solver.
  - intros i Hi Hst. apply HX in Hi as (_&_&Hnr'). apply Hnr'. constructor. done.
  - intros i c Hi Hb. apply HX in Hi as (_&Hai&Hnr'). apply HX.
    assert (active es h (Chan c)) as Hac.
    { destruct Hb as (p&q&k&π&_&_&Hq&_). exists q. done. }
    split; [apply HL; done|]. split; [done|]. intros Hr. apply Hnr'. eapply Thread_blocked_reachable; eauto.
  - intros c y Hc Hy. apply HX in Hc as (_&Hac&Hnr'). apply HX.
    assert (active es h y) as Hay by (eapply refs_active; eauto).
    split; [apply HL; done|]. split; [done|]. intros Hr. apply Hnr'. eapply Chan_ref_reachable; eauto.
Qed.

End M_F.
Import M_F.

Theorem deadlock_freedom_and_full_reachability e es h :
  typed ∅ e UnitT -> steps [e] ∅ es h ->
  deadlock_free es h ∧ fully_reachable es h.
Proof.
  intros Ht Hs. assert (inv es h) as Hinv by (eapply inv_steps; [apply inv_init; done|done]).
  split; [apply inv_deadlock_free; done|]. apply deadlock_free_fully_reachable. apply inv_deadlock_free. done.
Qed.
