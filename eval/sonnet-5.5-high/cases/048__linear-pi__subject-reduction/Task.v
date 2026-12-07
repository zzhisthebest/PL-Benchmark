Require Import pi_syntax type_system type_system_rules semantics.
Require Import header operations pairEq.
Require Import Permutation.
Require Import Classical Eqdep Lia List PeanoNat Bool.
Import ListNotations.
(* ===== Base ===== *)

Definition nd (g : typeEnv) := NoDup (domain g).

Lemma pair_eq_iff : forall a b : name*name, pair_eq a b = true <-> a = b.
Proof.
  intros [a1 a2] [b1 b2]. unfold pair_eq. simpl.
  rewrite andb_true_iff, !Nat.eqb_eq. split.
  - intros [-> ->]; reflexivity.
  - intros H; inversion H; auto.
Qed.

Lemma pair_eq_refl : forall a, pair_eq a a = true.
Proof. intros; apply pair_eq_iff; reflexivity. Qed.

Lemma pair_eq_false : forall a b, pair_eq a b = false <-> a <> b.
Proof.
  intros. rewrite <- not_true_iff_false. rewrite pair_eq_iff. tauto.
Qed.

Fixpoint lk (g : typeEnv) (n : name*name) : option (flag*piType) :=
  match g with
  | nil => None
  | (m,f,t)::r => if pair_eq n m then Some (f,t) else lk r n
  end.

Lemma domain_In : forall g n, In n (domain g) <-> exists f t, In (n,f,t) g.
Proof.
  induction g as [|[[m f] t] r IH]; simpl; intros n.
  - split; [tauto | intros [f [t []]]].
  - split.
    + intros [-> | H]; [exists f, t; auto | apply IH in H as [f' [t' H]]; exists f', t'; auto].
    + intros [f' [t' [H|H]]]; [inversion H; auto | right; apply IH; eauto].
Qed.

Lemma lk_None : forall g n, lk g n = None <-> ~ In n (domain g).
Proof.
  induction g as [|[[m f] t] r IH]; simpl; intros n.
  - tauto.
  - destruct (pair_eq n m) eqn:E.
    + apply pair_eq_iff in E; subst. split; [discriminate | intros H; exfalso; apply H; auto].
    + apply pair_eq_false in E. rewrite IH. split.
      * intros H [H1|H1]; [apply E; auto | apply H; auto].
      * intros H H1; apply H; auto.
Qed.

Lemma lk_In : forall g n f t, lk g n = Some (f,t) -> In (n,f,t) g.
Proof.
  induction g as [|[[m f0] t0] r IH]; simpl; intros n f t H.
  - discriminate.
  - destruct (pair_eq n m) eqn:E.
    + apply pair_eq_iff in E; subst. inversion H; subst; auto.
    + right; eauto.
Qed.

Lemma nd_In_lk : forall g, nd g -> forall n f t, In (n,f,t) g -> lk g n = Some (f,t).
Proof.
  unfold nd. induction g as [|[[m f0] t0] r IH]; simpl; intros Hnd n f t H.
  - destruct H.
  - inversion Hnd; subst. destruct H as [H|H].
    + inversion H; subst. rewrite pair_eq_refl; auto.
    + destruct (pair_eq n m) eqn:E.
      * apply pair_eq_iff in E; subst. exfalso. apply H2. apply domain_In; eauto.
      * apply IH; auto.
Qed.

Lemma isMap_nd : forall g, nd g -> isMap g.
Proof.
  intros g Hnd x f1 t1 f2 t2 [H1 H2].
  apply (nd_In_lk g Hnd) in H1. apply (nd_In_lk g Hnd) in H2.
  rewrite H1 in H2. inversion H2; auto.
Qed.

Lemma domain_remove_In : forall g n x, In x (domain (removeEntry n g)) -> In x (domain g).
Proof.
  induction g as [|[[m f] t] r IH]; simpl; intros n x H; auto.
  destruct (pair_eq m n); simpl in H; [right; auto|].
  destruct H as [H|H]; [left; auto | right; eauto].
Qed.

Lemma nd_remove : forall g n, nd g -> nd (removeEntry n g).
Proof.
  unfold nd. induction g as [|[[m f] t] r IH]; simpl; intros n Hnd; auto.
  inversion Hnd; subst. destruct (pair_eq m n) eqn:E; auto.
  simpl. constructor; auto.
  intro H. apply H1. eapply domain_remove_In; eauto.
Qed.

Lemma lk_remove_eq : forall g n, nd g -> lk (removeEntry n g) n = None.
Proof.
  unfold nd. induction g as [|[[m f] t] r IH]; simpl; intros n Hnd; auto.
  inversion Hnd; subst. destruct (pair_eq m n) eqn:E.
  - apply pair_eq_iff in E; subst. apply lk_None; auto.
  - simpl. apply pair_eq_false in E. destruct (pair_eq n m) eqn:E2.
    + apply pair_eq_iff in E2; congruence.
    + apply IH; auto.
Qed.

Lemma lk_remove_neq : forall g n m, n <> m -> lk (removeEntry n g) m = lk g m.
Proof.
  induction g as [|[[m' f] t] r IH]; simpl; intros n m Hne; auto.
  destruct (pair_eq m' n) eqn:E.
  - apply pair_eq_iff in E; subst. destruct (pair_eq m n) eqn:E2; auto.
    apply pair_eq_iff in E2; congruence.
  - simpl. destruct (pair_eq m m'); auto.
Qed.

Inductive comb : option (flag*piType) -> option (flag*piType) -> option (flag*piType) -> Prop :=
  | cNone : comb None None None
  | cLin : forall f g f' p q p' t, flag_plus f g f' -> pol_plus p q p' ->
      comb (Some (f, Chan lin p t)) (Some (g, Chan lin q t)) (Some (f', Chan lin p' t))
  | cUn : forall f g f' p t, flag_plus f g f' ->
      comb (Some (f, Chan un p t)) (Some (g, Chan un p t)) (Some (f', Chan un p t))
  | cTop : forall f g f', flag_plus f g f' ->
      comb (Some (f, Top)) (Some (g, Top)) (Some (f', Top)).

Definition spl (g1 g2 g3 : typeEnv) := forall n, comb (lk g1 n) (lk g2 n) (lk g3 n).

Definition pdec : forall a b : name*name, {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition cnt (g : typeEnv) (m : name*name) := count_occ pdec (domain g) m.

Lemma cnt_remove : forall g n m, In n (domain g) ->
  cnt g m = cnt (removeEntry n g) m + (if pdec n m then 1 else 0).
Proof.
  unfold cnt. induction g as [|[[k f] t] r IH]; simpl; intros n m H; [destruct H|].
  destruct (pair_eq k n) eqn:E.
  - apply pair_eq_iff in E; subst. destruct (pdec n m); simpl; lia.
  - apply pair_eq_false in E. destruct H as [H|H]; [congruence|].
    simpl. rewrite (IH n m H). destruct (pdec k m); destruct (pdec n m); simpl; lia.
Qed.

Lemma split_count : forall g1 g2 g3 pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3 ->
  forall m, cnt g1 m = cnt g3 m /\ cnt g2 m = cnt g3 m.
Proof.
  intros g1 g2 g3 pf1 pf2 pf3 H. induction H; intros m.
  - subst; simpl; auto.
  - assert (Hn1 : In n (domain g1)) by (apply domain_In; eauto).
    assert (Hn2 : In n (domain g2)) by (apply domain_In; eauto).
    assert (Hn3 : In n (domain g3)).
    { inversion H5; subst. apply domain_In; eauto. }
    specialize (IHtEnv_split m). subst.
    rewrite (cnt_remove g1 n m Hn1), (cnt_remove g2 n m Hn2), (cnt_remove g3 n m Hn3). lia.
  - assert (Hn1 : In n (domain g1)) by (apply domain_In; eauto).
    assert (Hn2 : In n (domain g2)) by (apply domain_In; eauto).
    assert (Hn3 : In n (domain g3)).
    { inversion H4; subst. apply domain_In; eauto. }
    specialize (IHtEnv_split m). subst.
    rewrite (cnt_remove g1 n m Hn1), (cnt_remove g2 n m Hn2), (cnt_remove g3 n m Hn3). lia.
  - assert (Hn1 : In n (domain g1)) by (apply domain_In; eauto).
    assert (Hn2 : In n (domain g2)) by (apply domain_In; eauto).
    assert (Hn3 : In n (domain g3)).
    { inversion H4; subst. apply domain_In; eauto. }
    specialize (IHtEnv_split m). subst.
    rewrite (cnt_remove g1 n m Hn1), (cnt_remove g2 n m Hn2), (cnt_remove g3 n m Hn3). lia.
Qed.

Lemma nd_cnt : forall g, nd g <-> forall m, cnt g m <= 1.
Proof.
  intros g. unfold nd, cnt. apply NoDup_count_occ.
Qed.

Lemma split_nd : forall g1 g2 g3 pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3 ->
  nd g3 -> nd g1 /\ nd g2.
Proof.
  intros g1 g2 g3 pf1 pf2 pf3 H Hnd. split; apply nd_cnt; intros m;
  apply nd_cnt with (m:=m) in Hnd; destruct (split_count _ _ _ _ _ _ H m); lia.
Qed.

Lemma spl_cons : forall g1 g2 g3 n e1 e2 e3,
  nd g1 -> nd g2 -> nd g3 ->
  lk g1 n = Some e1 -> lk g2 n = Some e2 -> lk g3 n = Some e3 ->
  comb (Some e1) (Some e2) (Some e3) ->
  spl (removeEntry n g1) (removeEntry n g2) (removeEntry n g3) -> spl g1 g2 g3.
Proof.
  intros g1 g2 g3 n e1 e2 e3 H1 H2 H3 L1 L2 L3 C S m.
  destruct (pdec n m) as [<-|Hne].
  - rewrite L1, L2, L3; auto.
  - specialize (S m). rewrite !lk_remove_neq in S; auto.
Qed.

Lemma lk3 : forall g n f f' t t', nd g -> In (n,f,t) g -> In (n,f',t') g -> lk g n = Some (f,t) /\ f = f' /\ t = t'.
Proof.
  intros g n f f' t t' Hnd H H'.
  pose proof (nd_In_lk g Hnd _ _ _ H) as E1. pose proof (nd_In_lk g Hnd _ _ _ H') as E2.
  rewrite E1 in E2. inversion E2; subst; auto.
Qed.

Lemma split_spl : forall g1 g2 g3 pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3 ->
  nd g3 -> spl g1 g2 g3.
Proof.
  intros g1 g2 g3 pf1 pf2 pf3 H. induction H; intros Hnd.
  - subst. intro n; simpl. constructor.
  - destruct (split_nd _ _ _ _ _ _ (SpLin g1 g2 g3 pf1 pf2 pf3 n f f' g p q p' t g''' pf' pf'' pf''' H H0 H1 H2 H3 H4 H5 H6) Hnd) as [Hn1 Hn2].
    assert (Hr : nd g''') by (subst; apply nd_remove; auto).
    inversion H5 as [? ? ? ? Ha]; subst. inversion H6 as [? ? ? ? Hb]; subst.
    destruct (lk3 g3 n _ _ _ _ Hnd Ha Hb) as [L3 [Ef Et]]; subst.
    refine (spl_cons g1 g2 g3 n _ _ _ Hn1 Hn2 Hnd (nd_In_lk _ Hn1 _ _ _ H1) (nd_In_lk _ Hn2 _ _ _ H2) L3 _ _).
    + constructor; auto.
    + subst. apply IHtEnv_split; auto.
  - destruct (split_nd _ _ _ _ _ _ (SpUn g1 g2 g3 pf1 pf2 pf3 n f f' g p t g''' pf' pf'' pf''' H H0 H1 H2 H3 H4 H5) Hnd) as [Hn1 Hn2].
    assert (Hr : nd g''') by (subst; apply nd_remove; auto).
    inversion H4 as [? ? ? ? Ha]; subst. inversion H5 as [? ? ? ? Hb]; subst.
    destruct (lk3 g3 n _ _ _ _ Hnd Ha Hb) as [L3 [Ef Et]]; subst.
    refine (spl_cons g1 g2 g3 n _ _ _ Hn1 Hn2 Hnd (nd_In_lk _ Hn1 _ _ _ H0) (nd_In_lk _ Hn2 _ _ _ H1) L3 _ _).
    + constructor; auto.
    + subst. apply IHtEnv_split; auto.
  - destruct (split_nd _ _ _ _ _ _ (SpTop g1 g2 g3 pf1 pf2 pf3 n f f' g g''' pf' pf'' pf''' H H0 H1 H2 H3 H4 H5) Hnd) as [Hn1 Hn2].
    assert (Hr : nd g''') by (subst; apply nd_remove; auto).
    inversion H4 as [? ? ? ? Ha]; subst. inversion H5 as [? ? ? ? Hb]; subst.
    destruct (lk3 g3 n _ _ _ _ Hnd Ha Hb) as [L3 [Ef Et]]; subst.
    refine (spl_cons g1 g2 g3 n _ _ _ Hn1 Hn2 Hnd (nd_In_lk _ Hn1 _ _ _ H0) (nd_In_lk _ Hn2 _ _ _ H1) L3 _ _).
    + constructor; auto.
    + subst. apply IHtEnv_split; auto.
Qed.

Lemma lk_nil : forall g, (forall n, lk g n = None) -> g = nil.
Proof.
  intros [|[[m f] t] r] H; auto.
  specialize (H m). simpl in H. rewrite pair_eq_refl in H. discriminate.
Qed.

Lemma length_remove : forall g n, In n (domain g) -> length (removeEntry n g) < length g.
Proof.
  induction g as [|[[m f] t] r IH]; simpl; intros n H; [destruct H|].
  destruct (pair_eq m n) eqn:E; simpl; [lia|].
  apply pair_eq_false in E. destruct H as [H|H]; [congruence|].
  apply IH in H. lia.
Qed.

Lemma spl_split : forall (n : nat) g1 g2 g3, length g3 = n -> nd g1 -> nd g2 -> nd g3 -> spl g1 g2 g3 ->
  forall pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3.
Proof.
  induction n as [n IH] using lt_wf_ind.
  intros g1 g2 g3 Hlen Hn1 Hn2 Hn3 S pf1 pf2 pf3.
  destruct g3 as [|[[k f3] t3] r].
  - apply SpNil; apply lk_nil; intro m; specialize (S m); simpl in S; inversion S; auto.
  - set (g3 := ((k,f3,t3)::r)) in *.
    assert (L3 : lk g3 k = Some (f3,t3)) by (subst g3; simpl; rewrite pair_eq_refl; auto).
    assert (I3 : In (k,f3,t3) g3) by (subst g3; left; auto).
    assert (Hlt : length (removeEntry k g3) < n).
    { rewrite <- Hlen. apply length_remove. subst g3; left; auto. }
    assert (Sr : spl (removeEntry k g1) (removeEntry k g2) (removeEntry k g3)).
    { intro m. destruct (pdec k m) as [<-|Hne].
      - rewrite !lk_remove_eq; auto. constructor.
      - rewrite !lk_remove_neq; auto using S. }
    pose proof (S k) as Sk. rewrite L3 in Sk.
    pose proof (nd_remove g1 k Hn1) as R1. pose proof (nd_remove g2 k Hn2) as R2.
    pose proof (nd_remove g3 k Hn3) as R3.
    pose proof (IH _ Hlt _ _ _ eq_refl R1 R2 R3 Sr (isMap_nd _ R1) (isMap_nd _ R2) (isMap_nd _ R3)) as Rec.
    inversion Sk; subst.
    + eapply SpLin; try eassumption; try (eapply lk_In; eauto); try reflexivity; try (eapply F_Entry; eauto); try (eapply T_Entry; eauto).
    + eapply SpUn; try eassumption; try (eapply lk_In; eauto); try reflexivity; try (eapply F_Entry; eauto); try (eapply T_Entry; eauto).
    + eapply SpTop; try eassumption; try (eapply lk_In; eauto); try reflexivity; try (eapply F_Entry; eauto); try (eapply T_Entry; eauto).
Qed.

Lemma split_iff : forall g1 g2 g3 pf1 pf2 pf3, nd g1 -> nd g2 -> nd g3 ->
  (tEnv_split g1 g2 g3 pf1 pf2 pf3 <-> spl g1 g2 g3).
Proof.
  intros; split.
  - intro H'; eapply split_spl; eauto.
  - intro H'; eapply spl_split; eauto.
Qed.
(* ===== Defs ===== *)

(* ---------- environments as functions ---------- *)
Definition Ent := (flag * piType)%type.
Definition Env := (name*name) -> option Ent.

Definition upd (e : Env) (n : name*name) (v : option Ent) : Env :=
  fun m => if pdec n m then v else e m.
Definition eqE (e1 e2 : Env) := forall n, e1 n = e2 n.
Definition splE (e1 e2 e : Env) := forall n, comb (e1 n) (e2 n) (e n).

Definition okt (t : piType) : Prop :=
  match t with Top => True | Chan un _ _ => True | Chan lin p _ => p = empty end.
Definition consE (e : Env) := forall n f t, e n = Some (f,t) -> okt t.
Definition consVI (e : Env) := forall n f t, e n = Some (f,t) -> f <> hid -> okt t.
Definition bndE (M : nat) (e : Env) := forall k, e k <> None -> snd k <= M.
Definition freshE (x : name*name) (e : Env) :=
  e x = None /\ exists k, e k <> None /\ snd x < snd k.

(* ---------- typing on function environments ---------- *)
Inductive TC : Env -> dproc -> Prop :=
  | TC_nil : forall e, consE e -> TC e dZero
  | TC_new : forall e n t p,
      e n = Some (hid, t) ->
      TC (upd e n (Some (vis, t))) p ->
      TC e (dNu (fst n) (snd n) p)
  | TC_par : forall e e1 e2 p1 p2,
      splE e1 e2 e -> TC e1 p1 -> TC e2 p2 -> TC e (dPar p1 p2)
  | TC_outL : forall e u p t v t' q t1 t2,
      type_remove (Chan lin p t) (Chan lin out t) t1 ->
      type_remove t' t t2 ->
      e u = Some (vis, Chan lin p t) -> e v = Some (vis, t') -> u <> v ->
      TC (upd (upd e v (Some (vis, t2))) u (Some (vis, t1))) q ->
      TC e (dOut (fst u) (snd u) (fst v) (snd v) q)
  | TC_outUn : forall e u p t v t' q t2,
      (p = io \/ p = out) ->
      type_remove t' t t2 ->
      e u = Some (vis, Chan un p t) -> e v = Some (vis, t') ->
      TC (upd e v (Some (vis, t2))) q ->
      TC e (dOut (fst u) (snd u) (fst v) (snd v) q)
  | TC_inL : forall e u p t x q t1,
      type_remove (Chan lin p t) (Chan lin inp t) t1 ->
      e u = Some (vis, Chan lin p t) -> freshE x e ->
      TC (upd (upd e x (Some (vis, t))) u (Some (vis, t1))) q ->
      TC e (dInp (fst u) (snd u) (fst x) (snd x) q)
  | TC_inUn : forall e u p t x q,
      (p = io \/ p = inp) ->
      e u = Some (vis, Chan un p t) -> freshE x e ->
      TC (upd e x (Some (vis, t))) q ->
      TC e (dInp (fst u) (snd u) (fst x) (snd x) q)
  | TC_inU : forall e u p t x q,
      (p = io \/ p = inp) ->
      e u = Some (vis, Chan un p t) -> freshE x e -> consVI e ->
      TC (upd e x (Some (vis, t))) q ->
      TC e (dBang (fst u) (snd u) (fst x) (snd x) q).

(* ---------- relabelling used by replication ---------- *)
Fixpoint relabel (p : dproc) (M : nat) : dproc :=
  match p with
  | dZero => dZero
  | dBang x1 x2 y1 y2 q => dBang x1 x2 y1 y2 (relabel q M)
  | dInp x1 x2 y1 y2 q => dInp x1 x2 y1 y2 (relabel q M)
  | dOut x1 x2 y1 y2 q => dOut x1 x2 y1 y2 (relabel q M)
  | dPar p q => dPar (relabel p M) (relabel q M)
  | dNu h i q => dNu h (i + M) (pmap (relabel q M) h i h (i + M))
  end.

Definition nwE (e : Env) (L : list (name*name)) (M : nat) : Env :=
  fun n => if in_dec pdec n L then
             match e n with
             | None => Some (match e (fst n, snd n - M) with Some v => v | None => (ill, Top) end)
             | Some _ => None
             end
           else None.

(* ---------- untyped transitions ---------- *)
(* ex = true : the output extrudes a restricted name *)
Inductive outS : bool -> dproc -> name*name -> name*name -> dproc -> Prop :=
  | oBase : forall a b q,
      outS false (dOut (fst a) (snd a) (fst b) (snd b) q) a b q
  | oL : forall ex p a b p' q, outS ex p a b p' -> outS ex (dPar p q) a b (dPar p' q)
  | oR : forall ex p a b p' q, outS ex p a b p' -> outS ex (dPar q p) a b (dPar q p')
  | oHide : forall ex p a b p' c, outS ex p a b p' -> c <> a -> c <> b ->
      outS ex (dNu (fst c) (snd c) p) a b (dNu (fst c) (snd c) p')
  | oOpen : forall ex p a b p', outS ex p a b p' ->
      outS true (dNu (fst b) (snd b) p) a b p'.

Inductive inS (M : nat) : dproc -> name*name -> name*name -> dproc -> list (name*name) -> Prop :=
  | iBase : forall a x b q,
      inS M (dInp (fst a) (snd a) (fst x) (snd x) q) a b
          (pmap q (fst x) (snd x) (fst b) (snd b)) nil
  | iBang : forall a x b q,
      inS M (dBang (fst a) (snd a) (fst x) (snd x) q) a b
          (dPar (pmap q (fst x) (snd x) (fst b) (snd b))
                (dBang (fst a) (snd a) (fst x) (snd x) (relabel q M)))
          (secLabs (relabel q M))
  | iL : forall p a b p' q L, inS M p a b p' L -> inS M (dPar p q) a b (dPar p' q) L
  | iR : forall p a b p' q L, inS M p a b p' L -> inS M (dPar q p) a b (dPar q p') L
  | iHide : forall p a b p' c L, inS M p a b p' L -> c <> a -> c <> b ->
      inS M (dNu (fst c) (snd c) p) a b (dNu (fst c) (snd c) p') L.

Inductive tauS (M : nat) : dproc -> name*name -> name*name -> dproc -> list (name*name) -> Prop :=
  | tComL : forall p1 q1 p2 q2 a b L,
      outS false p1 a b p2 -> inS M q1 a b q2 L ->
      tauS M (dPar p1 q1) a b (dPar p2 q2) L
  | tComR : forall p1 q1 p2 q2 a b L,
      outS false p1 a b p2 -> inS M q1 a b q2 L ->
      tauS M (dPar q1 p1) a b (dPar q2 p2) L
  | tClsL : forall p1 q1 p2 q2 a b L,
      outS true p1 a b p2 -> inS M q1 a b q2 L ->
      tauS M (dPar p1 q1) a b (dNu (fst b) (snd b) (dPar p2 q2)) L
  | tClsR : forall p1 q1 p2 q2 a b L,
      outS true p1 a b p2 -> inS M q1 a b q2 L ->
      tauS M (dPar q1 p1) a b (dNu (fst b) (snd b) (dPar q2 p2)) L
  | tL : forall p a b p' q L, tauS M p a b p' L -> tauS M (dPar p q) a b (dPar p' q) L
  | tR : forall p a b p' q L, tauS M p a b p' L -> tauS M (dPar q p) a b (dPar q p') L
  | tHide : forall p a b p' c L, tauS M p a b p' L ->
      tauS M (dNu (fst c) (snd c) p) a b (dNu (fst c) (snd c) p') L.

(* ---------- environment effects of transitions ---------- *)
Definition Eff_out (ex : bool) (e : Env) (a b : name*name) (e' : Env) : Prop :=
  a <> b /\
  ( (exists pa t t1 t' t2 f, (if ex then f = hid else f = vis) /\
       e a = Some (vis, Chan lin pa t) /\
       type_remove (Chan lin pa t) (Chan lin out t) t1 /\
       e b = Some (f, t') /\ type_remove t' t t2 /\
       eqE e' (upd (upd e b (Some (vis, t2))) a (Some (vis, t1))))
  \/ (exists pa t t' t2 f, (pa = io \/ pa = out) /\ (if ex then f = hid else f = vis) /\
       e a = Some (vis, Chan un pa t) /\
       e b = Some (f, t') /\ type_remove t' t t2 /\
       eqE e' (upd e b (Some (vis, t2))))).

Definition Eff_in (M : nat) (L : list (name*name)) (e : Env) (a b : name*name) (e' : Env) : Prop :=
  a <> b /\
  ( (L = nil /\ exists pa t ta t1 t2 f, f <> hid /\
       e a = Some (vis, Chan lin pa t) /\
       type_remove (Chan lin pa t) (Chan lin inp t) ta /\
       e b = Some (f, t1) /\ type_plus t1 t t2 /\
       eqE e' (upd (upd e b (Some (vis, t2))) a (Some (vis, ta))))
  \/ (exists pol t t1 t2 f, (pol = inp \/ pol = io) /\ f <> hid /\
       e a = Some (vis, Chan un pol t) /\
       e b = Some (f, t1) /\ type_plus t1 t t2 /\
       forall n, e' n = match nwE e L M n with
                        | Some v => Some v
                        | None => upd e b (Some (vis, t2)) n
                        end)).

Definition TauEff (M : nat) (L : list (name*name)) (e : Env) (a b : name*name) (e' : Env) : Prop :=
  a <> b /\
  exists fa fb t s s1, fa <> ill /\ fb <> ill /\ type_remove s t s1 /\
    e b = Some (fb, s) /\
    ( (L = nil /\ e a = Some (fa, Chan lin io t) /\
        eqE e' (upd e a (Some (fa, Chan lin empty t))))
    \/ (e a = Some (fa, Chan un io t) /\
        exists e1, Eff_in M L (upd (upd e a (Some (vis, Chan un io t))) b (Some (vis, s1))) a b e1 /\
          eqE e' (upd (upd e1 b (Some (fb, s))) a (Some (fa, Chan un io t))))).

(* ---------- raising of environments (frame for siblings) ---------- *)
Definition polle (q q' : pol) := pol_cup q q' = q'.

Definition Raise (e e' : Env) : Prop :=
  forall n, match e n, e' n with
  | None, None => True
  | None, Some (f', t') => f' = ill /\ okt t' /\ (forall k, e k <> None -> snd k < snd n)
  | Some (f, t), Some (f', t') =>
      (f' = f \/ (f = ill /\ f' = vis)) /\
      (t' = t \/ exists q q' w, t = Chan un q w /\ t' = Chan un q' w /\ polle q q')
  | Some _, None => False
  end.
Definition PreIn (e : Env) (a b : name*name) : Prop :=
  exists f t1, e b = Some (f, t1) /\ f <> hid /\
    forall m pa t k, e a = Some (k, Chan m pa t) -> exists t2, type_plus t1 t t2.
(* ===== G1a ===== *)

(* ---------- bnd_max ---------- *)
Lemma bnd_max : forall g, bndE (pi_syntax.max (domain g)) (lk g).
Proof.
  induction g as [|[[m f] t] r IH]; intros k Hk.
  - exfalso; apply Hk; reflexivity.
  - destruct m as [m1 m2].
    change (lk ((m1,m2,f,t)::r) k) with (if pair_eq k (m1,m2) then Some (f,t) else lk r k) in Hk.
    change (pi_syntax.max (domain ((m1,m2,f,t)::r))) with
      (if m2 <? pi_syntax.max (domain r) then pi_syntax.max (domain r) else m2).
    destruct (pair_eq k (m1,m2)) eqn:E.
    + apply pair_eq_iff in E; subst; simpl.
      destruct (m2 <? pi_syntax.max (domain r)) eqn:E2.
      * apply Nat.ltb_lt in E2; lia.
      * lia.
    + specialize (IH k Hk).
      destruct (m2 <? pi_syntax.max (domain r)) eqn:E2; [|apply Nat.ltb_ge in E2]; lia.
Qed.

(* ---------- eqE helpers ---------- *)
Lemma g1a_eqE_refl : forall e, eqE e e.
Proof. intros e n; reflexivity. Qed.
Lemma g1a_eqE_sym : forall e1 e2, eqE e1 e2 -> eqE e2 e1.
Proof. intros e1 e2 H n; symmetry; apply H. Qed.
Lemma g1a_eqE_trans : forall e1 e2 e3, eqE e1 e2 -> eqE e2 e3 -> eqE e1 e3.
Proof. intros e1 e2 e3 H1 H2 n; rewrite H1; apply H2. Qed.
Lemma g1a_upd_eqE : forall e e' n v, eqE e e' -> eqE (upd e n v) (upd e' n v).
Proof. intros e e' n v H m; unfold upd; destruct (pdec n m); auto. Qed.
Lemma g1a_splE_eqE : forall e1 e2 e e', splE e1 e2 e -> eqE e e' -> splE e1 e2 e'.
Proof. intros e1 e2 e e' S H n; rewrite <- H; apply S. Qed.
Lemma g1a_consE_eqE : forall e e', consE e -> eqE e e' -> consE e'.
Proof. intros e e' C H n f t Hn; apply (C n f t); rewrite H; auto. Qed.
Lemma g1a_consVI_eqE : forall e e', consVI e -> eqE e e' -> consVI e'.
Proof. intros e e' C H n f t Hn; apply (C n f t); rewrite H; auto. Qed.
Lemma g1a_freshE_eqE : forall x e e', freshE x e -> eqE e e' -> freshE x e'.
Proof.
  intros x e e' [H1 [k [H2 H3]]] H. split; [rewrite <- H; auto|].
  exists k; split; auto; rewrite <- H; auto.
Qed.

(* ---------- TC_ext ---------- *)
Lemma TC_ext : forall e p, TC e p -> forall e', eqE e e' -> TC e' p.
Proof.
  intros e p H. induction H; intros e' He.
  - constructor; eapply g1a_consE_eqE; eauto.
  - econstructor; [rewrite <- He; eauto|].
    apply IHTC. apply g1a_upd_eqE; auto.
  - econstructor; [eapply g1a_splE_eqE; eauto | apply IHTC1, g1a_eqE_refl | apply IHTC2, g1a_eqE_refl].
  - eapply TC_outL; try eassumption; try (rewrite <- He; eauto).
    apply IHTC. repeat apply g1a_upd_eqE; auto.
  - eapply TC_outUn; try eassumption; try (rewrite <- He; eauto).
    apply IHTC. repeat apply g1a_upd_eqE; auto.
  - eapply TC_inL; try eassumption; try (rewrite <- He; eauto).
    + eapply g1a_freshE_eqE; eauto.
    + apply IHTC. repeat apply g1a_upd_eqE; auto.
  - eapply TC_inUn; try eassumption; try (rewrite <- He; eauto).
    + eapply g1a_freshE_eqE; eauto.
    + apply IHTC. repeat apply g1a_upd_eqE; auto.
  - eapply TC_inU; try eassumption; try (rewrite <- He; eauto).
    + eapply g1a_freshE_eqE; eauto.
    + eapply g1a_consVI_eqE; eauto.
    + apply IHTC. repeat apply g1a_upd_eqE; auto.
Qed.

(* ---------- uniqueness for type_remove / type_plus ---------- *)
Lemma g1a_pol_plus_canc : forall x y1 y2 z, pol_plus x y1 z -> pol_plus x y2 z -> y1 = y2.
Proof.
  intros x y1 y2 z H1 H2; inversion H1; inversion H2; subst; congruence.
Qed.

Lemma g1a_pol_plus_fun : forall x y z1 z2, pol_plus x y z1 -> pol_plus x y z2 -> z1 = z2.
Proof.
  intros x y z1 z2 H1 H2; inversion H1; inversion H2; subst; congruence.
Qed.

Lemma g1a_type_remove_det : forall s t r1 r2, type_remove s t r1 -> type_remove s t r2 -> r1 = r2.
Proof.
  intros s t r1 r2 [S1 [P1 U1]] [S2 [P2 U2]].
  destruct s as [m p s'|].
  - destruct m.
    + inversion P1; subst; inversion P2; subst.
      f_equal. eapply g1a_pol_plus_canc; eauto.
    + rewrite U1, U2; auto; do 3 eexists; reflexivity.
  - inversion P1; subst; inversion P2; subst; auto.
Qed.

Lemma g1a_type_plus_fun : forall t1 t t2 t2', type_plus t1 t t2 -> type_plus t1 t t2' -> t2 = t2'.
Proof.
  intros t1 t t2 t2' H1 H2. inversion H1; subst; inversion H2; subst; auto.
  f_equal. eapply g1a_pol_plus_fun; eauto.
Qed.

(* ---------- Eff_out_det ---------- *)
Lemma Eff_out_det : forall ex e a b e1 e2, Eff_out ex e a b e1 -> Eff_out ex e a b e2 -> eqE e1 e2.
Proof.
  intros ex e a b e1 e2 [Hab H1] [_ H2].
  destruct H1 as [(pa & t & t1 & t' & t2 & f & Hf & Ha & Hr1 & Hb & Hr2 & He)
                | (pa & t & t' & t2 & f & Hp & Hf & Ha & Hb & Hr2 & He)];
  destruct H2 as [(pa' & s & s1 & s' & s2 & f' & Hf' & Ha' & Hr1' & Hb' & Hr2' & He')
                | (pa' & s & s' & s2 & f' & Hp' & Hf' & Ha' & Hb' & Hr2' & He')];
  rewrite Ha in Ha'; try discriminate; inversion Ha'; subst;
  rewrite Hb in Hb'; inversion Hb'; subst.
  - assert (t1 = s1) by (eapply g1a_type_remove_det; eauto).
    assert (t2 = s2) by (eapply g1a_type_remove_det; eauto). subst.
    eapply g1a_eqE_trans; [exact He | apply g1a_eqE_sym; exact He'].
  - assert (t2 = s2) by (eapply g1a_type_remove_det; eauto). subst.
    eapply g1a_eqE_trans; [exact He | apply g1a_eqE_sym; exact He'].
Qed.

(* ---------- Eff_in_det ---------- *)
Lemma Eff_in_det : forall M L e a b e1 e2, Eff_in M L e a b e1 -> Eff_in M L e a b e2 -> eqE e1 e2.
Proof.
  intros M L e a b e1 e2 [Hab H1] [_ H2].
  destruct H1 as [(HL & pa & t & ta & t1 & t2 & f & Hf & Ha & Hr1 & Hb & Hr2 & He)
                | (pol & t & t1 & t2 & f & Hp & Hf & Ha & Hb & Hr2 & He)];
  destruct H2 as [(HL' & pa' & s & ta' & s1 & s2 & f' & Hf' & Ha' & Hr1' & Hb' & Hr2' & He')
                | (pol' & s & s1 & s2 & f' & Hp' & Hf' & Ha' & Hb' & Hr2' & He')];
  rewrite Ha in Ha'; try discriminate; inversion Ha'; subst;
  rewrite Hb in Hb'; inversion Hb'; subst.
  - assert (ta = ta') by (eapply g1a_type_remove_det; eauto).
    assert (t2 = s2) by (eapply g1a_type_plus_fun; eauto). subst.
    eapply g1a_eqE_trans; [exact He | apply g1a_eqE_sym; exact He'].
  - assert (t2 = s2) by (eapply g1a_type_plus_fun; eauto). subst.
    intro n. rewrite He, He'. reflexivity.
Qed.

(* ---------- TauEff_det ---------- *)
Lemma TauEff_det : forall M L e a b e1 e2, TauEff M L e a b e1 -> TauEff M L e a b e2 -> eqE e1 e2.
Proof.
  intros M L e a b e1 e2 [Hab H1] [_ H2].
  destruct H1 as (fa & fb & t & s & s1 & Hfa & Hfb & Hr & Hb & H1).
  destruct H2 as (fa' & fb' & t' & s' & s1' & Hfa' & Hfb' & Hr' & Hb' & H2).
  rewrite Hb in Hb'; inversion Hb'; subst.
  destruct H1 as [(HL & Ha & He) | (Ha & x & Hx & He)];
  destruct H2 as [(HL' & Ha' & He') | (Ha' & x' & Hx' & He')];
  rewrite Ha in Ha'; try discriminate; inversion Ha'; subst.
  - eapply g1a_eqE_trans; [exact He | apply g1a_eqE_sym; exact He'].
  - assert (s1 = s1') by (eapply g1a_type_remove_det; eauto). subst.
    assert (eqE x x') by (eapply Eff_in_det; eauto).
    eapply g1a_eqE_trans; [exact He|].
    eapply g1a_eqE_trans; [|apply g1a_eqE_sym; exact He'].
    apply g1a_upd_eqE. apply g1a_upd_eqE. auto.
Qed.

(* ===== G3 ===== *)

(* ================= basic upd lemmas ================= *)
Lemma g3_upd_same : forall e n v, upd e n v n = v.
Proof. intros; unfold upd; destruct (pdec n n); [reflexivity | congruence]. Qed.
Lemma g3_upd_other : forall e n v m, n <> m -> upd e n v m = e m.
Proof. intros; unfold upd; destruct (pdec n m); [congruence | reflexivity]. Qed.

(* ================= TC_mono ================= *)
Definition g3_rat (t t' : piType) : Prop :=
  t' = t \/ exists q q' w, t = Chan un q w /\ t' = Chan un q' w /\ polle q q'.

Definition g3_rp (a a' : option Ent) (fr : Prop) : Prop :=
  match a, a' with
  | None, None => True
  | None, Some (f', t') => f' = ill /\ okt t' /\ fr
  | Some (f, t), Some (f', t') => (f' = f \/ (f = ill /\ f' = vis)) /\ g3_rat t t'
  | Some _, None => False
  end.

Lemma g3_Raise_rp : forall e e', Raise e e' <->
  forall n, g3_rp (e n) (e' n) (forall k, e k <> None -> snd k < snd n).
Proof.
  intros; split; intros H n; specialize (H n); unfold g3_rp, g3_rat;
  destruct (e n) as [[f t]|], (e' n) as [[f' t']|]; auto.
Qed.

Lemma g3_Raise_some : forall e e' n f t, Raise e e' -> e n = Some (f,t) ->
  exists f' t', e' n = Some (f',t') /\ (f' = f \/ (f = ill /\ f' = vis)) /\ g3_rat t t'.
Proof.
  intros e e' n f t H E. apply g3_Raise_rp in H. specialize (H n). rewrite E in H.
  destruct (e' n) as [[f' t']|]; [|contradiction].
  exists f', t'. auto.
Qed.

Lemma g3_Raise_dom : forall e e' k, Raise e e' -> e k <> None -> e' k <> None.
Proof.
  intros e e' k H Hk. destruct (e k) as [[f t]|] eqn:E; [|congruence].
  destruct (g3_Raise_some _ _ _ _ _ H E) as (f' & t' & E' & _). rewrite E'; discriminate.
Qed.

Lemma g3_Raise_fresh : forall e e' x, Raise e e' -> e x = None ->
  (exists k, e k <> None /\ snd x < snd k) -> e' x = None.
Proof.
  intros e e' x H Hx [k [Hk Hlt]]. apply g3_Raise_rp in H. specialize (H x).
  rewrite Hx in H. destruct (e' x) as [[f t]|]; [|reflexivity].
  destruct H as (_ & _ & H). specialize (H k Hk). lia.
Qed.

Lemma g3_Raise_upd_some : forall e e' n f t f' t', Raise e e' -> e n <> None ->
  (f' = f \/ (f = ill /\ f' = vis)) -> g3_rat t t' ->
  Raise (upd e n (Some (f,t))) (upd e' n (Some (f',t'))).
Proof.
  intros e e' n f t f' t' H Hn Hf Ht. apply g3_Raise_rp. intro m.
  destruct (pdec n m) as [<-|Hne].
  - rewrite !g3_upd_same. simpl. auto.
  - rewrite !g3_upd_other by auto. apply g3_Raise_rp in H. specialize (H m).
    destruct (e m) as [[fm tm]|]; [exact H|].
    destruct (e' m) as [[fm' tm']|]; [|exact H].
    destruct H as (H1 & H2 & H3). repeat split; auto.
    intros k Hk. destruct (pdec n k) as [<-|Hnk].
    + apply H3; auto.
    + rewrite g3_upd_other in Hk by auto. apply H3; auto.
Qed.

Lemma g3_Raise_upd_new : forall e e' x a, Raise e e' -> e x = None ->
  (exists k, e k <> None /\ snd x < snd k) ->
  Raise (upd e x (Some a)) (upd e' x (Some a)).
Proof.
  intros e e' x [f t] H Hx Hk. apply g3_Raise_rp. intro m.
  destruct (pdec x m) as [<-|Hne].
  - rewrite !g3_upd_same. simpl. split; [auto | left; reflexivity].
  - rewrite !g3_upd_other by auto. apply g3_Raise_rp in H. specialize (H m).
    destruct (e m) as [[fm tm]|] eqn:Em; [exact H|].
    destruct (e' m) as [[fm' tm']|]; [|exact H].
    destruct H as (H1 & H2 & H3). repeat split; auto.
    intros k Hkk. destruct (pdec x k) as [<-|Hnk].
    + destruct Hk as [k0 [Hk0 Hlt]]. specialize (H3 k0 Hk0). lia.
    + rewrite g3_upd_other in Hkk by auto. apply H3; auto.
Qed.

Lemma g3_cup_trans : forall a b c, pol_cup a b = b -> pol_cup b c = c -> pol_cup a c = c.
Proof. intros [] [] []; simpl; congruence. Qed.

Lemma g3_polle_sub : forall m a b w, pol_cup a b = b -> type_sub (Chan m a w) (Chan m b w).
Proof.
  intros m a b w H. destruct a, b; simpl in H; try discriminate;
  first [apply Ts_id | apply Ts_empty | apply Ts_inp | apply Ts_out].
Qed.

Lemma g3_cup_idem : forall a, pol_cup a a = a.
Proof. intros []; reflexivity. Qed.

Lemma g3_rat_remove : forall t' t'n t t2, g3_rat t' t'n -> type_remove t' t t2 ->
  exists t2n, type_remove t'n t t2n /\ g3_rat t2 t2n.
Proof.
  intros t' t'n t t2 [-> | (q & q' & w & -> & -> & Hq)] Hr.
  - exists t2; split; [exact Hr | left; reflexivity].
  - destruct Hr as (Hs & Hp & Hu). specialize (Hu (ex_intro _ q (ex_intro _ w eq_refl))). subst t2.
    inversion Hp; subst. rewrite H3.
    exists (Chan un q' w). split; [|right; exists q, q', w; auto].
    unfold polle in Hq.
    assert (Hc : pol_cup p1 q' = q') by (eapply g3_cup_trans; eauto).
    split; [|split].
    + apply g3_polle_sub; auto.
    + pose proof (Tp_UnPlus p1 q' w) as Hx. rewrite Hc in Hx. exact Hx.
    + intros _. reflexivity.
Qed.

Lemma g3_rat_un : forall p t t', g3_rat (Chan un p t) t' ->
  exists p', t' = Chan un p' t /\ polle p p'.
Proof.
  intros p t t' [-> | (q & q' & w & H1 & -> & Hq)].
  - exists p. split; [reflexivity | apply g3_cup_idem].
  - inversion H1; subst. exists q'; auto.
Qed.

Lemma g3_rat_lin : forall p t t', g3_rat (Chan lin p t) t' -> t' = Chan lin p t.
Proof.
  intros p t t' [-> | (q & q' & w & H1 & -> & Hq)]; [reflexivity | discriminate].
Qed.

Lemma g3_polle_io_out : forall p p', (p = io \/ p = out) -> polle p p' -> (p' = io \/ p' = out).
Proof. intros p p' [-> | ->] H; unfold polle in H; destruct p'; simpl in H; auto; discriminate. Qed.
Lemma g3_polle_io_inp : forall p p', (p = io \/ p = inp) -> polle p p' -> (p' = io \/ p' = inp).
Proof. intros p p' [-> | ->] H; unfold polle in H; destruct p'; simpl in H; auto; discriminate. Qed.

Lemma g3_okt_rat : forall t t', okt t -> g3_rat t t' -> okt t'.
Proof. intros t t' H [-> | (q & q' & w & -> & -> & _)]; [exact H | simpl; trivial]. Qed.

Definition g3_up (s en e'n : option Ent) : option Ent :=
  match en, e'n with
  | None, x => x
  | Some (f0,t0), Some (f',t') =>
      match s with
      | Some (f1, ts) => Some ((match f0 with ill => f' | _ => f1 end),
                               (match t0 with Chan un _ _ => t' | _ => ts end))
      | None => None
      end
  | Some _, None => None
  end.

Lemma g3_flag_up : forall f g f' f'', flag_plus f g f' -> (f'' = f' \/ (f' = ill /\ f'' = vis)) ->
  flag_plus (match f' with ill => f'' | _ => f end) (match f' with ill => f'' | _ => g end) f'' /\
  ((match f' with ill => f'' | _ => f end) = f \/ (f = ill /\ (match f' with ill => f'' | _ => f end) = vis)) /\
  ((match f' with ill => f'' | _ => g end) = g \/ (g = ill /\ (match f' with ill => f'' | _ => g end) = vis)).
Proof.
  intros f g f' f'' H Hf. inversion H; subst; simpl;
  destruct Hf as [-> | [Hx ->]]; try discriminate; simpl; repeat split; try (left; reflexivity); try (right; split; reflexivity); try constructor.
Qed.

Lemma g3_split_pt : forall a1 a2 a a' fr, comb a1 a2 a -> g3_rp a a' fr ->
  comb (g3_up a1 a a') (g3_up a2 a a') a' /\ g3_rp a1 (g3_up a1 a a') fr /\
  g3_rp a2 (g3_up a2 a a') fr.
Proof.
  intros a1 a2 a a' fr H Hr. inversion H; subst; unfold g3_rp in Hr.
  - destruct a' as [[f' t']|]; simpl.
    + destruct Hr as (-> & Hok & Hfr).
      destruct t' as [m p t|]; [destruct m | ]; simpl.
      * simpl in Hok. subst. repeat split; auto; try constructor; constructor.
      * repeat split; auto; constructor; constructor.
      * repeat split; auto; constructor; constructor.
    + repeat split; auto; constructor.
  - destruct a' as [[f'' t'']|]; [|contradiction]. destruct Hr as [Hf Ht].
    apply g3_rat_lin in Ht. subst t''. simpl.
    destruct (g3_flag_up f g f' f'' H0 Hf) as (F1 & F2 & F3).
    refine (conj (cLin _ _ _ _ _ _ _ F1 H1) (conj _ _)); (split; [assumption | left; reflexivity]).
  - destruct a' as [[f'' t'']|]; [|contradiction]. destruct Hr as [Hf Ht].
    apply g3_rat_un in Ht as (p' & -> & Hp). simpl.
    destruct (g3_flag_up f g f' f'' H0 Hf) as (F1 & F2 & F3).
    refine (conj (cUn _ _ _ _ _ F1) (conj _ _)); (split; [assumption | right; exists p, p', t; auto]).
  - destruct a' as [[f'' t'']|]; [|contradiction]. destruct Hr as [Hf Ht].
    destruct Ht as [-> | (q & q' & w & H1 & _)]; [|discriminate]. simpl.
    destruct (g3_flag_up f g f' f'' H0 Hf) as (F1 & F2 & F3).
    refine (conj (cTop _ _ _ F1) (conj _ _)); (split; [assumption | left; reflexivity]).
Qed.

Lemma g3_comb_dom1 : forall a b c, comb a b c -> (a = None <-> c = None).
Proof. intros a b c H; inversion H; subst; split; intro; congruence. Qed.
Lemma g3_comb_dom2 : forall a b c, comb a b c -> (b = None <-> c = None).
Proof. intros a b c H; inversion H; subst; split; intro; congruence. Qed.

Lemma g3_rp_mono : forall a a' fr fr', g3_rp a a' fr -> (fr -> fr') -> g3_rp a a' fr'.
Proof.
  intros a a' fr fr' H Hi. unfold g3_rp in *.
  destruct a as [[f t]|], a' as [[f' t']|]; auto.
  destruct H as (H1 & H2 & H3); auto.
Qed.

Lemma g3_Raise_split : forall e1 e2 e e', splE e1 e2 e -> Raise e e' ->
  exists e1' e2', splE e1' e2' e' /\ Raise e1 e1' /\ Raise e2 e2'.
Proof.
  intros e1 e2 e e' Hs HR.
  exists (fun n => g3_up (e1 n) (e n) (e' n)), (fun n => g3_up (e2 n) (e n) (e' n)).
  apply g3_Raise_rp in HR.
  assert (P : forall n, comb (g3_up (e1 n) (e n) (e' n)) (g3_up (e2 n) (e n) (e' n)) (e' n) /\
     g3_rp (e1 n) (g3_up (e1 n) (e n) (e' n)) (forall k, e k <> None -> snd k < snd n) /\
     g3_rp (e2 n) (g3_up (e2 n) (e n) (e' n)) (forall k, e k <> None -> snd k < snd n))
    by (intro n; apply g3_split_pt; [apply Hs | apply HR]).
  split; [|split].
  - intro n. apply P.
  - apply g3_Raise_rp. intro n. destruct (P n) as (_ & H1 & _).
    eapply g3_rp_mono; [exact H1|]. intros Hf k Hk. apply Hf.
    intro Hc. apply Hk. apply (g3_comb_dom1 _ _ _ (Hs k)). exact Hc.
  - apply g3_Raise_rp. intro n. destruct (P n) as (_ & _ & H1).
    eapply g3_rp_mono; [exact H1|]. intros Hf k Hk. apply Hf.
    intro Hc. apply Hk. apply (g3_comb_dom2 _ _ _ (Hs k)). exact Hc.
Qed.

Lemma g3_upd_nn : forall e m a n, e n <> None -> upd e m (Some a) n <> None.
Proof. intros e m a n H. unfold upd. destruct (pdec m n); [discriminate | exact H]. Qed.

Lemma g3_vis_flag2 : forall f', (f' = vis \/ (vis = ill /\ f' = vis)) -> f' = vis.
Proof. intros f' [H | [H _]]; [exact H | discriminate]. Qed.

Lemma g3_hid_flag : forall f', (f' = hid \/ (hid = ill /\ f' = vis)) -> f' = hid.
Proof. intros f' [H | [H _]]; [exact H | discriminate]. Qed.

Lemma g3_Raise_vis : forall e e' n t, Raise e e' -> e n = Some (vis, t) ->
  exists t', e' n = Some (vis, t') /\ g3_rat t t'.
Proof.
  intros e e' n t HR H. destruct (g3_Raise_some _ _ _ _ _ HR H) as (f' & t' & E & Hf & Ht).
  apply g3_vis_flag2 in Hf. subst. eauto.
Qed.

Lemma g3_Raise_vis_lin : forall e e' n p t, Raise e e' -> e n = Some (vis, Chan lin p t) ->
  e' n = Some (vis, Chan lin p t).
Proof.
  intros. destruct (g3_Raise_vis _ _ _ _ H H0) as (t' & E & Ht).
  apply g3_rat_lin in Ht. subst. exact E.
Qed.

Lemma g3_Raise_vis_un : forall e e' n p t, Raise e e' -> e n = Some (vis, Chan un p t) ->
  exists p', e' n = Some (vis, Chan un p' t) /\ polle p p'.
Proof.
  intros. destruct (g3_Raise_vis _ _ _ _ H H0) as (t' & E & Ht).
  apply g3_rat_un in Ht as (p' & -> & Hp). eauto.
Qed.

Lemma g3_Raise_freshE : forall e e' x, Raise e e' -> freshE x e -> freshE x e'.
Proof.
  intros e e' x HR [Hx [k [Hk Hlt]]]. split.
  - eapply g3_Raise_fresh; eauto.
  - exists k. split; [eapply g3_Raise_dom; eauto | exact Hlt].
Qed.

Lemma TC_mono : forall e q, TC e q -> forall e', Raise e e' -> TC e' q.
Proof.
  intros e q H. induction H; intros e' HR.
  - constructor. intros n f t Hn. pose proof (proj1 (g3_Raise_rp _ _) HR n) as HR'.
    rewrite Hn in HR'. unfold g3_rp in HR'.
    destruct (e n) as [[f0 t0]|] eqn:E.
    + destruct HR' as [_ Ht]. eapply g3_okt_rat; [eapply H; exact E | exact Ht].
    + destruct HR' as (_ & Hok & _). exact Hok.
  - destruct (g3_Raise_some _ _ _ _ _ HR H) as (f' & t' & E' & Hf & Ht).
    apply g3_hid_flag in Hf. subst f'.
    eapply TC_new; [exact E'|].
    apply IHTC. apply g3_Raise_upd_some; [exact HR | rewrite H; discriminate | left; reflexivity | exact Ht].
  - destruct (g3_Raise_split _ _ _ _ H HR) as (e1' & e2' & Hs & R1 & R2).
    eapply TC_par; [exact Hs | apply IHTC1; exact R1 | apply IHTC2; exact R2].
  - 
    destruct (g3_Raise_vis _ _ _ _ HR H2) as (tv & Ev & Htv).
    destruct (g3_rat_remove _ _ _ _ Htv H0) as (t2n & Hr2 & Ht2).
    eapply TC_outL with (t2 := t2n); [exact H | exact Hr2 | exact (g3_Raise_vis_lin _ _ _ _ _ HR H1) | exact Ev | exact H3 |].
    apply IHTC.
    apply g3_Raise_upd_some.
    + apply g3_Raise_upd_some; [exact HR | rewrite H2; discriminate | left; reflexivity | exact Ht2].
    + apply g3_upd_nn. rewrite H1; discriminate.
    + left; reflexivity.
    + left; reflexivity.
  - destruct (g3_Raise_vis_un _ _ _ _ _ HR H1) as (p' & Eu & Hp).
    destruct (g3_Raise_vis _ _ _ _ HR H2) as (tv & Ev & Htv).
    destruct (g3_rat_remove _ _ _ _ Htv H0) as (t2n & Hr2 & Ht2).
    eapply TC_outUn with (t2 := t2n) (p := p'); [apply g3_polle_io_out with p; auto | exact Hr2 | exact Eu | exact Ev |].
    apply IHTC.
    apply g3_Raise_upd_some; [exact HR | rewrite H2; discriminate | left; reflexivity | exact Ht2].
  - pose proof (g3_Raise_vis_lin _ _ _ _ _ HR H0) as Eu.
    eapply TC_inL; [exact H | exact Eu | eapply g3_Raise_freshE; eauto |].
    apply IHTC.
    destruct H1 as [Hy Hk].
    apply g3_Raise_upd_some.
    + apply g3_Raise_upd_new; auto.
    + apply g3_upd_nn. rewrite H0; discriminate.
    + left; reflexivity.
    + left; reflexivity.
  - destruct (g3_Raise_vis_un _ _ _ _ _ HR H0) as (p' & Eu & Hp).
    eapply TC_inUn with (p := p'); [apply g3_polle_io_inp with p; auto | exact Eu | eapply g3_Raise_freshE; eauto |].
    apply IHTC. destruct H1 as [Hy Hk]. apply g3_Raise_upd_new; auto.
  - destruct (g3_Raise_vis_un _ _ _ _ _ HR H0) as (p' & Eu & Hp).
    eapply TC_inU with (p := p'); [apply g3_polle_io_inp with p; auto | exact Eu | eapply g3_Raise_freshE; eauto | |].
    + intros n f t9 Hn Hf. pose proof (proj1 (g3_Raise_rp _ _) HR n) as HR'.
      rewrite Hn in HR'. unfold g3_rp in HR'.
      destruct (e n) as [[f0 t0]|] eqn:E.
      * destruct HR' as [Hff Ht]. eapply g3_okt_rat; [eapply H2; [exact E |] | exact Ht].
        destruct Hff as [-> | [-> _]]; [exact Hf | discriminate].
      * destruct HR' as (_ & Hok & _). exact Hok.
    + apply IHTC. destruct H1 as [Hy Hk]. apply g3_Raise_upd_new; auto.
Qed.

(* ================= TC_subst : type algebra ================= *)
Definition g3_pay (t : piType) : option piType :=
  match t with Chan _ _ w => Some w | Top => None end.

Lemma g3_sub_pay : forall t t', type_sub t t' -> g3_pay t = g3_pay t'.
Proof. intros t t' H; inversion H; reflexivity. Qed.

Lemma g3_plus_pay : forall a b c, type_plus a b c -> g3_pay a = g3_pay b /\ g3_pay b = g3_pay c.
Proof. intros a b c H; inversion H; split; reflexivity. Qed.

Lemma g3_noself : forall w m p, w <> Chan m p w.
Proof.
  induction w as [m0 p0 w0 IH|]; intros m p H; [|discriminate].
  inversion H; subst. eapply IH. eauto.
Qed.

Lemma g3_K : forall t' t t2, type_remove t' t t2 -> g3_pay t' = Some t -> False.
Proof.
  intros t' t t2 [Hs _] Hp. apply g3_sub_pay in Hs. rewrite Hp in Hs.
  destruct t as [m p w|]; simpl in Hs; [|discriminate]. inversion Hs. eapply g3_noself. eauto.
Qed.

Lemma g3_pol_comm : forall a b c, pol_plus a b c -> pol_plus b a c.
Proof. intros a b c H; inversion H; constructor. Qed.

Lemma g3_cup_comm : forall a b, pol_cup a b = pol_cup b a.
Proof. intros [] []; reflexivity. Qed.

Lemma g3_plus_comm : forall a b c, type_plus a b c -> type_plus b a c.
Proof.
  intros a b c H; inversion H; subst.
  - constructor.
  - constructor. apply g3_pol_comm; auto.
  - rewrite g3_cup_comm. constructor.
Qed.

Lemma g3_plus_lin_r : forall tb p t tm, type_plus tb (Chan lin p t) tm ->
  exists pb pm, tb = Chan lin pb t /\ tm = Chan lin pm t /\ pol_plus pb p pm.
Proof. intros tb p t tm H; inversion H; subst; eauto. Qed.
Lemma g3_plus_lin_l : forall tx p t tm, type_plus (Chan lin p t) tx tm ->
  exists px pm, tx = Chan lin px t /\ tm = Chan lin pm t /\ pol_plus p px pm.
Proof. intros tb p t tm H; inversion H; subst; eauto. Qed.
Lemma g3_plus_un_r : forall tb p t tm, type_plus tb (Chan un p t) tm ->
  exists pb, tb = Chan un pb t /\ tm = Chan un (pol_cup pb p) t.
Proof. intros tb p t tm H; inversion H; subst; eauto. Qed.
Lemma g3_plus_un_l : forall tx p t tm, type_plus (Chan un p t) tx tm ->
  exists px, tx = Chan un px t /\ tm = Chan un (pol_cup p px) t.
Proof. intros tb p t tm H; inversion H; subst; eauto. Qed.

Lemma g3_okt_plus : forall a b c, okt a -> okt b -> type_plus a b c -> okt c.
Proof.
  intros a b c Ha Hb H; inversion H; subst; simpl in *; auto.
  inversion H0; subst; auto; discriminate.
Qed.

Lemma g3_pol_assoc : forall pb px pm ps px2, pol_plus pb px pm -> pol_plus ps px2 px ->
  exists pm2, pol_plus pb px2 pm2 /\ pol_plus ps pm2 pm.
Proof.
  intros pb px pm ps px2 H1 H2.
  destruct pb, ps, px2; inversion H2; subst; inversion H1; subst;
  eexists; split; first [apply Pp_emptyL | apply Pp_emptyR | apply Pp_inpL | apply Pp_inpR].
Qed.

Lemma g3_pol_sub : forall m a b c w, pol_plus a b c -> type_sub (Chan m a w) (Chan m c w).
Proof. intros m a b c w H; inversion H; subst; constructor. Qed.

Lemma g3_cup_fact : forall ps pb px, pol_cup ps px = px -> pol_cup ps (pol_cup pb px) = pol_cup pb px.
Proof. intros [] [] []; simpl; congruence. Qed.

Lemma g3_R1 : forall tb tx tm s tx2, type_remove tx s tx2 -> type_plus tb tx tm ->
  exists tm2, type_remove tm s tm2 /\ type_plus tb tx2 tm2.
Proof.
  intros tb tx tm s tx2 [Hs [Hp Hu]] H. inversion H as [| pb px pm w Hpl | pb px w]; subst.
  - (* Top *) inversion Hs; subst. inversion Hp; subst.
    exists Top. split; [|constructor]. split; [constructor | split; [constructor | intros [? [? ?]]; discriminate]].
  - (* lin *)
    inversion Hp as [| ps px2 px' w' Hq | ]; subst.
    destruct (g3_pol_assoc _ _ _ _ _ Hpl Hq) as (pm2 & A1 & A2).
    exists (Chan lin pm2 w). split; [|constructor; auto].
    split; [eapply g3_pol_sub; eauto | split; [constructor; auto | intros [? [? Hx]]; discriminate]].
  - (* un *)
    inversion Hp as [| | ps px2 w']; subst.
    assert (E : px2 = pol_cup ps px2).
    { assert (Hu' := Hu (ex_intro _ _ (ex_intro _ _ eq_refl))). injection Hu' as Hx. exact Hx. }
    pose proof (Tp_UnPlus pb px2 w) as H1.
    assert (E' : pol_cup ps px2 = px2) by auto. rewrite E'.
    pose proof (g3_cup_fact ps pb px2 E') as F.
    exists (Chan un (pol_cup pb px2) w).
    split; [|constructor].
    split; [|split; [|intros _; reflexivity]].
    + apply g3_polle_sub. exact F.
    + pose proof (Tp_UnPlus ps (pol_cup pb px2) w) as Hx. rewrite F in Hx. exact Hx.
Qed.

Lemma g3_R1b : forall tb tx tm s tb2, type_remove tb s tb2 -> type_plus tb tx tm ->
  exists tm2, type_remove tm s tm2 /\ type_plus tb2 tx tm2.
Proof.
  intros. destruct (g3_R1 tx tb tm s tb2 H (g3_plus_comm _ _ _ H0)) as (tm2 & A & B).
  exists tm2; split; auto. apply g3_plus_comm; auto.
Qed.

Definition g3_tc (t1 t2 t : piType) : Prop :=
  comb (Some (ill, t1)) (Some (ill, t2)) (Some (ill, t)).

Lemma g3_comb_tc : forall f1 t1 f2 t2 f t,
  comb (Some (f1, t1)) (Some (f2, t2)) (Some (f, t)) <-> flag_plus f1 f2 f /\ g3_tc t1 t2 t.
Proof.
  intros; split.
  - intro H; inversion H; subst; split; auto; constructor; auto; constructor.
  - intros [Hf Ht]. inversion Ht; subst; constructor; auto.
Qed.

Lemma g3_pol4 : forall p1 q1 r1 r2 pb px pm, pol_plus p1 q1 pb -> pol_plus r1 r2 px -> pol_plus pb px pm ->
  exists y1 y2, pol_plus p1 r1 y1 /\ pol_plus q1 r2 y2 /\ pol_plus y1 y2 pm.
Proof.
  intros p1 q1 r1 r2 pb px pm H1 H2 H3.
  destruct p1, q1, r1, r2; inversion H1; subst; inversion H2; subst; inversion H3; subst;
  eexists; eexists; repeat split; first [apply Pp_emptyL | apply Pp_emptyR | apply Pp_inpL | apply Pp_inpR].
Qed.

Lemma g3_4way : forall tb1 tb2 tb tx1 tx2 tx tm, g3_tc tb1 tb2 tb -> g3_tc tx1 tx2 tx -> type_plus tb tx tm ->
  exists y1 y2, type_plus tb1 tx1 y1 /\ type_plus tb2 tx2 y2 /\ g3_tc y1 y2 tm.
Proof.
  intros tb1 tb2 tb tx1 tx2 tx tm Hb Hx Hp. unfold g3_tc in *.
  inversion Hb; subst; inversion Hx; subst; inversion Hp; subst; try discriminate.
  - destruct (g3_pol4 _ _ _ _ _ _ _ H6 H8 H7) as (y1 & y2 & A & B & C).
    exists (Chan lin y1 t0), (Chan lin y2 t0). repeat split; constructor; auto.
  - exists (Chan un (pol_cup p p0) t0), (Chan un (pol_cup p p0) t0). repeat split; try constructor. all: try apply Fp_ii.

  - exists Top, Top. repeat split; try constructor. all: try apply Fp_ii.
Qed.

(* ================= TC_subst : merged environments ================= *)
Definition g3_mrg (x b : name*name) (e0 e : Env) : Prop :=
  x <> b /\ e x = None /\ (exists k, e0 k <> None /\ snd x < snd k) /\
  (forall n, n <> x -> n <> b -> e n = e0 n) /\
  exists fb tb tx tm, fb <> hid /\ e0 x = Some (vis, tx) /\ e0 b = Some (fb, tb) /\
    type_plus tb tx tm /\ e b = Some (vis, tm).

Lemma g3_mrg_other : forall x b e0 e n a, g3_mrg x b e0 e -> n <> x -> n <> b ->
  g3_mrg x b (upd e0 n (Some a)) (upd e n (Some a)).
Proof.
  intros x b e0 e n a (Hxb & Hx & (k & Hk & Hlt) & Hoth & fb & tb & tx & tm & Hfb & E0x & E0b & Hp & Eb) Hnx Hnb.
  repeat split; auto.
  - rewrite g3_upd_other; auto.
  - exists k. split; [apply g3_upd_nn; auto | exact Hlt].
  - intros m Hmx Hmb. destruct (pdec n m) as [<-|Hnm].
    + rewrite !g3_upd_same; reflexivity.
    + rewrite !g3_upd_other by auto. apply Hoth; auto.
  - exists fb, tb, tx, tm. rewrite !g3_upd_other by auto. repeat split; auto.
Qed.

Lemma g3_mrg_b : forall x b e0 e fb' tb' tx tm', g3_mrg x b e0 e -> fb' <> hid ->
  e0 x = Some (vis, tx) -> type_plus tb' tx tm' ->
  g3_mrg x b (upd e0 b (Some (fb', tb'))) (upd e b (Some (vis, tm'))).
Proof.
  intros x b e0 e fb' tb' tx tm' (Hxb & Hx & (k & Hk & Hlt) & Hoth & fb & tb & tx0 & tm & Hfb & E0x & E0b & Hp & Eb) Hf' E0x' Hp'.
  repeat split; auto.
  - rewrite g3_upd_other; auto.
  - exists k. split; [apply g3_upd_nn; auto | exact Hlt].
  - intros m Hmx Hmb. rewrite !g3_upd_other by auto. apply Hoth; auto.
  - exists fb', tb', tx, tm'. rewrite g3_upd_other by auto. rewrite !g3_upd_same.
    repeat split; auto.
Qed.

Lemma g3_mrg_x : forall x b e0 e tx' tm' fb tb, g3_mrg x b e0 e ->
  e0 b = Some (fb, tb) -> type_plus tb tx' tm' ->
  g3_mrg x b (upd e0 x (Some (vis, tx'))) (upd e b (Some (vis, tm'))).
Proof.
  intros x b e0 e tx' tm' fb0 tb0 (Hxb & Hx & (k & Hk & Hlt) & Hoth & fb & tb & tx0 & tm & Hfb & E0x & E0b & Hp & Eb) E0b' Hp'.
  repeat split; auto.
  - rewrite g3_upd_other; auto.
  - exists k. split; [apply g3_upd_nn; auto | exact Hlt].
  - intros m Hmx Hmb. rewrite g3_upd_other by auto. rewrite g3_upd_other by auto. apply Hoth; auto.
  - rewrite E0b in E0b'. injection E0b' as <- <-.
    exists fb, tb, tx', tm'. rewrite g3_upd_same. rewrite g3_upd_other by auto. rewrite g3_upd_same.
    repeat split; auto.
Qed.

Lemma g3_mrg_dom : forall x b e0 e n, g3_mrg x b e0 e -> n <> x -> e0 n <> None -> e n <> None.
Proof.
  intros x b e0 e n (Hxb & Hx & Hk & Hoth & fb & tb & tx & tm & Hfb & E0x & E0b & Hp & Eb) Hnx Hn.
  destruct (pdec n b) as [->|Hnb]; [rewrite Eb; discriminate | rewrite Hoth; auto].
Qed.

Lemma g3_mrg_fresh : forall x b e0 e y, g3_mrg x b e0 e -> freshE y e0 -> freshE y e.
Proof.
  intros x b e0 e y Hm [Hy [k [Hk Hlt]]].
  pose proof Hm as Hm'.
  destruct Hm' as (Hxb & Hx & (k0 & Hk0 & Hlt0) & Hoth & fb & tb & tx & tm & Hfb & E0x & E0b & Hp & Eb).
  assert (Hyx : y <> x) by (intro; subst; rewrite Hy in E0x; discriminate).
  assert (Hyb : y <> b) by (intro; subst; rewrite Hy in E0b; discriminate).
  split.
  - rewrite Hoth; auto.
  - destruct (pdec k x) as [->|Hkx].
    + exists k0. split; [|lia]. apply (g3_mrg_dom x b e0 e k0 Hm); auto.
      intro; subst; lia.
    + exists k. split; [|exact Hlt]. apply (g3_mrg_dom x b e0 e k Hm); auto.
Qed.

Lemma g3_mrg_upd_new : forall x b e0 e y a, g3_mrg x b e0 e -> freshE y e0 ->
  g3_mrg x b (upd e0 y (Some a)) (upd e y (Some a)).
Proof.
  intros x b e0 e y a Hm Hf. apply g3_mrg_other; auto.
  - intro; subst. destruct Hf as [Hy _]. destruct Hm as (_ & _ & _ & _ & fb & tb & tx & tm & _ & E & _). rewrite Hy in E; discriminate.
  - intro; subst. destruct Hf as [Hy _]. destruct Hm as (_ & _ & _ & _ & fb & tb & tx & tm & _ & _ & E & _). rewrite Hy in E; discriminate.
Qed.

(* ---- syntax ---- *)
Definition g3_sb (x b u : name*name) : name*name := if pdec u x then b else u.

Lemma g3_mv : forall u x b, mv (fst u, snd u) (fst x, snd x) (fst b, snd b) =
  (fst (g3_sb x b u), snd (g3_sb x b u)).
Proof.
  intros [u1 u2] [x1 x2] [b1 b2]. unfold mv, g3_sb. cbn [fst snd].
  destruct (pdec (u1,u2) (x1,x2)) as [E|N].
  - inversion E; subst. rewrite !Nat.eqb_refl. reflexivity.
  - destruct (u1 =? x1) eqn:A; destruct (u2 =? x2) eqn:B; simpl; try reflexivity.
    exfalso; apply N. apply Nat.eqb_eq in A. apply Nat.eqb_eq in B. subst. reflexivity.
Qed.

Lemma g3_pmap_out : forall u v q x b,
  pmap (dOut (fst u) (snd u) (fst v) (snd v) q) (fst x) (snd x) (fst b) (snd b) =
  dOut (fst (g3_sb x b u)) (snd (g3_sb x b u)) (fst (g3_sb x b v)) (snd (g3_sb x b v))
       (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof. intros. simpl. rewrite !g3_mv. reflexivity. Qed.

Lemma g3_pmap_inp : forall u y q x b,
  pmap (dInp (fst u) (snd u) (fst y) (snd y) q) (fst x) (snd x) (fst b) (snd b) =
  dInp (fst (g3_sb x b u)) (snd (g3_sb x b u)) (fst y) (snd y)
       (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof. intros. simpl. rewrite !g3_mv. reflexivity. Qed.

Lemma g3_pmap_bang : forall u y q x b,
  pmap (dBang (fst u) (snd u) (fst y) (snd y) q) (fst x) (snd x) (fst b) (snd b) =
  dBang (fst (g3_sb x b u)) (snd (g3_sb x b u)) (fst y) (snd y)
       (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof. intros. simpl. rewrite !g3_mv. reflexivity. Qed.

Definition g3_pm (q : dproc) (x b : name*name) : dproc := pmap q (fst x) (snd x) (fst b) (snd b).

Ltac g3_open Hm :=
  let H := fresh "Hm0" in
  pose proof Hm as H;
  destruct H as (?Hxb & ?Hx & ?Hk & ?Hoth & ?fb & ?tb & ?tx & ?tm & ?Hfb & ?E0x & ?E0b & ?Hp & ?Eb).

Lemma g3_s_nil : forall x b e0 e, consE e0 -> g3_mrg x b e0 e -> consE e.
Proof.
  intros x b e0 e Hc Hm. g3_open Hm.
  intros n f t Hn. destruct (pdec n x) as [->|Hnx]; [rewrite Hx in Hn; discriminate|].
  destruct (pdec n b) as [->|Hnb].
  - rewrite Eb in Hn. inversion Hn; subst. eapply g3_okt_plus; [eapply Hc; exact E0b | eapply Hc; exact E0x | exact Hp].
  - rewrite Hoth in Hn by auto. eapply Hc; eauto.
Qed.

Lemma g3_s_new : forall x b e0 e n t p, e0 n = Some (hid,t) -> g3_mrg x b e0 e ->
  (forall e1, g3_mrg x b (upd e0 n (Some (vis,t))) e1 -> TC e1 (g3_pm p x b)) ->
  TC e (g3_pm (dNu (fst n) (snd n) p) x b).
Proof.
  intros x b e0 e n t p E Hm IH. g3_open Hm.
  assert (Hnx : n <> x) by (intro; subst; rewrite E in E0x; discriminate).
  assert (Hnb : n <> b) by (intro; subst; rewrite E in E0b; inversion E0b; subst; congruence).
  unfold g3_pm in *. simpl. eapply (TC_new e n t).
  - rewrite Hoth; auto.
  - apply IH. apply g3_mrg_other; auto.
Qed.

Lemma g3_flag_nohid : forall f1 f2 f, flag_plus f1 f2 f -> f <> hid -> f1 <> hid /\ f2 <> hid.
Proof. intros f1 f2 f H Hn; inversion H; subst; split; intro; try discriminate; apply Hn; reflexivity. Qed.

Lemma g3_flag_vis : forall f1 f2, flag_plus f1 f2 vis -> f1 = vis /\ f2 = vis.
Proof. intros f1 f2 H; inversion H; subst; auto. Qed.

Lemma g3_comb_some1 : forall a b c, comb a b (Some c) -> exists c1, a = Some c1.
Proof. intros a b c H; inversion H; subst; eauto. Qed.
Lemma g3_comb_some2 : forall a b c, comb a b (Some c) -> exists c2, b = Some c2.
Proof. intros a b c H; inversion H; subst; eauto. Qed.

Lemma g3_s_par : forall x b e0 e e1 e2 p1 p2, splE e1 e2 e0 -> g3_mrg x b e0 e ->
  (forall e1', g3_mrg x b e1 e1' -> TC e1' (g3_pm p1 x b)) ->
  (forall e2', g3_mrg x b e2 e2' -> TC e2' (g3_pm p2 x b)) ->
  TC e (g3_pm (dPar p1 p2) x b).
Proof.
  intros x b e0 e e1 e2 p1 p2 Hs Hm IH1 IH2. g3_open Hm.
  pose proof (Hs b) as Sb0. rewrite E0b in Sb0.
  pose proof (Hs x) as Sx0. rewrite E0x in Sx0.
  destruct (g3_comb_some1 _ _ _ Sb0) as ([fb1 tb1] & E1b).
  destruct (g3_comb_some2 _ _ _ Sb0) as ([fb2 tb2] & E2b).
  destruct (g3_comb_some1 _ _ _ Sx0) as ([fx1 tx1] & E1x).
  destruct (g3_comb_some2 _ _ _ Sx0) as ([fx2 tx2] & E2x).
  pose proof (Hs b) as Sb. rewrite E1b, E2b, E0b in Sb. apply g3_comb_tc in Sb as [Fb Tb].
  pose proof (Hs x) as Sx. rewrite E1x, E2x, E0x in Sx. apply g3_comb_tc in Sx as [Fx Tx].
  destruct (g3_flag_nohid _ _ _ Fb Hfb) as [Hf1 Hf2].
  destruct (g3_flag_vis _ _ Fx) as [-> ->].
  destruct (g3_4way _ _ _ _ _ _ _ Tb Tx Hp) as (y1 & y2 & P1 & P2 & Ty).
  destruct Hk as (k & Hk & Hlt).
  assert (Hk1 : e1 k <> None).
  { intro H0. apply Hk. pose proof (Hs k) as Sk. rewrite H0 in Sk. apply g3_comb_dom1 in Sk. apply Sk. reflexivity. }
  assert (Hk2 : e2 k <> None).
  { intro H0. apply Hk. pose proof (Hs k) as Sk. rewrite H0 in Sk. apply g3_comb_dom2 in Sk. apply Sk. reflexivity. }
  set (e1m := upd (upd e1 x None) b (Some (vis, y1))).
  set (e2m := upd (upd e2 x None) b (Some (vis, y2))).
  assert (Hxb' : b <> x) by auto.
  assert (M1 : g3_mrg x b e1 e1m).
  { unfold e1m. repeat split; auto.
    - rewrite g3_upd_other by auto. apply g3_upd_same.
    - exists k. split; auto.
    - intros n Hnx Hnb. rewrite !g3_upd_other by auto. reflexivity.
    - exists fb1, tb1, tx1, y1. repeat split; auto. rewrite g3_upd_same. reflexivity. }
  assert (M2 : g3_mrg x b e2 e2m).
  { unfold e2m. repeat split; auto.
    - rewrite g3_upd_other by auto. apply g3_upd_same.
    - exists k. split; auto.
    - intros n Hnx Hnb. rewrite !g3_upd_other by auto. reflexivity.
    - exists fb2, tb2, tx2, y2. repeat split; auto. rewrite g3_upd_same. reflexivity. }
  unfold g3_pm in *. simpl. eapply TC_par with (e1 := e1m) (e2 := e2m).
  - pose proof M1 as M1c. pose proof M2 as M2c. destruct M1c as (_ & X1 & _ & O1 & _). destruct M2c as (_ & X2 & _ & O2 & _).
    assert (B1 : e1m b = Some (vis, y1)) by apply g3_upd_same.
    assert (B2 : e2m b = Some (vis, y2)) by apply g3_upd_same.
    intro n. destruct (pdec n x) as [->|Hnx].
    + rewrite X1, X2, Hx. constructor.
    + destruct (pdec n b) as [->|Hnb].
      * rewrite B1, B2, Eb. apply g3_comb_tc. split; [constructor | exact Ty].
      * rewrite O1, O2, Hoth by auto. apply Hs.
  - apply IH1; exact M1.
  - apply IH2; exact M2.
Qed.

Lemma g3_s_outL : forall x b e0 e u p t v t' q t1 t2,
  type_remove (Chan lin p t) (Chan lin out t) t1 -> type_remove t' t t2 ->
  e0 u = Some (vis, Chan lin p t) -> e0 v = Some (vis, t') -> u <> v -> g3_mrg x b e0 e ->
  (forall e1, g3_mrg x b (upd (upd e0 v (Some (vis,t2))) u (Some (vis,t1))) e1 -> TC e1 (g3_pm q x b)) ->
  TC e (g3_pm (dOut (fst u) (snd u) (fst v) (snd v) q) x b).
Proof.
  intros x b e0 e u p t v t' q t1 t2 R1 R2 Eu Ev Hne Hm IH. g3_open Hm.
  unfold g3_pm in *. rewrite g3_pmap_out. unfold g3_sb. set (q' := pmap q (fst x) (snd x) (fst b) (snd b)) in *.
  destruct (pdec u x) as [Hux|Hux]; destruct (pdec v x) as [Hvx|Hvx]; cbv iota.
  - exfalso; apply Hne; congruence.
  - (* u = x, v <> x *) subst u.
    rewrite E0x in Eu; inversion Eu; subst tx.
    destruct (pdec v b) as [Hvb|Hvb].
    + exfalso. subst v. rewrite E0b in Ev; inversion Ev; subst.
      apply g3_plus_pay in Hp as [A B]. simpl in A. exact (g3_K _ _ _ R2 A).
    + destruct (g3_R1 _ _ _ _ _ R1 Hp) as (tm1 & Rm & Pm).
      destruct (g3_plus_lin_r _ _ _ _ Hp) as (pb & pm & -> & -> & _).
      eapply (TC_outL e b pm t v t' q' tm1 t2); [exact Rm | exact R2 | exact Eb | rewrite Hoth by auto; exact Ev | auto |].
      apply IH.
      eapply g3_mrg_x; [apply g3_mrg_other; eauto | | exact Pm].
      rewrite g3_upd_other by auto. exact E0b.
  - (* u <> x, v = x *) subst v.
    rewrite E0x in Ev; inversion Ev; subst tx.
    destruct (pdec u b) as [Hub|Hub].
    + exfalso. subst u. rewrite E0b in Eu; inversion Eu; subst.
      apply g3_plus_pay in Hp as [A B]. simpl in A. symmetry in A. exact (g3_K _ _ _ R2 A).
    + destruct (g3_R1 _ _ _ _ _ R2 Hp) as (tm2 & Rm & Pm).
      eapply (TC_outL e u p t b tm q' t1 tm2); [exact R1 | exact Rm | rewrite Hoth by auto; exact Eu | exact Eb | auto |].
      apply IH.
      apply g3_mrg_other; auto.
      eapply g3_mrg_x; [exact Hm | exact E0b | exact Pm].
  - destruct (pdec u b) as [Hub|Hub]; destruct (pdec v b) as [Hvb|Hvb].
    + exfalso; apply Hne; congruence.
    + subst u. rewrite E0b in Eu; inversion Eu; subst fb tb.
      destruct (g3_plus_lin_l _ _ _ _ Hp) as (px & pm & -> & -> & _).
      destruct (g3_R1b _ _ _ _ _ R1 Hp) as (tm1 & Rm & Pm).
      eapply (TC_outL e b pm t v t' q' tm1 t2); [exact Rm | exact R2 | exact Eb | rewrite Hoth by auto; exact Ev | auto |].
      apply IH.
      eapply g3_mrg_b; [apply g3_mrg_other; eauto | discriminate | | exact Pm].
      rewrite g3_upd_other by auto. exact E0x.
    + subst v. rewrite E0b in Ev; inversion Ev; subst fb tb.
      destruct (g3_R1b _ _ _ _ _ R2 Hp) as (tm2 & Rm & Pm).
      eapply (TC_outL e u p t b tm q' t1 tm2); [exact R1 | exact Rm | rewrite Hoth by auto; exact Eu | exact Eb | auto |].
      apply IH.
      apply g3_mrg_other; auto.
      eapply g3_mrg_b; [exact Hm | discriminate | exact E0x | exact Pm].
    + eapply (TC_outL e u p t v t' q' t1 t2); [exact R1 | exact R2 | rewrite Hoth by auto; exact Eu | rewrite Hoth by auto; exact Ev | exact Hne |].
      apply IH. apply g3_mrg_other; auto. apply g3_mrg_other; auto.
Qed.

Lemma g3_cup_io : forall a p, (p = io \/ p = out) -> (pol_cup a p = io \/ pol_cup a p = out).
Proof. intros a p [-> | ->]; destruct a; simpl; auto. Qed.
Lemma g3_cup_io' : forall a p, (p = io \/ p = out) -> (pol_cup p a = io \/ pol_cup p a = out).
Proof. intros a p H. rewrite g3_cup_comm. apply g3_cup_io; auto. Qed.
Lemma g3_cup_ii : forall a p, (p = io \/ p = inp) -> (pol_cup a p = io \/ pol_cup a p = inp).
Proof. intros a p [-> | ->]; destruct a; simpl; auto. Qed.
Lemma g3_cup_ii' : forall a p, (p = io \/ p = inp) -> (pol_cup p a = io \/ pol_cup p a = inp).
Proof. intros a p H. rewrite g3_cup_comm. apply g3_cup_ii; auto. Qed.

Lemma g3_s_outUn : forall x b e0 e u p t v t' q t2,
  (p = io \/ p = out) -> type_remove t' t t2 ->
  e0 u = Some (vis, Chan un p t) -> e0 v = Some (vis, t') -> g3_mrg x b e0 e ->
  (forall e1, g3_mrg x b (upd e0 v (Some (vis,t2))) e1 -> TC e1 (g3_pm q x b)) ->
  TC e (g3_pm (dOut (fst u) (snd u) (fst v) (snd v) q) x b).
Proof.
  intros x b e0 e u p t v t' q t2 Hio R2 Eu Ev Hm IH. g3_open Hm.
  unfold g3_pm in *. rewrite g3_pmap_out. unfold g3_sb. set (q' := pmap q (fst x) (snd x) (fst b) (snd b)) in *.
  destruct (pdec u x) as [Hux|Hux]; destruct (pdec v x) as [Hvx|Hvx]; cbv iota.
  - exfalso. subst u v. rewrite Eu in Ev. inversion Ev; subst. exact (g3_K _ _ _ R2 eq_refl).
  - (* u = x, v <> x *) subst u.
    rewrite E0x in Eu; inversion Eu; subst tx.
    destruct (pdec v b) as [Hvb|Hvb].
    + exfalso. subst v. rewrite E0b in Ev; inversion Ev; subst.
      apply g3_plus_pay in Hp as [A B]. simpl in A. exact (g3_K _ _ _ R2 A).
    + destruct (g3_plus_un_r _ _ _ _ Hp) as (pb & -> & ->).
      eapply (TC_outUn e b (pol_cup pb p) t v t' q' t2); [apply g3_cup_io; auto | exact R2 | exact Eb | rewrite Hoth by auto; exact Ev |].
      apply IH. apply g3_mrg_other; auto.
  - (* u <> x, v = x *) subst v.
    rewrite E0x in Ev; inversion Ev; subst tx.
    destruct (pdec u b) as [Hub|Hub].
    + exfalso. subst u. rewrite E0b in Eu; inversion Eu; subst.
      apply g3_plus_pay in Hp as [A B]. simpl in A. symmetry in A. exact (g3_K _ _ _ R2 A).
    + destruct (g3_R1 _ _ _ _ _ R2 Hp) as (tm2 & Rm & Pm).
      eapply (TC_outUn e u p t b tm q' tm2); [exact Hio | exact Rm | rewrite Hoth by auto; exact Eu | exact Eb |].
      apply IH. eapply g3_mrg_x; [exact Hm | exact E0b | exact Pm].
  - destruct (pdec u b) as [Hub|Hub]; destruct (pdec v b) as [Hvb|Hvb].
    + exfalso. subst u v. rewrite Eu in Ev. inversion Ev; subst. exact (g3_K _ _ _ R2 eq_refl).
    + subst u. rewrite E0b in Eu; inversion Eu; subst fb tb.
      destruct (g3_plus_un_l _ _ _ _ Hp) as (px & -> & ->).
      eapply (TC_outUn e b (pol_cup p px) t v t' q' t2); [apply g3_cup_io'; auto | exact R2 | exact Eb | rewrite Hoth by auto; exact Ev |].
      apply IH. apply g3_mrg_other; auto.
    + subst v. rewrite E0b in Ev; inversion Ev; subst fb tb.
      destruct (g3_R1b _ _ _ _ _ R2 Hp) as (tm2 & Rm & Pm).
      eapply (TC_outUn e u p t b tm q' tm2); [exact Hio | exact Rm | rewrite Hoth by auto; exact Eu | exact Eb |].
      apply IH. eapply g3_mrg_b; [exact Hm | discriminate | exact E0x | exact Pm].
    + eapply (TC_outUn e u p t v t' q' t2); [exact Hio | exact R2 | rewrite Hoth by auto; exact Eu | rewrite Hoth by auto; exact Ev |].
      apply IH. apply g3_mrg_other; auto.
Qed.

Lemma g3_fresh_neq : forall x b e0 y, e0 x <> None -> e0 b <> None -> freshE y e0 -> y <> x /\ y <> b.
Proof.
  intros x b e0 y Hx Hb [Hy _]. split; intro; subst; congruence.
Qed.

Lemma g3_s_inL : forall x b e0 e u p t y q t1,
  type_remove (Chan lin p t) (Chan lin inp t) t1 ->
  e0 u = Some (vis, Chan lin p t) -> freshE y e0 -> g3_mrg x b e0 e ->
  (forall e1, g3_mrg x b (upd (upd e0 y (Some (vis,t))) u (Some (vis,t1))) e1 -> TC e1 (g3_pm q x b)) ->
  TC e (g3_pm (dInp (fst u) (snd u) (fst y) (snd y) q) x b).
Proof.
  intros x b e0 e u p t y q t1 R1 Eu Fy Hm IH. g3_open Hm.
  assert (Fy' := g3_mrg_fresh _ _ _ _ _ Hm Fy).
  assert (Hy : y <> x /\ y <> b).
  { apply g3_fresh_neq with (e0 := e0); auto; [rewrite E0x | rewrite E0b]; discriminate. }
  destruct Hy as [Hyx Hyb].
  assert (M1 := g3_mrg_upd_new _ _ _ _ _ (vis,t) Hm Fy).
  unfold g3_pm in *. rewrite g3_pmap_inp. unfold g3_sb. set (q' := pmap q (fst x) (snd x) (fst b) (snd b)) in *.
  destruct (pdec u x) as [Hux|Hux]; cbv iota.
  - subst u. rewrite E0x in Eu; inversion Eu; subst tx.
    destruct (g3_R1 _ _ _ _ _ R1 Hp) as (tm1 & Rm & Pm).
    destruct (g3_plus_lin_r _ _ _ _ Hp) as (pb & pm & -> & -> & _).
    eapply (TC_inL e b pm t y q' tm1); [exact Rm | exact Eb | exact Fy' |].
    apply IH. eapply g3_mrg_x; [exact M1 | | exact Pm].
    rewrite g3_upd_other by auto. exact E0b.
  - destruct (pdec u b) as [Hub|Hub].
    + subst u. rewrite E0b in Eu; inversion Eu; subst fb tb.
      destruct (g3_plus_lin_l _ _ _ _ Hp) as (px & pm & -> & -> & _).
      destruct (g3_R1b _ _ _ _ _ R1 Hp) as (tm1 & Rm & Pm).
      eapply (TC_inL e b pm t y q' tm1); [exact Rm | exact Eb | exact Fy' |].
      apply IH. eapply g3_mrg_b; [exact M1 | discriminate | | exact Pm].
      rewrite g3_upd_other by auto. exact E0x.
    + eapply (TC_inL e u p t y q' t1); [exact R1 | rewrite Hoth by auto; exact Eu | exact Fy' |].
      apply IH. apply g3_mrg_other; auto.
Qed.

Lemma g3_s_inUn : forall x b e0 e u p t y q,
  (p = io \/ p = inp) -> e0 u = Some (vis, Chan un p t) -> freshE y e0 -> g3_mrg x b e0 e ->
  (forall e1, g3_mrg x b (upd e0 y (Some (vis,t))) e1 -> TC e1 (g3_pm q x b)) ->
  TC e (g3_pm (dInp (fst u) (snd u) (fst y) (snd y) q) x b).
Proof.
  intros x b e0 e u p t y q Hio Eu Fy Hm IH. g3_open Hm.
  assert (Fy' := g3_mrg_fresh _ _ _ _ _ Hm Fy).
  assert (M1 := g3_mrg_upd_new _ _ _ _ _ (vis,t) Hm Fy).
  unfold g3_pm in *. rewrite g3_pmap_inp. unfold g3_sb. set (q' := pmap q (fst x) (snd x) (fst b) (snd b)) in *.
  destruct (pdec u x) as [Hux|Hux]; cbv iota.
  - subst u. rewrite E0x in Eu; inversion Eu; subst tx.
    destruct (g3_plus_un_r _ _ _ _ Hp) as (pb & -> & ->).
    eapply (TC_inUn e b (pol_cup pb p) t y q'); [apply g3_cup_ii; auto | exact Eb | exact Fy' |].
    apply IH. exact M1.
  - destruct (pdec u b) as [Hub|Hub].
    + subst u. rewrite E0b in Eu; inversion Eu; subst fb tb.
      destruct (g3_plus_un_l _ _ _ _ Hp) as (px & -> & ->).
      eapply (TC_inUn e b (pol_cup p px) t y q'); [apply g3_cup_ii'; auto | exact Eb | exact Fy' |].
      apply IH. exact M1.
    + eapply (TC_inUn e u p t y q'); [exact Hio | rewrite Hoth by auto; exact Eu | exact Fy' |].
      apply IH. exact M1.
Qed.

Lemma g3_s_consVI : forall x b e0 e, consVI e0 -> g3_mrg x b e0 e -> consVI e.
Proof.
  intros x b e0 e Hc Hm. g3_open Hm.
  intros n f t Hn Hf. destruct (pdec n x) as [->|Hnx]; [rewrite Hx in Hn; discriminate|].
  destruct (pdec n b) as [->|Hnb].
  - rewrite Eb in Hn. inversion Hn; subst.
    eapply g3_okt_plus; [eapply Hc; [exact E0b | exact Hfb] | eapply Hc; [exact E0x | discriminate] | exact Hp].
  - rewrite Hoth in Hn by auto. eapply Hc; eauto.
Qed.

Lemma g3_s_inU : forall x b e0 e u p t y q,
  (p = io \/ p = inp) -> e0 u = Some (vis, Chan un p t) -> freshE y e0 -> consVI e0 -> g3_mrg x b e0 e ->
  (forall e1, g3_mrg x b (upd e0 y (Some (vis,t))) e1 -> TC e1 (g3_pm q x b)) ->
  TC e (g3_pm (dBang (fst u) (snd u) (fst y) (snd y) q) x b).
Proof.
  intros x b e0 e u p t y q Hio Eu Fy Hc Hm IH. g3_open Hm.
  assert (Fy' := g3_mrg_fresh _ _ _ _ _ Hm Fy).
  assert (Hc' := g3_s_consVI _ _ _ _ Hc Hm).
  assert (M1 := g3_mrg_upd_new _ _ _ _ _ (vis,t) Hm Fy).
  unfold g3_pm in *. rewrite g3_pmap_bang. unfold g3_sb. set (q' := pmap q (fst x) (snd x) (fst b) (snd b)) in *.
  destruct (pdec u x) as [Hux|Hux]; cbv iota.
  - subst u. rewrite E0x in Eu; inversion Eu; subst tx.
    destruct (g3_plus_un_r _ _ _ _ Hp) as (pb & -> & ->).
    eapply (TC_inU e b (pol_cup pb p) t y q'); [apply g3_cup_ii; auto | exact Eb | exact Fy' | exact Hc' |].
    apply IH. exact M1.
  - destruct (pdec u b) as [Hub|Hub].
    + subst u. rewrite E0b in Eu; inversion Eu; subst fb tb.
      destruct (g3_plus_un_l _ _ _ _ Hp) as (px & -> & ->).
      eapply (TC_inU e b (pol_cup p px) t y q'); [apply g3_cup_ii'; auto | exact Eb | exact Fy' | exact Hc' |].
      apply IH. exact M1.
    + eapply (TC_inU e u p t y q'); [exact Hio | rewrite Hoth by auto; exact Eu | exact Fy' | exact Hc' |].
      apply IH. exact M1.
Qed.

Lemma g3_subst_gen : forall e0 q, TC e0 q -> forall x b e, g3_mrg x b e0 e -> TC e (g3_pm q x b).
Proof.
  intros e0 q H. induction H; intros x0 b0 ee Hm.
  - unfold g3_pm. simpl. constructor. eapply g3_s_nil; eauto.
  - eapply g3_s_new; eauto.
  - eapply g3_s_par; eauto.
  - eapply g3_s_outL; eauto.
  - eapply g3_s_outUn; eauto.
  - eapply g3_s_inL; eauto.
  - eapply g3_s_inUn; eauto.
  - eapply g3_s_inU; eauto.
Qed.

Lemma TC_subst : forall e0 q x b t t1 t2 f, TC e0 q ->
  e0 x = Some (vis, t) -> e0 b = Some (f, t1) -> f <> hid -> type_plus t1 t t2 -> x <> b ->
  (exists k, e0 k <> None /\ snd x < snd k) ->
  TC (upd (upd e0 x None) b (Some (vis, t2))) (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof.
  intros e0 q x b t t1 t2 f H Ex Eb Hf Hp Hxb Hk.
  apply (g3_subst_gen e0 q H x b). repeat split; auto.
  - rewrite g3_upd_other by auto. apply g3_upd_same.
  - intros n Hnx Hnb. rewrite !g3_upd_other by auto. reflexivity.
  - exists f, t1, t, t2. repeat split; auto. rewrite g3_upd_same. reflexivity.
Qed.

(* ===== G1b ===== *)

(* ---------- comb inversions ---------- *)
Lemma g1b_comb_none : forall a b, comb a b None -> a = None /\ b = None.
Proof. intros a b H; inversion H; auto. Qed.

Lemma g1b_comb_some : forall a b c, comb a b (Some c) -> (exists x, a = Some x) /\ (exists y, b = Some y).
Proof. intros a b c H; inversion H; split; eexists; reflexivity. Qed.

(* ---------- acyclicity ---------- *)
Fixpoint g1b_size (t : piType) : nat := match t with Top => 0 | Chan _ _ t' => S (g1b_size t') end.

Lemma g1b_sub_size : forall s t, type_sub s t -> g1b_size s = g1b_size t.
Proof. intros s t H; inversion H; reflexivity. Qed.

Lemma g1b_no_self : forall m p t t2, ~ type_remove (Chan m p t) t t2.
Proof.
  intros m p t t2 [H _]. apply g1b_sub_size in H. simpl in H. lia.
Qed.

(* ---------- list helpers ---------- *)
Lemma g1b_In_rem : forall g n x, In x (removeEntry n g) -> In x g.
Proof.
  induction g as [|[[m f] t] r IH]; simpl; intros n x H; auto.
  destruct (pair_eq m n); [right; auto|].
  destruct H as [H|H]; [left; auto | right; eauto].
Qed.

Lemma g1b_In_rem_neq : forall g n m f t, In (m,f,t) g -> m <> n -> In (m,f,t) (removeEntry n g).
Proof.
  induction g as [|[[m' f'] t'] r IH]; simpl; intros n m f t H Hne; auto.
  destruct (pair_eq m' n) eqn:E.
  - apply pair_eq_iff in E; subst. destruct H as [H|H]; [inversion H; subst; congruence | auto].
  - simpl. destruct H as [H|H]; [left; auto | right; eauto].
Qed.

Lemma g1b_notin_rem : forall g n, nd g -> ~ In n (domain (removeEntry n g)).
Proof. intros g n H. apply lk_None. apply lk_remove_eq; auto. Qed.

Lemma g1b_lk_cons : forall g n f t m, lk ((n,f,t)::g) m = upd (lk g) n (Some (f,t)) m.
Proof.
  intros. simpl. unfold upd. destruct (pdec n m).
  - subst. rewrite pair_eq_refl. auto.
  - destruct (pair_eq m n) eqn:E; auto. apply pair_eq_iff in E; congruence.
Qed.

Lemma g1b_lk_rem : forall g n m, nd g -> lk (removeEntry n g) m = upd (lk g) n None m.
Proof.
  intros. unfold upd. destruct (pdec n m).
  - subst. apply lk_remove_eq; auto.
  - apply lk_remove_neq; auto.
Qed.

Lemma g1b_lk_cons' : forall g n f t m, lk ((n,f,t)::g) m = if pdec n m then Some (f,t) else lk g m.
Proof. intros. rewrite g1b_lk_cons. reflexivity. Qed.

Lemma g1b_lk_rem' : forall g n m, nd g -> lk (removeEntry n g) m = if pdec n m then None else lk g m.
Proof. intros. rewrite g1b_lk_rem; auto. Qed.

Lemma g1b_nd_fresh : forall g n f t, nd g -> ~ In n (domain g) -> nd ((n,f,t)::g).
Proof. intros. unfold nd in *. simpl. constructor; auto. Qed.

Lemma g1b_nd_set : forall g n f t, nd g -> nd ((n,f,t)::removeEntry n g).
Proof.
  intros. apply g1b_nd_fresh; [apply nd_remove; auto | apply g1b_notin_rem; auto].
Qed.

Lemma g1b_eqE_set : forall g n f t, nd g ->
  eqE (lk ((n,f,t)::removeEntry n g)) (upd (lk g) n (Some (f,t))).
Proof.
  intros g n f t H m. rewrite g1b_lk_cons. unfold upd. destruct (pdec n m); auto.
  rewrite g1b_lk_rem; auto. unfold upd. destruct (pdec n m); [congruence | auto].
Qed.

(* ---------- max ---------- *)
Lemma g1b_max_lt : forall l x, x < pi_syntax.max l -> exists k, In k l /\ x < snd k.
Proof.
  induction l as [|[a b] t IH]; simpl; intros x H; [lia|].
  destruct (b <? pi_syntax.max t) eqn:E.
  - apply Nat.ltb_lt in E. destruct (IH x H) as [k [Hk Hl]]. exists k; auto.
  - exists (a,b). simpl. split; auto.
Qed.

Lemma g1b_lt_max : forall g x k, In k (domain g) -> x < snd k -> x < pi_syntax.max (domain g).
Proof.
  intros g x k Hk Hl.
  assert (lk g k <> None) by (intro H; apply lk_None in H; auto).
  pose proof (bnd_max g k H). lia.
Qed.

(* ---------- cons <-> consE ---------- *)
Lemma g1b_cons_eq : forall g pf g' pf', g = g' -> type_system_rules.cons g pf -> type_system_rules.cons g' pf'.
Proof. intros; subst. rewrite (proof_irrelevance _ pf' pf); auto. Qed.

Lemma g1b_cons_okt : forall g pf, type_system_rules.cons g pf -> nd g -> forall n f t, In (n,f,t) g -> okt t.
Proof.
  intros g pf H. induction H; intros Hnd m f0 t0 HI.
  - subst; destruct HI.
  - inversion H as [? ? f1 ? Hi]; subst.
    destruct (pdec m n) as [->|Hne].
    + destruct (lk3 g n f0 f1 t0 Top Hnd HI Hi) as [_ [_ ->]]; exact I.
    + eapply IHcons; [apply nd_remove; auto | apply g1b_In_rem_neq; eauto].
  - inversion H as [? ? f1 ? Hi]; subst.
    destruct (pdec m n) as [->|Hne].
    + destruct (lk3 g n f0 f1 t0 _ Hnd HI Hi) as [_ [_ ->]]; exact I.
    + eapply IHcons; [apply nd_remove; auto | apply g1b_In_rem_neq; eauto].
  - inversion H as [? ? f1 ? Hi]; subst.
    destruct (pdec m n) as [->|Hne].
    + destruct (lk3 g n f0 f1 t0 _ Hnd HI Hi) as [_ [_ ->]]; reflexivity.
    + eapply IHcons; [apply nd_remove; auto | apply g1b_In_rem_neq; eauto].
Qed.

Lemma g1b_okt_cons : forall g, nd g -> (forall n f t, In (n,f,t) g -> okt t) -> forall pf, type_system_rules.cons g pf.
Proof.
  induction g as [|[[m f] t] r IH]; intros Hnd Hok pf.
  - apply Co_nil; auto.
  - assert (Hr : removeEntry m ((m,f,t)::r) = r) by (simpl; rewrite pair_eq_refl; auto).
    assert (Hnr : nd r) by (unfold nd in *; simpl in Hnd; inversion Hnd; auto).
    assert (Hokr : forall n f t, In (n,f,t) r -> okt t) by (intros; eapply Hok; right; eauto).
    assert (Hc : forall pf', type_system_rules.cons (removeEntry m ((m,f,t)::r)) pf').
    { intros pf'. exact (g1b_cons_eq r (isMap_nd _ Hnr) _ pf' (eq_sym Hr) (IH Hnr Hokr _)). }
    assert (Hi : In (m,f,t) ((m,f,t)::r)) by (left; auto).
    pose proof (Hok _ _ _ Hi) as Ht.
    destruct t as [mo po t0|].
    + destruct mo.
      * simpl in Ht; subst po.
        exact (Co_lin _ _ m t0 (isMap_nd _ (nd_remove _ m Hnd)) (T_Entry _ _ f _ Hi) (Hc _)).
      * exact (Co_un _ _ m po t0 (isMap_nd _ (nd_remove _ m Hnd)) (T_Entry _ _ f _ Hi) (Hc _)).
    + exact (Co_top _ _ m (isMap_nd _ (nd_remove _ m Hnd)) (T_Entry _ _ f _ Hi) (Hc _)).
Qed.

Lemma g1b_cons_iff : forall g pf, nd g -> (type_system_rules.cons g pf <-> consE (lk g)).
Proof.
  intros g pf Hnd; split.
  - intros H n f t Hl. apply lk_In in Hl. eapply g1b_cons_okt; eauto.
  - intros H. apply g1b_okt_cons; auto. intros n f t HI. eapply H. apply nd_In_lk; eauto.
Qed.

(* ---------- consVI ---------- *)
Lemma g1b_In_vp : forall g n f t, In (n,f,t) (vis_proj g) <-> In (n,f,t) g /\ f = vis.
Proof.
  induction g as [|[[[a1 a2] f0] t0] r IH]; simpl; intros n f t.
  - tauto.
  - destruct f0; simpl; rewrite ?IH; split.
    + intros H. destruct H as [H H']; split; auto.
    + intros [[H|H] H']; [inversion H; congruence | auto].
    + intros H. destruct H as [H H']; split; auto.
    + intros [[H|H] H']; [inversion H; congruence | auto].
    + intros [H|H]; [split; [left; auto | inversion H; auto] | split; [right; tauto | tauto]].
    + intros [[H|H] H']; [left; inversion H; subst; auto | right; auto].
Qed.

Lemma g1b_In_ip : forall g n f t, In (n,f,t) (ill_proj g) <-> In (n,f,t) g /\ f = ill.
Proof.
  induction g as [|[[[a1 a2] f0] t0] r IH]; simpl; intros n f t.
  - tauto.
  - destruct f0; simpl; rewrite ?IH; split.
    + intros H. destruct H as [H H']; split; auto.
    + intros [[H|H] H']; [inversion H; congruence | auto].
    + intros [H|H]; [split; [left; auto | inversion H; auto] | split; [right; tauto | tauto]].
    + intros [[H|H] H']; [left; inversion H; subst; auto | right; auto].
    + intros H. destruct H as [H H']; split; auto.
    + intros [[H|H] H']; [inversion H; congruence | auto].
Qed.

Lemma g1b_dom_vp : forall g x, In x (domain (vis_proj g)) -> In x (domain g).
Proof.
  intros g x H. apply domain_In in H as [f [t H]]. apply g1b_In_vp in H as [H _].
  apply domain_In; eauto.
Qed.

Lemma g1b_dom_ip : forall g x, In x (domain (ill_proj g)) -> In x (domain g).
Proof.
  intros g x H. apply domain_In in H as [f [t H]]. apply g1b_In_ip in H as [H _].
  apply domain_In; eauto.
Qed.

Lemma g1b_domain_app : forall l1 l2, domain (l1 ++ l2) = domain l1 ++ domain l2.
Proof.
  induction l1 as [|[[a f] t] r IH]; simpl; intros; auto. rewrite IH; auto.
Qed.

Lemma g1b_nd_h : forall g, nd g -> nd (vis_proj g ++ ill_proj g).
Proof.
  unfold nd. induction g as [|[[[a1 a2] f] t] r IH]; simpl; intros Hnd; auto.
  inversion Hnd; subst. 
  specialize (IH H2). rewrite g1b_domain_app in IH.
  assert (Hsub : forall x, In x (domain (vis_proj r) ++ domain (ill_proj r)) -> In x (domain r)).
  { intros x HH. apply in_app_iff in HH as [HH|HH]; [eapply g1b_dom_vp | eapply g1b_dom_ip]; eauto. }
  destruct f; simpl.
  - rewrite g1b_domain_app. apply IH.
  - rewrite g1b_domain_app. simpl.
    apply (Permutation_NoDup (l := (a1,a2) :: (domain (vis_proj r) ++ domain (ill_proj r)))).
    + apply Permutation_middle.
    + constructor; auto.
  - rewrite g1b_domain_app. simpl. constructor; auto.
Qed.

Lemma g1b_In_h : forall g n f t, In (n,f,t) (vis_proj g ++ ill_proj g) <-> In (n,f,t) g /\ f <> hid.
Proof.
  intros. rewrite in_app_iff, g1b_In_vp, g1b_In_ip.
  split.
  - intros [[H1 H2]|[H1 H2]]; subst; (split; [auto | discriminate]).
  - intros [H1 H2]. destruct f; [congruence | right; split; auto | left; split; auto].
Qed.

Lemma g1b_consVI_iff : forall g pf, nd g -> (type_system_rules.cons (vis_proj g ++ ill_proj g) pf <-> consVI (lk g)).
Proof.
  intros g pf Hnd; split.
  - intros H n f t Hl Hf. apply lk_In in Hl.
    exact (g1b_cons_okt _ pf H (g1b_nd_h g Hnd) n f t (proj2 (g1b_In_h g n f t) (conj Hl Hf))).
  - intros H. apply g1b_okt_cons; [apply g1b_nd_h; auto|].
    intros n f t HI. apply g1b_In_h in HI as [HI Hf]. exact (H n f t (nd_In_lk g Hnd n f t HI) Hf).
Qed.

Lemma g1b_fresh : forall g x, nd g -> ~ In x (domain g) -> snd x < pi_syntax.max (domain g) ->
  freshE x (lk g).
Proof.
  intros g x Hnd Hn Hl. split.
  - apply lk_None; auto.
  - destruct (g1b_max_lt _ _ Hl) as [k [Hk Hlt]]. exists k; split; auto.
    intro H. apply lk_None in H; auto.
Qed.

Lemma g1b_nd2 : forall g u v f1 t1 f2 t2, nd g -> u <> v ->
  nd ((u,f1,t1)::(v,f2,t2)::removeEntry v (removeEntry u g)).
Proof.
  intros g u v f1 t1 f2 t2 Hnd Hne.
  apply g1b_nd_fresh.
  - apply g1b_nd_fresh; [apply nd_remove, nd_remove; auto|].
    apply g1b_notin_rem. apply nd_remove; auto.
  - intros [H|H]; [apply Hne; auto|].
    apply domain_remove_In in H. revert H. apply g1b_notin_rem; auto.
Qed.

Lemma g1b_eqE2 : forall g u v f1 t1 f2 t2, nd g ->
  eqE (lk ((u,f1,t1)::(v,f2,t2)::removeEntry v (removeEntry u g)))
      (upd (upd (lk g) v (Some (f2,t2))) u (Some (f1,t1))).
Proof.
  intros g u v f1 t1 f2 t2 Hnd m.
  unfold upd; cbv beta. rewrite !g1b_lk_cons'. rewrite g1b_lk_rem' by (apply nd_remove; auto).
  rewrite g1b_lk_rem' by auto.

  destruct (pdec u m); destruct (pdec v m); auto.
Qed.

Lemma g1b_ne : forall g u v p t t' t2, nd g -> In (u,vis,Chan lin p t) g -> In (v,vis,t') g ->
  type_remove t' t t2 -> u <> v.
Proof.
  intros g u v p t t' t2 Hnd Hu Hv Hr Heq. subst v.
  destruct (lk3 g u _ _ _ _ Hnd Hu Hv) as [_ [_ Ht]]. subst t'.
  eapply g1b_no_self; eauto.
Qed.

Lemma g1b_nd3 : forall g u x f1 t1 f2 t2, nd g -> ~ In x (domain g) -> In u (domain g) ->
  nd ((u,f1,t1)::(x,f2,t2)::removeEntry u g).
Proof.
  intros g u x f1 t1 f2 t2 Hnd Hx Hu.
  apply g1b_nd_fresh.
  - apply g1b_nd_fresh; [apply nd_remove; auto|]. intro H. apply Hx. eapply domain_remove_In; eauto.
  - intros [H|H]; [apply Hx; subst; auto|]. revert H. apply g1b_notin_rem; auto.
Qed.

Lemma g1b_eqE3 : forall g u x f1 t1 f2 t2, nd g ->
  eqE (lk ((u,f1,t1)::(x,f2,t2)::removeEntry u g))
      (upd (upd (lk g) x (Some (f2,t2))) u (Some (f1,t1))).
Proof.
  intros g u x f1 t1 f2 t2 Hnd m.
  unfold upd; cbv beta. rewrite !g1b_lk_cons'. rewrite g1b_lk_rem' by auto.
  destruct (pdec u m); destruct (pdec x m); auto.
Qed.

Lemma g1b_nd4 : forall g x f t, nd g -> ~ In x (domain g) -> nd ((x,f,t)::g).
Proof. intros; apply g1b_nd_fresh; auto. Qed.

Lemma g1b_eqE_cons : forall g x f t, eqE (lk ((x,f,t)::g)) (upd (lk g) x (Some (f,t))).
Proof. intros g x f t m. apply g1b_lk_cons. Qed.

Lemma g1b_fwd : forall g pf p, typeCheck g pf p -> nd g -> TC (lk g) p.
Proof.
  intros g pf p H.
  induction H as [g pf Hc | g pf p n t pf1 Hin Ht IH | g pf g1 g2 p1 p2 pf1 pf2 Hsp H1 IH1 H2 IH2 | g pf u p t v t' q t1 t2 pf1 Hr1 Hr2 Hu Hv Hq IH | g pf u p t v t' q t2 pf1 Hp Hr Hu Hv Hq IH | g pf u p t x q t1 pf1 Hr Hu Hx Hm Hq IH | g pf u p t x q pf1 Hp Hu Hx Hm Hq IH | g pf u p t x q pf1 pf2 Hp Hu Hx Hm Hcv Hq IH]; intros Hnd.
  - apply TC_nil. exact (proj1 (g1b_cons_iff g pf Hnd) Hc).
  - apply TC_new with (t := t); [apply nd_In_lk; auto|].
    eapply TC_ext; [apply IH; apply g1b_nd_set; auto | apply g1b_eqE_set; auto].
  - destruct (split_nd _ _ _ _ _ _ Hsp Hnd) as [Hn1 Hn2].
    apply split_iff in Hsp; auto.
    eapply TC_par; [exact Hsp | apply IH1; auto | apply IH2; auto].
  - pose proof (g1b_ne g u v p t t' t2 Hnd Hu Hv Hr2) as Hne.
    eapply TC_outL; [exact Hr1 | exact Hr2 | apply nd_In_lk; eauto | apply nd_In_lk; eauto | exact Hne|].
    eapply TC_ext; [apply IH; apply g1b_nd2; auto | apply g1b_eqE2; auto].
  - eapply TC_outUn; [exact Hp | exact Hr | apply nd_In_lk; eauto | apply nd_In_lk; eauto |].
    eapply TC_ext; [apply IH; apply g1b_nd_set; auto | apply g1b_eqE_set; auto].
  - assert (Hug : In u (domain g)) by (apply domain_In; eauto).
    eapply TC_inL; [exact Hr | apply nd_In_lk; eauto | apply g1b_fresh; auto |].
    eapply TC_ext; [apply IH; apply g1b_nd3; auto | apply g1b_eqE3; auto].
  - eapply TC_inUn; [exact Hp | apply nd_In_lk; eauto | apply g1b_fresh; auto |].
    eapply TC_ext; [apply IH; apply g1b_nd4; auto | apply g1b_eqE_cons; auto].
  - eapply TC_inU; [exact Hp | apply nd_In_lk; eauto | apply g1b_fresh; auto | exact (proj1 (g1b_consVI_iff g pf2 Hnd) Hcv) |].
    eapply TC_ext; [apply IH; apply g1b_nd4; auto | apply g1b_eqE_cons; auto].
Qed.

(* ---------- backward direction ---------- *)
Lemma g1b_eqE_tr : forall a b c, eqE a b -> eqE b c -> eqE a c.
Proof. intros a b c H1 H2 n. rewrite H1; auto. Qed.

Lemma g1b_upd_cong : forall b b' n v, eqE b b' -> eqE (upd b n v) (upd b' n v).
Proof. intros b b' n v H m. unfold upd. destruct (pdec n m); auto. Qed.

Lemma g1b_fresh_rev : forall g e x, eqE (lk g) e -> freshE x e ->
  ~ In x (domain g) /\ snd x < pi_syntax.max (domain g).
Proof.
  intros g e x Hg [H1 [k [H2 H3]]]. split.
  - apply lk_None. rewrite Hg; auto.
  - eapply g1b_lt_max; [|exact H3]. apply NNPP. intro HH. apply lk_None in HH.
    apply H2. rewrite <- Hg; auto.
Qed.

Definition g1b_mk (e : Env) (g : typeEnv) : typeEnv :=
  map (fun x : (name*name)*flag*piType =>
         match e (fst (fst x)) with Some (f,t) => (fst (fst x), f, t) | None => (fst (fst x), ill, Top) end) g.

Lemma g1b_domain_mk : forall e g, domain (g1b_mk e g) = domain g.
Proof.
  induction g as [|[[m f] t] r IH]; simpl; auto.
  destruct (e m) as [[f' t']|]; simpl; rewrite IH; auto.
Qed.

Lemma g1b_nd_mk : forall e g, nd g -> nd (g1b_mk e g).
Proof. unfold nd; intros. rewrite g1b_domain_mk; auto. Qed.

Lemma g1b_lk_mk : forall e g n, (In n (domain g) -> e n <> None) -> (~ In n (domain g) -> e n = None) ->
  lk (g1b_mk e g) n = e n.
Proof.
  intros e. induction g as [|[[m f] t] r IH]; simpl; intros n H1 H2.
  - symmetry. apply H2. auto.
  - destruct (pdec m n) as [<-|Hne].
    + destruct (e m) as [[f' t']|] eqn:E; simpl; rewrite pair_eq_refl; auto.
      exfalso. apply H1; auto.
    + destruct (e m) as [[f' t']|]; simpl;
      (destruct (pair_eq n m) eqn:E2; [apply pair_eq_iff in E2; congruence|];
       apply IH; [intros; apply H1; auto | intros HH; apply H2; intros [HH2|HH2]; [apply Hne; auto | auto]]).
Qed.

Lemma g1b_split_part : forall g e e1 e2, eqE (lk g) e -> splE e1 e2 e ->
  (forall n, In n (domain g) -> e1 n <> None) /\ (forall n, ~ In n (domain g) -> e1 n = None) /\
  (forall n, In n (domain g) -> e2 n <> None) /\ (forall n, ~ In n (domain g) -> e2 n = None).
Proof.
  intros g e e1 e2 Hg Hs. repeat split; intros n Hn.
  - pose proof (Hs n) as C. assert (e n <> None) by (rewrite <- Hg; intro H; apply lk_None in H; auto).
    destruct (e n) as [c|] eqn:E; [|congruence]. destruct (g1b_comb_some _ _ _ C) as [[x Hx] _]; congruence.
  - pose proof (Hs n) as C. assert (e n = None) by (rewrite <- Hg; apply lk_None; auto).
    rewrite H in C. destruct (g1b_comb_none _ _ C); auto.
  - pose proof (Hs n) as C. assert (e n <> None) by (rewrite <- Hg; intro H; apply lk_None in H; auto).
    destruct (e n) as [c|] eqn:E; [|congruence]. destruct (g1b_comb_some _ _ _ C) as [_ [x Hx]]; congruence.
  - pose proof (Hs n) as C. assert (e n = None) by (rewrite <- Hg; apply lk_None; auto).
    rewrite H in C. destruct (g1b_comb_none _ _ C); auto.
Qed.

Lemma g1b_bwd : forall e p, TC e p -> forall g, nd g -> eqE (lk g) e -> forall pf, typeCheck g pf p.
Proof.
  intros e p H. induction H; intros g Hnd Hg pf.
  - apply TNil. apply g1b_cons_iff; auto. intros n f t Hl. eapply H. rewrite <- Hg; eauto.
  - assert (Hin : In (n,hid,t) g) by (apply lk_In; rewrite Hg; auto).
    assert (HN : nd ((n,vis,t)::removeEntry n g)) by (apply g1b_nd_set; auto).
    eapply TNew with (pf1 := isMap_nd _ HN); [exact Hin|].
    apply IHTC; auto.
    eapply g1b_eqE_tr; [apply g1b_eqE_set; auto | apply g1b_upd_cong; auto].
  - destruct (g1b_split_part g e e1 e2 Hg H) as [A [B [C D]]].
    set (g1 := g1b_mk e1 g). set (g2 := g1b_mk e2 g).
    assert (Hn1 : nd g1) by (apply g1b_nd_mk; auto).
    assert (Hn2 : nd g2) by (apply g1b_nd_mk; auto).
    assert (Hl1 : forall n, lk g1 n = e1 n) by (intro n; apply g1b_lk_mk; [apply A | apply B]).
    assert (Hl2 : forall n, lk g2 n = e2 n) by (intro n; apply g1b_lk_mk; [apply C | apply D]).
    assert (Hs : spl g1 g2 g) by (intro n; rewrite Hl1, Hl2, Hg; apply H).
    eapply TPar with (g1 := g1) (g2 := g2) (pf1 := isMap_nd _ Hn1) (pf2 := isMap_nd _ Hn2).
    + exact (spl_split (length g) g1 g2 g eq_refl Hn1 Hn2 Hnd Hs _ _ _).
    + exact (IHTC1 g1 Hn1 Hl1 _).
    + exact (IHTC2 g2 Hn2 Hl2 _).
  - assert (Hiu : In (u,vis,Chan lin p t) g) by (apply lk_In; rewrite Hg; auto).
    assert (Hiv : In (v,vis,t') g) by (apply lk_In; rewrite Hg; auto).
    assert (HN : nd ((u,vis,t1)::(v,vis,t2)::removeEntry v (removeEntry u g))) by (apply g1b_nd2; auto).
    eapply TOutL with (pf1 := isMap_nd _ HN); [exact H | exact H0 | exact Hiu | exact Hiv | ].
    apply IHTC; auto.
    eapply g1b_eqE_tr; [apply g1b_eqE2; auto | apply g1b_upd_cong; apply g1b_upd_cong; auto].
  - assert (Hiu : In (u,vis,Chan un p t) g) by (apply lk_In; rewrite Hg; auto).
    assert (Hiv : In (v,vis,t') g) by (apply lk_In; rewrite Hg; auto).
    assert (HN : nd ((v,vis,t2)::removeEntry v g)) by (apply g1b_nd_set; auto).
    eapply TOutUn with (pf1 := isMap_nd _ HN); [exact H | exact H0 | exact Hiu | exact Hiv | ].
    apply IHTC; auto.
    eapply g1b_eqE_tr; [apply g1b_eqE_set; auto | apply g1b_upd_cong; auto].
  - assert (Hiu : In (u,vis,Chan lin p t) g) by (apply lk_In; rewrite Hg; auto).
    destruct (g1b_fresh_rev g e x Hg H1) as [Hx Hm].
    assert (Hug : In u (domain g)) by (apply domain_In; eauto).
    assert (HN : nd ((u,vis,t1)::(x,vis,t)::removeEntry u g)) by (apply g1b_nd3; auto).
    eapply TInL with (pf1 := isMap_nd _ HN); [exact H | exact Hiu | exact Hx | exact Hm | ].
    apply IHTC; auto.
    eapply g1b_eqE_tr; [apply g1b_eqE3; auto | apply g1b_upd_cong; apply g1b_upd_cong; auto].
  - assert (Hiu : In (u,vis,Chan un p t) g) by (apply lk_In; rewrite Hg; auto).
    destruct (g1b_fresh_rev g e x Hg H1) as [Hx Hm].
    assert (HN : nd ((x,vis,t)::g)) by (apply g1b_nd4; auto).
    eapply TInUn with (pf1 := isMap_nd _ HN); [exact H | exact Hiu | exact Hx | exact Hm | ].
    apply IHTC; auto.
    eapply g1b_eqE_tr; [apply g1b_eqE_cons; auto | apply g1b_upd_cong; auto].
  - assert (Hiu : In (u,vis,Chan un p t) g) by (apply lk_In; rewrite Hg; auto).
    destruct (g1b_fresh_rev g e x Hg H1) as [Hx Hm].
    assert (Hcv : consVI (lk g)) by (intros n f t0 Hl; eapply H2; rewrite <- Hg; eauto).
    assert (HN : nd ((x,vis,t)::g)) by (apply g1b_nd4; auto).
    eapply TInU with (pf1 := isMap_nd _ HN) (pf2 := isMap_nd _ (g1b_nd_h g Hnd));
      [exact H | exact Hiu | exact Hx | exact Hm | exact (proj2 (g1b_consVI_iff g (isMap_nd _ (g1b_nd_h g Hnd)) Hnd) Hcv) | ].
    apply IHTC; auto.
    eapply g1b_eqE_tr; [apply g1b_eqE_cons; auto | apply g1b_upd_cong; auto].
Qed.

Lemma tc_iff : forall g pf p, nd g -> (typeCheck g pf p <-> TC (lk g) p).
Proof.
  intros g pf p Hnd; split.
  - intros H. eapply g1b_fwd; eauto.
  - intros H. eapply g1b_bwd; eauto. intro n; reflexivity.
Qed.

(* ---------- secLabs ---------- *)
Lemma g1b_upd_hid : forall e n f t m t0, f <> hid -> upd e n (Some (f,t)) m = Some (hid,t0) -> e m = Some (hid,t0).
Proof.
  unfold upd; intros e n f t m t0 Hf H. destruct (pdec n m); auto.
  inversion H; congruence.
Qed.

Lemma g1b_comb_hid_r : forall a t c, comb a (Some (hid,t)) c -> exists t', c = Some (hid,t') /\ exists f t'', a = Some (f,t'') /\ f = ill.
Proof.
  intros a t c H. inversion H; subst;
  match goal with Hf : flag_plus _ _ _ |- _ => inversion Hf; subst end;
  (eexists; split; [reflexivity | eexists; eexists; split; reflexivity]).
Qed.

Lemma g1b_comb_hid_l : forall b t c, comb (Some (hid,t)) b c -> exists t', c = Some (hid,t') /\ exists f t'', b = Some (f,t'') /\ f = ill.
Proof.
  intros b t c H. inversion H; subst;
  match goal with Hf : flag_plus _ _ _ |- _ => inversion Hf; subst end;
  (eexists; split; [reflexivity | eexists; eexists; split; reflexivity]).
Qed.

Lemma g1b_comb_hh : forall t1 t2 c, ~ comb (Some (hid,t1)) (Some (hid,t2)) c.
Proof.
  intros t1 t2 c H. inversion H; subst;
  match goal with Hf : flag_plus _ _ _ |- _ => inversion Hf end.
Qed.

Lemma g1b_sec : forall e p, TC e p ->
  (forall n, In n (secLabs p) -> exists t, e n = Some (hid,t)) /\ NoDup (secLabs p).
Proof.
  intros e p H. induction H.
  - simpl; split; [intros n [] | constructor].
  - destruct n as [a b]. simpl in *. destruct IHTC as [IH1 IH2].
    assert (Hnot : ~ In (a,b) (secLabs p)).
    { intro HI. destruct (IH1 _ HI) as [t0 Ht0]. unfold upd in Ht0. destruct (pdec (a,b) (a,b)); [|congruence].
      inversion Ht0. }
    split.
    + intros m Hm. apply in_app_iff in Hm as [Hm|[Hm|[]]].
      * destruct (IH1 _ Hm) as [t0 Ht0]. exists t0. eapply g1b_upd_hid; [|exact Ht0]. discriminate.
      * subst m. exists t; auto.
    + apply (Permutation_NoDup (l := (a,b) :: secLabs p)).
      * apply Permutation_cons_append.
      * constructor; auto.
  - simpl. destruct IHTC1 as [A1 A2]. destruct IHTC2 as [B1 B2].
    assert (Hdis : forall x, In x (secLabs p2) -> ~ In x (secLabs p1)).
    { intros x Hx Hy. destruct (A1 _ Hy) as [t1 E1]. destruct (B1 _ Hx) as [t2 E2].
      pose proof (H x) as C. rewrite E1, E2 in C. eapply g1b_comb_hh; eauto. }
    split.
    + intros n Hn. apply in_app_iff in Hn as [Hn|Hn].
      * destruct (B1 _ Hn) as [t0 E]. pose proof (H n) as C. rewrite E in C.
        destruct (g1b_comb_hid_r _ _ _ C) as [t' [E' _]]. exists t'; auto.
      * destruct (A1 _ Hn) as [t0 E]. pose proof (H n) as C. rewrite E in C.
        destruct (g1b_comb_hid_l _ _ _ C) as [t' [E' _]]. exists t'; auto.
    + apply NoDup_app; auto.
  - simpl. destruct IHTC as [IH1 IH2]. split; auto.
    intros n Hn. destruct (IH1 _ Hn) as [t0 E]. exists t0.
    eapply g1b_upd_hid; [|eapply g1b_upd_hid; [|exact E]]; discriminate.
  - simpl. destruct IHTC as [IH1 IH2]. split; auto.
    intros n Hn. destruct (IH1 _ Hn) as [t0 E]. exists t0.
    eapply g1b_upd_hid; [|exact E]; discriminate.
  - simpl. destruct IHTC as [IH1 IH2]. split; auto.
    intros n Hn. destruct (IH1 _ Hn) as [t0 E]. exists t0.
    eapply g1b_upd_hid; [|eapply g1b_upd_hid; [|exact E]]; discriminate.
  - simpl. destruct IHTC as [IH1 IH2]. split; auto.
    intros n Hn. destruct (IH1 _ Hn) as [t0 E]. exists t0.
    eapply g1b_upd_hid; [|exact E]; discriminate.
  - simpl. destruct IHTC as [IH1 IH2]. split; auto.
    intros n Hn. destruct (IH1 _ Hn) as [t0 E]. exists t0.
    eapply g1b_upd_hid; [|exact E]; discriminate.
Qed.

Lemma secLabs_nodup : forall e p, TC e p -> NoDup (secLabs p).
Proof. intros e p H. exact (proj2 (g1b_sec e p H)). Qed.

(* ===== G2 ===== *)

Lemma g2_upd_eq : forall e n v, upd e n v n = v.
Proof. intros. unfold upd. destruct (pdec n n); [reflexivity | contradiction]. Qed.

Lemma g2_upd_ne : forall e n m v, n <> m -> upd e n v m = e m.
Proof. intros. unfold upd. destruct (pdec n m); [contradiction | reflexivity]. Qed.

Lemma g2_sub_plus : forall x y z m w, pol_plus x y z -> type_sub (Chan m x w) (Chan m z w).
Proof. intros x y z m w H; inversion H; subst; constructor. Qed.

Lemma g2_pol_a : forall p1 pa q p', pol_plus out p1 pa -> pol_plus pa q p' ->
  exists p1', pol_plus p1 q p1' /\ pol_plus out p1' p'.
Proof.
  intros p1 pa q p' H1 H2.
  inversion H1; subst; inversion H2; subst;
  try (eexists; split; constructor; fail).
Qed.

Lemma g2_pol_assoc : forall x y p1 p2 p3, pol_plus x y p1 -> pol_plus p1 p2 p3 ->
  exists z, pol_plus y p2 z /\ pol_plus x z p3.
Proof.
  intros x y p1 p2 p3 H1 H2.
  inversion H1; subst; inversion H2; subst;
  try (eexists; split; constructor; fail).
Qed.

Lemma g2_unr_top : ~ is_unrestricted Top.
Proof. intros [p [t H]]; discriminate. Qed.

Lemma g2_lin_not_unr : forall p t, ~ is_unrestricted (Chan lin p t).
Proof. intros p t [p' [t' H]]; discriminate. Qed.

Lemma g2_b : forall f g f'' t' T t'' t t2,
  comb (Some (f,t')) (Some (g,T)) (Some (f'',t'')) -> type_remove t' t t2 ->
  exists t2', type_remove t'' t t2' /\ comb (Some (vis,t2)) (Some (vis,T)) (Some (vis,t2')).
Proof.
  intros f g f'' t' T t'' t t2 C [H1 [H2 H3]].
  inversion C; subst.
  - (* lin *)
    inversion H2; subst.
    destruct (g2_pol_assoc _ _ _ _ _ H6 H9) as [z [Hz1 Hz2]].
    exists (Chan lin z t0). split.
    + repeat split.
      * eapply g2_sub_plus; eauto.
      * constructor; auto.
      * intro Hu; exfalso; eapply g2_lin_not_unr; eauto.
    + constructor; auto; constructor.
  - (* un *)
    assert (Hu : is_unrestricted (Chan un p t0)) by (exists p, t0; reflexivity).
    exists t2. specialize (H3 Hu). subst t2.
    split; [repeat split; auto|].
    constructor. constructor.
  - inversion H2; subst.
    exists Top. split.
    + refine (conj _ (conj _ _)); [constructor|constructor|intro Hu; exfalso; eapply g2_unr_top; eauto].
    + constructor. constructor.
Qed.

Lemma g2_fl : forall f g f'', flag_plus f g f'' -> f <> ill ->
  f'' = f /\ ((f = hid /\ g = ill) \/ (f = vis /\ g = vis)).
Proof. intros f g f'' H Hn; inversion H; subst; try congruence; auto. Qed.

Lemma g2_raise_b : forall e2 b g T, e2 b = Some (g,T) -> (g = ill \/ g = vis) ->
  Raise e2 (upd e2 b (Some (vis,T))).
Proof.
  intros e2 b g T H Hg n. unfold upd. destruct (pdec b n).
  - subst. rewrite H. split.
    + destruct Hg; subst; [right; auto | left; auto].
    + left; reflexivity.
  - destruct (e2 n) as [[f t]|]; auto.
Qed.

Lemma g2_comb_sym : forall x y z, comb x y z -> comb y x z.
Proof.
  intros x y z H; inversion H; subst; constructor; try (inversion H0; subst; constructor).
  all: try (inversion H1; subst; constructor).
Qed.

Lemma g2_splE_sym : forall e1 e2 e, splE e1 e2 e -> splE e2 e1 e.
Proof. intros e1 e2 e H n. apply g2_comb_sym, H. Qed.


Lemma g2_comb_lin : forall pa t o2 o3, comb (Some (vis, Chan lin pa t)) o2 o3 ->
  exists q p', o2 = Some (vis, Chan lin q t) /\ o3 = Some (vis, Chan lin p' t) /\ pol_plus pa q p'.
Proof.
  intros pa t o2 o3 H. inversion H; subst.
  match goal with Hf : flag_plus vis _ _ |- _ => inversion Hf; subst end.
  eexists _, _. auto.
Qed.

Lemma g2_comb_un : forall pa t o2 o3, comb (Some (vis, Chan un pa t)) o2 o3 ->
  o2 = Some (vis, Chan un pa t) /\ o3 = Some (vis, Chan un pa t).
Proof.
  intros pa t o2 o3 H. inversion H; subst.
  match goal with Hf : flag_plus vis _ _ |- _ => inversion Hf; subst end.
  auto.
Qed.

Lemma g2_comb_b : forall f t' o2 o3, comb (Some (f,t')) o2 o3 -> f <> ill ->
  exists g T f'' t'', o2 = Some (g,T) /\ o3 = Some (f'',t'') /\
    comb (Some (f,t')) (Some (g,T)) (Some (f'',t'')) /\ f'' = f /\
    ((f = hid /\ g = ill) \/ (f = vis /\ g = vis)).
Proof.
  intros f t' o2 o3 H Hn.
  inversion H; subst; (eexists _, _, _, _; do 2 (split; [reflexivity|]); split; [exact H|]);
  (eapply g2_fl; eauto) .
Qed.

Lemma g2_lift : forall ex e1 e2 e a b e1', splE e1 e2 e -> Eff_out ex e1 a b e1' ->
  exists e' e2', Eff_out ex e a b e' /\ splE e1' e2' e' /\ Raise e2 e2'.
Proof.
  intros ex e1 e2 e a b e1' Hs [Hab [H|H]].
  - destruct H as (pa & t & t1 & t' & t2 & f & Hf & Ha & HR1 & Hb & HR2 & Heq).
    assert (Hfne : f <> ill) by (destruct ex; subst; discriminate).
    pose proof (Hs a) as Ca. rewrite Ha in Ca.
    destruct (g2_comb_lin _ _ _ _ Ca) as (q & p' & E2a & Eea & Hpl).
    pose proof (Hs b) as Cb. rewrite Hb in Cb.
    destruct (g2_comb_b _ _ _ _ Cb Hfne) as (g & T & f'' & t'' & E2b & Eeb & Cb' & Hf'' & Hg).
    destruct (g2_b _ _ _ _ _ _ _ _ Cb' HR2) as (t2' & HR2' & Cb2).
    destruct HR1 as [HR1a [HR1b HR1c]].
    inversion HR1b; subst.
    match goal with Hq : pol_plus out _ _ |- _ => destruct (g2_pol_a _ _ _ _ Hq Hpl) as [p1' [Hp1' Hp1'']] end.
    exists (upd (upd e b (Some (vis, t2'))) a (Some (vis, Chan lin p1' t))),
           (upd e2 b (Some (vis, T))).
    split; [|split].
    + split; [exact Hab|]. left.
      exists p', t, (Chan lin p1' t), t'', t2', f.
      refine (conj Hf (conj Eea (conj _ (conj Eeb (conj HR2' _))))).
      * repeat split.
        -- eapply g2_sub_plus. exact Hp1''.
        -- constructor; auto.
        -- intro Hu; exfalso; eapply g2_lin_not_unr; eauto.
      * intro n; reflexivity.
    + intro n. rewrite (Heq n).
      destruct (pdec a n) as [<-|Hna].
      * rewrite g2_upd_eq, (g2_upd_ne _ b a), g2_upd_eq, E2a by (apply not_eq_sym; exact Hab).
        apply cLin; [constructor | auto].
      * rewrite !(g2_upd_ne _ a n) by auto.
        destruct (pdec b n) as [<-|Hnb].
        -- rewrite !g2_upd_eq. exact Cb2.
        -- rewrite !(g2_upd_ne _ b n) by auto. apply Hs.
    + eapply g2_raise_b; [exact E2b|]. destruct Hg as [[? ?]|[? ?]]; auto.
  - destruct H as (pa & t & t' & t2 & f & Hpa & Hf & Ha & Hb & HR2 & Heq).
    assert (Hfne : f <> ill) by (destruct ex; subst; discriminate).
    pose proof (Hs a) as Ca. rewrite Ha in Ca.
    destruct (g2_comb_un _ _ _ _ Ca) as (E2a & Eea).
    pose proof (Hs b) as Cb. rewrite Hb in Cb.
    destruct (g2_comb_b _ _ _ _ Cb Hfne) as (g & T & f'' & t'' & E2b & Eeb & Cb' & Hf'' & Hg).
    destruct (g2_b _ _ _ _ _ _ _ _ Cb' HR2) as (t2' & HR2' & Cb2).
    exists (upd e b (Some (vis, t2'))), (upd e2 b (Some (vis, T))).
    split; [|split].
    + split; [exact Hab|]. right.
      exists pa, t, t'', t2', f. subst f''.
      refine (conj Hpa (conj Hf (conj Eea (conj Eeb (conj HR2' _))))).
      intro n; reflexivity.
    + intro n. rewrite (Heq n).
      destruct (pdec b n) as [<-|Hnb].
      * rewrite !g2_upd_eq. exact Cb2.
      * rewrite !(g2_upd_ne _ b n) by auto. apply Hs.
    + eapply g2_raise_b; [exact E2b|]. destruct Hg as [[? ?]|[? ?]]; auto.
Qed.

Lemma g2_noloop : forall t m p, t <> Chan m p t.
Proof.
  induction t as [m0 p0 t0 IH|]; intros m p H.
  - injection H as H1 H2 H3. subst. eapply IH. exact H3.
  - discriminate.
Qed.

Lemma g2_un_ne : forall (e : Env) u v p t t' t2,
  type_remove t' t t2 -> e u = Some (vis, Chan un p t) -> e v = Some (vis, t') -> u <> v.
Proof.
  intros e u v p t t' t2 [H1 [H2 H3]] Hu Hv Heq. subst v.
  rewrite Hu in Hv. injection Hv as Hv. subst t'.
  inversion H2; subst. eapply g2_noloop. exact H6.
Qed.


Lemma g2_oBase : forall a b q e, TC e (dOut (fst a) (snd a) (fst b) (snd b) q) ->
  exists e', Eff_out false e a b e' /\ TC e' q.
Proof.
  intros [a1 a2] [b1 b2] q e H. simpl in H. inversion H; subst.
  - destruct u as [u1 u2], v as [v1 v2]. simpl in *. subst.
    eexists. split; [|eassumption].
    split; [assumption|]. left.
    exists p, t, t1, t', t2, vis. refine (conj eq_refl (conj _ (conj _ (conj _ (conj _ (fun n => eq_refl)))))); assumption.
  - destruct u as [u1 u2], v as [v1 v2]. simpl in *. subst.
    eexists. split; [|eassumption].
    split; [eapply g2_un_ne; eauto|]. right.
    exists p, t, t', t2, vis. refine (conj _ (conj eq_refl (conj _ (conj _ (conj _ (fun n => eq_refl)))))); assumption.
Qed.

Lemma g2_hide_eq : forall (e e1 : Env) a b c t X Y,
  c <> a -> c <> b -> e c = Some (hid,t) ->
  e1 c = Some (vis,t) ->
  eqE e1 (upd (upd (upd e c (Some (vis,t))) b X) a Y) ->
  eqE (upd e1 c (Some (hid,t))) (upd (upd e b X) a Y).
Proof.
  intros e e1 a b c t X Y Hca Hcb Hc Hc1 Heq n.
  unfold upd. destruct (pdec c n).
  - subst. destruct (pdec a n); [subst; contradiction|].
    destruct (pdec b n); [subst; contradiction|]. symmetry; exact Hc.
  - pose proof (Heq n) as H. unfold upd in H. rewrite H.
    destruct (pdec a n); [reflexivity|]. destruct (pdec b n); [reflexivity|].
    destruct (pdec c n); [contradiction|reflexivity].
Qed.

Lemma g2_hide : forall ex (e e1 : Env) a b c t,
  Eff_out ex (upd e c (Some (vis,t))) a b e1 -> c <> a -> c <> b -> e c = Some (hid,t) ->
  Eff_out ex e a b (upd e1 c (Some (hid,t))) /\ e1 c = Some (vis,t).
Proof.
  intros ex e e1 a b c t [Hab [H|H]] Hca Hcb Hc.
  - destruct H as (pa & t0 & t1 & t' & t2 & f & Hf & Ha & HR1 & Hb & HR2 & Heq).
    rewrite (g2_upd_ne _ c a) in Ha by auto. rewrite (g2_upd_ne _ c b) in Hb by auto.
    assert (Hc1 : e1 c = Some (vis,t)).
    { rewrite (Heq c). rewrite (g2_upd_ne _ a c), (g2_upd_ne _ b c), g2_upd_eq; auto. }
    split; [|exact Hc1].
    split; [exact Hab|]. left.
    exists pa, t0, t1, t', t2, f. 
    refine (conj Hf (conj Ha (conj HR1 (conj Hb (conj HR2 _))))).
    eapply g2_hide_eq; eauto.
  - destruct H as (pa & t0 & t' & t2 & f & Hpa & Hf & Ha & Hb & HR2 & Heq).
    rewrite (g2_upd_ne _ c a) in Ha by auto. rewrite (g2_upd_ne _ c b) in Hb by auto.
    assert (Hc1 : e1 c = Some (vis,t)).
    { rewrite (Heq c). rewrite (g2_upd_ne _ b c), g2_upd_eq; auto. }
    split; [|exact Hc1].
    split; [exact Hab|]. right.
    exists pa, t0, t', t2, f.
    refine (conj Hpa (conj Hf (conj Ha (conj Hb (conj HR2 _))))).
    intro n. unfold upd. destruct (pdec c n).
    + subst. destruct (pdec b n); [subst; contradiction|]. symmetry; exact Hc.
    + pose proof (Heq n) as H. unfold upd in H. rewrite H.
      destruct (pdec b n); [reflexivity|].
      destruct (pdec c n); [contradiction|reflexivity].
Qed.

Lemma g2_open_eq : forall (e e1 : Env) a b t X Y,
  eqE e1 (upd (upd (upd e b (Some (vis,t))) b X) a Y) ->
  eqE e1 (upd (upd e b X) a Y).
Proof.
  intros e e1 a b t X Y Heq n. pose proof (Heq n) as H. unfold upd in *.
  rewrite H. destruct (pdec a n); [reflexivity|]. destruct (pdec b n); reflexivity.
Qed.

Lemma g2_open : forall ex (e e1 : Env) a b t,
  Eff_out ex (upd e b (Some (vis,t))) a b e1 -> e b = Some (hid,t) -> Eff_out true e a b e1.
Proof.
  intros ex e e1 a b t [Hab [H|H]] Hb0.
  - destruct H as (pa & t0 & t1 & t' & t2 & f & Hf & Ha & HR1 & Hb & HR2 & Heq).
    rewrite (g2_upd_ne _ b a) in Ha by (apply not_eq_sym; exact Hab).
    rewrite g2_upd_eq in Hb. injection Hb as <- <-.
    destruct ex; [discriminate Hf|].
    split; [exact Hab|]. left. exists pa, t0, t1, t, t2, hid.
    refine (conj eq_refl (conj Ha (conj HR1 (conj Hb0 (conj HR2 _))))).
    eapply g2_open_eq; eauto.
  - destruct H as (pa & t0 & t' & t2 & f & Hpa & Hf & Ha & Hb & HR2 & Heq).
    rewrite (g2_upd_ne _ b a) in Ha by (apply not_eq_sym; exact Hab).
    rewrite g2_upd_eq in Hb. injection Hb as <- <-.
    destruct ex; [discriminate Hf|].
    split; [exact Hab|]. right. exists pa, t0, t, t2, hid.
    refine (conj Hpa (conj eq_refl (conj Ha (conj Hb0 (conj HR2 _))))).
    intro n. pose proof (Heq n) as H. unfold upd in *.
    rewrite H. destruct (pdec b n); reflexivity.
Qed.

Lemma Out_t : forall ex p a b p', outS ex p a b p' ->
  forall e, TC e p -> exists e', Eff_out ex e a b e' /\ TC e' p'.
Proof.
  intros ex p a b p' HO. induction HO; intros e HT.
  - apply g2_oBase. exact HT.
  - inversion HT; subst.
    destruct (IHHO _ H3) as (e1' & HE & HT1).
    destruct (g2_lift _ _ _ _ _ _ _ H1 HE) as (e' & e2' & HE' & Hs' & Hr).
    exists e'. split; [exact HE'|].
    econstructor; [exact Hs' | exact HT1 | eapply TC_mono; eauto].
  - inversion HT; subst.
    destruct (IHHO _ H4) as (e1' & HE & HT1).
    destruct (g2_lift _ _ _ _ _ _ _ (g2_splE_sym _ _ _ H1) HE) as (e' & e2' & HE' & Hs' & Hr).
    exists e'. split; [exact HE'|].
    econstructor; [apply g2_splE_sym; exact Hs' | eapply TC_mono; eauto | exact HT1].
  - destruct c as [c1 c2]. simpl in HT. inversion HT; subst. destruct n as [n1 n2]. simpl in *. subst.
    destruct (IHHO _ H6) as (e1 & HE & HT1).
    destruct (g2_hide _ _ _ _ _ _ _ HE H H0 H4) as [HE' Hc1].
    exists (upd e1 (n1,n2) (Some (hid,t))). split; [exact HE'|].
    apply (TC_new _ (n1,n2) t p'); [apply g2_upd_eq|].
    eapply TC_ext; [exact HT1|].
    intro n. unfold upd. destruct (pdec (n1,n2) n); [subst; exact Hc1|reflexivity].
  - destruct b as [b1 b2]. simpl in HT. inversion HT; subst. destruct n as [n1 n2]. simpl in *. subst.
    destruct (IHHO _ ltac:(eassumption)) as (e1 & HE & HT1).
    exists e1. split; [|exact HT1].
    eapply g2_open; eauto.
Qed.

(* ===== G4 ===== *)

(* ---------- basic update lemmas ---------- *)
Lemma g4_upd_eq : forall e n v, upd e n v n = v.
Proof. intros; unfold upd; destruct (pdec n n); [reflexivity | congruence]. Qed.
Lemma g4_upd_neq : forall e n v m, n <> m -> upd e n v m = e m.
Proof. intros; unfold upd; destruct (pdec n m); [congruence | reflexivity]. Qed.

Lemma g4_bnd_upd : forall M E m v, bndE M E -> snd m <= M -> bndE M (upd E m v).
Proof.
  intros M E m v H Hm k Hk. unfold upd in Hk. destruct (pdec m k); [subst; exact Hm | apply H; exact Hk].
Qed.

Lemma g4_comb_None_r : forall a b, comb a b None -> a = None /\ b = None.
Proof. intros a b H; inversion H; auto. Qed.
Lemma g4_comb_Some_l : forall a b c, comb a b c -> (a = None <-> c = None) /\ (b = None <-> c = None).
Proof. intros a b c H; inversion H; split; split; intro; congruence. Qed.

Lemma g4_bnd_split : forall M e1 e2 e, splE e1 e2 e -> bndE M e -> bndE M e1 /\ bndE M e2.
Proof.
  intros M e1 e2 e S B; split; intros k Hk; apply B; intro Hc;
  destruct (g4_comb_Some_l _ _ _ (S k)) as [A1 A2]; apply Hk; [apply A1 | apply A2]; exact Hc.
Qed.

(* ---------- zero ---------- *)
Definition g4_zero (t : piType) : piType :=
  match t with Chan lin p w => Chan lin empty w | _ => t end.
Lemma g4_zero_okt : forall t, okt (g4_zero t).
Proof. intros [[|] p w|]; simpl; auto. Qed.
Lemma g4_zero_id : forall t, okt t -> g4_zero t = t.
Proof. intros [[|] p w|]; simpl; intro H; try subst; reflexivity. Qed.

Lemma g4_zero_rem_r : forall t' t t2, type_remove t' t t2 -> g4_zero t2 = g4_zero t'.
Proof.
  intros t' t t2 [Hs [Hp Hu]]. inversion Hp; subst; simpl; try reflexivity.
  apply Hu. exists (pol_cup p1 p2), t0. reflexivity.
Qed.
Lemma g4_zero_rem_out : forall p t t1, type_remove (Chan lin p t) (Chan lin out t) t1 ->
  g4_zero t1 = g4_zero (Chan lin p t).
Proof. intros p t t1 H; exact (g4_zero_rem_r _ _ _ H). Qed.
Lemma g4_zero_rem_inp : forall p t t1, type_remove (Chan lin p t) (Chan lin inp t) t1 ->
  g4_zero t1 = g4_zero (Chan lin p t).
Proof. intros p t t1 H; exact (g4_zero_rem_r _ _ _ H). Qed.

Lemma g4_size_neq : forall t m p, t <> Chan m p t.
Proof. induction t as [m0 p0 t IH|]; intros m p H; [|discriminate]. injection H as H1 H2 H3. exact (IH m0 p0 H3). Qed.

(* ---------- secLabs / ib ---------- *)
Fixpoint g4_ib (p : dproc) : list (name*name) :=
  match p with
  | dZero => []
  | dBang _ _ y1 y2 q | dInp _ _ y1 y2 q => (y1,y2) :: g4_ib q
  | dOut _ _ _ _ q => g4_ib q
  | dPar p q => g4_ib p ++ g4_ib q
  | dNu _ _ q => g4_ib q
  end.
Lemma g4_ib_pmap : forall p a b c d, g4_ib (pmap p a b c d) = g4_ib p.
Proof. induction p; intros; simpl; try rewrite IHp; try rewrite IHp1, IHp2; auto. Qed.
Lemma g4_ib_relabel : forall p M, g4_ib (relabel p M) = g4_ib p.
Proof. induction p; intros; simpl; try rewrite IHp; try rewrite IHp1, IHp2; try rewrite g4_ib_pmap; auto. Qed.
Lemma g4_sec_pmap : forall p a b c d, secLabs (pmap p a b c d) = secLabs p.
Proof. induction p; intros; simpl; try rewrite IHp; try rewrite IHp1, IHp2; auto. Qed.
Definition g4_sh (M : nat) (n : name*name) : name*name := (fst n, snd n + M).
Lemma g4_sec_relabel : forall p M, secLabs (relabel p M) = map (g4_sh M) (secLabs p).
Proof.
  induction p; intros; simpl; auto.
  - rewrite map_app. rewrite IHp1, IHp2. reflexivity.
  - rewrite g4_sec_pmap, IHp, map_app. reflexivity.
Qed.

Lemma g4_upd_same : forall e n v, upd e n v n = v. Proof. exact g4_upd_eq. Qed.
Lemma g4_upd_other : forall e n v m, n <> m -> upd e n v m = e m. Proof. exact g4_upd_neq. Qed.
Lemma g4_flag_plus_sym : forall f g h, flag_plus f g h -> flag_plus g f h.
Proof. intros f g h H; inversion H; constructor. Qed.
Lemma g4_pol_plus_sym : forall f g h, pol_plus f g h -> pol_plus g f h.
Proof. intros f g h H; inversion H; constructor. Qed.

Lemma g4_comb_sym : forall x y z, comb x y z -> comb y x z.
Proof.
  intros x y z H; inversion H; subst.
  - constructor.
  - constructor; apply g4_flag_plus_sym || apply g4_pol_plus_sym; assumption.
  - constructor; apply g4_flag_plus_sym; assumption.
  - constructor; apply g4_flag_plus_sym; assumption.
Qed.
Lemma g4_splE_sym : forall e1 e2 e, splE e1 e2 e -> splE e2 e1 e.
Proof. intros e1 e2 e H n; apply g4_comb_sym, H. Qed.

(* ================= typing facts ================= *)
Lemma g4_comb_ill : forall f1 f2 t1 t2 s, comb (Some (f1,t1)) (Some (f2,t2)) (Some (ill,s)) ->
  f1 = ill /\ f2 = ill /\ (okt t1 -> okt t2 -> okt s).
Proof.
  intros f1 f2 t1 t2 s H; inversion H; subst;
  match goal with H : flag_plus _ _ _ |- _ => inversion H; subst end;
  repeat split; auto; simpl; intros O1 O2; auto.
  all: try (inversion H7; subst; try discriminate; reflexivity).
Qed.

Lemma g4_ill_ok : forall e p, TC e p -> forall n t, e n = Some (ill, t) -> okt t.
Proof.
  intros e p H; induction H; intros m s Hm.
  - eapply H; eauto.
  - destruct (pdec n m) as [->|Hne].
    + congruence.
    + eapply IHTC. rewrite g4_upd_other; eauto.
  - specialize (H m). rewrite Hm in H.
    destruct (e1 m) as [[f1 t1]|] eqn:E1; destruct (e2 m) as [[f2 t2]|] eqn:E2;
      try (inversion H; fail).
    destruct (g4_comb_ill _ _ _ _ _ H) as [-> [-> K]].
    apply K; [eapply IHTC1 | eapply IHTC2]; eauto.
  - eapply IHTC. destruct (pdec u m) as [<-|N1]; [congruence|].
    destruct (pdec v m) as [<-|N2]; [congruence|].
    rewrite !g4_upd_other; eauto.
  - eapply IHTC. destruct (pdec v m) as [<-|N2]; [congruence|].
    rewrite !g4_upd_other; eauto.
  - eapply IHTC. destruct (pdec u m) as [<-|N1]; [congruence|].
    destruct (pdec x m) as [<-|N2]; [unfold freshE in *; destruct H1 as [H1 _]; congruence|].
    rewrite !g4_upd_other; eauto.
  - eapply IHTC. destruct (pdec x m) as [<-|N2]; [unfold freshE in *; destruct H1 as [H1 _]; congruence|].
    rewrite !g4_upd_other; eauto.
  - eapply IHTC. destruct (pdec x m) as [<-|N2]; [unfold freshE in *; destruct H1 as [H1 _]; congruence|].
    rewrite !g4_upd_other; eauto.
Qed.


Lemma g4_comb_hidL : forall y z t, comb (Some (hid,t)) y z -> exists t', z = Some (hid,t').
Proof.
  intros y z t H; inversion H; subst; match goal with H : flag_plus _ _ _ |- _ => inversion H; subst end; eexists; reflexivity.
Qed.

Lemma g4_hid : forall e p, TC e p -> forall n, In n (secLabs p) -> exists t, e n = Some (hid, t).
Proof.
  intros e p H; induction H; intros m Hm; simpl in Hm.
  - contradiction.
  - apply in_app_or in Hm as [Hm|Hm].
    + destruct (IHTC m Hm) as [tt Htt]. destruct (pdec n m) as [->|Hne].
      * rewrite g4_upd_same in Htt; discriminate.
      * rewrite g4_upd_other in Htt; eauto.
    + destruct Hm as [Hm|[]]. replace m with n by (destruct n; simpl in Hm; congruence). eauto.
  - apply in_app_or in Hm as [Hm|Hm].
    + destruct (IHTC2 m Hm) as [tt Htt]. specialize (H m). rewrite Htt in H.
      apply g4_comb_sym in H. apply g4_comb_hidL in H; auto.
    + destruct (IHTC1 m Hm) as [tt Htt]. specialize (H m). rewrite Htt in H.
      apply g4_comb_hidL in H; auto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec u m) as [<-|N1]; [rewrite g4_upd_same in Htt; discriminate|].
    destruct (pdec v m) as [<-|N2]; [rewrite g4_upd_other in Htt by congruence; rewrite g4_upd_same in Htt; discriminate|].
    rewrite !g4_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec v m) as [<-|N2]; [rewrite g4_upd_same in Htt; discriminate|].
    rewrite !g4_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec u m) as [<-|N1]; [rewrite g4_upd_same in Htt; discriminate|].
    destruct (pdec x m) as [<-|N2]; [rewrite g4_upd_other in Htt by congruence; rewrite g4_upd_same in Htt; discriminate|].
    rewrite !g4_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec x m) as [<-|N2]; [rewrite g4_upd_same in Htt; discriminate|].
    rewrite !g4_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec x m) as [<-|N2]; [rewrite g4_upd_same in Htt; discriminate|].
    rewrite !g4_upd_other in Htt; eauto.
Qed.

Lemma g4_notin_sec : forall E p, TC E p -> forall m f t, E m = Some (f,t) -> f <> hid -> ~ In m (secLabs p).
Proof.
  intros E p H m f t Hm Hf Hin. destruct (g4_hid _ _ H m Hin) as [t' Ht']. rewrite Hm in Ht'. inversion Ht'; congruence.
Qed.

Lemma g4_ib_lt : forall M E p, TC E p -> bndE M E -> forall y, In y (g4_ib p) -> snd y < M.
Proof.
  intros M E p H; induction H; intros B y Hy; simpl in Hy.
  - contradiction.
  - destruct n as [n1 n2]. apply (IHTC (g4_bnd_upd _ _ _ _ B (B (n1,n2) (ltac:(rewrite H; discriminate)))) y Hy).
  - apply in_app_or in Hy as [Hy|Hy]; destruct (g4_bnd_split _ _ _ _ H B) as [B1 B2]; eauto.
  - eapply IHTC; eauto. apply g4_bnd_upd; [apply g4_bnd_upd|]; auto;
      apply B; rewrite ?H1, ?H2; discriminate.
  - eapply IHTC; eauto. apply g4_bnd_upd; auto; apply B; rewrite ?H1, ?H2; discriminate.
  - destruct Hy as [Hy|Hy].
    + destruct H1 as [_ [k [Hk Hl]]]. subst y. pose proof (B k Hk) as Bk. simpl in *. lia.
    + eapply IHTC; eauto. destruct H1 as [_ [k [Hk Hl]]]. pose proof (B k Hk) as Bk.
      apply g4_bnd_upd; [apply g4_bnd_upd|]; auto; try lia; apply B; rewrite ?H0; discriminate.
  - destruct Hy as [Hy|Hy].
    + destruct H1 as [_ [k [Hk Hl]]]. subst y. pose proof (B k Hk) as Bk. simpl in *. lia.
    + eapply IHTC; eauto. destruct H1 as [_ [k [Hk Hl]]]. pose proof (B k Hk) as Bk.
      apply g4_bnd_upd; auto. lia.
  - destruct Hy as [Hy|Hy].
    + destruct H1 as [_ [k [Hk Hl]]]. subst y. pose proof (B k Hk) as Bk. simpl in *. lia.
    + eapply IHTC; eauto. destruct H1 as [_ [k [Hk Hl]]]. pose proof (B k Hk) as Bk.
      apply g4_bnd_upd; auto. lia.
Qed.

(* ---------- the renaming environment transformation ---------- *)
Definition g4_zf (v : Ent) : Ent := match v with (hid,t) => (ill, g4_zero t) | _ => v end.
Definition g4_cpy (v : Ent) : Ent := match v with (hid,t) => (hid,t) | (_,t) => (ill, g4_zero t) end.
Definition g4_pos (L : list (name*name)) := forall h i, In (h,i) L -> i > 0.

Definition g4_R (M : nat) (L : list (name*name)) (E : Env) : Env :=
  fun n => if in_dec pdec n (map (g4_sh M) L)
           then option_map g4_cpy (E (fst n, snd n - M))
           else option_map g4_zf (E n).

Lemma g4_sh_inj : forall M a b, g4_sh M a = g4_sh M b -> a = b.
Proof. intros M [a1 a2] [b1 b2]; unfold g4_sh; simpl; intro H; inversion H; f_equal; lia. Qed.

Lemma g4_in_sh : forall M L n, In n (map (g4_sh M) L) -> exists n0, n = g4_sh M n0 /\ In n0 L.
Proof. intros M L n H; apply in_map_iff in H as [n0 [H1 H2]]; exists n0; auto. Qed.

Lemma g4_in_sh_snd : forall M L n, g4_pos L -> In n (map (g4_sh M) L) -> snd n > M.
Proof.
  intros M L n P H; destruct (g4_in_sh _ _ _ H) as [[h i] [-> Hi]]. unfold g4_sh; simpl.
  pose proof (P _ _ Hi); lia.
Qed.

Lemma g4_notin_sh : forall M L n, g4_pos L -> snd n <= M -> ~ In n (map (g4_sh M) L).
Proof. intros M L n P Hn H; pose proof (g4_in_sh_snd _ _ _ P H); lia. Qed.

Lemma g4_R_old : forall M L E n, g4_pos L -> snd n <= M -> g4_R M L E n = option_map g4_zf (E n).
Proof.
  intros; unfold g4_R; destruct (in_dec pdec n (map (g4_sh M) L)); [exfalso; eapply g4_notin_sh; eauto | reflexivity].
Qed.

Lemma g4_R_sh : forall M L E n0, In n0 L -> g4_R M L E (g4_sh M n0) = option_map g4_cpy (E n0).
Proof.
  intros M L E [h i] Hi. unfold g4_R. destruct (in_dec pdec (g4_sh M (h,i)) (map (g4_sh M) L)).
  - unfold g4_sh; simpl. rewrite Nat.add_sub. reflexivity.
  - exfalso; apply n; apply in_map; auto.
Qed.

Lemma g4_R_shnot : forall M L E n, ~ In n (map (g4_sh M) L) -> g4_R M L E n = option_map g4_zf (E n).
Proof. intros; unfold g4_R; destruct (in_dec pdec n (map (g4_sh M) L)); [contradiction | reflexivity]. Qed.

Lemma g4_zf_okt : forall v, okt (snd v) -> okt (snd (g4_zf v)).
Proof. intros [f t]; destruct f; simpl; auto using g4_zero_okt. Qed.
Lemma g4_cpy_okt : forall v, okt (snd v) -> okt (snd (g4_cpy v)).
Proof. intros [f t]; destruct f; simpl; auto using g4_zero_okt. Qed.

Lemma g4_R_consE : forall M L E, consE E -> consE (g4_R M L E).
Proof.
  intros M L E C n f t H. unfold g4_R in H. destruct (in_dec pdec n (map (g4_sh M) L)).
  - destruct (E (fst n, snd n - M)) as [v|] eqn:Ev; simpl in H; [|discriminate].
    inversion H; subst. destruct v as [f0 t0]. pose proof (C _ _ _ Ev) as O.
    pose proof (g4_cpy_okt (f0,t0) O) as K. rewrite H1 in K. exact K.
  - destruct (E n) as [v|] eqn:Ev; simpl in H; [|discriminate].
    inversion H; subst. destruct v as [f0 t0]. pose proof (C _ _ _ Ev) as O.
    pose proof (g4_zf_okt (f0,t0) O) as K. rewrite H1 in K. exact K.
Qed.

Lemma g4_R_consVI : forall M L E, consVI E -> consVI (g4_R M L E).
Proof.
  intros M L E C n f t H Hf. unfold g4_R in H. destruct (in_dec pdec n (map (g4_sh M) L)).
  - destruct (E (fst n, snd n - M)) as [v|] eqn:Ev; simpl in H; [|discriminate].
    destruct v as [f0 t0]. destruct f0; simpl in H; inversion H; subst; try congruence;
      apply g4_zero_okt.
  - destruct (E n) as [v|] eqn:Ev; simpl in H; [|discriminate].
    destruct v as [f0 t0]. destruct f0; simpl in H; inversion H; subst; try congruence.
    + apply g4_zero_okt.
    + eapply C; eauto; discriminate.
    + eapply C; eauto; discriminate.
Qed.

Lemma g4_R_dom : forall M L E k, g4_pos L -> snd k <= M -> (E k <> None <-> g4_R M L E k <> None).
Proof.
  intros; rewrite g4_R_old by auto. destruct (E k); simpl; split; congruence.
Qed.

(* update lemma *)
Lemma g4_R_upd : forall M L E m v, g4_pos L -> snd m <= M ->
  (In m L -> option_map g4_cpy (E m) = Some (g4_cpy v)) ->
  eqE (g4_R M L (upd E m (Some v))) (upd (g4_R M L E) m (Some (g4_zf v))).
Proof.
  intros M L E m v P Hm Hc n. destruct (pdec m n) as [<-|Hne].
  - rewrite g4_upd_eq, g4_R_old by auto. rewrite g4_upd_eq. reflexivity.
  - rewrite g4_upd_neq by auto. destruct (in_dec pdec n (map (g4_sh M) L)) as [Hin|Hout].
    + destruct (g4_in_sh _ _ _ Hin) as [n0 [-> Hn0]]. rewrite !g4_R_sh by auto.
      destruct (pdec m n0) as [<-|Hne2].
      * rewrite g4_upd_eq. rewrite (Hc Hn0). reflexivity.
      * rewrite g4_upd_neq by auto. reflexivity.
    + rewrite !g4_R_shnot by auto. rewrite g4_upd_neq by auto. reflexivity.
Qed.

(* split lemma *)
Definition g4_iok (a : option Ent) := forall t, a = Some (ill, t) -> okt t.

Lemma g4_pol_ee : forall p, pol_plus empty empty p -> p = empty.
Proof. intros p H; inversion H; auto. Qed.
Lemma g4_comb_cpy : forall a b c, comb a b c -> g4_iok a -> g4_iok b ->
  comb (option_map g4_cpy a) (option_map g4_cpy b) (option_map g4_cpy c).
Proof.
  intros a b c H Ia Ib; inversion H; subst; simpl; try constructor;
  match goal with H : flag_plus _ _ _ |- _ => inversion H; subst; clear H end;
  try (pose proof (Ia _ eq_refl)); try (pose proof (Ib _ eq_refl)); simpl in *; subst;
  simpl; try constructor; try constructor; auto.
Qed.

Lemma g4_comb_zf : forall a b c, comb a b c -> g4_iok a -> g4_iok b ->
  comb (option_map g4_zf a) (option_map g4_zf b) (option_map g4_zf c).
Proof.
  intros a b c H Ia Ib; inversion H; subst; simpl; try constructor;
  match goal with H : flag_plus _ _ _ |- _ => inversion H; subst; clear H end;
  try (pose proof (Ia _ eq_refl)); try (pose proof (Ib _ eq_refl)); simpl in *; subst;
  simpl; try constructor; try constructor; auto.
Qed.

Lemma g4_R_splE : forall M L e1 e2 e p1 p2, splE e1 e2 e -> TC e1 p1 -> TC e2 p2 ->
  splE (g4_R M L e1) (g4_R M L e2) (g4_R M L e).
Proof.
  intros M L e1 e2 e p1 p2 S T1 T2 n. unfold g4_R.
  destruct (in_dec pdec n (map (g4_sh M) L));
  [apply g4_comb_cpy | apply g4_comb_zf]; try apply S;
  intros t H; first [exact (g4_ill_ok _ _ T1 _ _ H) | exact (g4_ill_ok _ _ T2 _ _ H)].
Qed.

(* ---------- single name renaming ---------- *)
Definition g4_mvp (n n' m : name*name) : name*name := if pdec n m then n' else m.
Definition g4_ren (n n' : name*name) (E : Env) : Env :=
  fun m => if pdec n' m then E n
           else if pdec n m then option_map (fun v => (ill, g4_zero (snd v))) (E n)
           else E m.

Lemma g4_mv : forall u n n', mv (fst u, snd u) (fst n, snd n) (fst n', snd n') = g4_mvp n n' u.
Proof.
  intros [u1 u2] [n1 n2] [n1' n2']. unfold mv. simpl. unfold g4_mvp.
  destruct (pdec (n1,n2) (u1,u2)) as [E|E].
  - inversion E; subst. rewrite !Nat.eqb_refl. reflexivity.
  - destruct (u1 =? n1) eqn:A; destruct (u2 =? n2) eqn:B; simpl; try reflexivity.
    apply Nat.eqb_eq in A; apply Nat.eqb_eq in B; subst. exfalso; apply E; reflexivity.
Qed.

Lemma g4_pmap_Out : forall u v q n n',
  pmap (dOut (fst u) (snd u) (fst v) (snd v) q) (fst n) (snd n) (fst n') (snd n') =
  dOut (fst (g4_mvp n n' u)) (snd (g4_mvp n n' u)) (fst (g4_mvp n n' v)) (snd (g4_mvp n n' v))
       (pmap q (fst n) (snd n) (fst n') (snd n')).
Proof. intros; simpl. rewrite !g4_mv. reflexivity. Qed.
Lemma g4_pmap_Inp : forall u x q n n',
  pmap (dInp (fst u) (snd u) (fst x) (snd x) q) (fst n) (snd n) (fst n') (snd n') =
  dInp (fst (g4_mvp n n' u)) (snd (g4_mvp n n' u)) (fst x) (snd x)
       (pmap q (fst n) (snd n) (fst n') (snd n')).
Proof. intros; simpl. rewrite !g4_mv. reflexivity. Qed.
Lemma g4_pmap_Bang : forall u x q n n',
  pmap (dBang (fst u) (snd u) (fst x) (snd x) q) (fst n) (snd n) (fst n') (snd n') =
  dBang (fst (g4_mvp n n' u)) (snd (g4_mvp n n' u)) (fst x) (snd x)
       (pmap q (fst n) (snd n) (fst n') (snd n')).
Proof. intros; simpl. rewrite !g4_mv. reflexivity. Qed.

Lemma g4_mvp_neq : forall n n' m, n <> m -> g4_mvp n n' m = m.
Proof. intros; unfold g4_mvp; destruct (pdec n m); [congruence | reflexivity]. Qed.
Lemma g4_mvp_eq : forall n n', g4_mvp n n' n = n'.
Proof. intros; unfold g4_mvp; destruct (pdec n n); [reflexivity | congruence]. Qed.

Lemma g4_ren_n' : forall n n' E, g4_ren n n' E n' = E n.
Proof. intros; unfold g4_ren; destruct (pdec n' n'); [reflexivity | congruence]. Qed.
Lemma g4_ren_n : forall n n' E, n <> n' -> g4_ren n n' E n = option_map (fun v => (ill, g4_zero (snd v))) (E n).
Proof. intros; unfold g4_ren; destruct (pdec n' n); [congruence|]; destruct (pdec n n); [reflexivity | congruence]. Qed.
Lemma g4_ren_o : forall n n' E m, m <> n -> m <> n' -> g4_ren n n' E m = E m.
Proof.
  intros; unfold g4_ren; destruct (pdec n' m); [congruence|]; destruct (pdec n m); [congruence | reflexivity].
Qed.
Lemma g4_ren_mv : forall n n' E m, E m <> None -> E n' = None -> g4_ren n n' E (g4_mvp n n' m) = E m.
Proof.
  intros n n' E m H H'. unfold g4_mvp. destruct (pdec n m) as [<-|Hne].
  - apply g4_ren_n'.
  - apply g4_ren_o; auto. intro; subst; congruence.
Qed.

Lemma g4_mvp_inj : forall n n' a b, a <> n' -> b <> n' -> g4_mvp n n' a = g4_mvp n n' b -> a = b.
Proof.
  intros n n' a b Ha Hb H. unfold g4_mvp in H. destruct (pdec n a); destruct (pdec n b); congruence.
Qed.
Lemma g4_mvp_ne : forall n n' a b, a <> n' -> b <> n' -> a <> b -> g4_mvp n n' a <> g4_mvp n n' b.
Proof. intros n n' a b Ha Hb Hab H; apply Hab; exact (g4_mvp_inj _ _ _ _ Ha Hb H). Qed.

Lemma g4_ren_upd : forall n n' E m v, n <> n' -> E n' = None -> m <> n' ->
  (m = n -> option_map (fun w => (ill, g4_zero (snd w))) (E n) = Some (ill, g4_zero (snd v))) ->
  eqE (g4_ren n n' (upd E m (Some v))) (upd (g4_ren n n' E) (g4_mvp n n' m) (Some v)).
Proof.
  intros n n' E m v Hnn HE Hm Hz k.
  destruct (pdec n' k) as [<-|Hk1].
  - rewrite g4_ren_n'. destruct (pdec n m) as [<-|Hnm].
    + rewrite g4_mvp_eq, g4_upd_eq. rewrite g4_upd_eq. reflexivity.
    + rewrite g4_mvp_neq by auto. rewrite g4_upd_neq by auto. rewrite g4_upd_neq by auto.
      rewrite g4_ren_n'. reflexivity.
  - destruct (pdec n k) as [<-|Hk2].
    + rewrite g4_ren_n by auto. destruct (pdec n m) as [<-|Hnm].
      * rewrite g4_mvp_eq, g4_upd_eq, g4_upd_neq by auto. rewrite g4_ren_n by auto. 
        rewrite (Hz eq_refl). reflexivity.
      * rewrite g4_mvp_neq by auto. rewrite g4_upd_neq by auto. rewrite g4_upd_neq by auto.
        rewrite g4_ren_n by auto. reflexivity.
    + rewrite g4_ren_o by auto. destruct (pdec n m) as [<-|Hnm].
      * rewrite g4_mvp_eq. rewrite g4_upd_neq by auto. rewrite g4_upd_neq by auto.
        rewrite g4_ren_o by auto. reflexivity.
      * rewrite g4_mvp_neq by auto. destruct (pdec m k) as [<-|Hmk].
        -- rewrite !g4_upd_eq. reflexivity.
        -- rewrite !g4_upd_neq by auto. rewrite g4_ren_o by auto. reflexivity.
Qed.

Lemma g4_upd_keep_vis : forall E n t m t0, E n = Some (vis,t) -> exists t', upd E m (Some (vis,t0)) n = Some (vis,t').
Proof.
  intros E n t m t0 H. destruct (pdec m n) as [<-|Hne].
  - rewrite g4_upd_eq; eauto.
  - rewrite g4_upd_neq by auto; eauto.
Qed.
Lemma g4_upd_None : forall E n' m v, E n' = None -> m <> n' -> upd E m v n' = None.
Proof. intros; rewrite g4_upd_neq by auto; auto. Qed.

Lemma g4_comb_zero : forall a b c, comb (Some a) (Some b) (Some c) ->
  comb (Some (ill, g4_zero (snd a))) (Some (ill, g4_zero (snd b))) (Some (ill, g4_zero (snd c))).
Proof. intros a b c H; inversion H; subst; simpl; constructor; constructor. Qed.

Lemma g4_comb_vis : forall a b t, comb a b (Some (vis,t)) -> exists t1 t2, a = Some (vis,t1) /\ b = Some (vis,t2).
Proof.
  intros a b t H; inversion H; subst;
  match goal with H : flag_plus _ _ _ |- _ => inversion H; subst; clear H end; eauto.
Qed.

Lemma g4_ren_consE : forall n n' E t, E n = Some (vis,t) -> consE E -> consE (g4_ren n n' E).
Proof.
  intros n n' E t En C k f t0 H. unfold g4_ren in H. destruct (pdec n' k); [exact (C _ _ _ H)|].
  destruct (pdec n k); [|exact (C _ _ _ H)]. rewrite En in H; simpl in H. inversion H; apply g4_zero_okt.
Qed.
Lemma g4_ren_consVI : forall n n' E t, E n = Some (vis,t) -> consVI E -> consVI (g4_ren n n' E).
Proof.
  intros n n' E t En C k f t0 H Hf. unfold g4_ren in H. destruct (pdec n' k); [exact (C _ _ _ H Hf)|].
  destruct (pdec n k); [|exact (C _ _ _ H Hf)]. rewrite En in H; simpl in H. inversion H; apply g4_zero_okt.
Qed.
Lemma g4_ren_dom : forall n n' E t k, E n = Some (vis,t) -> E n' = None -> E k <> None -> g4_ren n n' E k <> None.
Proof.
  intros n n' E t k En En' Hk. destruct (pdec n' k) as [<-|N1]; [congruence|].
  destruct (pdec n k) as [<-|N2].
  - rewrite g4_ren_n by (intro; subst; congruence). rewrite En; simpl; discriminate.
  - rewrite g4_ren_o by auto. exact Hk.
Qed.

Lemma g4_ren_splE : forall n n' e1 e2 e t, splE e1 e2 e -> e n = Some (vis,t) -> e n' = None -> n <> n' ->
  splE (g4_ren n n' e1) (g4_ren n n' e2) (g4_ren n n' e).
Proof.
  intros n n' e1 e2 e t S En En' Hnn k.
  destruct (pdec n' k) as [<-|N1].
  - rewrite !g4_ren_n'. apply S.
  - destruct (pdec n k) as [<-|N2].
    + rewrite !g4_ren_n by auto. pose proof (S n) as Sn. rewrite En in Sn.
      destruct (g4_comb_vis _ _ _ Sn) as [t1 [t2 [E1 E2]]]. rewrite E1, E2 in Sn |- *.
      rewrite En. simpl. exact (g4_comb_zero _ _ _ Sn).
    + rewrite !g4_ren_o by auto. apply S.
Qed.

Lemma g4_ne_from_None : forall (E : Env) a b v, E a = Some v -> E b = None -> a <> b.
Proof. intros; intro; subst; congruence. Qed.
Lemma g4_eqE_trans : forall a b c, eqE a b -> eqE b c -> eqE a c.
Proof. intros a b c H1 H2 k; rewrite H1; apply H2. Qed.
Lemma g4_eqE_upd : forall a b m v, eqE a b -> eqE (upd a m v) (upd b m v).
Proof. intros a b m v H k; unfold upd; destruct (pdec m k); [reflexivity | apply H]. Qed.

Lemma g4_sn : forall E p, TC E p -> forall n n' tn, E n = Some (vis,tn) -> E n' = None -> n <> n' ->
  ~ In n' (g4_ib p) ->
  TC (g4_ren n n' E) (pmap p (fst n) (snd n) (fst n') (snd n')).
Proof.
  intros E p H.
  induction H as
   [ e C
   | e n0 t0 p Hn T IH
   | e e1 e2 p1 p2 S T1 IH1 T2 IH2
   | e u p t v t' q t1 t2 R1 R2 Eu Ev Nuv T IH
   | e u p t v t' q t2 Hp R2 Eu Ev T IH
   | e u p t x q t1 R1 Eu Fx T IH
   | e u p t x q Hp Eu Fx T IH
   | e u p t x q Hp Eu Fx CV T IH ]; intros n n' tn En En' Hnn Hib.
  - simpl. apply TC_nil. eapply g4_ren_consE; eauto.
  - simpl in Hib. simpl.
    assert (N1 : n0 <> n) by (intro; subst; congruence).
    assert (N2 : n0 <> n') by (intro; subst; congruence).
    apply TC_new with (t := t0).
    + rewrite g4_ren_o by auto. exact Hn.
    + eapply TC_ext.
      * eapply IH; eauto.
        -- rewrite g4_upd_neq by auto. exact En.
        -- rewrite g4_upd_neq by auto. exact En'.
      * intro k. rewrite (g4_ren_upd n n' e n0 (vis,t0)) by (auto; intro; congruence).
        rewrite g4_mvp_neq by auto. reflexivity.
  - simpl. 
    pose proof (S n) as Sn. rewrite En in Sn.
    destruct (g4_comb_vis _ _ _ Sn) as [t1 [t2 [E1 E2]]].
    assert (N1 : e1 n' = None) by (pose proof (S n') as K; rewrite En' in K; apply g4_comb_None_r in K; tauto).
    assert (N2 : e2 n' = None) by (pose proof (S n') as K; rewrite En' in K; apply g4_comb_None_r in K; tauto).
    simpl in Hib. rewrite in_app_iff in Hib.
    eapply TC_par.
    + eapply g4_ren_splE; eauto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - rewrite g4_pmap_Out. 
    assert (Nu : u <> n') by (eapply g4_ne_from_None; eauto).
    assert (Nv : v <> n') by (eapply g4_ne_from_None; eauto).
    destruct (g4_upd_keep_vis e n tn v t2 En) as [x Hx].
    destruct (g4_upd_keep_vis _ n x u t1 Hx) as [tn' En1].
    assert (Hn' : upd (upd e v (Some (vis, t2))) u (Some (vis, t1)) n' = None).
    { repeat apply g4_upd_None; auto. }
    pose proof (IH n n' tn' En1 Hn' Hnn ltac:(simpl in Hib; exact Hib)) as IH'.
    assert (Hz1 : v = n -> option_map (fun w => (ill, g4_zero (snd w))) (e n) = Some (ill, g4_zero (snd (vis,t2)))).
    { intro; subst v. rewrite Ev; simpl. rewrite (g4_zero_rem_r _ _ _ R2). reflexivity. }
    assert (Hz2 : u = n -> option_map (fun w => (ill, g4_zero (snd w))) (upd e v (Some (vis,t2)) n) = Some (ill, g4_zero (snd (vis,t1)))).
    { intro; subst u. rewrite g4_upd_neq by auto. rewrite Eu; simpl. rewrite (g4_zero_rem_out _ _ _ R1). reflexivity. }
    pose proof (g4_ren_upd n n' e v (vis,t2) Hnn En' Nv Hz1) as EQ2.
    pose proof (g4_ren_upd n n' (upd e v (Some (vis,t2))) u (vis,t1) Hnn ltac:(apply g4_upd_None; auto) Nu Hz2) as EQ1.
    eapply (TC_outL _ (g4_mvp n n' u) p t (g4_mvp n n' v) t' _ t1 t2); eauto.
    + rewrite g4_ren_mv; auto; congruence.
    + rewrite g4_ren_mv; auto; congruence.
    + apply g4_mvp_ne; auto.
    + eapply TC_ext; [exact IH'|].
      eapply g4_eqE_trans; [exact EQ1 | apply g4_eqE_upd; exact EQ2].
  - rewrite g4_pmap_Out. 
    assert (Nu : u <> n') by (eapply g4_ne_from_None; eauto).
    assert (Nv : v <> n') by (eapply g4_ne_from_None; eauto).
    destruct (g4_upd_keep_vis e n tn v t2 En) as [x Hx].
    assert (Hn' : upd e v (Some (vis, t2)) n' = None) by (apply g4_upd_None; auto).
    pose proof (IH n n' x Hx Hn' Hnn ltac:(simpl in Hib; exact Hib)) as IH'.
    assert (Hz1 : v = n -> option_map (fun w => (ill, g4_zero (snd w))) (e n) = Some (ill, g4_zero (snd (vis,t2)))).
    { intro; subst v. rewrite Ev; simpl. rewrite (g4_zero_rem_r _ _ _ R2). reflexivity. }
    pose proof (g4_ren_upd n n' e v (vis,t2) Hnn En' Nv Hz1) as EQ2.
    eapply (TC_outUn _ (g4_mvp n n' u) p t (g4_mvp n n' v) t' _ t2); eauto.
    + rewrite g4_ren_mv; auto; congruence.
    + rewrite g4_ren_mv; auto; congruence.
    + eapply TC_ext; [exact IH'|exact EQ2].
  - rewrite g4_pmap_Inp. 
    assert (Nu : u <> n') by (eapply g4_ne_from_None; eauto).
    assert (Nx : x <> n) by (intro; subst; destruct Fx as [Fx _]; congruence).
    assert (Nx' : x <> n') by (intro Hx; apply Hib; left; rewrite <- Hx; destruct x; reflexivity).
    destruct (g4_upd_keep_vis e n tn x t En) as [y Hy].
    destruct (g4_upd_keep_vis _ n y u t1 Hy) as [tn' En1].
    assert (Hn0 : upd e x (Some (vis, t)) n' = None) by (apply g4_upd_None; auto).
    assert (Hn' : upd (upd e x (Some (vis, t))) u (Some (vis, t1)) n' = None) by (apply g4_upd_None; auto).
    pose proof (IH n n' tn' En1 Hn' Hnn ltac:(intro; apply Hib; right; auto)) as IH'.
    assert (Hz1 : x = n -> option_map (fun w => (ill, g4_zero (snd w))) (e n) = Some (ill, g4_zero (snd (vis,t)))).
    { intro; exfalso; apply Nx; auto. }
    assert (Hz2 : u = n -> option_map (fun w => (ill, g4_zero (snd w))) (upd e x (Some (vis,t)) n) = Some (ill, g4_zero (snd (vis,t1)))).
    { intro; subst u. rewrite g4_upd_neq by auto. rewrite Eu; simpl. rewrite (g4_zero_rem_inp _ _ _ R1). reflexivity. }
    pose proof (g4_ren_upd n n' e x (vis,t) Hnn En' Nx' Hz1) as EQ2.
    rewrite g4_mvp_neq in EQ2 by (intro; apply Nx; auto).
    pose proof (g4_ren_upd n n' _ u (vis,t1) Hnn Hn0 Nu Hz2) as EQ1.
    eapply (TC_inL _ (g4_mvp n n' u) p t x _ t1); eauto.
    + rewrite g4_ren_mv; auto; congruence.
    + destruct Fx as [Fx1 [k [Hk Hl]]]. split.
      * rewrite g4_ren_o by auto. exact Fx1.
      * exists k. split; [eapply g4_ren_dom; eauto | exact Hl].
    + eapply TC_ext; [exact IH'|].
      eapply g4_eqE_trans; [exact EQ1 | apply g4_eqE_upd; exact EQ2].
  - rewrite g4_pmap_Inp. 
    assert (Nx : x <> n) by (intro; subst; destruct Fx as [Fx _]; congruence).
    assert (Nx' : x <> n') by (intro Hx; apply Hib; left; rewrite <- Hx; destruct x; reflexivity).
    destruct (g4_upd_keep_vis e n tn x t En) as [y Hy].
    assert (Hn0 : upd e x (Some (vis, t)) n' = None) by (apply g4_upd_None; auto).
    pose proof (IH n n' y Hy Hn0 Hnn ltac:(intro; apply Hib; right; auto)) as IH'.
    assert (Hz1 : x = n -> option_map (fun w => (ill, g4_zero (snd w))) (e n) = Some (ill, g4_zero (snd (vis,t)))).
    { intro; exfalso; apply Nx; auto. }
    pose proof (g4_ren_upd n n' e x (vis,t) Hnn En' Nx' Hz1) as EQ2.
    rewrite g4_mvp_neq in EQ2 by (intro; apply Nx; auto).
    eapply (TC_inUn _ (g4_mvp n n' u) p t x _); eauto.
    + rewrite g4_ren_mv; auto; congruence.
    + destruct Fx as [Fx1 [k [Hk Hl]]]. split.
      * rewrite g4_ren_o by auto. exact Fx1.
      * exists k. split; [eapply g4_ren_dom; eauto | exact Hl].
    + eapply TC_ext; [exact IH'|exact EQ2].
  - rewrite g4_pmap_Bang. 
    assert (Nx : x <> n) by (intro; subst; destruct Fx as [Fx _]; congruence).
    assert (Nx' : x <> n') by (intro Hx; apply Hib; left; rewrite <- Hx; destruct x; reflexivity).
    destruct (g4_upd_keep_vis e n tn x t En) as [y Hy].
    assert (Hn0 : upd e x (Some (vis, t)) n' = None) by (apply g4_upd_None; auto).
    pose proof (IH n n' y Hy Hn0 Hnn ltac:(intro; apply Hib; right; auto)) as IH'.
    assert (Hz1 : x = n -> option_map (fun w => (ill, g4_zero (snd w))) (e n) = Some (ill, g4_zero (snd (vis,t)))).
    { intro; exfalso; apply Nx; auto. }
    pose proof (g4_ren_upd n n' e x (vis,t) Hnn En' Nx' Hz1) as EQ2.
    rewrite g4_mvp_neq in EQ2 by (intro; apply Nx; auto).
    eapply (TC_inU _ (g4_mvp n n' u) p t x _); eauto.
    + rewrite g4_ren_mv; auto; congruence.
    + destruct Fx as [Fx1 [k [Hk Hl]]]. split.
      * rewrite g4_ren_o by auto. exact Fx1.
      * exists k. split; [eapply g4_ren_dom; eauto | exact Hl].
    + eapply g4_ren_consVI; eauto.
    + eapply TC_ext; [exact IH'|exact EQ2].
Qed.

(* ---------- main renaming lemma ---------- *)
Definition g4_NH (E : Env) (n : name*name) := exists f t, E n = Some (f,t) /\ f <> hid.
Definition g4_H (S L : list (name*name)) (E : Env) := forall n, In n L -> In n S \/ g4_NH E n.

Lemma g4_H_upd : forall S L E m t0, g4_H S L E -> g4_H S L (upd E m (Some (vis,t0))).
Proof.
  intros S L E m t0 H n Hn. destruct (H n Hn) as [H1|H1]; [left; auto|].
  destruct (pdec m n) as [<-|Hne].
  - right. exists vis, t0. split; [apply g4_upd_eq | discriminate].
  - right. unfold g4_NH. rewrite g4_upd_neq by auto. exact H1.
Qed.

Lemma g4_none_big : forall M E k, bndE M E -> snd k > M -> E k = None.
Proof. intros M E k B H; destruct (E k) eqn:Ek; [exfalso; assert (E k <> None) by congruence; specialize (B k H0); lia | reflexivity]. Qed.

Lemma g4_R_vis : forall M L E m t, g4_pos L -> snd m <= M -> E m = Some (vis,t) -> g4_R M L E m = Some (vis,t).
Proof. intros; rewrite g4_R_old by auto; rewrite H1; reflexivity. Qed.

Lemma g4_comb_hid_other_r : forall a c t, comb a (Some (hid,t)) c -> exists t1, a = Some (ill,t1).
Proof. intros; inversion H; subst; match goal with H : flag_plus _ _ _ |- _ => inversion H; subst; clear H end; eauto. Qed.
Lemma g4_comb_hid_other_l : forall b c t, comb (Some (hid,t)) b c -> exists t1, b = Some (ill,t1).
Proof. intros; inversion H; subst; match goal with H : flag_plus _ _ _ |- _ => inversion H; subst; clear H end; eauto. Qed.
Lemma g4_comb_nonhid : forall a b f t, comb a b (Some (f,t)) -> f <> hid ->
  (exists f1 t1, a = Some (f1,t1) /\ f1 <> hid) /\ (exists f2 t2, b = Some (f2,t2) /\ f2 <> hid).
Proof.
  intros a b f t H Hf; inversion H; subst; match goal with H : flag_plus _ _ _ |- _ => inversion H; subst; clear H end;
  split; do 2 eexists; split; try reflexivity; try discriminate; congruence.
Qed.

Lemma g4_sh_unfold : forall M n, g4_sh M n = (fst n, snd n + M).
Proof. reflexivity. Qed.

Lemma g4_main : forall M E p, TC E p -> bndE M E -> forall L, g4_pos L ->
  (forall n, In n (secLabs p) -> In n L) -> g4_H (secLabs p) L E ->
  TC (g4_R M L E) (relabel p M).
Proof.
  intros M E p H.
  induction H as
   [ e C
   | e n0 t0 p Hn T IH
   | e e1 e2 p1 p2 S T1 IH1 T2 IH2
   | e u p t v t' q t1 t2 R1 R2 Eu Ev Nuv T IH
   | e u p t v t' q t2 Hp R2 Eu Ev T IH
   | e u p t x q t1 R1 Eu Fx T IH
   | e u p t x q Hp Eu Fx T IH
   | e u p t x q Hp Eu Fx CV T IH ]; intros B L P Hs Hh.
  - simpl. apply TC_nil. apply g4_R_consE; auto.
  - (* new *)
    assert (Hn0B : snd n0 <= M) by (apply B; rewrite Hn; discriminate).
    assert (Hn0L : In n0 L) by (apply Hs; simpl; apply in_or_app; right; left; destruct n0; reflexivity).
    assert (Hn0P : snd n0 > 0) by (destruct n0 as [h i]; apply (P h i Hn0L)).
    assert (Hnsec : ~ In n0 (secLabs p)) by (eapply g4_notin_sec; [exact T | rewrite g4_upd_eq; reflexivity | discriminate]).
    set (L2 := remove pdec n0 L).
    assert (P2 : g4_pos L2).
    { intros h i Hi. apply (P h i). eapply in_remove; eauto. }
    pose proof (IH (g4_bnd_upd _ _ _ _ B Hn0B) L2 P2) as IH'.
    assert (Hs2 : forall m, In m (secLabs p) -> In m L2).
    { intros m Hm. apply in_in_remove; [intro; subst; auto | apply Hs; simpl; apply in_or_app; left; auto]. }
    assert (Hh2 : g4_H (secLabs p) L2 (upd e n0 (Some (vis,t0)))).
    { intros m Hm. apply in_remove in Hm as [HmL Hne].
      destruct (Hh m HmL) as [H1|H1].
      - simpl in H1. apply in_app_iff in H1 as [H1|[H1|[]]]; [left; auto | exfalso; apply Hne; rewrite <- H1; destruct n0; reflexivity].
      - right. unfold g4_NH. rewrite g4_upd_neq by auto. exact H1. }
    specialize (IH' Hs2 Hh2).
    set (n' := g4_sh M n0).
    assert (Hn'big : snd n' > M) by (unfold n', g4_sh; simpl; lia).
    assert (Hnn : n0 <> n') by (intro Hc; rewrite Hc in Hn0B; lia).
    assert (E2n : g4_R M L2 (upd e n0 (Some (vis,t0))) n0 = Some (vis,t0)).
    { rewrite g4_R_old by auto. rewrite g4_upd_eq. reflexivity. }
    assert (E2n' : g4_R M L2 (upd e n0 (Some (vis,t0))) n' = None).
    { rewrite g4_R_shnot.
      - rewrite g4_upd_neq by auto. rewrite (g4_none_big M e n' B Hn'big). reflexivity.
      - intro Hc. destruct (g4_in_sh _ _ _ Hc) as [m [Hm1 Hm2]]. apply g4_sh_inj in Hm1. subst m.
        apply in_remove in Hm2 as [_ Hm2]. congruence. }
    assert (Hib : ~ In n' (g4_ib (relabel p M))).
    { rewrite g4_ib_relabel. intro Hc. pose proof (g4_ib_lt M _ _ T (g4_bnd_upd _ _ _ _ B Hn0B) _ Hc). lia. }
    pose proof (g4_sn _ _ IH' n0 n' t0 E2n E2n' Hnn Hib) as SN.
    simpl. 
    apply (TC_new _ n' t0).
    + unfold n'. rewrite g4_R_sh by auto. rewrite Hn. reflexivity.
    + eapply TC_ext; [exact SN|].
      intro k. destruct (pdec n' k) as [<-|N1].
      * rewrite g4_ren_n', g4_upd_eq. exact E2n.
      * rewrite g4_upd_neq by auto. destruct (pdec n0 k) as [<-|N2].
        -- rewrite g4_ren_n by auto. rewrite E2n. simpl.
           rewrite g4_R_old by auto. rewrite Hn. reflexivity.
        -- rewrite g4_ren_o by auto.
           destruct (in_dec pdec k (map (g4_sh M) L)) as [Hin|Hout].
           ++ destruct (g4_in_sh _ _ _ Hin) as [m [-> Hm]].
              assert (m <> n0) by (intro; subst m; apply N1; reflexivity).
              rewrite !g4_R_sh by (auto; apply in_in_remove; auto).
              rewrite g4_upd_neq by auto. reflexivity.
           ++ rewrite !g4_R_shnot.
              ** rewrite g4_upd_neq by auto. reflexivity.
              ** exact Hout.
              ** intro Hc; apply Hout. destruct (g4_in_sh _ _ _ Hc) as [m [-> Hm]].
                 apply in_map. eapply in_remove; eauto.
  - (* par *)
    destruct (g4_bnd_split _ _ _ _ S B) as [B1 B2].
    simpl in Hs. 
    assert (Hh1 : g4_H (secLabs p1) L e1).
    { intros n Hn. destruct (Hh n Hn) as [H1|H1].
      - simpl in H1. apply in_app_iff in H1 as [H1|H1]; [|left; exact H1].
        destruct (in_dec pdec n (secLabs p1)); [left; auto|right].
        destruct (g4_hid _ _ T2 n H1) as [tt Htt]. pose proof (S n) as Sn. rewrite Htt in Sn.
        destruct (g4_comb_hid_other_r _ _ _ Sn) as [t1 Ht1]. exists ill, t1. split; [exact Ht1 | discriminate].
      - right. destruct H1 as [f [t [Hf1 Hf2]]]. pose proof (S n) as Sn. rewrite Hf1 in Sn.
        destruct (g4_comb_nonhid _ _ _ _ Sn Hf2) as [[f1 [t1 [E1 F1]]] _]. exists f1, t1; auto. }
    assert (Hh2 : g4_H (secLabs p2) L e2).
    { intros n Hn. destruct (Hh n Hn) as [H1|H1].
      - simpl in H1. apply in_app_iff in H1 as [H1|H1]; [left; exact H1|].
        destruct (in_dec pdec n (secLabs p2)); [left; auto|right].
        destruct (g4_hid _ _ T1 n H1) as [tt Htt]. pose proof (S n) as Sn. rewrite Htt in Sn.
        destruct (g4_comb_hid_other_l _ _ _ Sn) as [t1 Ht1]. exists ill, t1. split; [exact Ht1 | discriminate].
      - right. destruct H1 as [f [t [Hf1 Hf2]]]. pose proof (S n) as Sn. rewrite Hf1 in Sn.
        destruct (g4_comb_nonhid _ _ _ _ Sn Hf2) as [_ [f1 [t1 [E1 F1]]]]. exists f1, t1; auto. }
    eapply TC_par.
    + eapply g4_R_splE; eauto.
    + apply IH1; auto. intros n Hn; apply Hs; apply in_or_app; auto.
    + apply IH2; auto. intros n Hn; apply Hs; apply in_or_app; auto.
  - (* outL *)
    simpl.
    assert (Bu : snd u <= M) by (apply B; rewrite Eu; discriminate).
    assert (Bv : snd v <= M) by (apply B; rewrite Ev; discriminate).
    pose proof (g4_bnd_upd _ _ _ (Some (vis,t1)) (g4_bnd_upd _ _ _ (Some (vis,t2)) B Bv) Bu) as B1.
    assert (Hh1 : g4_H (secLabs q) L (upd (upd e v (Some (vis,t2))) u (Some (vis,t1)))).
    { apply g4_H_upd. apply g4_H_upd. exact Hh. }
    pose proof (IH B1 L P Hs Hh1) as IH'.
    pose proof (g4_R_upd M L e v (vis,t2) P Bv ltac:(intro; rewrite Ev; simpl; rewrite (g4_zero_rem_r _ _ _ R2); reflexivity)) as EQ2.
    pose proof (g4_R_upd M L (upd e v (Some (vis,t2))) u (vis,t1) P Bu
      ltac:(intro; rewrite g4_upd_neq by auto; rewrite Eu; simpl; rewrite (g4_zero_rem_out _ _ _ R1); reflexivity)) as EQ1.
    eapply TC_outL; [exact R1 | exact R2 | apply g4_R_vis; eauto | apply g4_R_vis; eauto | exact Nuv | ].
    eapply TC_ext; [exact IH'|].
    eapply g4_eqE_trans; [exact EQ1 | apply g4_eqE_upd; exact EQ2].
  - (* outUn *)
    simpl.
    assert (Bu : snd u <= M) by (apply B; rewrite Eu; discriminate).
    assert (Bv : snd v <= M) by (apply B; rewrite Ev; discriminate).
    pose proof (g4_bnd_upd _ _ _ (Some (vis,t2)) B Bv) as B1.
    assert (Hh1 : g4_H (secLabs q) L (upd e v (Some (vis,t2)))).
    { apply g4_H_upd. exact Hh. }
    pose proof (IH B1 L P Hs Hh1) as IH'.
    pose proof (g4_R_upd M L e v (vis,t2) P Bv ltac:(intro; rewrite Ev; simpl; rewrite (g4_zero_rem_r _ _ _ R2); reflexivity)) as EQ2.
    eapply TC_outUn; [exact Hp | exact R2 | apply g4_R_vis; eauto | apply g4_R_vis; eauto | ].
    eapply TC_ext; [exact IH'|exact EQ2].
  - (* inL *)
    simpl.
    destruct Fx as [Fx1 [k [Hk Hl]]].
    pose proof (B k Hk) as Bk.
    assert (Bu : snd u <= M) by (apply B; rewrite Eu; discriminate).
    assert (Bx : snd x <= M) by lia.
    assert (Nxu : x <> u) by (intro; subst; congruence).
    pose proof (g4_bnd_upd _ _ _ (Some (vis,t1)) (g4_bnd_upd _ _ _ (Some (vis,t)) B Bx) Bu) as B1.
    assert (Hh1 : g4_H (secLabs q) L (upd (upd e x (Some (vis,t))) u (Some (vis,t1)))).
    { apply g4_H_upd. apply g4_H_upd. exact Hh. }
    assert (NxL : ~ In x L).
    { intro Hc. destruct (Hh x Hc) as [H1|[f [t0 [H1 _]]]]; [|congruence].
      refine (g4_notin_sec _ _ T x vis t _ _ H1); [rewrite g4_upd_neq by auto; apply g4_upd_eq | discriminate]. }
    pose proof (IH B1 L P Hs Hh1) as IH'.
    pose proof (g4_R_upd M L e x (vis,t) P Bx ltac:(intro; contradiction)) as EQ2.
    pose proof (g4_R_upd M L (upd e x (Some (vis,t))) u (vis,t1) P Bu
      ltac:(intro; rewrite g4_upd_neq by auto; rewrite Eu; simpl; rewrite (g4_zero_rem_inp _ _ _ R1); reflexivity)) as EQ1.
    eapply TC_inL; [exact R1 | apply g4_R_vis; eauto | | ].
    + split.
      * rewrite g4_R_old by auto. rewrite Fx1. reflexivity.
      * exists k. split; [apply g4_R_dom; auto | exact Hl].
    + eapply TC_ext; [exact IH'|].
      eapply g4_eqE_trans; [exact EQ1 | apply g4_eqE_upd; exact EQ2].
  - (* inUn *)
    simpl.
    destruct Fx as [Fx1 [k [Hk Hl]]].
    pose proof (B k Hk) as Bk.
    assert (Bx : snd x <= M) by lia.
    pose proof (g4_bnd_upd _ _ _ (Some (vis,t)) B Bx) as B1.
    assert (Hh1 : g4_H (secLabs q) L (upd e x (Some (vis,t)))).
    { apply g4_H_upd. exact Hh. }
    assert (NxL : ~ In x L).
    { intro Hc. destruct (Hh x Hc) as [H1|[f [t0 [H1 _]]]]; [|congruence].
      refine (g4_notin_sec _ _ T x vis t _ _ H1); [apply g4_upd_eq | discriminate]. }
    pose proof (IH B1 L P Hs Hh1) as IH'.
    pose proof (g4_R_upd M L e x (vis,t) P Bx ltac:(intro; contradiction)) as EQ2.
    assert (Bu : snd u <= M) by (apply B; rewrite Eu; discriminate).
    eapply TC_inUn; [exact Hp | apply g4_R_vis; eauto | | ].
    + split.
      * rewrite g4_R_old by auto. rewrite Fx1. reflexivity.
      * exists k. split; [apply g4_R_dom; auto | exact Hl].
    + eapply TC_ext; [exact IH'|exact EQ2].
  - (* inU *)
    simpl.
    destruct Fx as [Fx1 [k [Hk Hl]]].
    pose proof (B k Hk) as Bk.
    assert (Bx : snd x <= M) by lia.
    pose proof (g4_bnd_upd _ _ _ (Some (vis,t)) B Bx) as B1.
    assert (Hh1 : g4_H (secLabs q) L (upd e x (Some (vis,t)))).
    { apply g4_H_upd. exact Hh. }
    assert (NxL : ~ In x L).
    { intro Hc. destruct (Hh x Hc) as [H1|[f [t0 [H1 _]]]]; [|congruence].
      refine (g4_notin_sec _ _ T x vis t _ _ H1); [apply g4_upd_eq | discriminate]. }
    pose proof (IH B1 L P Hs Hh1) as IH'.
    pose proof (g4_R_upd M L e x (vis,t) P Bx ltac:(intro; contradiction)) as EQ2.
    assert (Bu : snd u <= M) by (apply B; rewrite Eu; discriminate).
    eapply TC_inU; [exact Hp | apply g4_R_vis; eauto | | apply g4_R_consVI; exact CV | ].
    + split.
      * rewrite g4_R_old by auto. rewrite Fx1. reflexivity.
      * exists k. split; [apply g4_R_dom; auto | exact Hl].
    + eapply TC_ext; [exact IH'|exact EQ2].
Qed.

(* ---------- final assembly helpers ---------- *)
Lemma g4_plus_self : forall m p t t2, type_plus (Chan m p t) t t2 -> False.
Proof.
  intros m p t t2 H. inversion H; subst.
  - eapply g4_size_neq; eauto.
  - eapply g4_size_neq; eauto.
Qed.

Lemma g4_b_raise : forall t1 t t2, okt t1 -> type_plus t1 t t2 ->
  g4_zero t2 = t1 \/ exists q q' w, t1 = Chan un q w /\ g4_zero t2 = Chan un q' w /\ polle q q'.
Proof.
  intros t1 t t2 O H. inversion H; subst.
  - left; reflexivity.
  - left. simpl in O. subst. reflexivity.
  - right. exists p1, (pol_cup p1 p2), t0. repeat split. unfold polle. destruct p1, p2; reflexivity.
Qed.

Lemma g4_zf_nonhid : forall f t, f <> hid -> g4_zf (f,t) = (f,t).
Proof. intros [] t H; simpl; auto; congruence. Qed.

Lemma g4_comb_ill_hid : forall t0, comb (Some (ill, g4_zero t0)) (Some (hid,t0)) (Some (hid,t0)).
Proof. intros [[] p w|]; simpl; constructor; try constructor. Qed.
Lemma g4_comb_hid_ill : forall t0, comb (Some (hid,t0)) (Some (ill, g4_zero t0)) (Some (hid,t0)).
Proof. intros [[] p w|]; simpl; constructor; try constructor. Qed.
Lemma g4_comb_vis_zero : forall t2, comb (Some (vis,t2)) (Some (vis, g4_zero t2)) (Some (vis,t2)).
Proof. intros [[] p w|]; simpl; constructor; try constructor. Qed.
Lemma g4_comb_same : forall f t0, okt t0 -> f <> hid -> (f = ill \/ f = vis) ->
  comb (Some (f,t0)) (Some (f,t0)) (Some (f,t0)).
Proof.
  intros f [[] p w|] O Hf Hf2; simpl in O; try subst; constructor; try constructor;
  destruct Hf2; subst; constructor.
Qed.
Lemma g4_flag_cases : forall f, f <> hid -> f = ill \/ f = vis.
Proof. intros []; auto; congruence. Qed.

Lemma Bang_case : forall M e a x b q pa t f t1 t2,
  (pa = io \/ pa = inp) -> e a = Some (vis, Chan un pa t) -> freshE x e -> consVI e ->
  TC (upd e x (Some (vis, t))) q -> bndE M e -> sl_pos q ->
  e b = Some (f, t1) -> f <> hid -> type_plus t1 t t2 ->
  exists e', Eff_in M (secLabs (relabel q M)) e a b e' /\
    TC e' (dPar (pmap q (fst x) (snd x) (fst b) (snd b))
                (dBang (fst a) (snd a) (fst x) (snd x) (relabel q M))).
Proof.
  intros M e a x b q pa t f t1 t2 Hpa Ea Fx CV T B Hpos Eb Hf Hplus.
  destruct Fx as [Fx1 [k [Hk Hl]]].
  pose proof (B k Hk) as Bk.
  assert (Bx : snd x <= M) by lia.
  assert (Ba : snd a <= M) by (apply B; rewrite Ea; discriminate).
  assert (Bb : snd b <= M) by (apply B; rewrite Eb; discriminate).
  assert (Nxb : x <> b) by (intro; subst; congruence).
  assert (Nab : a <> b).
  { intro Hc; subst a. rewrite Ea in Eb. inversion Eb; subst. eapply g4_plus_self; eauto. }
  assert (P : g4_pos (secLabs q)) by exact Hpos.
  set (L := secLabs q) in *.
  assert (Ot1 : okt t1) by (eapply CV; eauto).
  (* the bang component *)
  assert (NxL : ~ In x L).
  { intro Hc. refine (g4_notin_sec _ _ T x vis t _ _ Hc); [apply g4_upd_eq | discriminate]. }
  assert (Hmain : TC (g4_R M L (upd e x (Some (vis,t)))) (relabel q M)).
  { apply g4_main; auto using g4_bnd_upd.
    intros n Hn; left; exact Hn. }
  pose proof (g4_R_upd M L e x (vis,t) P Bx ltac:(intro; contradiction)) as EQ.
  set (e2 := fun n => if pdec b n then Some (vis, g4_zero t2) else g4_R M L e n).
  assert (Rz : Raise (upd (g4_R M L e) x (Some (vis,t))) (upd e2 x (Some (vis,t)))).
  { intro n. destruct (pdec x n) as [<-|Hxn].
    - rewrite !g4_upd_eq. split; left; reflexivity.
    - rewrite !g4_upd_neq by auto. unfold e2. destruct (pdec b n) as [<-|Hbn].
      + rewrite (g4_R_old M L e b P Bb). rewrite Eb. cbn [option_map]. rewrite (g4_zf_nonhid _ _ Hf).
        split.
        * destruct (g4_flag_cases _ Hf) as [E|E]; subst; [right; split; reflexivity | left; reflexivity].
        * destruct (g4_b_raise _ _ _ Ot1 Hplus) as [H1|H1]; [left; auto | right; auto].
      + destruct (g4_R M L e n) as [[f0 t0]|]; [split; left; reflexivity | exact I]. }
  assert (Hbang : TC e2 (dBang (fst a) (snd a) (fst x) (snd x) (relabel q M))).
  { eapply (TC_inU e2 a pa t x); [exact Hpa | | | | ].
    - unfold e2. destruct (pdec b a); [congruence|]. apply g4_R_vis; auto.
    - split.
      + unfold e2. destruct (pdec b x); [congruence|]. rewrite g4_R_old by auto. rewrite Fx1. reflexivity.
      + exists k. split; [|exact Hl]. unfold e2. destruct (pdec b k); [discriminate|].
        apply g4_R_dom; auto.
    - intros n f' t' H Hf'. unfold e2 in H. destruct (pdec b n).
      + inversion H; apply g4_zero_okt.
      + eapply g4_R_consVI; eauto.
    - eapply TC_mono; [|exact Rz]. eapply TC_ext; [exact Hmain | exact EQ]. }
  (* the substituted component *)
  assert (Hsub : TC (upd e b (Some (vis,t2))) (pmap q (fst x) (snd x) (fst b) (snd b))).
  { eapply TC_ext.
    - eapply (TC_subst (upd e x (Some (vis,t))) q x b t t1 t2 f T); auto.
      + apply g4_upd_eq.
      + rewrite g4_upd_neq by auto. exact Eb.
      + exists k. split; [rewrite g4_upd_neq by (intro; subst; congruence); exact Hk | exact Hl].
    - intro n. destruct (pdec b n) as [<-|Hbn].
      + rewrite !g4_upd_eq. reflexivity.
      + rewrite !g4_upd_neq by auto. destruct (pdec x n) as [<-|Hxn].
        * rewrite g4_upd_eq. rewrite g4_upd_neq by auto. congruence.
        * repeat (rewrite g4_upd_neq by auto). reflexivity. }
  set (Lr := secLabs (relabel q M)).
  assert (HLr : Lr = map (g4_sh M) L) by (unfold Lr, L; apply g4_sec_relabel).
  set (e1 := fun n => if in_dec pdec n Lr
                      then option_map (fun v => (ill, g4_zero (snd v))) (e (fst n, snd n - M))
                      else upd e b (Some (vis,t2)) n).
  assert (Hhid : forall n0, In n0 L -> exists t0, e n0 = Some (hid,t0)).
  { intros n0 H0. destruct (g4_hid _ _ T n0 H0) as [t0 Ht0]. rewrite g4_upd_neq in Ht0; eauto.
    intro; subst. apply NxL; exact H0. }
  assert (Hr1 : Raise (upd e b (Some (vis,t2))) e1).
  { assert (Bb' : bndE M (upd e b (Some (vis,t2)))) by (apply g4_bnd_upd; auto).
    intro n. unfold e1. destruct (in_dec pdec n Lr) as [Hin|Hout].
    - rewrite HLr in Hin. destruct (g4_in_sh _ _ _ Hin) as [n0 [-> Hn0]].
      destruct (Hhid n0 Hn0) as [t0 Ht0].
      pose proof (g4_in_sh_snd M L _ P Hin) as Hbig.
      rewrite (g4_none_big M _ _ Bb' Hbig). 
      assert (Hsh : (fst (g4_sh M n0), snd (g4_sh M n0) - M) = n0)
        by (destruct n0; unfold g4_sh; simpl; rewrite Nat.add_sub; reflexivity).
      rewrite Hsh. rewrite Ht0. simpl.
      repeat split; [apply g4_zero_okt|]. intros k' Hk'. specialize (Bb' k' Hk'). unfold g4_sh in Hbig. simpl in Hbig. lia.
    - destruct (upd e b (Some (vis,t2)) n) as [[f0 t0]|]; [split; left; reflexivity | exact I]. }
  assert (Hcomp : TC e1 (pmap q (fst x) (snd x) (fst b) (snd b))) by (eapply TC_mono; eauto).
  set (e' := fun n => match nwE e Lr M n with Some v => Some v | None => upd e b (Some (vis,t2)) n end).
  assert (Hspl : splE e1 e2 e').
  { intro n. unfold e', e1, e2, nwE.
    destruct (in_dec pdec n Lr) as [Hin|Hout].
    - rewrite HLr in Hin. destruct (g4_in_sh _ _ _ Hin) as [n0 [-> Hn0]].
      destruct (Hhid n0 Hn0) as [t0 Ht0].
      pose proof (g4_in_sh_snd M L _ P Hin) as Hbig.
      assert (Hsh : (fst (g4_sh M n0), snd (g4_sh M n0) - M) = n0)
        by (destruct n0; unfold g4_sh; simpl; rewrite Nat.add_sub; reflexivity).
      rewrite (g4_none_big M e _ B Hbig). rewrite Hsh, Ht0.
      destruct (pdec b (g4_sh M n0)) as [Hc|_]; [exfalso; rewrite <- Hc in Hbig; lia|].
      rewrite g4_R_sh by auto. rewrite Ht0. simpl. apply g4_comb_ill_hid.
    - destruct (in_dec pdec n Lr) as [Hc|_]; [contradiction|].
      destruct (pdec b n) as [<-|Hbn].
      + rewrite g4_upd_eq. apply g4_comb_vis_zero.
      + rewrite g4_upd_neq by auto. rewrite HLr in Hout. rewrite g4_R_shnot by auto.
        destruct (e n) as [[f0 t0]|] eqn:En; simpl.
        * destruct f0.
          -- simpl. apply g4_comb_hid_ill.
          -- simpl. apply g4_comb_same; [eapply CV; eauto; discriminate | discriminate | left; auto].
          -- simpl. apply g4_comb_same; [eapply CV; eauto; discriminate | discriminate | right; auto].
        * constructor. }
  exists e'. split.
  - split; [exact Nab|]. right.
    exists pa, t, t1, t2, f. split; [tauto|]. repeat split; auto.
  - eapply TC_par; [exact Hspl | exact Hcomp | exact Hbang].
Qed.

(* ===== G5 ===== *)

(* ================= basic helpers ================= *)
Lemma g5_upd_same : forall e n v, upd e n v n = v.
Proof. intros; unfold upd; destruct (pdec n n); [reflexivity | congruence]. Qed.
Lemma g5_upd_other : forall e n v m, n <> m -> upd e n v m = e m.
Proof. intros; unfold upd; destruct (pdec n m); [congruence | reflexivity]. Qed.

Lemma g5_flag_plus_sym : forall f g h, flag_plus f g h -> flag_plus g f h.
Proof. intros f g h H; inversion H; constructor. Qed.
Lemma g5_pol_plus_sym : forall f g h, pol_plus f g h -> pol_plus g f h.
Proof. intros f g h H; inversion H; constructor. Qed.

Lemma g5_comb_sym : forall x y z, comb x y z -> comb y x z.
Proof.
  intros x y z H; inversion H; subst.
  - constructor.
  - constructor; apply g5_flag_plus_sym || apply g5_pol_plus_sym; assumption.
  - constructor; apply g5_flag_plus_sym; assumption.
  - constructor; apply g5_flag_plus_sym; assumption.
Qed.
Lemma g5_splE_sym : forall e1 e2 e, splE e1 e2 e -> splE e2 e1 e.
Proof. intros e1 e2 e H n; apply g5_comb_sym, H. Qed.

Lemma g5_bnd_split : forall M e1 e2 e, splE e1 e2 e -> bndE M e -> bndE M e1.
Proof.
  intros M e1 e2 e S B k Hk. apply B. specialize (S k).
  destruct (e1 k) as [[? ?]|] eqn:E1; [|congruence].
  inversion S; subst; try discriminate; congruence.
Qed.

(* ================= secLabs facts ================= *)
Lemma g5_pmap_secLabs : forall p z1 z2 v1 v2, secLabs (pmap p z1 z2 v1 v2) = secLabs p.
Proof.
  induction p; intros; simpl; auto.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp; reflexivity.
Qed.

Lemma g5_relabel_secLabs : forall q M nn, In nn (secLabs (relabel q M)) ->
  exists h i, nn = (h, i + M) /\ In (h,i) (secLabs q).
Proof.
  induction q; intros M nn H; simpl in *; try (apply IHq in H; auto; fail).
  - contradiction.
  - apply in_app_or in H as [H|H].
    + apply IHq2 in H as [h [i [? ?]]]; exists h, i; split; auto; apply in_or_app; auto.
    + apply IHq1 in H as [h [i [? ?]]]; exists h, i; split; auto; apply in_or_app; auto.
  - rewrite g5_pmap_secLabs in H. apply in_app_or in H as [H|H].
    + apply IHq in H as [h [i [? ?]]]; exists h, i; split; auto; apply in_or_app; auto.
    + destruct H as [H|[]]. exists n, n0. split; [symmetry; exact H|]. apply in_or_app; right; left; reflexivity.
Qed.

Lemma g5_inS_L : forall M p a b p' L, inS M p a b p' L ->
  forall n, In n L -> exists h i, n = (h, i + M) /\ In (h,i) (secLabs p).
Proof.
  intros M p a b p' L H; induction H; intros n Hn.
  - contradiction.
  - apply g5_relabel_secLabs in Hn; auto.
  - apply IHinS in Hn as [h [i [? ?]]]; exists h, i; split; auto; simpl; apply in_or_app; auto.
  - apply IHinS in Hn as [h [i [? ?]]]; exists h, i; split; auto; simpl; apply in_or_app; auto.
  - apply IHinS in Hn as [h [i [? ?]]]; exists h, i; split; auto; simpl; apply in_or_app; auto.
Qed.

(* ================= typing facts ================= *)
Lemma g5_comb_ill : forall f1 f2 t1 t2 s, comb (Some (f1,t1)) (Some (f2,t2)) (Some (ill,s)) ->
  f1 = ill /\ f2 = ill /\ (okt t1 -> okt t2 -> okt s).
Proof.
  intros f1 f2 t1 t2 s H; inversion H; subst;
  match goal with H : flag_plus _ _ _ |- _ => inversion H; subst end;
  repeat split; auto; simpl; intros O1 O2; auto.
  all: try (inversion H7; subst; try discriminate; reflexivity).
Qed.

Lemma g5_ill_ok : forall e p, TC e p -> forall n t, e n = Some (ill, t) -> okt t.
Proof.
  intros e p H; induction H; intros m s Hm.
  - eapply H; eauto.
  - destruct (pdec n m) as [->|Hne].
    + congruence.
    + eapply IHTC. rewrite g5_upd_other; eauto.
  - specialize (H m). rewrite Hm in H.
    destruct (e1 m) as [[f1 t1]|] eqn:E1; destruct (e2 m) as [[f2 t2]|] eqn:E2;
      try (inversion H; fail).
    destruct (g5_comb_ill _ _ _ _ _ H) as [-> [-> K]].
    apply K; [eapply IHTC1 | eapply IHTC2]; eauto.
  - eapply IHTC. destruct (pdec u m) as [<-|N1]; [congruence|].
    destruct (pdec v m) as [<-|N2]; [congruence|].
    rewrite !g5_upd_other; eauto.
  - eapply IHTC. destruct (pdec v m) as [<-|N2]; [congruence|].
    rewrite !g5_upd_other; eauto.
  - eapply IHTC. destruct (pdec u m) as [<-|N1]; [congruence|].
    destruct (pdec x m) as [<-|N2]; [unfold freshE in *; destruct H1 as [H1 _]; congruence|].
    rewrite !g5_upd_other; eauto.
  - eapply IHTC. destruct (pdec x m) as [<-|N2]; [unfold freshE in *; destruct H1 as [H1 _]; congruence|].
    rewrite !g5_upd_other; eauto.
  - eapply IHTC. destruct (pdec x m) as [<-|N2]; [unfold freshE in *; destruct H1 as [H1 _]; congruence|].
    rewrite !g5_upd_other; eauto.
Qed.


Lemma g5_comb_hidL : forall y z t, comb (Some (hid,t)) y z -> exists t', z = Some (hid,t').
Proof.
  intros y z t H; inversion H; subst; match goal with H : flag_plus _ _ _ |- _ => inversion H; subst end; eexists; reflexivity.
Qed.

Lemma g5_hid : forall e p, TC e p -> forall n, In n (secLabs p) -> exists t, e n = Some (hid, t).
Proof.
  intros e p H; induction H; intros m Hm; simpl in Hm.
  - contradiction.
  - apply in_app_or in Hm as [Hm|Hm].
    + destruct (IHTC m Hm) as [tt Htt]. destruct (pdec n m) as [->|Hne].
      * rewrite g5_upd_same in Htt; discriminate.
      * rewrite g5_upd_other in Htt; eauto.
    + destruct Hm as [Hm|[]]. replace m with n by (destruct n; simpl in Hm; congruence). eauto.
  - apply in_app_or in Hm as [Hm|Hm].
    + destruct (IHTC2 m Hm) as [tt Htt]. specialize (H m). rewrite Htt in H.
      apply g5_comb_sym in H. apply g5_comb_hidL in H; auto.
    + destruct (IHTC1 m Hm) as [tt Htt]. specialize (H m). rewrite Htt in H.
      apply g5_comb_hidL in H; auto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec u m) as [<-|N1]; [rewrite g5_upd_same in Htt; discriminate|].
    destruct (pdec v m) as [<-|N2]; [rewrite g5_upd_other in Htt by congruence; rewrite g5_upd_same in Htt; discriminate|].
    rewrite !g5_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec v m) as [<-|N2]; [rewrite g5_upd_same in Htt; discriminate|].
    rewrite !g5_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec u m) as [<-|N1]; [rewrite g5_upd_same in Htt; discriminate|].
    destruct (pdec x m) as [<-|N2]; [rewrite g5_upd_other in Htt by congruence; rewrite g5_upd_same in Htt; discriminate|].
    rewrite !g5_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec x m) as [<-|N2]; [rewrite g5_upd_same in Htt; discriminate|].
    rewrite !g5_upd_other in Htt; eauto.
  - destruct (IHTC m Hm) as [tt Htt].
    destruct (pdec x m) as [<-|N2]; [rewrite g5_upd_same in Htt; discriminate|].
    rewrite !g5_upd_other in Htt; eauto.
Qed.

Lemma g5_pol_ii : forall pol q p', (pol = inp \/ pol = io) -> pol_plus pol q p' -> (p' = inp \/ p' = io).
Proof. intros pol q p' [E|E] H; subst pol; inversion H; subst; auto. Qed.

Lemma g5_comb_shape : forall m pol t y z, comb (Some (vis, Chan m pol t)) y z -> (pol = inp \/ pol = io) ->
  exists pol', z = Some (vis, Chan m pol' t) /\ (pol' = inp \/ pol' = io).
Proof.
  intros m pol t y z H Hp; inversion H; subst;
  match goal with H : flag_plus vis _ _ |- _ => inversion H; subst end.
  - eexists; split; [reflexivity|]. eapply g5_pol_ii; eauto.
  - eexists; split; [reflexivity|]. auto.
Qed.

Lemma g5_sub_inp : forall m p t, type_sub (Chan m inp t) (Chan m p t) -> p = inp \/ p = io.
Proof. intros m p t H; inversion H; subst; auto; discriminate. Qed.

Lemma g5_shape : forall M p a b p' L, inS M p a b p' L ->
  forall e, TC e p -> exists m pol t, e a = Some (vis, Chan m pol t) /\ (pol = inp \/ pol = io) /\ (m = lin -> L = nil).
Proof.
  intros M p a b p' L H; induction H; intros e T.
  - inversion T; subst.
    + assert (u = a) by (destruct u, a; simpl in *; congruence); subst.
      eexists lin, _, _. split; [eassumption|]. split; [|intros; reflexivity].
      match goal with H : type_remove _ _ _ |- _ => destruct H as [Hs _]; apply g5_sub_inp in Hs; exact Hs end.
    + assert (u = a) by (destruct u, a; simpl in *; congruence); subst.
      eexists un, _, _. split; [eassumption|]. split; [tauto|]. intros; discriminate.
  - inversion T; subst.
    assert (u = a) by (destruct u, a; simpl in *; congruence); subst.
    eexists un, _, _. split; [eassumption|]. split; [tauto|]. intros; discriminate.
  - inversion T as [| | e0 e1 e2 p1 p2 Hs T1 T2 | | | | | ]; subst.
    destruct (IHinS _ T1) as [m [pol [t [E1 [P K]]]]].
    specialize (Hs a). rewrite E1 in Hs.
    destruct (g5_comb_shape _ _ _ _ _ Hs P) as [pol' [E P']].
    exists m, pol', t. repeat split; auto.
  - inversion T as [| | e0 e1 e2 p1 p2 Hs T1 T2 | | | | | ]; subst.
    destruct (IHinS _ T2) as [m [pol [t [E1 [P K]]]]].
    specialize (Hs a). rewrite E1 in Hs. apply g5_comb_sym in Hs.
    destruct (g5_comb_shape _ _ _ _ _ Hs P) as [pol' [E P']].
    exists m, pol', t. repeat split; auto.
  - inversion T as [| e0 n t0 p0 Hn T1 | | | | | | ]; subst.
    assert (n = c) by (destruct n, c; simpl in *; congruence); subst n.
    destruct (IHinS _ T1) as [m [pol [t [E1 [P K]]]]].
    exists m, pol, t. repeat split; auto.
    rewrite g5_upd_other in E1; auto.
Qed.

Lemma g5_HL : forall M p a b p' L, inS M p a b p' L -> forall e1, TC e1 p -> sl_pos p ->
  forall n, In n L -> snd n > M /\ exists t, e1 (fst n, snd n - M) = Some (hid, t).
Proof.
  intros M p a b p' L H e1 T Hpos n Hn.
  destruct (g5_inS_L _ _ _ _ _ _ H n Hn) as [h [i [-> Hi]]].
  split.
  - simpl. specialize (Hpos h i Hi). lia.
  - simpl. replace (i + M - M) with i by lia. apply (g5_hid _ _ T). auto.
Qed.

Lemma g5_pp_assoc : forall p1 p2 p p' p'', pol_plus p1 p2 p -> pol_plus p p' p'' ->
  exists r, pol_plus p1 p' r /\ pol_plus r p2 p''.
Proof.
  intros p1 p2 p p' p'' H1 H2.
  destruct p1, p2, p, p', p''; try (exfalso; inversion H1; fail); try (exfalso; inversion H2; fail);
  solve [ (exists empty; split; constructor) | (exists inp; split; constructor)
        | (exists out; split; constructor) | (exists io; split; constructor) ].
Qed.

Lemma g5_pol_cup_idem : forall p p', pol_cup p (pol_cup p p') = pol_cup p p'.
Proof. intros p p'; destruct p, p'; reflexivity. Qed.

Lemma g5_fp : forall f1 f2 f, flag_plus f1 f2 f -> f <> hid -> f1 = f /\ f2 = f.
Proof. intros f1 f2 f H Hf; inversion H; subst; try (exfalso; apply Hf; reflexivity); auto. Qed.

(* splitting of the entry at b *)
Lemma g5_bsplit : forall f1 f2 t11 t12 f t1 t t2,
  comb (Some (f1,t11)) (Some (f2,t12)) (Some (f,t1)) -> f <> hid -> type_plus t1 t t2 ->
  exists t21 t22, f1 = f /\ f2 = f /\ type_plus t11 t t21 /\
    comb (Some (vis,t21)) (Some (vis,t22)) (Some (vis,t2)) /\
    (t22 = t12 \/ exists q q' w, t12 = Chan un q w /\ t22 = Chan un q' w /\ polle q q').
Proof.
  intros f1 f2 t11 t12 f t1 t t2 H Hf Hp.
  inversion H; subst.
  - match goal with H : flag_plus _ _ _ |- _ => destruct (g5_fp _ _ _ H Hf) as [-> ->] end.
    inversion Hp; subst.
    destruct (g5_pp_assoc _ _ _ _ _ H7 H5) as [r [R1 R2]].
    exists (Chan lin r t0), (Chan lin q t0). repeat split.
    + constructor; auto.
    + constructor; [constructor | auto].
    + left; reflexivity.
  - match goal with H : flag_plus _ _ _ |- _ => destruct (g5_fp _ _ _ H Hf) as [-> ->] end.
    inversion Hp; subst.
    exists (Chan un (pol_cup p p2) t0), (Chan un (pol_cup p p2) t0). repeat split.
    + constructor.
    + constructor. constructor.
    + right. exists p, (pol_cup p p2), t0. repeat split. unfold polle. apply g5_pol_cup_idem.
  - match goal with H : flag_plus _ _ _ |- _ => destruct (g5_fp _ _ _ H Hf) as [-> ->] end.
    inversion Hp; subst.
    exists Top, Top. repeat split.
    + constructor.
    + constructor. constructor.
    + left; reflexivity.
Qed.

Lemma g5_bdata : forall e1 e2 e b f t1 t t2, splE e1 e2 e -> e b = Some (f,t1) -> f <> hid -> type_plus t1 t t2 ->
  exists t11 t12 t21 t22, e1 b = Some (f,t11) /\ e2 b = Some (f,t12) /\ type_plus t11 t t21 /\
    comb (Some (vis,t21)) (Some (vis,t22)) (Some (vis,t2)) /\
    (t22 = t12 \/ exists q q' w, t12 = Chan un q w /\ t22 = Chan un q' w /\ polle q q').
Proof.
  intros e1 e2 e b f t1 t t2 S Eb Hf Hp. specialize (S b). rewrite Eb in S.
  destruct (e1 b) as [[f1 t11]|] eqn:E1; [|inversion S].
  destruct (e2 b) as [[f2 t12]|] eqn:E2; [|inversion S].
  destruct (g5_bsplit _ _ _ _ _ _ _ _ S Hf Hp) as [t21 [t22 [-> [-> [P [C R]]]]]].
  exists t11, t12, t21, t22. auto.
Qed.

Lemma g5_Raise_refl : forall e, Raise e e.
Proof.
  intros e n. destruct (e n) as [[f t]|]; auto.
Qed.

Lemma g5_flag_cases : forall f, f <> hid -> f = vis \/ f = ill.
Proof. intros f H; destruct f; auto; congruence. Qed.

Lemma g5_pol_ex : forall pol, (pol = inp \/ pol = io) -> exists tp1, pol_plus inp tp1 pol.
Proof. intros pol [E|E]; subst; [exists empty | exists out]; constructor. Qed.

Lemma g5_pp_rem : forall tp1 pol q pa tp, pol_plus inp tp1 pol -> pol_plus pol q pa -> pol_plus inp tp pa -> pol_plus tp1 q tp.
Proof.
  intros tp1 pol q pa tp H1 H2 H3.
  destruct tp1, pol, q, pa, tp; try (exfalso; inversion H1; fail); try (exfalso; inversion H2; fail);
    try (exfalso; inversion H3; fail); constructor.
Qed.

Lemma g5_remove_inp : forall pol t tp1, pol_plus inp tp1 pol ->
  type_remove (Chan lin pol t) (Chan lin inp t) (Chan lin tp1 t).
Proof.
  intros pol t tp1 H. unfold type_remove. repeat split.
  - inversion H; subst; constructor.
  - constructor; auto.
  - intros [p0 [t' Hu]]; discriminate.
Qed.

Lemma g5_remove_inv : forall pa t ta, type_remove (Chan lin pa t) (Chan lin inp t) ta ->
  exists tp, ta = Chan lin tp t /\ pol_plus inp tp pa.
Proof.
  intros pa t ta [_ [Hp _]]. inversion Hp; subst. eexists; split; eauto.
Qed.

Lemma g5_Raise_b : forall e2 b f t12 t22, e2 b = Some (f,t12) -> f <> hid ->
  (t22 = t12 \/ exists q q' w, t12 = Chan un q w /\ t22 = Chan un q' w /\ polle q q') ->
  Raise e2 (upd e2 b (Some (vis,t22))).
Proof.
  intros e2 b f t12 t22 Eb Hf R n. destruct (pdec b n) as [<-|Hne].
  - rewrite g5_upd_same, Eb. split.
    + destruct (g5_flag_cases _ Hf) as [E|E]; subst; tauto.
    + exact R.
  - rewrite g5_upd_other by auto. destruct (e2 n) as [[f' t']|]; auto.
Qed.

Lemma g5_lift_lin : forall M e1 e2 e a b e' pa t ta t1 t2 f pol t0,
  splE e1 e2 e -> a <> b -> f <> hid -> e a = Some (vis, Chan lin pa t) ->
  type_remove (Chan lin pa t) (Chan lin inp t) ta -> e b = Some (f,t1) -> type_plus t1 t t2 ->
  eqE e' (upd (upd e b (Some (vis,t2))) a (Some (vis,ta))) ->
  e1 a = Some (vis, Chan lin pol t0) -> (pol = inp \/ pol = io) ->
  exists e1' e2', Eff_in M nil e1 a b e1' /\ Raise e2 e2' /\ splE e1' e2' e'.
Proof.
  intros M e1 e2 e a b e' pa t ta t1 t2 f pol t0 S Hab Hf Ea Hr Eb Hp He' E1a Pol.
  destruct (g5_remove_inv _ _ _ Hr) as [tp [-> Htp]].
  destruct (g5_pol_ex _ Pol) as [tp1 Htp1].
  destruct (g5_bdata _ _ _ _ _ _ _ _ S Eb Hf Hp) as [t11 [t12 [t21 [t22 [E1b [E2b [P [C R]]]]]]]].
  pose proof (S a) as Sa. rewrite E1a, Ea in Sa.
  destruct (e2 a) as [[g y]|] eqn:E2a; [|inversion Sa].
  inversion Sa; subst.
  match goal with H : flag_plus vis _ vis |- _ => inversion H; subst end.
  exists (upd (upd e1 b (Some (vis,t21))) a (Some (vis, Chan lin tp1 t))), (upd e2 b (Some (vis,t22))).
  split; [|split].
  - split; [exact Hab|]. left. split; [reflexivity|].
    exists pol, t, (Chan lin tp1 t), t11, t21, f.
    refine (conj Hf (conj E1a (conj (g5_remove_inp _ _ _ Htp1) (conj E1b (conj P _))))).
    intro n; reflexivity.
  - eapply g5_Raise_b; eauto.
  - intro n. rewrite (He' n).
    destruct (pdec a n) as [<-|Hne1].
    + rewrite !g5_upd_same. rewrite (g5_upd_other e2 b _ a) by auto. rewrite E2a.
      constructor; [constructor|]. eapply g5_pp_rem; eauto.
    + rewrite !(g5_upd_other _ a) by auto.
      destruct (pdec b n) as [<-|Hne2].
      * rewrite !g5_upd_same. exact C.
      * rewrite !(g5_upd_other _ b) by auto. apply S.
Qed.

Lemma g5_nwE_notin : forall e L M n, ~ In n L -> nwE e L M n = None.
Proof. intros; unfold nwE; destruct (in_dec pdec n L); [contradiction | reflexivity]. Qed.

Lemma g5_nwE_in : forall e L M n, In n L -> e n = None ->
  nwE e L M n = Some (match e (fst n, snd n - M) with Some v => v | None => (ill, Top) end).
Proof. intros e L M n H E; unfold nwE; destruct (in_dec pdec n L); [rewrite E; reflexivity | contradiction]. Qed.

Lemma g5_nwE_some : forall e L M n v, nwE e L M n = Some v ->
  In n L /\ e n = None /\ v = match e (fst n, snd n - M) with Some v => v | None => (ill, Top) end.
Proof.
  intros e L M n v H; unfold nwE in H; destruct (in_dec pdec n L); [|discriminate].
  destruct (e n) eqn:E; [discriminate|]. inversion H; auto.
Qed.

Lemma g5_nwE_inEnone : forall e L M n, e n <> None -> nwE e L M n = None.
Proof.
  intros e L M n H; unfold nwE; destruct (in_dec pdec n L); [|reflexivity].
  destruct (e n); [reflexivity | congruence].
Qed.

Lemma g5_comb_none : forall x y, comb x y None -> x = None /\ y = None.
Proof. intros x y H; inversion H; auto. Qed.

Lemma g5_comb_nn : forall x y z, comb x y z -> z <> None -> x <> None /\ y <> None.
Proof. intros x y z H Hz; inversion H; subst; try (exfalso; apply Hz; reflexivity); split; discriminate. Qed.

Lemma g5_comb_hid_ill : forall tt g y z, comb (Some (hid,tt)) (Some (g,y)) z -> g = ill.
Proof. intros tt g y z H; inversion H; subst; match goal with H : flag_plus _ _ _ |- _ => inversion H; subst end; reflexivity. Qed.

Lemma g5_bnd_split2 : forall M e1 e2 e, splE e1 e2 e -> bndE M e -> bndE M e2.
Proof. intros; eapply g5_bnd_split; [apply g5_splE_sym; eauto | eauto]. Qed.

Lemma g5_raise_nw : forall M L e1 e2 e b t22,
  splE e1 e2 e -> bndE M e ->
  (forall n, In n L -> snd n > M /\ exists tt, e1 (fst n, snd n - M) = Some (hid,tt)) ->
  (forall n tt, e2 n = Some (ill,tt) -> okt tt) ->
  Raise e2 (upd e2 b (Some (vis,t22))) ->
  Raise e2 (fun n => match nwE e2 L M n with Some v => Some v | None => upd e2 b (Some (vis,t22)) n end).
Proof.
  intros M L e1 e2 e b t22 S Bn HL Hok RB n.
  destruct (nwE e2 L M n) as [v|] eqn:Nw; [|apply RB].
  destruct (g5_nwE_some _ _ _ _ _ Nw) as [Hin [E2n Hv]].
  destruct (HL n Hin) as [Hgt [tt Ett]].
  rewrite E2n. pose proof (S (fst n, snd n - M)) as Sh. rewrite Ett in Sh.
  destruct (e2 (fst n, snd n - M)) as [[g2 y2]|] eqn:Ehh; [|inversion Sh].
  pose proof (g5_comb_hid_ill _ _ _ _ Sh) as Hg. subst g2.
  pose proof (Hok _ _ Ehh) as Ok2.
  rewrite Hv. repeat split; auto.
  intros k Hk. pose proof (g5_bnd_split2 _ _ _ _ S Bn k Hk). lia.
Qed.

Lemma g5_lift_un : forall M L e1 e2 e a b e' pol t t1 t2 f m pol1 t0,
  splE e1 e2 e -> bndE M e -> a <> b -> f <> hid ->
  e a = Some (vis, Chan un pol t) -> e b = Some (f,t1) -> type_plus t1 t t2 ->
  (pol = inp \/ pol = io) ->
  (forall n, e' n = match nwE e L M n with Some v => Some v | None => upd e b (Some (vis,t2)) n end) ->
  e1 a = Some (vis, Chan m pol1 t0) ->
  (forall n, In n L -> snd n > M /\ exists tt, e1 (fst n, snd n - M) = Some (hid,tt)) ->
  (forall n tt, e2 n = Some (ill,tt) -> okt tt) ->
  exists e1' e2', Eff_in M L e1 a b e1' /\ Raise e2 e2' /\ splE e1' e2' e'.
Proof.
  intros M L e1 e2 e a b e' pol t t1 t2 f m pol1 t0 S Bn Hab Hf Ea Eb Hp Pol He' E1a HL Hok.
  destruct (g5_bdata _ _ _ _ _ _ _ _ S Eb Hf Hp) as [t11 [t12 [t21 [t22 [E1b [E2b [P [C R]]]]]]]].
  pose proof (S a) as Sa. rewrite E1a, Ea in Sa.
  destruct (e2 a) as [[g y]|] eqn:E2a; [|inversion Sa].
  inversion Sa; subst.
  exists (fun n => match nwE e1 L M n with Some v => Some v | None => upd e1 b (Some (vis,t21)) n end),
         (fun n => match nwE e2 L M n with Some v => Some v | None => upd e2 b (Some (vis,t22)) n end).
  split; [|split].
  - split; [exact Hab|]. right.
    exists pol, t, t11, t21, f.
    refine (conj Pol (conj Hf (conj E1a (conj E1b (conj P _))))).
    intro n; reflexivity.
  - eapply g5_raise_nw; eauto. eapply g5_Raise_b; eauto.
  - intro n. rewrite (He' n).
    destruct (in_dec pdec n L) as [Hin|Hnin].
    + destruct (HL n Hin) as [Hgt [tt Ett]].
      assert (Een : e n = None).
      { destruct (e n) eqn:E; [|reflexivity]. exfalso. pose proof (Bn n). rewrite E in H. specialize (H ltac:(discriminate)). lia. }
      pose proof (S n) as Sn. rewrite Een in Sn. destruct (g5_comb_none _ _ Sn) as [E1n E2n].
      rewrite (g5_nwE_in e L M n Hin Een), (g5_nwE_in e1 L M n Hin E1n), (g5_nwE_in e2 L M n Hin E2n).
      pose proof (S (fst n, snd n - M)) as Sh. rewrite Ett in Sh.
      destruct (e2 (fst n, snd n - M)) as [[g2 y2]|] eqn:Ehh; [|inversion Sh].
      destruct (e (fst n, snd n - M)) as [[f' z]|] eqn:Eeh; [|inversion Sh].
      rewrite Ett. exact Sh.
    + rewrite !g5_nwE_notin by auto.
      destruct (pdec b n) as [<-|Hne].
      * rewrite !g5_upd_same. exact C.
      * rewrite !(g5_upd_other _ b) by auto. apply S.
Qed.

Lemma g5_comb_lin_inv : forall m pol t0 y pa t, comb (Some (vis, Chan m pol t0)) y (Some (vis, Chan lin pa t)) ->
  m = lin /\ t0 = t.
Proof. intros m pol t0 y pa t H; inversion H; subst; auto. Qed.

Lemma g5_comb_un_inv : forall m pol t0 y pa t, comb (Some (vis, Chan m pol t0)) y (Some (vis, Chan un pa t)) ->
  m = un /\ t0 = t /\ pol = pa.
Proof. intros m pol t0 y pa t H; inversion H; subst; auto. Qed.

Lemma g5_lift : forall M L e1 e2 e a b e' m pol t0,
  splE e1 e2 e -> bndE M e -> Eff_in M L e a b e' ->
  e1 a = Some (vis, Chan m pol t0) -> (pol = inp \/ pol = io) ->
  (forall n, In n L -> snd n > M /\ exists tt, e1 (fst n, snd n - M) = Some (hid,tt)) ->
  (forall n tt, e2 n = Some (ill,tt) -> okt tt) ->
  exists e1' e2', Eff_in M L e1 a b e1' /\ Raise e2 e2' /\ splE e1' e2' e'.
Proof.
  intros M L e1 e2 e a b e' m pol t0 S Bn [Hab [D|D]] E1a Pol HL Hok.
  - destruct D as [-> [pa [t [ta [t1 [t2 [f [Hf [Ea [Hr [Eb [Hp He']]]]]]]]]]]].
    pose proof (S a) as Sa. rewrite E1a, Ea in Sa.
    destruct (g5_comb_lin_inv _ _ _ _ _ _ Sa) as [-> ->].
    eapply g5_lift_lin; eauto.
  - destruct D as [pl [t [t1 [t2 [f [Pl [Hf [Ea [Eb [Hp He']]]]]]]]]].
    pose proof (S a) as Sa. rewrite E1a, Ea in Sa.
    destruct (g5_comb_un_inv _ _ _ _ _ _ Sa) as [-> [-> ->]].
    eapply g5_lift_un; eauto.
Qed.

Lemma g5_nwE_upd : forall e L M c w n, n <> c -> (forall k, In k L -> (fst k, snd k - M) <> c) ->
  nwE (upd e c (Some w)) L M n = nwE e L M n.
Proof.
  intros e L M c w n Hn H. unfold nwE. destruct (in_dec pdec n L) as [Hin|]; [|reflexivity].
  rewrite (g5_upd_other _ c _ n) by auto.
  destruct (e n); [reflexivity|]. rewrite (g5_upd_other _ c _ (fst n, snd n - M)); [reflexivity|].
  intro X. apply (H n Hin). auto.
Qed.

Lemma g5_upd_upd_comm : forall e c b v w, c <> b -> forall n, upd (upd e c v) b w n = upd (upd e b w) c v n.
Proof.
  intros e c b v w H n. unfold upd. destruct (pdec b n); destruct (pdec c n); subst; congruence || reflexivity.
Qed.

Lemma g5_Eff_in_upd : forall M L e a b e' c w w',
  Eff_in M L e a b e' -> c <> a -> c <> b -> e c = Some w ->
  (forall k, In k L -> (fst k, snd k - M) <> c) ->
  Eff_in M L (upd e c (Some w')) a b (upd e' c (Some w')).
Proof.
  intros M L e a b e' c w w' [Hab [D|D]] Hca Hcb Ec HL.
  - split; [exact Hab|]. left. destruct D as [-> [pa [t [ta [t1 [t2 [f [Hf [Ea [Hr [Eb [Hp He']]]]]]]]]]]].
    split; [reflexivity|]. exists pa, t, ta, t1, t2, f.
    rewrite (g5_upd_other _ c _ a) by auto. rewrite (g5_upd_other _ c _ b) by auto.
    refine (conj Hf (conj Ea (conj Hr (conj Eb (conj Hp _))))).
    intro n. destruct (pdec c n) as [<-|Hne].
    + rewrite g5_upd_same. rewrite (g5_upd_other _ a _ c) by auto. rewrite (g5_upd_other _ b _ c) by auto.
      rewrite g5_upd_same. reflexivity.
    + rewrite (g5_upd_other _ c _ n) by auto. rewrite He'.
      destruct (pdec a n) as [<-|N1]; [rewrite !g5_upd_same; reflexivity|].
      rewrite !(g5_upd_other _ a _ n) by auto.
      destruct (pdec b n) as [<-|N2]; [rewrite !g5_upd_same; reflexivity|].
      rewrite !(g5_upd_other _ b _ n) by auto. rewrite (g5_upd_other _ c _ n) by auto. reflexivity.
  - split; [exact Hab|]. right. destruct D as [pl [t [t1 [t2 [f [Pl [Hf [Ea [Eb [Hp He']]]]]]]]]].
    exists pl, t, t1, t2, f.
    rewrite (g5_upd_other _ c _ a) by auto. rewrite (g5_upd_other _ c _ b) by auto.
    refine (conj Pl (conj Hf (conj Ea (conj Eb (conj Hp _))))).
    intro n. destruct (pdec c n) as [<-|Hne].
    + rewrite g5_upd_same. rewrite g5_nwE_inEnone by (rewrite g5_upd_same; discriminate).
      rewrite (g5_upd_other _ b _ c) by auto. rewrite g5_upd_same. reflexivity.
    + rewrite (g5_upd_other _ c _ n) by auto. rewrite He'. rewrite g5_nwE_upd by auto.
      destruct (nwE e L M n); [reflexivity|].
      destruct (pdec b n) as [<-|N2]; [rewrite !g5_upd_same; reflexivity|].
      rewrite !(g5_upd_other _ b _ n) by auto. rewrite (g5_upd_other _ c _ n) by auto. reflexivity.
Qed.

Lemma g5_Eff_in_other : forall M L e a b e' c,
  Eff_in M L e a b e' -> c <> a -> c <> b -> e c <> None -> e' c = e c.
Proof.
  intros M L e a b e' c [Hab [D|D]] Hca Hcb Hc.
  - destruct D as [-> [pa [t [ta [t1 [t2 [f [Hf [Ea [Hr [Eb [Hp He']]]]]]]]]]]].
    rewrite He'. rewrite (g5_upd_other _ a _ c) by auto. rewrite (g5_upd_other _ b _ c) by auto. reflexivity.
  - destruct D as [pl [t [t1 [t2 [f [Pl [Hf [Ea [Eb [Hp He']]]]]]]]]].
    rewrite He'. rewrite g5_nwE_inEnone by auto. rewrite (g5_upd_other _ b _ c) by auto. reflexivity.
Qed.

Lemma g5_pos_parL : forall p q, sl_pos (dPar p q) -> sl_pos p.
Proof. intros p q H x1 x2 Hx. apply (H x1 x2). simpl. apply in_or_app; right; auto. Qed.
Lemma g5_pos_parR : forall p q, sl_pos (dPar p q) -> sl_pos q.
Proof. intros p q H x1 x2 Hx. apply (H x1 x2). simpl. apply in_or_app; left; auto. Qed.
Lemma g5_pos_nu : forall h i p, sl_pos (dNu h i p) -> sl_pos p.
Proof. intros h i p H x1 x2 Hx. apply (H x1 x2). simpl. apply in_or_app; left; auto. Qed.

Lemma g5_bnd_upd : forall M e c w, bndE M e -> e c <> None -> bndE M (upd e c (Some w)).
Proof.
  intros M e c w B Hc k Hk. destruct (pdec c k) as [<-|Hne].
  - apply B; auto.
  - rewrite g5_upd_other in Hk by auto. apply B; auto.
Qed.

Lemma g5_pp_inp_det : forall x y p, pol_plus inp x p -> pol_plus inp y p -> x = y.
Proof. intros x y p H1 H2; inversion H1; subst; inversion H2; subst; congruence. Qed.

Lemma g5_remove_det : forall pa t ta ta', type_remove (Chan lin pa t) (Chan lin inp t) ta ->
  type_remove (Chan lin pa t) (Chan lin inp t) ta' -> ta = ta'.
Proof.
  intros pa t ta ta' H1 H2. destruct (g5_remove_inv _ _ _ H1) as [x [-> Hx]].
  destruct (g5_remove_inv _ _ _ H2) as [y [-> Hy]]. rewrite (g5_pp_inp_det _ _ _ Hx Hy). reflexivity.
Qed.

Lemma g5_fresh_ne : forall x e b f t, freshE x e -> e b = Some (f,t) -> x <> b.
Proof. intros x e b f t [H _] Hb E. subst. congruence. Qed.

Lemma g5_eq_pair : forall (u a : name*name), fst u = fst a -> snd u = snd a -> u = a.
Proof. intros [u1 u2] [a1 a2]; simpl; intros -> ->; reflexivity. Qed.

Lemma g5_in_base_lin : forall e e' a b x q p t t1 M,
  Eff_in M nil e a b e' ->
  type_remove (Chan lin p t) (Chan lin inp t) t1 -> e a = Some (vis, Chan lin p t) -> freshE x e ->
  TC (upd (upd e x (Some (vis, t))) a (Some (vis, t1))) q ->
  TC e' (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof.
  intros e e' a b x q p t t1 M Ef Hr Ea Hf Tq.
  destruct Ef as [Hab [D|D]].
  - destruct D as [_ [pa [t0 [ta [t1b [t2 [f [Hf0 [Ea' [Hr' [Eb [Hp He']]]]]]]]]]]].
    rewrite Ea in Ea'. inversion Ea'; subst.
    pose proof (g5_remove_det _ _ _ _ Hr Hr') as Hta. subst ta.
    assert (Hxa : x <> a) by (intro X; subst; destruct Hf as [Hf _]; congruence).
    assert (Hxb : x <> b) by (eapply g5_fresh_ne; eauto).
    eapply TC_ext.
    + eapply (TC_subst _ _ x b _ t1b t2 f); eauto.
      * rewrite g5_upd_other by auto. apply g5_upd_same.
      * rewrite g5_upd_other by auto. rewrite g5_upd_other by auto. auto.
      * destruct Hf as [_ [k [Hk Hlt]]]. exists k. split; [|exact Hlt].
        destruct (pdec a k) as [<-|N1]; [rewrite g5_upd_same; discriminate|].
        rewrite g5_upd_other by auto.
        destruct (pdec x k) as [<-|N2]; [lia|].
        rewrite g5_upd_other by auto. exact Hk.
    + intro n. rewrite (He' n).
      unfold upd. repeat (destruct (pdec _ _)); subst; try reflexivity; try congruence;
      try (destruct Hf as [Hf _]; congruence).
  - destruct D as [pl [t0 [t1b [t2 [f [Pl [Hf0 [Ea' _]]]]]]]]. rewrite Ea in Ea'. discriminate.
Qed.

Lemma g5_in_base_un : forall e e' a b x q p t M L,
  Eff_in M L e a b e' -> L = nil ->
  e a = Some (vis, Chan un p t) -> freshE x e ->
  TC (upd e x (Some (vis, t))) q ->
  TC e' (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof.
  intros e e' a b x q p t M L Ef HL Ea Hf Tq. subst L.
  destruct Ef as [Hab [D|D]].
  - destruct D as [_ [pa [t0 [ta [t1b [t2 [f [Hf0 [Ea' _]]]]]]]]]. rewrite Ea in Ea'. discriminate.
  - destruct D as [pl [t0 [t1b [t2 [f [Pl [Hf0 [Ea' [Eb [Hp He']]]]]]]]]].
    rewrite Ea in Ea'. inversion Ea'; subst.
    assert (Hxb : x <> b) by (eapply g5_fresh_ne; eauto).
    eapply TC_ext.
    + eapply (TC_subst _ _ x b _ t1b t2 f); eauto.
      * apply g5_upd_same.
      * rewrite g5_upd_other by auto. auto.
      * destruct Hf as [_ [k [Hk Hlt]]]. exists k. split; [|exact Hlt].
        destruct (pdec x k) as [<-|N2]; [lia|].
        rewrite g5_upd_other by auto. exact Hk.
    + intro n. rewrite (He' n). simpl.
      unfold upd. repeat (destruct (pdec _ _)); subst; try reflexivity; try congruence;
      try (destruct Hf as [Hf _]; congruence).
Qed.

Lemma In_t' : forall M p a b p' L, inS M p a b p' L ->
  forall e e', Eff_in M L e a b e' -> TC e p -> bndE M e -> sl_pos p -> TC e' p'.
Proof.
  intros M p a b p' L H; induction H; intros e e' Ef T Bn Hpos.
  - (* iBase *)
    inversion T as [| | | | | e0 u p0 t0 x0 q0 t1 Hr Hu Hf Hq | e0 u p0 t0 x0 q0 Hpp Hu Hf Hq | ]; subst.
    + assert (u = a) by (apply g5_eq_pair; auto); subst u.
      assert (x0 = x) by (apply g5_eq_pair; auto); subst x0.
      eapply g5_in_base_lin; eauto.
    + assert (u = a) by (apply g5_eq_pair; auto); subst u.
      assert (x0 = x) by (apply g5_eq_pair; auto); subst x0.
      eapply g5_in_base_un; eauto.
  - (* iBang *)
    inversion T as [| | | | | | | e0 u p0 t0 x0 q0 Hpp Hu Hf Hc Hq]; subst.
    assert (u = a) by (apply g5_eq_pair; auto); subst u.
    assert (x0 = x) by (apply g5_eq_pair; auto); subst x0.
    assert (EfC := Ef). destruct Ef as [Hab [D|D]].
    + destruct D as [_ [pa [t' [ta [t1b [t2 [f [Hf0 [Ea' _]]]]]]]]]. rewrite Hu in Ea'. discriminate.
    + destruct D as [pl [t' [t1b [t2 [f [Pl [Hf0 [Ea' [Eb [Hp He']]]]]]]]]].
      rewrite Hu in Ea'. inversion Ea'; subst.
      destruct (Bang_case M e a x b q _ _ f t1b t2 Hpp Hu Hf Hc Hq Bn Hpos Eb Hf0 Hp) as [e'' [Ef'' T'']].
      eapply TC_ext; [exact T''|].
      eapply Eff_in_det; [exact Ef''|exact EfC].
  - (* iL *)
    inversion T as [| | e0 e1 e2 p1 p2 Hs T1 T2 | | | | | ]; subst.
    destruct (g5_shape _ _ _ _ _ _ H _ T1) as [m [pol [t0 [E1a [Pol _]]]]].
    destruct (g5_lift M L e1 e2 e a b e' m pol t0 Hs Bn Ef E1a Pol
                (g5_HL _ _ _ _ _ _ H e1 T1 (g5_pos_parL _ _ Hpos)) (g5_ill_ok _ _ T2))
      as [e1' [e2' [Ef1 [Rz Sp]]]].
    eapply TC_par; [exact Sp| |].
    + eapply IHinS; [exact Ef1 | exact T1 | eapply g5_bnd_split; eauto | eapply g5_pos_parL; eauto].
    + eapply TC_mono; eauto.
  - (* iR *)
    inversion T as [| | e0 e1 e2 p1 p2 Hs T1 T2 | | | | | ]; subst.
    apply g5_splE_sym in Hs.
    destruct (g5_shape _ _ _ _ _ _ H _ T2) as [m [pol [t0 [E1a [Pol _]]]]].
    destruct (g5_lift M L e2 e1 e a b e' m pol t0 Hs Bn Ef E1a Pol
                (g5_HL _ _ _ _ _ _ H e2 T2 (g5_pos_parR _ _ Hpos)) (g5_ill_ok _ _ T1))
      as [e2' [e1' [Ef2 [Rz Sp]]]].
    apply g5_splE_sym in Sp.
    eapply TC_par; [exact Sp| |].
    + eapply TC_mono; eauto.
    + eapply IHinS; [exact Ef2 | exact T2 | eapply g5_bnd_split; [exact Hs | eauto] | eapply g5_pos_parR; eauto].
  - (* iHide *)
    inversion T as [| e0 n t0 p0 Hn T1 | | | | | | ]; subst.
    assert (n = c) by (apply g5_eq_pair; auto); subst n.
    assert (HLc : forall k, In k L -> (fst k, snd k - M) <> c).
    { intros k Hk X. destruct (g5_inS_L _ _ _ _ _ _ H k Hk) as [h [i [-> Hi]]].
      simpl in X. replace (i + M - M) with i in X by lia.
      destruct (g5_hid _ _ T1 (h,i) Hi) as [tt Htt]. rewrite X in Htt. rewrite g5_upd_same in Htt. discriminate. }
    pose proof (g5_Eff_in_upd M L e a b e' c (hid,t0) (vis,t0) Ef H0 H1 Hn HLc) as Ef'.
    assert (Hec : e' c = Some (hid, t0)).
    { rewrite (g5_Eff_in_other M L e a b e' c Ef H0 H1) by (rewrite Hn; discriminate). exact Hn. }
    eapply TC_new; [exact Hec|].
    eapply IHinS; [exact Ef' | exact T1 | | eapply g5_pos_nu; eauto].
    apply g5_bnd_upd; auto. rewrite Hn; discriminate.
Qed.

Lemma g5_not_self : forall t m p, t <> Chan m p t.
Proof. induction t as [m0 p0 t IH|]; intros m p H; [injection H as H1 H2 H3; apply (IH m0 p0); exact H3|discriminate]. Qed.

Lemma g5_noself : forall m pol t t2, ~ type_plus (Chan m pol t) t t2.
Proof.
  intros m pol t t2 H. inversion H; subst; eapply g5_not_self; eauto.
Qed.

Lemma Eff_in_pre : forall M L e a b e', Eff_in M L e a b e' -> PreIn e a b.
Proof.
  intros M L e a b e' [Hab [D|D]].
  - destruct D as [_ [pa [t [ta [t1 [t2 [f [Hf [Ea [Hr [Eb [Hp He']]]]]]]]]]]].
    exists f, t1. split; [exact Eb|]. split; [exact Hf|].
    intros m pa' t' k Ea'. rewrite Ea in Ea'. inversion Ea'; subst. exists t2; exact Hp.
  - destruct D as [pl [t [t1 [t2 [f [Pl [Hf [Ea [Eb [Hp He']]]]]]]]]].
    exists f, t1. split; [exact Eb|]. split; [exact Hf|].
    intros m pa' t' k Ea'. rewrite Ea in Ea'. inversion Ea'; subst. exists t2; exact Hp.
Qed.

Lemma In_t : forall M p a b p' L, inS M p a b p' L ->
  forall e, TC e p -> bndE M e -> sl_pos p -> PreIn e a b ->
  exists e', Eff_in M L e a b e' /\ TC e' p'.
Proof.
  intros M p a b p' L H e T Bn Hpos [f [t1 [Eb [Hf Pre]]]].
  destruct (g5_shape _ _ _ _ _ _ H _ T) as [m [pol [t0 [Ea [Pol HLn]]]]].
  destruct (Pre m pol t0 vis Ea) as [t2 Hp].
  assert (Hab : a <> b).
  { intro X; subst b. rewrite Ea in Eb. inversion Eb; subst. eapply g5_noself; eauto. }
  assert (Ef : exists e', Eff_in M L e a b e').
  { destruct m.
    - specialize (HLn eq_refl). subst L.
      destruct (g5_pol_ex _ Pol) as [tp Htp].
      exists (upd (upd e b (Some (vis,t2))) a (Some (vis, Chan lin tp t0))).
      split; [exact Hab|]. left. split; [reflexivity|].
      exists pol, t0, (Chan lin tp t0), t1, t2, f.
      refine (conj Hf (conj Ea (conj (g5_remove_inp _ _ _ Htp) (conj Eb (conj Hp _))))).
      intro n; reflexivity.
    - exists (fun n => match nwE e L M n with Some v => Some v | None => upd e b (Some (vis,t2)) n end).
      split; [exact Hab|]. right.
      exists pol, t0, t1, t2, f.
      refine (conj Pol (conj Hf (conj Ea (conj Eb (conj Hp _))))).
      intro n; reflexivity. }
  destruct Ef as [e' Ef]. exists e'. split; [exact Ef|].
  eapply In_t'; eauto.
Qed.

(* ===== G7 ===== *)

(* ================= basic helpers ================= *)
Lemma g7_eqE_refl : forall e, eqE e e.
Proof. intros e n; reflexivity. Qed.
Lemma g7_eqE_sym : forall e1 e2, eqE e1 e2 -> eqE e2 e1.
Proof. intros e1 e2 H n; symmetry; apply H. Qed.
Lemma g7_eqE_trans : forall e1 e2 e3, eqE e1 e2 -> eqE e2 e3 -> eqE e1 e3.
Proof. intros e1 e2 e3 H1 H2 n; rewrite H1; apply H2. Qed.
Lemma g7_upd_eq : forall e n v, upd e n v n = v.
Proof. intros; unfold upd; destruct (pdec n n); [reflexivity | congruence]. Qed.
Lemma g7_upd_ne : forall e n m v, n <> m -> upd e n v m = e m.
Proof. intros; unfold upd; destruct (pdec n m); [congruence | reflexivity]. Qed.
Lemma g7_eqE_upd : forall e1 e2 n v, eqE e1 e2 -> eqE (upd e1 n v) (upd e2 n v).
Proof. intros e1 e2 n v H m; unfold upd; destruct (pdec n m); auto. Qed.
Lemma g7_upd_idem : forall e n v w, eqE (upd (upd e n v) n w) (upd e n w).
Proof. intros e n v w m; unfold upd; destruct (pdec n m); auto. Qed.
Lemma g7_upd_comm : forall e n m v w, n <> m -> eqE (upd (upd e n v) m w) (upd (upd e m w) n v).
Proof. intros e n m v w H k; unfold upd; destruct (pdec n k); destruct (pdec m k); subst; auto; congruence. Qed.
Lemma g7_upd_same : forall e n v, e n = v -> eqE (upd e n v) e.
Proof. intros e n v H m; unfold upd; destruct (pdec n m); subst; auto. Qed.

Ltac g7_pg := match goal with |- ?g => idtac g end.
Ltac g7_sp := repeat match goal with |- ?A /\ ?B => apply conj end.
Ltac g7_pd :=
  match goal with
  | |- context [pdec ?a ?b] => destruct (pdec a b); try subst
  end.

(* lk lemmas *)
Lemma g7_lk_cons : forall n f t g m, lk ((n,f,t)::g) m = if pdec n m then Some (f,t) else lk g m.
Proof.
  intros. simpl. destruct (pair_eq m n) eqn:E; destruct (pdec n m) as [e|ne].
  - subst; reflexivity.
  - apply pair_eq_iff in E; congruence.
  - apply pair_eq_false in E; congruence.
  - reflexivity.
Qed.

Lemma g7_lk_app : forall l1 l2 n, lk (l1 ++ l2) n = match lk l1 n with Some v => Some v | None => lk l2 n end.
Proof.
  induction l1 as [|[[m f] t] r IH]; intros l2 n; simpl; auto.
  destruct (pair_eq n m); auto.
Qed.

Lemma g7_dom_lk : forall g x, In x (domain g) <-> lk g x <> None.
Proof.
  intros g x. split.
  - intros H H1. apply lk_None in H1. auto.
  - intros H. destruct (in_dec pdec x (domain g)) as [H1|H1]; auto.
    exfalso; apply H. apply lk_None; auto.
Qed.

Lemma g7_lk_cons_rem : forall n f t g, eqE (lk ((n,f,t)::removeEntry n g)) (upd (lk g) n (Some (f,t))).
Proof.
  intros n f t g m. rewrite g7_lk_cons. unfold upd. destruct (pdec n m); auto.
  apply lk_remove_neq; auto.
Qed.

Lemma g7_lk_cons2_rem : forall a b fa ta fb tb g,
  eqE (lk ((a,fa,ta)::(b,fb,tb)::removeEntry a (removeEntry b g)))
      (upd (upd (lk g) b (Some (fb,tb))) a (Some (fa,ta))).
Proof.
  intros a b fa ta fb tb g m. rewrite g7_lk_cons. unfold upd.
  destruct (pdec a m); auto. rewrite g7_lk_cons. destruct (pdec b m); auto.
  rewrite !lk_remove_neq; auto.
Qed.

Lemma g7_lk_none_notin_rem : forall g n, nd g -> ~ In n (domain (removeEntry n g)).
Proof.
  intros g n H. rewrite g7_dom_lk. intro H1. apply H1. apply lk_remove_eq; auto.
Qed.

Lemma g7_dom_rem : forall g n x, nd g -> In x (domain (removeEntry n g)) -> x <> n /\ In x (domain g).
Proof.
  intros g n x Hnd H. split.
  - intro; subst. eapply g7_lk_none_notin_rem; eauto.
  - eapply domain_remove_In; eauto.
Qed.

Lemma g7_nd_cons_rem : forall g n f t, nd g -> nd ((n,f,t)::removeEntry n g).
Proof.
  intros g n f t H. unfold nd. simpl. constructor.
  - eapply g7_lk_none_notin_rem; eauto.
  - apply nd_remove; auto.
Qed.

Lemma g7_nd_cons2_rem : forall g a b fa ta fb tb, nd g -> a <> b ->
  nd ((a,fa,ta)::(b,fb,tb)::removeEntry a (removeEntry b g)).
Proof.
  intros g a b fa ta fb tb H Hab. pose proof (nd_remove g b H) as H1.
  pose proof (nd_remove _ a H1) as H2.
  unfold nd. simpl. constructor.
  - intros [E|E]; [congruence|]. exact (g7_lk_none_notin_rem _ _ H1 E).
  - constructor.
    + intro E. apply g7_dom_rem in E as [_ E]; auto. exact (g7_lk_none_notin_rem _ _ H E).
    + exact H2.
Qed.

(* max of domains *)
Lemma g7_max_ge : forall l x, In x l -> snd x <= max l.
Proof.
  induction l as [|[u v] r IH]; simpl; intros x H; [destruct H|].
  destruct (v <? max r) eqn:E.
  - apply Nat.ltb_lt in E. destruct H as [H|H].
    + subst; simpl; lia.
    + apply IH; auto.
  - apply Nat.ltb_ge in E. destruct H as [H|H].
    + subst; simpl; lia.
    + pose proof (IH x H); lia.
Qed.

Lemma g7_max_in : forall l, max l = 0 \/ exists x, In x l /\ snd x = max l.
Proof.
  induction l as [|[u v] r IH]; simpl; [left; auto|].
  destruct (v <? max r) eqn:E.
  - destruct IH as [H|[x [H1 H2]]]; [left; auto | right; exists x; auto].
  - right; exists (u,v); simpl; auto.
Qed.

Lemma g7_max_ext : forall l1 l2, (forall x, In x l1 <-> In x l2) -> max l1 = max l2.
Proof.
  intros l1 l2 H.
  assert (forall l1 l2, (forall x, In x l1 <-> In x l2) -> max l1 <= max l2) as Key.
  { clear. intros l1 l2 H. destruct (g7_max_in l1) as [E|[x [H1 H2]]]; [lia|].
    rewrite <- H2. apply g7_max_ge. apply H; auto. }
  apply Nat.le_antisymm; apply Key; auto. intros; symmetry; auto.
Qed.

Lemma g7_max_lk : forall g1 g2, (forall x, lk g1 x <> None <-> lk g2 x <> None) ->
  max (domain g1) = max (domain g2).
Proof.
  intros g1 g2 H. apply g7_max_ext. intro x. rewrite !g7_dom_lk. auto.
Qed.

(* sizes *)
Fixpoint g7_size (t : piType) : nat := match t with Top => 0 | Chan _ _ s => S (g7_size s) end.

Lemma g7_sub_size : forall s t, type_sub s t -> g7_size s = g7_size t.
Proof. intros s t H; inversion H; subst; simpl; auto. Qed.

Lemma g7_plus_size : forall s t r, type_plus s t r -> g7_size s = g7_size t /\ g7_size t = g7_size r.
Proof. intros s t r H; inversion H; subst; simpl; auto. Qed.

Lemma g7_rem_neq : forall t1 t t2 m p, type_remove t1 t t2 -> t1 <> Chan m p t.
Proof.
  intros t1 t t2 m p [H _] E. subst. apply g7_sub_size in H. simpl in H. lia.
Qed.

Lemma g7_plus_neq : forall t1 t t2 m p, type_plus t1 t t2 -> t1 <> Chan m p t.
Proof.
  intros t1 t t2 m p H E. subst. apply g7_plus_size in H as [H _]. simpl in H. lia.
Qed.

(* Eff_out basics *)
Lemma g7_Eff_out_flag : forall ex e a b e' f t, Eff_out ex e a b e' -> e b = Some (f,t) ->
  (if ex then f = hid else f = vis).
Proof.
  intros ex e a b e' f t [Hab [H|H]] Hb.
  - destruct H as (pa & t0 & t1 & t' & t2 & f0 & Hf & Ha & _ & Hb' & _).
    rewrite Hb in Hb'. inversion Hb'; subst. auto.
  - destruct H as (pa & t0 & t' & t2 & f0 & _ & Hf & Ha & Hb' & _).
    rewrite Hb in Hb'. inversion Hb'; subst. auto.
Qed.

(* ================= extensionality of the effect relations ================= *)
Lemma g7_nwE_ext : forall e e2 L M n, eqE e e2 -> nwE e L M n = nwE e2 L M n.
Proof. intros e e2 L M n H. unfold nwE. rewrite (H n), (H (fst n, snd n - M)). reflexivity. Qed.

Lemma g7_Eff_out_ext : forall ex e e2 a b e' e2', eqE e e2 -> eqE e' e2' ->
  Eff_out ex e a b e' -> Eff_out ex e2 a b e2'.
Proof.
  intros ex e e2 a b e' e2' H1 H2 [Hab [H|H]]; split; auto.
  - left. destruct H as (pa&t&t1&t'&t2&f&Hf&Ha&Hr&Hb&Hr2&He).
    exists pa,t,t1,t',t2,f. rewrite <- H1, <- H1. g7_sp; auto.
    intro n. rewrite <- H2, He. unfold upd. repeat g7_pd; auto.
  - right. destruct H as (pa&t&t'&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    exists pa,t,t',t2,f. rewrite <- H1, <- H1. g7_sp; auto.
    intro n. rewrite <- H2, He. unfold upd. repeat g7_pd; auto.
Qed.

Lemma g7_Eff_in_ext : forall M L e e2 a b e' e2', eqE e e2 -> eqE e' e2' ->
  Eff_in M L e a b e' -> Eff_in M L e2 a b e2'.
Proof.
  intros M L e e2 a b e' e2' H1 H2 [Hab [H|H]]; split; auto.
  - left. destruct H as [HL (pa&t&ta&t1&t2&f&Hf&Ha&Hr&Hb&Hr2&He)]. split; auto.
    exists pa,t,ta,t1,t2,f. rewrite <- H1, <- H1. g7_sp; auto.
    intro n. rewrite <- H2, He. unfold upd. repeat g7_pd; auto.
  - right. destruct H as (pol&t&t1&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    exists pol,t,t1,t2,f. rewrite <- H1, <- H1. g7_sp; auto.
    intro n. rewrite <- H2, He, <- (g7_nwE_ext e e2 L M n H1). unfold upd. repeat g7_pd; auto.
    rewrite H1; auto.
Qed.

Lemma g7_TauEff_ext : forall M L e e2 a b e' e2', eqE e e2 -> eqE e' e2' ->
  TauEff M L e a b e' -> TauEff M L e2 a b e2'.
Proof.
  intros M L e e2 a b e' e2' H1 H2 [Hab (fa&fb&t&s&s1&Hfa&Hfb&Hr&Hb&H)]. split; auto.
  exists fa,fb,t,s,s1. rewrite <- H1. g7_sp; auto.
  destruct H as [[HL [Ha He]]|[Ha [e1 [HE He]]]].
  - left. split; auto. rewrite <- H1. split; auto.
    eapply g7_eqE_trans; [apply g7_eqE_sym; exact H2|].
    eapply g7_eqE_trans; [exact He|]. apply g7_eqE_upd; auto.
  - right. rewrite <- H1. split; auto. exists e1. split.
    + eapply g7_Eff_in_ext; [|apply g7_eqE_refl|exact HE].
      apply g7_eqE_upd. apply g7_eqE_upd. auto.
    + eapply g7_eqE_trans; [apply g7_eqE_sym; exact H2|]. auto.
Qed.

Lemma g7_nwE_flag : forall e e2 b L M n, (forall m, m <> b -> e2 m = e m) ->
  (e b = None <-> e2 b = None) -> (forall m, In m L -> (fst m, snd m - M) <> b) ->
  nwE e2 L M n = nwE e L M n.
Proof.
  intros e e2 b L M n H H0 H1. unfold nwE. destruct (in_dec pdec n L) as [HL|HL]; auto.
  assert (Hi : e2 (fst n, snd n - M) = e (fst n, snd n - M)) by (apply H; apply H1; auto).
  rewrite Hi. destruct (pdec n b) as [->|Hn].
  - destruct (e b) eqn:E1; destruct (e2 b) eqn:E2; auto.
    + destruct H0 as [_ H0]. specialize (H0 eq_refl). congruence.
    + destruct H0 as [H0 _]. specialize (H0 eq_refl). congruence.
  - rewrite H; auto.
Qed.

Lemma g7_Eff_in_flag : forall M L e e2 a b e', Eff_in M L e a b e' ->
  (forall n, n <> b -> e2 n = e n) ->
  (forall f t, e b = Some (f,t) -> exists f2, e2 b = Some (f2,t) /\ f2 <> hid) ->
  (forall m, In m L -> (fst m, snd m - M) <> b) -> Eff_in M L e2 a b e'.
Proof.
  intros M L e e2 a b e' [Hab [H|H]] H1 H2 H3; split; auto.
  - left. destruct H as [HL (pa&t&ta&t1&t2&f&Hf&Ha&Hr&Hb&Hr2&He)]. split; auto.
    destruct (H2 _ _ Hb) as [f2 [Hb2 Hf2]].
    exists pa,t,ta,t1,t2,f2. g7_sp; auto.
    + rewrite H1; auto.
    + intro n. rewrite He. unfold upd. repeat g7_pd; auto. symmetry; apply H1; auto.
  - right. destruct H as (pol&t&t1&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    destruct (H2 _ _ Hb) as [f2 [Hb2 Hf2]].
    exists pol,t,t1,t2,f2. g7_sp; auto.
    + rewrite H1; auto.
    + intro n. rewrite He.
      assert (Hn : nwE e2 L M n = nwE e L M n).
      { apply g7_nwE_flag with (b:=b); auto. split; intro h; congruence. }
      rewrite Hn. destruct (nwE e L M n); auto. unfold upd. destruct (pdec b n); auto. symmetry; apply H1; auto.
Qed.

(* ================= hiding transfer ================= *)
Lemma g7_upd2_c : forall e c b a V X Y, c <> a -> c <> b ->
  eqE (upd (upd (upd e c V) b X) a Y) (upd (upd (upd e b X) a Y) c V).
Proof.
  intros e c b a V X Y Hca Hcb n. unfold upd. repeat g7_pd; auto; congruence.
Qed.

Lemma g7_Eff_out_c : forall ex e a b e' c v, Eff_out ex e a b e' -> c <> a -> c <> b ->
  e c = Some v -> e' c = Some v.
Proof.
  intros ex e a b e' c v [Hab [H|H]] Hca Hcb Hc.
  - destruct H as (pa&t&t1&t'&t2&f&Hf&Ha&Hr&Hb&Hr2&He).
    rewrite He, g7_upd_ne, g7_upd_ne; auto.
  - destruct H as (pa&t&t'&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    rewrite He, g7_upd_ne; auto.
Qed.

Lemma g7_nwE_c : forall e c L M v, e c = Some v -> nwE e L M c = None.
Proof.
  intros e c L M v H. unfold nwE. destruct (in_dec pdec c L); auto. rewrite H; auto.
Qed.

Lemma g7_Eff_in_c : forall M L e a b e' c v, Eff_in M L e a b e' -> c <> a -> c <> b ->
  e c = Some v -> e' c = Some v.
Proof.
  intros M L e a b e' c v [Hab [H|H]] Hca Hcb Hc.
  - destruct H as [HL (pa&t&ta&t1&t2&f&Hf&Ha&Hr&Hb&Hr2&He)].
    rewrite He, g7_upd_ne, g7_upd_ne; auto.
  - destruct H as (pol&t&t1&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    rewrite He, (g7_nwE_c e c L M v Hc), g7_upd_ne; auto.
Qed.

Lemma g7_nwE_hide : forall e e_o c V L M n, eqE e_o (upd e c V) -> n <> c ->
  (In n L -> (fst n, snd n - M) <> c) -> nwE e_o L M n = nwE e L M n.
Proof.
  intros e e_o c V L M n H Hn HL. unfold nwE. destruct (in_dec pdec n L) as [Hi|Hi]; auto.
  rewrite (H n), g7_upd_ne; auto. rewrite (H (fst n, snd n - M)), g7_upd_ne; auto.
  apply not_eq_sym. apply HL; auto.
Qed.

Lemma g7_hide_eqE : forall e e' e_o e'_o c b a X Y t0, c <> a -> c <> b ->
  eqE e' (upd (upd e b X) a Y) -> eqE e_o (upd e c (Some (hid,t0))) ->
  eqE e'_o (upd e' c (Some (hid,t0))) -> eqE e'_o (upd (upd e_o b X) a Y).
Proof.
  intros e e' e_o e'_o c b a X Y t0 Hca Hcb He Ho Ho'.
  eapply g7_eqE_trans; [exact Ho'|].
  eapply g7_eqE_trans; [apply g7_eqE_upd; exact He|].
  eapply g7_eqE_trans; [apply g7_eqE_sym; apply g7_upd2_c; auto|].
  apply g7_eqE_upd. apply g7_eqE_upd. apply g7_eqE_sym; auto.
Qed.

Lemma g7_hide_eqE1 : forall e e' e_o e'_o c b X t0, c <> b ->
  eqE e' (upd e b X) -> eqE e_o (upd e c (Some (hid,t0))) ->
  eqE e'_o (upd e' c (Some (hid,t0))) -> eqE e'_o (upd e_o b X).
Proof.
  intros e e' e_o e'_o c b X t0 Hcb He Ho Ho'.
  eapply g7_eqE_trans; [exact Ho'|].
  eapply g7_eqE_trans; [apply g7_eqE_upd; exact He|].
  eapply g7_eqE_trans; [apply g7_eqE_sym; apply g7_upd_comm; auto|].
  apply g7_eqE_upd. apply g7_eqE_sym; auto.
Qed.

Lemma g7_Eff_out_hide : forall ex e a b e' c t0 e_o e'_o,
  Eff_out ex e a b e' -> c <> a -> c <> b -> e c = Some (vis,t0) ->
  eqE e_o (upd e c (Some (hid,t0))) -> eqE e'_o (upd e' c (Some (hid,t0))) ->
  Eff_out ex e_o a b e'_o.
Proof.
  intros ex e a b e' c t0 e_o e'_o HE Hca Hcb Hc Ho Ho'.
  assert (Hoa : e_o a = e a) by (rewrite Ho; apply g7_upd_ne; auto).
  assert (Hob : e_o b = e b) by (rewrite Ho; apply g7_upd_ne; auto).
  destruct HE as [Hab [H|H]]; split; auto.
  - left. destruct H as (pa&t&t1&t'&t2&f&Hf&Ha&Hr&Hb&Hr2&He).
    exists pa,t,t1,t',t2,f. rewrite Hoa, Hob. g7_sp; auto.
    eapply g7_hide_eqE; eauto.
  - right. destruct H as (pa&t&t'&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    exists pa,t,t',t2,f. rewrite Hoa, Hob. g7_sp; auto.
    eapply g7_hide_eqE1; eauto.
Qed.

Lemma g7_Eff_in_hide : forall M L e a b e' c t0 e_o e'_o,
  Eff_in M L e a b e' -> c <> a -> c <> b -> e c = Some (vis,t0) ->
  (forall m, In m L -> (fst m, snd m - M) <> c) ->
  eqE e_o (upd e c (Some (hid,t0))) -> eqE e'_o (upd e' c (Some (hid,t0))) ->
  Eff_in M L e_o a b e'_o.
Proof.
  intros M L e a b e' c t0 e_o e'_o HE Hca Hcb Hc HL Ho Ho'.
  assert (Hoa : e_o a = e a) by (rewrite Ho; apply g7_upd_ne; auto).
  assert (Hob : e_o b = e b) by (rewrite Ho; apply g7_upd_ne; auto).
  assert (Hoc : e_o c = Some (hid,t0)) by (rewrite Ho; apply g7_upd_eq).
  destruct HE as [Hab [H|H]]; split; auto.
  - left. destruct H as [HL0 (pa&t&ta&t1&t2&f&Hf&Ha&Hr&Hb&Hr2&He)]. split; auto.
    exists pa,t,ta,t1,t2,f. rewrite Hoa, Hob. g7_sp; auto.
    eapply g7_hide_eqE; eauto.
  - right. destruct H as (pol&t&t1&t2&f&Hp&Hf&Ha&Hb&Hr2&He).
    exists pol,t,t1,t2,f. rewrite Hoa, Hob. g7_sp; auto.
    intro n. destruct (pdec n c) as [->|Hn].
    + rewrite Ho', (g7_nwE_c e_o c L M _ Hoc), g7_upd_eq, g7_upd_ne; auto. 
    + rewrite Ho', g7_upd_ne; auto. rewrite He.
      rewrite (g7_nwE_hide e e_o c (Some (hid,t0)) L M n Ho Hn (fun h => HL n h)).
      destruct (nwE e L M n); auto.
      unfold upd. destruct (pdec b n); auto. rewrite Ho, g7_upd_ne; auto.
Qed.

Lemma g7_upd_over : forall e' E a W V, eqE e' (upd E a W) -> eqE (upd e' a V) (upd E a V).
Proof.
  intros e' E a W V H n. unfold upd. destruct (pdec a n); auto. rewrite H. unfold upd.
  destruct (pdec a n); auto; congruence.
Qed.

Lemma g7_upd_over2 : forall e' E a b B Z V, a <> b -> eqE e' (upd (upd E b B) a Z) ->
  eqE (upd e' b V) (upd (upd E b V) a Z).
Proof.
  intros e' E a b B Z V Hab H n. unfold upd. destruct (pdec b n).
  - subst. destruct (pdec a n); [congruence|]. destruct (pdec n n); [auto|congruence].
  - rewrite H. unfold upd. repeat g7_pd; try congruence; auto.
Qed.

Lemma g7_upd_over_c : forall e' E a b W V, a <> b -> eqE e' (upd E a W) ->
  eqE (upd e' b V) (upd (upd E b V) a W).
Proof.
  intros e' E a b W V Hab H n. unfold upd. destruct (pdec b n).
  - subst. destruct (pdec a n); [congruence|]. destruct (pdec n n); [auto|congruence].
  - rewrite H. unfold upd. repeat g7_pd; try congruence; auto.
Qed.

Lemma g7_TauEff_hide : forall M L e a b e' c t0 t0' e_o e'_o,
  TauEff M L e a b e' -> e c = Some (vis,t0) -> e' c = Some (vis,t0') ->
  (forall m, In m L -> (fst m, snd m - M) <> c) ->
  eqE e_o (upd e c (Some (hid,t0))) -> eqE e'_o (upd e' c (Some (hid,t0'))) ->
  TauEff M L e_o a b e'_o.
Proof.
  intros M L e a b e' c t0 t0' e_o e'_o [Hab (fa&fb&t&s&s1&Hfa&Hfb&Hr&Hb&H)] Hc Hc' HL Ho Ho'.
  split; auto.
  destruct (pdec c a) as [->|Hca].
  - (* c = a *)
    assert (Hob : e_o b = e b) by (rewrite Ho; apply g7_upd_ne; auto).
    assert (Hoa : e_o a = Some (hid,t0)) by (rewrite Ho; apply g7_upd_eq).
    exists hid, fb, t, s, s1. split; [discriminate|]. split; [auto|]. split; [auto|].
    split; [rewrite Hob; auto|].
    destruct H as [[HL0 [Ha He]]|[Ha [e1 [HE He]]]].
    + left. rewrite Hc in Ha. inversion Ha; subst.
      rewrite He, g7_upd_eq in Hc'. inversion Hc'; subst.
      split; [first [exact HL0|reflexivity]|]. split; [exact Hoa|].
      eapply g7_eqE_trans; [exact Ho'|].
      eapply g7_eqE_trans; [apply (g7_upd_over _ _ _ _ _ He)|].
      apply g7_eqE_sym. eapply g7_eqE_trans; [apply g7_eqE_upd; exact Ho|].
      apply g7_upd_idem.
    + right. rewrite Hc in Ha. inversion Ha; subst.
      rewrite He, g7_upd_eq in Hc'. inversion Hc'; subst.
      split; [exact Hoa|]. exists e1. split.
      * eapply g7_Eff_in_ext; [|apply g7_eqE_refl|exact HE].
        apply g7_eqE_upd. eapply g7_eqE_trans; [|apply g7_eqE_upd; apply g7_eqE_sym; exact Ho].
        apply g7_eqE_sym. apply g7_upd_idem.
      * eapply g7_eqE_trans; [exact Ho'|]. apply (g7_upd_over _ _ _ _ _ He).
  - destruct (pdec c b) as [->|Hcb].
    + (* c = b *)
      assert (Hoa : e_o a = e a) by (rewrite Ho; apply g7_upd_ne; auto).
      rewrite Hc in Hb. inversion Hb; subst.
      assert (Hob : e_o b = Some (hid, s)) by (rewrite Ho; apply g7_upd_eq).
      exists fa, hid, t, s, s1. split; [auto|]. split; [discriminate|]. split; [auto|].
      split; [exact Hob|].
      destruct H as [[HL0 [Ha He]]|[Ha [e1 [HE He]]]].
      * left. split; [first [exact HL0|reflexivity]|]. split; [rewrite Hoa; auto|].
        rewrite He, g7_upd_ne in Hc'; auto. rewrite Hc in Hc'. inversion Hc'; subst.
        eapply g7_eqE_trans; [exact Ho'|].
        eapply g7_eqE_trans; [apply (g7_upd_over_c _ _ _ _ _ _ Hab He)|].
        apply g7_eqE_sym. apply g7_eqE_upd. exact Ho.
      * right. split; [rewrite Hoa; auto|]. exists e1. split.
        -- eapply g7_Eff_in_ext; [|apply g7_eqE_refl|exact HE].
           intro n. unfold upd. repeat g7_pd; try congruence; auto. all: try (rewrite Ho; unfold upd; destruct (pdec b n); congruence).
        -- rewrite He, g7_upd_ne in Hc'; auto. rewrite g7_upd_eq in Hc'. inversion Hc'; subst.
           eapply g7_eqE_trans; [exact Ho'|]. apply (g7_upd_over2 _ _ _ _ _ _ _ Hab He).
    + (* c <> a, c <> b *)
      assert (Hoa : e_o a = e a) by (rewrite Ho; apply g7_upd_ne; auto).
      assert (Hob : e_o b = e b) by (rewrite Ho; apply g7_upd_ne; auto).
      assert (Hoc : e_o c = Some (hid,t0)) by (rewrite Ho; apply g7_upd_eq).
      exists fa, fb, t, s, s1. split; [auto|]. split; [auto|]. split; [auto|].
      split; [rewrite Hob; auto|].
      destruct H as [[HL0 [Ha He]]|[Ha [e1 [HE He]]]].
      * left. split; [first [exact HL0|reflexivity]|]. split; [rewrite Hoa; auto|].
        rewrite He, g7_upd_ne in Hc'; auto. rewrite Hc in Hc'. inversion Hc'; subst.
        eapply g7_eqE_trans; [exact Ho'|].
        eapply g7_eqE_trans; [apply g7_eqE_upd; exact He|].
        intro n. unfold upd. repeat g7_pd; try congruence; auto.
        rewrite Ho. unfold upd. destruct (pdec c n); try congruence; auto.
      * right. split; [rewrite Hoa; auto|].
        assert (Hx : (upd (upd e a (Some (vis, Chan un io t))) b (Some (vis, s1))) c = Some (vis,t0)).
        { rewrite !g7_upd_ne; auto. }
        pose proof (g7_Eff_in_c _ _ _ _ _ _ c _ HE Hca Hcb Hx) as He1c.
        exists (upd e1 c (Some (hid,t0))). split.
        -- eapply g7_Eff_in_hide; [exact HE|exact Hca|exact Hcb|exact Hx|exact HL| |apply g7_eqE_refl].
           eapply g7_eqE_trans; [|apply g7_upd2_c; auto]. apply g7_eqE_upd. apply g7_eqE_upd. auto.
        -- assert (Ht : e' c = Some (vis,t0)).
           { rewrite He, g7_upd_ne, g7_upd_ne; auto. }
           rewrite Ht in Hc'. inversion Hc'; subst.
           eapply g7_eqE_trans; [exact Ho'|].
           eapply g7_eqE_trans; [apply g7_eqE_upd; exact He|].
           apply g7_eqE_sym. apply g7_upd2_c; auto.
Qed.

Lemma g7_Eff_out_open : forall e a b e' t e_o, Eff_out false e a b e' -> e b = Some (vis,t) ->
  eqE e_o (upd e b (Some (hid,t))) -> Eff_out true e_o a b e'.
Proof.
  intros e a b e' t e_o [Hab Hd] Hb Ho.
  assert (Hoa : e_o a = e a) by (rewrite Ho; apply g7_upd_ne; auto).
  split; auto. destruct Hd as [H|H].
  - left. destruct H as (pa&t0&t1&t'&t2&f&Hf&Ha&Hr&Hb'&Hr2&He).
    rewrite Hb in Hb'. inversion Hb'; subst.
    assert (Hob : e_o b = Some (hid,t')) by (rewrite Ho; apply g7_upd_eq).
    exists pa,t0,t1,t',t2,hid. rewrite Hoa, Hob. g7_sp; auto.
    intro n. rewrite He. unfold upd. repeat g7_pd; try congruence; auto.
    rewrite Ho. unfold upd. destruct (pdec b n); congruence.
  - right. destruct H as (pa&t0&t'&t2&f&Hp&Hf&Ha&Hb'&Hr2&He).
    rewrite Hb in Hb'. inversion Hb'; subst.
    assert (Hob : e_o b = Some (hid,t')) by (rewrite Ho; apply g7_upd_eq).
    exists pa,t0,t',t2,hid. rewrite Hoa, Hob. g7_sp; auto.
    intro n. rewrite He. unfold upd. repeat g7_pd; try congruence; auto.
    rewrite Ho. unfold upd. destruct (pdec b n); congruence.
Qed.

(* ================= processes ================= *)
Lemma g7_pmap_secLabs : forall p z1 z2 v1 v2, secLabs (pmap p z1 z2 v1 v2) = secLabs p.
Proof.
  induction p; intros; simpl; auto.
  - rewrite IHp1, IHp2; auto.
  - rewrite IHp; auto.
Qed.

Definition g7_shift (M : nat) (x : name*name) : name*name := (fst x, snd x + M).

Lemma g7_secLabs_relabel : forall p M, secLabs (relabel p M) = map (g7_shift M) (secLabs p).
Proof.
  induction p; intros; simpl; auto.
  - rewrite IHp1, IHp2, map_app; auto.
  - rewrite g7_pmap_secLabs, IHp, map_app. reflexivity.
Qed.

Lemma g7_dep_relabel : forall p s pf, dep_relabel p s pf = relabel p (max s).
Proof.
  induction p; intros; simpl; auto.
  - rewrite IHp; auto.
  - rewrite IHp1, IHp2; auto.
  - rewrite IHp; auto.
  - rewrite IHp; auto.
  - rewrite IHp; auto.
Qed.

Lemma g7_NoDup_map : forall M l, NoDup l -> NoDup (map (g7_shift M) l).
Proof.
  intros M l H. induction H; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin as [y [Hy Hy']].
  apply H. unfold g7_shift in Hy. destruct x, y; simpl in *. inversion Hy; subst.
  assert (n0 = n2) by lia; subst. auto.
Qed.

Lemma g7_outS_true_in : forall ex p a b p', outS ex p a b p' -> ex = true -> In b (secLabs p).
Proof.
  intros ex p a b p' H. induction H; intros E; simpl.
  - discriminate.
  - apply in_or_app. right. auto.
  - apply in_or_app. left. auto.
  - apply in_or_app. left. auto.
  - apply in_or_app. right. destruct b. simpl. auto.
Qed.

Lemma g7_inS_L : forall M p a b p' L, inS M p a b p' L ->
  forall n, In n L -> In (fst n, snd n - M) (secLabs p).
Proof.
  intros M p a b p' L H. induction H; intros n Hn; simpl in *.
  - destruct Hn.
  - rewrite g7_secLabs_relabel in Hn. apply in_map_iff in Hn as [z [Hz Hz']].
    unfold g7_shift in Hz. subst n. simpl. replace (snd z + M - M) with (snd z) by lia.
    destruct z; auto.
  - apply in_or_app. right. auto.
  - apply in_or_app. left. auto.
  - apply in_or_app. left. auto.
Qed.

(* ================= newEntries ================= *)
Lemma g7_InB : forall x g, InB x g = match lk g x with Some v => (v,true) | None => ((ill,Top),false) end.
Proof.
  induction g as [|[[m f] t] r IH]; simpl; auto.
  destruct (pair_eq x m) eqn:E.
  - apply pair_eq_iff in E; subst. auto.
  - auto.
Qed.

Lemma g7_nwE_nil : forall e M n, nwE e nil M n = None.
Proof. intros. unfold nwE. simpl. auto. Qed.

Lemma g7_nwE_cons : forall e x r M n, nwE e (x::r) M n =
  if pdec x n then (match e n with None => Some (match e (fst n, snd n - M) with Some v => v | None => (ill,Top) end) | Some _ => None end)
  else nwE e r M n.
Proof.
  intros. unfold nwE. destruct (pdec x n) as [->|Hne].
  - destruct (in_dec pdec n (n::r)) as [_|H]; [reflexivity | exfalso; apply H; left; auto].
  - destruct (in_dec pdec n (x::r)) as [H|H]; destruct (in_dec pdec n r) as [H1|H1]; try reflexivity.
    + destruct H as [H|H]; [congruence|contradiction].
    + exfalso. apply H. right; auto.
Qed.

Lemma g7_lk_newEntries : forall l g m n, lk (newEntries g l m) n = nwE (lk g) l m n.
Proof.
  induction l as [|[a1 a2] r IH]; intros g m n.
  - cbn [newEntries]. rewrite g7_nwE_nil. reflexivity.
  - cbn [newEntries]. rewrite g7_InB, g7_nwE_cons. destruct (lk g (a1,a2)) as [v|] eqn:E.
    + rewrite IH. destruct (pdec (a1,a2) n) as [<-|Hne]; [rewrite E; exact (g7_nwE_c _ _ _ _ _ E) | reflexivity].
    + rewrite g7_InB. destruct (lk g (a1, a2 - m)) as [[w1 w2]|] eqn:E2; cbn [fst snd]; rewrite g7_lk_cons;
        destruct (pdec (a1,a2) n) as [<-|Hne]; try apply IH; rewrite E; cbn [fst snd]; rewrite ?E2; reflexivity.
Qed.

Lemma g7_dom_newEntries : forall l g m x, In x (domain (newEntries g l m)) -> In x l /\ lk g x = None.
Proof.
  induction l as [|[a1 a2] r IH]; intros g m x H.
  - cbn in H. destruct H.
  - cbn [newEntries] in H. rewrite g7_InB in H. destruct (lk g (a1,a2)) as [v|] eqn:E.
    + cbn in H. apply IH in H as [H1 H2]. split; [right; auto | auto].
    + rewrite g7_InB in H. destruct (lk g (a1, a2 - m)); cbn in H; destruct H as [H|H];
        try solve [subst; split; [simpl; auto | auto]];
        (apply IH in H as [H1 H2]; split; [right; auto | auto]).
Qed.

Lemma g7_nd_newEntries : forall l g m, NoDup l -> NoDup (domain (newEntries g l m)).
Proof.
  induction l as [|[a1 a2] r IH]; intros g m Hl.
  - cbn. constructor.
  - inversion Hl; subst. cbn [newEntries]. rewrite g7_InB. destruct (lk g (a1,a2)) as [v|] eqn:E.
    + cbn. apply IH; auto.
    + rewrite g7_InB. destruct (lk g (a1, a2 - m)); cbn; constructor;
        try (intro Hin; apply g7_dom_newEntries in Hin as [Hin _]; contradiction);
        apply IH; auto.
Qed.

(* ================= misc list lemmas ================= *)
Lemma g7_domain_app : forall l1 l2, domain (l1 ++ l2) = domain l1 ++ domain l2.
Proof. induction l1 as [|[[m f] t] r IH]; intros; simpl; auto. rewrite IH; auto. Qed.

Lemma g7_dom_mid : forall h1 h2 c f1 t1 f2 t2,
  domain (h1 ++ (c,f1,t1)::h2) = domain (h1 ++ (c,f2,t2)::h2).
Proof. intros. rewrite !g7_domain_app. simpl. auto. Qed.

Lemma g7_nodup_disj : forall (l1 l2 : list (name*name)) x, NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a r IH]; intros l2 x H H1 H2; [destruct H1|].
  inversion H as [|a' l' Ha Hb]; subst. destruct H1 as [->|H1].
  - apply Ha. apply in_or_app. right; auto.
  - eapply IH; [exact Hb|exact H1|exact H2].
Qed.

Lemma g7_lk_mid : forall h1 h2 c f t f2 t2, nd (h1 ++ (c,f,t)::h2) ->
  eqE (lk (h1 ++ (c,f2,t2)::h2)) (upd (lk (h1 ++ (c,f,t)::h2)) c (Some (f2,t2))).
Proof.
  intros h1 h2 c f t f2 t2 Hnd n. unfold nd in Hnd. rewrite g7_domain_app in Hnd. simpl in Hnd.
  assert (Hc : lk h1 c = None).
  { apply lk_None. intro H. eapply g7_nodup_disj; [exact Hnd|exact H|left; auto]. }
  unfold upd. rewrite !g7_lk_app, !g7_lk_cons. destruct (pdec c n) as [<-|Hne].
  - rewrite Hc. reflexivity.
  - destruct (lk h1 n); auto.
Qed.

Lemma g7_max_cons1 : forall g n f t, lk g n <> None -> max (domain ((n,f,t)::removeEntry n g)) = max (domain g).
Proof.
  intros g n f t H. apply g7_max_lk. intro x.
  rewrite (g7_lk_cons_rem n f t g x). unfold upd. destruct (pdec n x) as [<-|Hne]; split; intro H1; auto; discriminate.
Qed.

Lemma g7_max_cons2 : forall g a b fa ta fb tb, lk g a <> None -> lk g b <> None ->
  max (domain ((a,fa,ta)::(b,fb,tb)::removeEntry a (removeEntry b g))) = max (domain g).
Proof.
  intros g a b fa ta fb tb Ha Hb. apply g7_max_lk. intro x.
  rewrite (g7_lk_cons2_rem a b fa ta fb tb g x). unfold upd.
  destruct (pdec a x) as [<-|Hne]; [split; intro H1; auto; discriminate|].
  destruct (pdec b x) as [<-|Hne2]; [split; intro H1; auto; discriminate|]. tauto.
Qed.

Lemma g7_sl_par : forall p q, sl_pos (dPar p q) -> sl_pos p /\ sl_pos q.
Proof.
  intros p q H. split; intros x1 x2 Hi; apply (H x1 x2); simpl; apply in_or_app; [right|left]; auto.
Qed.
Lemma g7_sl_nu : forall h i p, sl_pos (dNu h i p) -> sl_pos p.
Proof. intros h i p H x1 x2 Hi; apply (H x1 x2); simpl; apply in_or_app; left; auto. Qed.
Lemma g7_nd_par : forall p q, NoDup (secLabs (dPar p q)) -> NoDup (secLabs p) /\ NoDup (secLabs q).
Proof.
  intros p q H. simpl in H. split; [eapply NoDup_app_remove_l | eapply NoDup_app_remove_r]; eauto.
Qed.

Definition g7_P (g : typeEnv) (p : dproc) (a : action) (g' : typeEnv) (p' : dproc) (pf : NoDup (domain g)) : Prop :=
  nd g -> NoDup (secLabs p) -> sl_pos p ->
  nd g' /\
  match a with
  | aOut a1 a2 b1 b2 => exists ex, outS ex p (a1,a2) (b1,b2) p' /\
        Eff_out ex (lk g) (a1,a2) (b1,b2) (lk g')
  | aIn a1 a2 b1 b2 => exists L, inS (pi_syntax.max (domain g)) p (a1,a2) (b1,b2) p' L /\
        Eff_in (pi_syntax.max (domain g)) L (lk g) (a1,a2) (b1,b2) (lk g')
  | aTau a1 a2 => exists b L, tauS (pi_syntax.max (domain g)) p (a1,a2) b p' L /\
        TauEff (pi_syntax.max (domain g)) L (lk g) (a1,a2) b (lk g')
  end.

Lemma g7_rem_full : forall p t, type_remove (Chan lin p t) (Chan lin p t) (Chan lin empty t).
Proof.
  intros. unfold type_remove. repeat split.
  - constructor.
  - constructor. constructor.
  - intros [p0 [t0 H]]. discriminate.
Qed.

(* ---- parL / parR ---- *)
Lemma g7_c_parL : forall g p1 a g' q p2 pf, g7_P g p1 a g' p2 pf -> g7_P g (dPar p1 q) a g' (dPar p2 q) pf.
Proof.
  intros g p1 a g' q p2 pf IH Hnd Hn Hp.
  apply g7_nd_par in Hn as [Hn2 Hn1]. apply g7_sl_par in Hp as [Hp2 Hp1].
  destruct (IH Hnd Hn2 Hp2) as [H1 H2]. split; auto.
  destruct a; simpl in *.
  - destruct H2 as [L [H3 H4]]. exists L; split; [apply iL; auto | auto].
  - destruct H2 as [ex [H3 H4]]. exists ex; split; [apply oL; auto | auto].
  - destruct H2 as [b [L [H3 H4]]]. exists b, L; split; [apply tL; auto | auto].
Qed.

Lemma g7_c_parR : forall g p1 a g' q p2 pf, g7_P g p1 a g' p2 pf -> g7_P g (dPar q p1) a g' (dPar q p2) pf.
Proof.
  intros g p1 a g' q p2 pf IH Hnd Hn Hp.
  apply g7_nd_par in Hn as [Hn1 Hn2]. apply g7_sl_par in Hp as [Hp1 Hp2].
  destruct (IH Hnd Hn2 Hp2) as [H1 H2]. split; auto.
  destruct a; simpl in *.
  - destruct H2 as [L [H3 H4]]. exists L; split; [apply iR; auto | auto].
  - destruct H2 as [ex [H3 H4]]. exists ex; split; [apply oR; auto | auto].
  - destruct H2 as [b [L [H3 H4]]]. exists b, L; split; [apply tR; auto | auto].
Qed.

(* ---- leaf rules ---- *)
Lemma g7_c_lOut : forall g p a1 a2 b1 b2 pf t t1 t2,
  type_remove t1 t t2 -> In ((a1,a2),vis,Chan lin out t) g -> In ((b1,b2),vis,t1) g ->
  g7_P g (dOut a1 a2 b1 b2 p) (aOut a1 a2 b1 b2)
    (((a1,a2),vis,Chan lin empty t) :: ((b1,b2),vis,t2) :: removeEntry (a1,a2) (removeEntry (b1,b2) g)) p pf.
Proof.
  intros g p a1 a2 b1 b2 pf t t1 t2 Hr Ha Hb Hnd _ _.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  assert (Hab : (a1,a2) <> (b1,b2)).
  { intro E. rewrite E in La. rewrite La in Lb. inversion Lb; subst. eapply g7_rem_neq; eauto. }
  split; [apply g7_nd_cons2_rem; auto|].
  exists false. split; [exact (oBase (a1,a2) (b1,b2) p)|].
  split; [exact Hab|]. left.
  exists out, t, (Chan lin empty t), t1, t2, vis. g7_sp; auto.
  - apply g7_rem_full.
  - apply g7_lk_cons2_rem.
Qed.

Lemma g7_c_uOut : forall g pol p a1 a2 b1 b2 pf t t1 t2,
  pol = out \/ pol = io -> type_remove t1 t t2 -> In ((a1,a2),vis,Chan un pol t) g -> In ((b1,b2),vis,t1) g ->
  g7_P g (dOut a1 a2 b1 b2 p) (aOut a1 a2 b1 b2) (((b1,b2),vis,t2) :: removeEntry (b1,b2) g) p pf.
Proof.
  intros g pol p a1 a2 b1 b2 pf t t1 t2 Hp Hr Ha Hb Hnd _ _.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  assert (Hab : (a1,a2) <> (b1,b2)).
  { intro E. rewrite E in La. rewrite La in Lb. inversion Lb; subst. eapply g7_rem_neq; eauto. }
  split; [apply g7_nd_cons_rem; auto|].
  exists false. split; [exact (oBase (a1,a2) (b1,b2) p)|].
  split; [exact Hab|]. right.
  exists pol, t, t1, t2, vis. g7_sp; auto.
  - destruct Hp; auto.
  - apply g7_lk_cons_rem.
Qed.

Lemma g7_c_lIn : forall g p a1 a2 x1 x2 b1 b2 pf f t t1 t2,
  type_plus t1 t t2 -> f <> hid -> In ((a1,a2),vis,Chan lin inp t) g -> In ((b1,b2),f,t1) g ->
  g7_P g (dInp a1 a2 x1 x2 p) (aIn a1 a2 b1 b2)
    (((a1,a2),vis,Chan lin empty t) :: ((b1,b2),vis,t2) :: removeEntry (a1,a2) (removeEntry (b1,b2) g))
    (pmap p x1 x2 b1 b2) pf.
Proof.
  intros g p a1 a2 x1 x2 b1 b2 pf f t t1 t2 Hr Hf Ha Hb Hnd _ _.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  assert (Hab : (a1,a2) <> (b1,b2)).
  { intro E. rewrite E in La. rewrite La in Lb. inversion Lb; subst. eapply g7_plus_neq; eauto. }
  split; [apply g7_nd_cons2_rem; auto|].
  exists nil. split; [exact (iBase _ (a1,a2) (x1,x2) (b1,b2) p)|].
  split; [exact Hab|]. left. split; [reflexivity|].
  exists inp, t, (Chan lin empty t), t1, t2, f. g7_sp; auto.
  - apply g7_rem_full.
  - apply g7_lk_cons2_rem.
Qed.

Lemma g7_c_uIn : forall g pol p a1 a2 x1 x2 b1 b2 pf f t t1 t2,
  pol = inp \/ pol = io -> type_plus t1 t t2 -> f <> hid ->
  In ((a1,a2),vis,Chan un pol t) g -> In ((b1,b2),f,t1) g ->
  g7_P g (dInp a1 a2 x1 x2 p) (aIn a1 a2 b1 b2)
    (((b1,b2),vis,t2) :: removeEntry (b1,b2) g) (pmap p x1 x2 b1 b2) pf.
Proof.
  intros g pol p a1 a2 x1 x2 b1 b2 pf f t t1 t2 Hp Hr Hf Ha Hb Hnd _ _.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  assert (Hab : (a1,a2) <> (b1,b2)).
  { intro E. rewrite E in La. rewrite La in Lb. inversion Lb; subst. eapply g7_plus_neq; eauto. }
  split; [apply g7_nd_cons_rem; auto|].
  exists nil. split; [exact (iBase _ (a1,a2) (x1,x2) (b1,b2) p)|].
  split; [exact Hab|]. right.
  exists pol, t, t1, t2, f. g7_sp; auto.
  intro n. rewrite g7_nwE_nil. apply g7_lk_cons_rem.
Qed.

Lemma g7_c_uRin : forall g pol p a1 a2 x1 x2 b1 b2 pf f t t1 t2,
  pol = inp \/ pol = io -> type_plus t1 t t2 -> f <> hid ->
  In ((a1,a2),vis,Chan un pol t) g -> In ((b1,b2),f,t1) g ->
  g7_P g (dBang a1 a2 x1 x2 p) (aIn a1 a2 b1 b2)
    ((newEntries g (secLabs (dep_relabel p (domain g) pf)) (max (domain g)))
       ++ (((b1,b2),vis,t2) :: removeEntry (b1,b2) g))
    (dPar (pmap p x1 x2 b1 b2) (dBang a1 a2 x1 x2 (dep_relabel p (domain g) pf))) pf.
Proof.
  intros g pol p a1 a2 x1 x2 b1 b2 pf f t t1 t2 Hp Hr Hf Ha Hb Hnd Hnl _.
  change (NoDup (secLabs p)) in Hnl.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  assert (Hab : (a1,a2) <> (b1,b2)).
  { intro E. rewrite E in La. rewrite La in Lb. inversion Lb; subst. eapply g7_plus_neq; eauto. }
  rewrite g7_dep_relabel. rewrite g7_secLabs_relabel.
  split.
  - unfold nd. rewrite g7_domain_app. apply NoDup_app.
    + apply g7_nd_newEntries. apply g7_NoDup_map; auto.
    + apply g7_nd_cons_rem; auto.
    + intros x Hx Hx2. apply g7_dom_newEntries in Hx as [_ Hx].
      simpl in Hx2. destruct Hx2 as [<-|Hx2].
      * rewrite Lb in Hx; discriminate.
      * apply g7_dom_rem in Hx2 as [_ Hx2]; auto. apply g7_dom_lk in Hx2. congruence.
  - exists (map (g7_shift (max (domain g))) (secLabs p)).
    split.
    + rewrite <- g7_secLabs_relabel. exact (iBang (max (domain g)) (a1,a2) (x1,x2) (b1,b2) p).
    + split; [exact Hab|]. right.
      exists pol, t, t1, t2, f. g7_sp; auto.
      intro n. rewrite g7_lk_app, g7_lk_newEntries.
      destruct (nwE (lk g) (map (g7_shift (max (domain g))) (secLabs p)) (max (domain g)) n); auto.
      apply g7_lk_cons_rem.
Qed.

(* ---- communication rules: environment-level cores ---- *)
Lemma g7_lk_cons2_a : forall a b fa ta fb tb r, lk ((a,fa,ta)::(b,fb,tb)::r) a = Some (fa,ta).
Proof. intros. rewrite g7_lk_cons. destruct (pdec a a); [reflexivity|congruence]. Qed.
Lemma g7_lk_cons2_b : forall a b fa ta fb tb r, a <> b -> lk ((a,fa,ta)::(b,fb,tb)::r) b = Some (fb,tb).
Proof.
  intros. rewrite g7_lk_cons. destruct (pdec a b); [congruence|].
  rewrite g7_lk_cons. destruct (pdec b b); [reflexivity|congruence].
Qed.

Lemma g7_lin_core : forall g a1 a2 b1 b2 s s1 t fb fb2 p1 p2 q1 q2 pf1 pf2,
  nd g -> type_remove s t s1 -> fb <> ill -> fb2 <> hid ->
  In ((a1,a2),vis,Chan lin io t) g -> In ((b1,b2),fb,s) g ->
  g7_P (((a1,a2),vis,Chan lin out t)::((b1,b2),fb,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       p1 (aOut a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) p2 pf1 ->
  g7_P (((a1,a2),vis,Chan lin inp t)::((b1,b2),fb2,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       q1 (aIn a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) q2 pf2 ->
  NoDup (secLabs p1) -> sl_pos p1 -> NoDup (secLabs q1) -> sl_pos q1 ->
  nd (((a1,a2),vis,Chan lin empty t)::((b1,b2),fb,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) /\
  exists ex L, outS ex p1 (a1,a2) (b1,b2) p2 /\ inS (max (domain g)) q1 (a1,a2) (b1,b2) q2 L /\
    (if ex then fb = hid else fb = vis) /\ L = nil /\
    TauEff (max (domain g)) L (lk g) (a1,a2) (b1,b2)
      (lk (((a1,a2),vis,Chan lin empty t)::((b1,b2),fb,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))).
Proof.
  intros g a1 a2 b1 b2 s s1 t fb fb2 p1 p2 q1 q2 pf1 pf2 Hnd Hr Hfb Hfb2 Ha Hb IH1 IH2 Hn1 Hs1 Hn2 Hs2.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  assert (Hab : (a1,a2) <> (b1,b2)).
  { intro E. rewrite E in La. rewrite La in Lb. inversion Lb; subst. eapply g7_rem_neq; eauto. }
  split; [apply g7_nd_cons2_rem; auto|].
  destruct (IH1 (g7_nd_cons2_rem g _ _ _ _ _ _ Hnd Hab) Hn1 Hs1) as [_ [ex [Hout Heffo]]].
  destruct (IH2 (g7_nd_cons2_rem g _ _ _ _ _ _ Hnd Hab) Hn2 Hs2) as [_ [L [Hin Heffi]]].
  assert (Hfl := g7_Eff_out_flag _ _ _ _ _ _ _ Heffo (g7_lk_cons2_b _ _ _ _ _ _ _ Hab)).
  assert (HL : L = nil).
  { destruct Heffi as [_ [[HL _]|H]]; [exact HL|].
    destruct H as (pol&t'&t1&t2&f&_&_&Ha'&_). rewrite g7_lk_cons2_a in Ha'. discriminate. }
  assert (HM : max (domain ((a1,a2,vis,Chan lin inp t) :: (b1,b2,fb2,s1) :: removeEntry (a1,a2) (removeEntry (b1,b2) g))) = max (domain g)).
  { apply g7_max_cons2; congruence. }
  rewrite HM in Hin.
  exists ex, L. split; [exact Hout|]. split; [exact Hin|]. split; [exact Hfl|]. split; [exact HL|].
  split; [exact Hab|].
  exists vis, fb, t, s, s1. split; [discriminate|]. split; [exact Hfb|]. split; [exact Hr|]. split; [exact Lb|].
  left. split; [exact HL|]. split; [exact La|].
  intro n. rewrite g7_lk_cons2_rem. unfold upd. repeat g7_pd; auto.
Qed.

Section g7_lin_cases.
Definition g7_lg0 (g : typeEnv) (a b : name*name) := removeEntry a (removeEntry b g).
End g7_lin_cases.

Lemma g7_c_lcomL : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan lin io t) g -> In ((b1,b2),vis,s) g ->
  g7_P (((a1,a2),vis,Chan lin out t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       p1 (aOut a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) p2 pf1 ->
  g7_P (((a1,a2),vis,Chan lin inp t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       q1 (aIn a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) q2 pf2 ->
  g7_P g (dPar p1 q1) (aTau a1 a2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       (dPar p2 q2) pf.
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2 Hr Ha Hb IH1 IH2 Hnd Hn Hp.
  apply g7_nd_par in Hn as [Hn1 Hn2]. apply g7_sl_par in Hp as [Hp1 Hp2].
  destruct (g7_lin_core g a1 a2 b1 b2 s s1 t vis vis p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) Ha Hb IH1 IH2 Hn1 Hp1 Hn2 Hp2)
    as [H3 [ex [L [Ho [Hi [Hfl [HL Ht]]]]]]].
  split; [exact H3|]. destruct ex; [discriminate|]. simpl.
  exists (b1,b2), L. split; [exact (tComL _ _ _ _ _ _ _ _ Ho Hi)|exact Ht].
Qed.

Lemma g7_c_lcomR : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan lin io t) g -> In ((b1,b2),vis,s) g ->
  g7_P (((a1,a2),vis,Chan lin out t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       p1 (aOut a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) p2 pf1 ->
  g7_P (((a1,a2),vis,Chan lin inp t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       q1 (aIn a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) q2 pf2 ->
  g7_P g (dPar q1 p1) (aTau a1 a2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       (dPar q2 p2) pf.
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2 Hr Ha Hb IH1 IH2 Hnd Hn Hp.
  apply g7_nd_par in Hn as [Hn2 Hn1]. apply g7_sl_par in Hp as [Hp2 Hp1].
  destruct (g7_lin_core g a1 a2 b1 b2 s s1 t vis vis p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) Ha Hb IH1 IH2 Hn1 Hp1 Hn2 Hp2)
    as [H3 [ex [L [Ho [Hi [Hfl [HL Ht]]]]]]].
  split; [exact H3|]. destruct ex; [discriminate|]. simpl.
  exists (b1,b2), L. split; [exact (tComR _ _ _ _ _ _ _ _ Ho Hi)|exact Ht].
Qed.

Lemma g7_c_lclsL : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan lin io t) g -> In ((b1,b2),hid,s) g ->
  g7_P (((a1,a2),vis,Chan lin out t)::((b1,b2),hid,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       p1 (aOut a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) p2 pf1 ->
  g7_P (((a1,a2),vis,Chan lin inp t)::((b1,b2),ill,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       q1 (aIn a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) q2 pf2 ->
  g7_P g (dPar p1 q1) (aTau a1 a2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),hid,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       (dNu b1 b2 (dPar p2 q2)) pf.
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2 Hr Ha Hb IH1 IH2 Hnd Hn Hp.
  apply g7_nd_par in Hn as [Hn1 Hn2]. apply g7_sl_par in Hp as [Hp1 Hp2].
  destruct (g7_lin_core g a1 a2 b1 b2 s s1 t hid ill p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) Ha Hb IH1 IH2 Hn1 Hp1 Hn2 Hp2)
    as [H3 [ex [L [Ho [Hi [Hfl [HL Ht]]]]]]].
  split; [exact H3|]. destruct ex; [|discriminate]. simpl.
  exists (b1,b2), L. split; [exact (tClsL _ _ _ _ _ _ _ _ Ho Hi)|exact Ht].
Qed.

Lemma g7_c_lclsR : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan lin io t) g -> In ((b1,b2),hid,s) g ->
  g7_P (((a1,a2),vis,Chan lin out t)::((b1,b2),hid,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       p1 (aOut a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) p2 pf1 ->
  g7_P (((a1,a2),vis,Chan lin inp t)::((b1,b2),ill,s1)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       q1 (aIn a1 a2 b1 b2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),vis,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g)) q2 pf2 ->
  g7_P g (dPar q1 p1) (aTau a1 a2)
       (((a1,a2),vis,Chan lin empty t)::((b1,b2),hid,s)::removeEntry (a1,a2) (removeEntry (b1,b2) g))
       (dNu b1 b2 (dPar q2 p2)) pf.
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf pf1 pf2 Hr Ha Hb IH1 IH2 Hnd Hn Hp.
  apply g7_nd_par in Hn as [Hn2 Hn1]. apply g7_sl_par in Hp as [Hp2 Hp1].
  destruct (g7_lin_core g a1 a2 b1 b2 s s1 t hid ill p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) Ha Hb IH1 IH2 Hn1 Hp1 Hn2 Hp2)
    as [H3 [ex [L [Ho [Hi [Hfl [HL Ht]]]]]]].
  split; [exact H3|]. destruct ex; [|discriminate]. simpl.
  exists (b1,b2), L. split; [exact (tClsR _ _ _ _ _ _ _ _ Ho Hi)|exact Ht].
Qed.

Lemma g7_un_core : forall g a1 a2 b1 b2 s s1 t fb fb2 g3 p1 p2 q1 q2 pf1 pf2,
  nd g -> type_remove s t s1 -> fb <> ill -> fb2 <> hid -> (fb = vis -> fb2 = vis) ->
  In ((a1,a2),vis,Chan un io t) g -> In ((b1,b2),fb,s) g ->
  In ((a1,a2),vis,Chan un io t) g3 -> In ((b1,b2),vis,s) g3 ->
  g7_P g p1 (aOut a1 a2 b1 b2) (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) p2 pf1 ->
  g7_P (((b1,b2),fb2,s1) :: removeEntry (b1,b2) g) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 ->
  NoDup (secLabs p1) -> sl_pos p1 -> NoDup (secLabs q1) -> sl_pos q1 ->
  (In (b1,b2) (secLabs p1) -> ~ In (b1,b2) (secLabs q1)) ->
  nd g3 /\ exists ex L, outS ex p1 (a1,a2) (b1,b2) p2 /\ inS (max (domain g)) q1 (a1,a2) (b1,b2) q2 L /\
    (if ex then fb = hid else fb = vis) /\
    forall E3o, eqE (lk E3o) (upd (lk g3) (b1,b2) (Some (fb,s))) ->
      TauEff (max (domain g)) L (lk g) (a1,a2) (b1,b2) (lk E3o).
Proof.
  intros g a1 a2 b1 b2 s s1 t fb fb2 g3 p1 p2 q1 q2 pf1 pf2 Hnd Hr Hfb Hfb2 Hvv Ha Hb Ha3 Hb3 IH1 IH2 Hn1 Hs1 Hn2 Hs2 Hdis.
  pose proof (nd_In_lk g Hnd _ _ _ Ha) as La. pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lb.
  destruct (IH1 Hnd Hn1 Hs1) as [_ [ex [Hout Heffo]]].
  assert (Hab : (a1,a2) <> (b1,b2)) by (exact (proj1 Heffo)).
  assert (Hfl := g7_Eff_out_flag _ _ _ _ _ _ _ Heffo Lb).
  destruct (IH2 (g7_nd_cons_rem g (b1,b2) fb2 s1 Hnd) Hn2 Hs2) as [Hnd3 [L [Hin Heffi]]].
  assert (HM : max (domain (((b1,b2),fb2,s1) :: removeEntry (b1,b2) g)) = max (domain g)).
  { apply g7_max_cons1. congruence. }
  rewrite HM in Hin, Heffi.
  pose proof (nd_In_lk g3 Hnd3 _ _ _ Ha3) as La3.
  assert (Hcr := g7_lk_cons_rem (b1,b2) fb2 s1 g).
  assert (Heffi' : Eff_in (max (domain g)) L
     (upd (upd (lk g) (a1,a2) (Some (vis, Chan un io t))) (b1,b2) (Some (vis,s1))) (a1,a2) (b1,b2) (lk g3)).
  { destruct fb.
    - destruct ex; [|discriminate]. 
      pose proof (g7_outS_true_in _ _ _ _ _ Hout eq_refl) as Hin1. specialize (Hdis Hin1).
      eapply g7_Eff_in_flag; [exact Heffi| | |].
      + intros n Hn. rewrite Hcr. unfold upd. repeat g7_pd; try congruence; auto.
      + intros f t0 Hbt. rewrite Hcr, g7_upd_eq in Hbt. inversion Hbt; subst.
        exists vis. split; [|discriminate]. rewrite g7_upd_eq. reflexivity.
      + intros m Hm Heq. apply Hdis. rewrite <- Heq. eapply g7_inS_L; eauto.
    - exfalso; apply Hfb; auto.
    - specialize (Hvv eq_refl). subst fb2.
      eapply g7_Eff_in_ext; [|apply g7_eqE_refl|exact Heffi].
      intro n. rewrite Hcr. unfold upd. repeat g7_pd; try congruence; auto. }
  split; [exact Hnd3|].
  exists ex, L. split; [exact Hout|]. split; [exact Hin|]. split; [exact Hfl|].
  intros E3o HE. split; [exact Hab|].
  exists vis, fb, t, s, s1. split; [discriminate|]. split; [exact Hfb|]. split; [exact Hr|]. split; [exact Lb|].
  right. split; [exact La|]. exists (lk g3). split; [exact Heffi'|].
  eapply g7_eqE_trans; [exact HE|].
  intro n. unfold upd. repeat g7_pd; try congruence; auto.
Qed.

Lemma g7_hid_vis : hid = vis -> False.
Proof. discriminate. Qed.

Lemma g7_lk_vis_same : forall g3 b s, nd g3 -> In (b,vis,s) g3 -> eqE (lk g3) (upd (lk g3) b (Some (vis,s))).
Proof.
  intros g3 b s Hnd Hb. apply g7_eqE_sym. apply g7_upd_same. apply (nd_In_lk g3 Hnd _ _ _ Hb).
Qed.

Lemma g7_c_ucomL : forall g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan un io t) g -> In ((b1,b2),vis,s) g ->
  g7_P g p1 (aOut a1 a2 b1 b2) (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) p2 pf1 ->
  g7_P (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 ->
  In ((a1,a2),vis,Chan un io t) g3 -> In ((b1,b2),vis,s) g3 ->
  g7_P g (dPar p1 q1) (aTau a1 a2) g3 (dPar p2 q2) pf.
Proof.
  intros g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2 Hr Ha Hb IH1 IH2 Ha3 Hb3 Hnd Hn Hp.
  pose proof Hn as Hn0.
  apply g7_nd_par in Hn as [Hn1 Hn2]. apply g7_sl_par in Hp as [Hp1 Hp2].
  destruct (g7_un_core g a1 a2 b1 b2 s s1 t vis vis g3 p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) (fun _ => eq_refl) Ha Hb Ha3 Hb3 IH1 IH2 Hn1 Hp1 Hn2 Hp2
     (fun H1 H2 => g7_nodup_disj _ _ _ Hn0 H2 H1))
    as [H3 [ex [L [Ho [Hi [Hfl Ht]]]]]].
  split; [exact H3|]. destruct ex; [discriminate|]. cbv iota beta.
  exists (b1,b2), L. split; [exact (tComL _ _ _ _ _ _ _ _ Ho Hi)|].
  apply Ht. apply g7_lk_vis_same; auto.
Qed.

Lemma g7_c_ucomR : forall g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan un io t) g -> In ((b1,b2),vis,s) g ->
  g7_P g p1 (aOut a1 a2 b1 b2) (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) p2 pf1 ->
  g7_P (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 ->
  In ((a1,a2),vis,Chan un io t) g3 -> In ((b1,b2),vis,s) g3 ->
  g7_P g (dPar q1 p1) (aTau a1 a2) g3 (dPar q2 p2) pf.
Proof.
  intros g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2 Hr Ha Hb IH1 IH2 Ha3 Hb3 Hnd Hn Hp.
  pose proof Hn as Hn0.
  apply g7_nd_par in Hn as [Hn2 Hn1]. apply g7_sl_par in Hp as [Hp2 Hp1].
  destruct (g7_un_core g a1 a2 b1 b2 s s1 t vis vis g3 p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) (fun _ => eq_refl) Ha Hb Ha3 Hb3 IH1 IH2 Hn1 Hp1 Hn2 Hp2
     (fun H1 H2 => g7_nodup_disj _ _ _ Hn0 H1 H2))
    as [H3 [ex [L [Ho [Hi [Hfl Ht]]]]]].
  split; [exact H3|]. destruct ex; [discriminate|]. cbv iota beta.
  exists (b1,b2), L. split; [exact (tComR _ _ _ _ _ _ _ _ Ho Hi)|].
  apply Ht. apply g7_lk_vis_same; auto.
Qed.

Lemma g7_c_uclsL : forall g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan un io t) g -> In ((b1,b2),hid,s) g ->
  g7_P g p1 (aOut a1 a2 b1 b2) (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) p2 pf1 ->
  g7_P (((b1,b2),ill,s1) :: removeEntry (b1,b2) g) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 ->
  In ((a1,a2),vis,Chan un io t) g3 -> In ((b1,b2),vis,s) g3 ->
  g7_P g (dPar p1 q1) (aTau a1 a2) (((b1,b2),hid,s) :: removeEntry (b1,b2) g3) (dNu b1 b2 (dPar p2 q2)) pf.
Proof.
  intros g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2 Hr Ha Hb IH1 IH2 Ha3 Hb3 Hnd Hn Hp.
  pose proof Hn as Hn0.
  apply g7_nd_par in Hn as [Hn1 Hn2]. apply g7_sl_par in Hp as [Hp1 Hp2].
  destruct (g7_un_core g a1 a2 b1 b2 s s1 t hid ill g3 p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) (fun h => False_ind _ (g7_hid_vis h)) Ha Hb Ha3 Hb3 IH1 IH2 Hn1 Hp1 Hn2 Hp2
     (fun H1 H2 => g7_nodup_disj _ _ _ Hn0 H2 H1))
    as [H3 [ex [L [Ho [Hi [Hfl Ht]]]]]].
  split; [apply g7_nd_cons_rem; exact H3|]. destruct ex; [|discriminate]. cbv iota beta.
  exists (b1,b2), L. split; [exact (tClsL _ _ _ _ _ _ _ _ Ho Hi)|].
  apply Ht. apply g7_lk_cons_rem.
Qed.

Lemma g7_c_uclsR : forall g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2,
  type_remove s t s1 -> In ((a1,a2),vis,Chan un io t) g -> In ((b1,b2),hid,s) g ->
  g7_P g p1 (aOut a1 a2 b1 b2) (((b1,b2),vis,s1) :: removeEntry (b1,b2) g) p2 pf1 ->
  g7_P (((b1,b2),ill,s1) :: removeEntry (b1,b2) g) q1 (aIn a1 a2 b1 b2) g3 q2 pf2 ->
  In ((a1,a2),vis,Chan un io t) g3 -> In ((b1,b2),vis,s) g3 ->
  g7_P g (dPar q1 p1) (aTau a1 a2) (((b1,b2),hid,s) :: removeEntry (b1,b2) g3) (dNu b1 b2 (dPar q2 p2)) pf.
Proof.
  intros g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g pf pf1 pf2 Hr Ha Hb IH1 IH2 Ha3 Hb3 Hnd Hn Hp.
  pose proof Hn as Hn0.
  apply g7_nd_par in Hn as [Hn2 Hn1]. apply g7_sl_par in Hp as [Hp2 Hp1].
  destruct (g7_un_core g a1 a2 b1 b2 s s1 t hid ill g3 p1 p2 q1 q2 pf1 pf2 Hnd Hr
     ltac:(discriminate) ltac:(discriminate) (fun h => False_ind _ (g7_hid_vis h)) Ha Hb Ha3 Hb3 IH1 IH2 Hn1 Hp1 Hn2 Hp2
     (fun H1 H2 => g7_nodup_disj _ _ _ Hn0 H1 H2))
    as [H3 [ex [L [Ho [Hi [Hfl Ht]]]]]].
  split; [apply g7_nd_cons_rem; exact H3|]. destruct ex; [|discriminate]. cbv iota beta.
  exists (b1,b2), L. split; [exact (tClsR _ _ _ _ _ _ _ _ Ho Hi)|].
  apply Ht. apply g7_lk_cons_rem.
Qed.

Lemma g7_lk_cons1 : forall a f t r, lk ((a,f,t)::r) a = Some (f,t).
Proof. intros. rewrite g7_lk_cons. destruct (pdec a a); [reflexivity|congruence]. Qed.

Lemma g7_c_open : forall g p a1 a2 b1 b2 g' p' t pf pf1,
  In ((b1,b2),hid,t) g ->
  g7_P (((b1,b2),vis,t) :: removeEntry (b1,b2) g) p (aOut a1 a2 b1 b2) g' p' pf1 ->
  g7_P g (dNu b1 b2 p) (aOut a1 a2 b1 b2) g' p' pf.
Proof.
  intros g p a1 a2 b1 b2 g' p' t pf pf1 Hb IH Hnd Hn Hp.
  assert (Hn' : NoDup (secLabs p)) by (eapply NoDup_app_remove_r; exact Hn).
  destruct (IH (g7_nd_cons_rem g _ vis t Hnd) Hn' (g7_sl_nu _ _ _ Hp)) as [H1 [ex [Ho He]]].
  split; [exact H1|].
  pose proof (nd_In_lk g Hnd _ _ _ Hb) as Lg.
  assert (Hfl := g7_Eff_out_flag _ _ _ _ _ _ _ He (g7_lk_cons1 (b1,b2) vis t _)).
  destruct ex; [discriminate|]. cbv iota beta.
  exists true. split; [exact (oOpen _ _ _ _ _ Ho)|].
  eapply g7_Eff_out_open; [exact He|apply g7_lk_cons1|].
  intro n. unfold upd. destruct (pdec (b1,b2) n) as [<-|Hne]; [exact Lg|].
  rewrite g7_lk_cons. destruct (pdec (b1,b2) n); [congruence|].
  symmetry. apply lk_remove_neq; auto.
Qed.

Lemma g7_tauS_L : forall M p a b p' L, tauS M p a b p' L ->
  forall n, In n L -> In (fst n, snd n - M) (secLabs p).
Proof.
  intros M p a b p' L H. induction H; intros n Hn; simpl in *.
  - apply in_or_app. left. eapply g7_inS_L; eauto.
  - apply in_or_app. right. eapply g7_inS_L; eauto.
  - apply in_or_app. left. eapply g7_inS_L; eauto.
  - apply in_or_app. right. eapply g7_inS_L; eauto.
  - apply in_or_app. right. auto.
  - apply in_or_app. left. auto.
  - apply in_or_app. left. auto.
Qed.

Lemma g7_c_hide : forall g b1 b2 t p a h1 h2 h' h'' t' p' pf pf1,
  g7_P (h1 ++ ((b1,b2),vis,t)::h2) p a (h' ++ ((b1,b2),vis,t')::h'') p' pf1 ->
  notHidden b1 b2 a -> g = h1 ++ ((b1,b2),hid,t)::h2 ->
  g7_P g (dNu b1 b2 p) a (h' ++ ((b1,b2),hid,t')::h'') (dNu b1 b2 p') pf.
Proof.
  intros g b1 b2 t p a h1 h2 h' h'' t' p' pf pf1 IH Hnh Hg Hnd Hn Hp. subst g.
  assert (Hdom := g7_dom_mid h1 h2 (b1,b2) vis t hid t).
  assert (Hndp : nd (h1 ++ ((b1,b2),vis,t)::h2)) by (unfold nd; rewrite Hdom; exact Hnd).
  assert (Hn' : NoDup (secLabs p)) by (eapply NoDup_app_remove_r; exact Hn).
  assert (Hnc : ~ In (b1,b2) (secLabs p)).
  { intro H. eapply g7_nodup_disj; [exact Hn|exact H|left; reflexivity]. }
  destruct (IH Hndp Hn' (g7_sl_nu _ _ _ Hp)) as [H1 H2].
  assert (Hnd' : nd (h' ++ ((b1,b2),hid,t')::h'')).
  { unfold nd in *. rewrite <- (g7_dom_mid h' h'' (b1,b2) vis t' hid t'). exact H1. }
  split; [exact Hnd'|].
  assert (Lc : lk (h1 ++ ((b1,b2),vis,t)::h2) (b1,b2) = Some (vis,t)).
  { apply nd_In_lk; [exact Hndp|]. apply in_or_app. right. left. reflexivity. }
  assert (Lc' : lk (h' ++ ((b1,b2),vis,t')::h'') (b1,b2) = Some (vis,t')).
  { apply nd_In_lk; [exact H1|]. apply in_or_app. right. left. reflexivity. }
  pose proof (g7_lk_mid h1 h2 (b1,b2) vis t hid t Hndp) as Heq.
  pose proof (g7_lk_mid h' h'' (b1,b2) vis t' hid t' H1) as Heq'.
  rewrite Hdom in H2.
  destruct a as [a1 a2 c1 c2|a1 a2 c1 c2|a1 a2]; cbv iota beta in *.
  - destruct H2 as [L [Hi He]]. destruct Hnh as [Hna Hnb].
    exists L. split; [exact (iHide _ _ _ _ _ (b1,b2) _ Hi (not_eq_sym Hna) (not_eq_sym Hnb))|].
    pose proof (g7_Eff_in_c _ _ _ _ _ _ (b1,b2) _ He (not_eq_sym Hna) (not_eq_sym Hnb) Lc) as Hc.
    rewrite Lc' in Hc. inversion Hc; subst.
    eapply g7_Eff_in_hide; [exact He|exact (not_eq_sym Hna)|exact (not_eq_sym Hnb)|exact Lc| | exact Heq | exact Heq'].
    intros m Hm Heqm. apply Hnc. rewrite <- Heqm. eapply g7_inS_L; eauto.
  - destruct H2 as [ex [Ho He]]. destruct Hnh as [Hna Hnb].
    exists ex. split; [exact (oHide _ _ _ _ _ (b1,b2) Ho (not_eq_sym Hna) (not_eq_sym Hnb))|].
    pose proof (g7_Eff_out_c _ _ _ _ _ (b1,b2) _ He (not_eq_sym Hna) (not_eq_sym Hnb) Lc) as Hc.
    rewrite Lc' in Hc. inversion Hc; subst.
    eapply g7_Eff_out_hide; [exact He|exact (not_eq_sym Hna)|exact (not_eq_sym Hnb)|exact Lc| exact Heq | exact Heq'].
  - destruct H2 as [b [L [Ht He]]].
    exists b, L. split; [exact (tHide _ _ _ _ _ (b1,b2) _ Ht)|].
    eapply g7_TauEff_hide; [exact He|exact Lc|exact Lc'| | exact Heq | exact Heq'].
    intros m Hm Heqm. apply Hnc. rewrite <- Heqm. eapply g7_tauS_L; eauto.
Qed.

Lemma g7_main : forall g p a g' p' pf, lts g p a g' p' pf -> g7_P g p a g' p' pf.
Proof.
  intros g p a g' p' pf H. induction H.
  - eapply g7_c_parL; eauto.
  - eapply g7_c_lOut; eauto.
  - eapply g7_c_uOut; eauto.
  - eapply g7_c_lIn; eauto.
  - eapply g7_c_uIn; eauto.
  - eapply g7_c_uRin; eauto.
  - eapply g7_c_lcomL; eauto.
  - eapply g7_c_lclsL; eauto.
  - eapply g7_c_ucomL; eauto.
  - eapply g7_c_uclsL; eauto.
  - eapply g7_c_open; eauto.
  - eapply g7_c_hide; eauto.
  - eapply g7_c_parR; eauto.
  - eapply g7_c_lcomR; eauto.
  - eapply g7_c_lclsR; eauto.
  - eapply g7_c_ucomR; eauto.
  - eapply g7_c_uclsR; eauto.
Qed.

Theorem lts_shape : forall E p a E' p' pf, lts E p a E' p' pf ->
  nd E -> NoDup (secLabs p) -> sl_pos p ->
  nd E' /\
  match a with
  | aOut a1 a2 b1 b2 => exists ex, outS ex p (a1,a2) (b1,b2) p' /\
        Eff_out ex (lk E) (a1,a2) (b1,b2) (lk E')
  | aIn a1 a2 b1 b2 => exists L, inS (pi_syntax.max (domain E)) p (a1,a2) (b1,b2) p' L /\
        Eff_in (pi_syntax.max (domain E)) L (lk E) (a1,a2) (b1,b2) (lk E')
  | aTau a1 a2 => exists b L, tauS (pi_syntax.max (domain E)) p (a1,a2) b p' L /\
        TauEff (pi_syntax.max (domain E)) L (lk E) (a1,a2) b (lk E')
  end.
Proof.
  intros E p a E' p' pf H. exact (g7_main E p a E' p' pf H).
Qed.

(* ===== G6 ===== *)

(* ================= pol / type algebra ================= *)
Lemma g6_pp_comm : forall p q r, pol_plus p q r -> pol_plus q p r.
Proof. intros p q r H; inversion H; subst; constructor. Qed.

Lemma g6_cup_comm : forall p q, pol_cup p q = pol_cup q p.
Proof. intros p q; destruct p, q; reflexivity. Qed.

Lemma g6_pp_assoc : forall pt r p q ps q', pol_plus pt r p -> pol_plus p q ps -> pol_plus q pt q' -> pol_plus r q' ps.
Proof.
  intros pt r p q ps q' H1 H2 H3.
  destruct pt, r, q; inversion H1; subst; inversion H2; subst; inversion H3; subst; constructor.
Qed.

Lemma g6_pp_exists : forall pt r p q ps, pol_plus pt r p -> pol_plus p q ps ->
  exists x, pol_plus r q x /\ pol_plus pt x ps.
Proof.
  intros pt r p q ps H1 H2.
  destruct pt, r, q; inversion H1; subst; inversion H2; subst;
    eexists; split; constructor.
Qed.

Lemma g6_pp_exists2 : forall pt r p q ps, pol_plus pt r p -> pol_plus p q ps ->
  exists q', pol_plus q pt q'.
Proof.
  intros pt r p q ps H1 H2.
  destruct pt, r, q; inversion H1; subst; inversion H2; subst;
    eexists; constructor.
Qed.

Lemma g6_ts_pp : forall m pt x p' u, pol_plus pt x p' -> type_sub (Chan m pt u) (Chan m p' u).
Proof.
  intros m pt x p' u H; inversion H; subst; constructor.
Qed.

Lemma g6_type_plus_comm : forall x y z, type_plus x y z -> type_plus y x z.
Proof.
  intros x y z H; inversion H; subst.
  - constructor.
  - constructor; apply g6_pp_comm; auto.
  - rewrite g6_cup_comm. constructor.
Qed.

Inductive g6_tcb : piType -> piType -> piType -> Prop :=
  | g6_tcLin : forall p q p' u, pol_plus p q p' -> g6_tcb (Chan lin p u) (Chan lin q u) (Chan lin p' u)
  | g6_tcUn : forall p u, g6_tcb (Chan un p u) (Chan un p u) (Chan un p u)
  | g6_tcTop : g6_tcb Top Top Top.

Lemma g6_comb_inv : forall f g f' T1 T2 T3,
  comb (Some (f,T1)) (Some (g,T2)) (Some (f',T3)) <-> flag_plus f g f' /\ g6_tcb T1 T2 T3.
Proof.
  intros; split.
  - intro H; inversion H; subst; split.
    all: try assumption.
    all: constructor; auto.
  - intros [H1 H2]; inversion H2; subst; econstructor; eauto.
Qed.

Lemma g6_A_core : forall T1 T2 T3 t t2, g6_tcb T1 T2 T3 -> type_remove T1 t t2 ->
  exists s1, type_remove T3 t s1 /\ g6_tcb t2 T2 s1.
Proof.
  intros T1 T2 T3 t t2 Hc [Hs [Hp Hu]].
  inversion Hc; subst.
  - inversion Hp; subst.
    match goal with H1 : pol_plus _ _ _, H2 : pol_plus _ _ _ |- _ =>
      destruct (g6_pp_exists _ _ _ _ _ H1 H2) as [x [Hx1 Hx2]] end.
    exists (Chan lin x u). split; [|constructor; auto].
    split; [|split; [constructor; auto|]].
    + eapply g6_ts_pp; eauto.
    + intros [? [? ?]]; discriminate.
  - exists (Chan un p u). split; [|].
    + split; [exact Hs|split; [|auto]].
      rewrite Hu in Hp; auto. exists p, u; reflexivity.
    + rewrite Hu; [constructor|]. exists p, u; reflexivity.
  - inversion Hp; subst. exists Top. split; [|constructor].
    split; [exact Hs|split; [exact Hp|]].
    intros [? [? ?]]; discriminate.
Qed.

Lemma g6_A1 : forall T1 T2 T3 t t2 t2', g6_tcb T1 T2 T3 -> type_remove T1 t t2 ->
  type_plus T2 t t2' -> g6_tcb t2 t2' T3.
Proof.
  intros T1 T2 T3 t t2 t2' Hc [Hs [Hp Hu]] Hq.
  inversion Hc; subst.
  - inversion Hp; subst. inversion Hq; subst.
    constructor.
    match goal with H1 : pol_plus _ _ _, H2 : pol_plus _ _ _, H3 : pol_plus _ _ _ |- _ =>
      eapply g6_pp_assoc; [exact H1 | exact H | exact H3] end.
  - inversion Hp; subst. inversion Hq; subst.
    assert (E : pol_cup p1 p2 = p2).
    { symmetry. injection (Hu ltac:(do 2 eexists; reflexivity)); auto. }
    rewrite E. rewrite g6_cup_comm, E. constructor.
  - inversion Hp; subst. inversion Hq; subst. constructor.
Qed.

Lemma g6_A3 : forall T1 T2 T3 t t2, g6_tcb T1 T2 T3 -> type_remove T1 t t2 ->
  exists t2', type_plus T2 t t2'.
Proof.
  intros T1 T2 T3 t t2 Hc [Hs [Hp Hu]].
  inversion Hc; subst.
  - inversion Hp; subst.
    match goal with H1 : pol_plus _ _ _, H2 : pol_plus _ _ _ |- _ =>
      destruct (g6_pp_exists2 _ _ _ _ _ H1 H2) as [q' Hq] end.
    exists (Chan lin q' u); constructor; auto.
  - inversion Hp; subst. eexists; constructor.
  - inversion Hp; subst. eexists; constructor.
Qed.

Lemma g6_lin_a : forall pa q p' t t1 ta,
  type_remove (Chan lin pa t) (Chan lin out t) t1 ->
  type_remove (Chan lin q t) (Chan lin inp t) ta -> pol_plus pa q p' ->
  pa = out /\ q = inp /\ p' = io /\ t1 = Chan lin empty t /\ ta = Chan lin empty t.
Proof.
  intros pa q p' t t1 ta [S1 [P1 _]] [S2 [P2 _]] Hp.
  inversion P1; subst; inversion P2; subst.
  inversion S1; subst; inversion S2; subst;
  inversion Hp; subst; auto; try discriminate.
  inversion H2; inversion H3; subst; auto.
Qed.

(* ================= environment helpers ================= *)
Lemma g6_upd_eq : forall e n v, upd e n v n = v.
Proof. intros; unfold upd; destruct (pdec n n); [reflexivity | congruence]. Qed.
Lemma g6_upd_ne : forall e n m v, n <> m -> upd e n v m = e m.
Proof. intros; unfold upd; destruct (pdec n m); [congruence | reflexivity]. Qed.

Lemma g6_upd_flag : forall e k T n f t, f <> vis -> upd e k (Some (vis,T)) n = Some (f,t) ->
  k <> n /\ e n = Some (f,t).
Proof.
  intros e k T n f t Hf H. unfold upd in H. destruct (pdec k n).
  - inversion H; congruence.
  - split; auto.
Qed.

Lemma g6_fp_vis : forall g f', flag_plus vis g f' -> g = vis /\ f' = vis.
Proof. intros g f' H; inversion H; auto. Qed.
Lemma g6_fp_hid : forall g f', flag_plus hid g f' -> g = ill /\ f' = hid.
Proof. intros g f' H; inversion H; auto. Qed.
Lemma g6_fp_hid_r : forall f f', flag_plus f hid f' -> f = ill /\ f' = hid.
Proof. intros f f' H; inversion H; auto. Qed.
Lemma g6_fp_ill : forall f g, flag_plus f g ill -> f = ill /\ g = ill.
Proof. intros f g H; inversion H; auto. Qed.
Lemma g6_fp_nill : forall f g f', flag_plus f g f' -> f <> ill -> f' <> ill.
Proof. intros f g f' H H1 H2; subst; apply g6_fp_ill in H; destruct H; auto. Qed.
Lemma g6_fp_vis_l : forall f g, flag_plus f g vis -> f = vis /\ g = vis.
Proof. intros f g H; inversion H; auto. Qed.

(* ill entries are okt *)
Lemma g6_ill_okt : forall e p, TC e p -> forall n t, e n = Some (ill,t) -> okt t.
Proof.
  intros e p H. induction H; intros m s Hm.
  - eapply H; eauto.
  - apply (IHTC m s); unfold upd. destruct (pdec n m); [subst; congruence | exact Hm].
  - specialize (H m). rewrite Hm in H. inversion H; subst;
    match goal with Hf : flag_plus _ _ ill |- _ => destruct (g6_fp_ill _ _ Hf) as [? ?]; subst end.
    + pose proof (IHTC1 m _ (eq_sym H2)) as O1. pose proof (IHTC2 m _ (eq_sym H3)) as O2.
      simpl in *. subst. inversion H7; reflexivity.
    + simpl; auto.
    + simpl; auto.
  - apply (IHTC m s); unfold upd. destruct (pdec u m); [subst; congruence|].
    destruct (pdec v m); [subst; congruence|]. exact Hm.
  - apply (IHTC m s); unfold upd. destruct (pdec v m); [subst; congruence|]. exact Hm.
  - apply (IHTC m s); unfold upd. destruct (pdec u m); [subst; congruence|].
    destruct (pdec x m); [match goal with F : freshE _ _ |- _ => destruct F as [F0 _]; subst; congruence end|]. exact Hm.
  - apply (IHTC m s); unfold upd. destruct (pdec x m); [match goal with F : freshE _ _ |- _ => destruct F as [F0 _]; subst; congruence end|]. exact Hm.
  - apply (IHTC m s); unfold upd. destruct (pdec x m); [match goal with F : freshE _ _ |- _ => destruct F as [F0 _]; subst; congruence end|]. exact Hm.
Qed.

(* secLabs entries are hidden *)
Lemma g6_sec_hid : forall e p, TC e p -> forall z, In z (secLabs p) -> exists t, e z = Some (hid,t).
Proof.
  intros e p H. induction H; intros z Hx; simpl in Hx.
  - destruct Hx.
  - apply in_app_iff in Hx. destruct Hx as [Hx|[Hx|[]]].
    + destruct (IHTC z Hx) as [w Hw]. apply g6_upd_flag in Hw as [? ?]; [eauto | discriminate].
    + destruct n as [n1 n2]. simpl in Hx. subst. eauto.
  - apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
    + destruct (IHTC2 z Hx) as [w Hw]. specialize (H z). rewrite Hw in H. inversion H; subst;
        match goal with Hf : flag_plus _ hid _ |- _ => destruct (g6_fp_hid_r _ _ Hf) as [? ?]; subst end; eauto.
    + destruct (IHTC1 z Hx) as [w Hw]. specialize (H z). rewrite Hw in H. inversion H; subst;
        match goal with Hf : flag_plus hid _ _ |- _ => destruct (g6_fp_hid _ _ Hf) as [? ?]; subst end; eauto.
  - destruct (IHTC z Hx) as [w Hw].
    apply g6_upd_flag in Hw as [? Hw]; [|discriminate]. apply g6_upd_flag in Hw as [? ?]; [eauto|discriminate].
  - destruct (IHTC z Hx) as [w Hw].
    apply g6_upd_flag in Hw as [? ?]; [eauto|discriminate].
  - destruct (IHTC z Hx) as [w Hw].
    apply g6_upd_flag in Hw as [? Hw]; [|discriminate]. apply g6_upd_flag in Hw as [? ?]; [eauto|discriminate].
  - destruct (IHTC z Hx) as [w Hw].
    apply g6_upd_flag in Hw as [? ?]; [eauto|discriminate].
  - destruct (IHTC z Hx) as [w Hw].
    apply g6_upd_flag in Hw as [? ?]; [eauto|discriminate].
Qed.

(* ================= secLabs / L-shape ================= *)
Definition g6_Lsh (M : nat) (L : list (name*name)) (p : dproc) :=
  forall n, In n L -> exists h i, n = (h, i+M) /\ In (h,i) (secLabs p).

Definition g6_Lok (M : nat) (L : list (name*name)) (a b : name*name) :=
  forall n, In n L -> (fst n, snd n - M) <> a /\ (fst n, snd n - M) <> b.

Lemma g6_secLabs_pmap : forall p z1 z2 v1 v2, secLabs (pmap p z1 z2 v1 v2) = secLabs p.
Proof.
  induction p; intros; simpl; auto.
  - rewrite IHp1, IHp2; auto.
  - rewrite IHp; auto.
Qed.

Lemma g6_secLabs_relabel : forall q M m, In m (secLabs (relabel q M)) ->
  exists h i, m = (h, i+M) /\ In (h,i) (secLabs q).
Proof.
  induction q; intros M m Hn; simpl in *; auto.
  - destruct Hn.
  - apply in_app_iff in Hn as [Hn|Hn].
    + destruct (IHq2 _ _ Hn) as [h [i [? ?]]]; exists h, i; split; auto; apply in_app_iff; auto.
    + destruct (IHq1 _ _ Hn) as [h [i [? ?]]]; exists h, i; split; auto; apply in_app_iff; auto.
  - rewrite g6_secLabs_pmap in Hn. apply in_app_iff in Hn as [Hn|[Hn|[]]].
    + destruct (IHq _ _ Hn) as [h [i [? ?]]]; exists h, i; split; auto; apply in_app_iff; auto.
    + subst. eexists _, _. split; [reflexivity|]. apply in_app_iff; right; left; auto.
Qed.

Lemma g6_inS_Lsh : forall M p a b p' L, inS M p a b p' L -> g6_Lsh M L p.
Proof.
  intros M p a b p' L H. induction H; intros n Hn; simpl in *.
  - destruct Hn.
  - destruct (g6_secLabs_relabel _ _ _ Hn) as [h [i [? ?]]]. exists h, i; auto.
  - destruct (IHinS _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (IHinS _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (IHinS _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
Qed.

Lemma g6_tauS_Lsh : forall M p a b p' L, tauS M p a b p' L -> g6_Lsh M L p.
Proof.
  intros M p a b p' L H. induction H; intros n Hn; simpl in *.
  - destruct (g6_inS_Lsh _ _ _ _ _ _ H0 _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (g6_inS_Lsh _ _ _ _ _ _ H0 _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (g6_inS_Lsh _ _ _ _ _ _ H0 _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (g6_inS_Lsh _ _ _ _ _ _ H0 _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (IHtauS _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (IHtauS _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
  - destruct (IHtauS _ Hn) as [h [i [? ?]]]. exists h, i; split; auto; apply in_app_iff; auto.
Qed.

Lemma g6_Lsh_sub : forall M L p q, g6_Lsh M L p -> (forall x, In x (secLabs p) -> In x (secLabs q)) -> g6_Lsh M L q.
Proof.
  intros M L p q H Hs n Hn. destruct (H n Hn) as [h [i [? ?]]]. exists h, i; auto.
Qed.

Lemma g6_sl_pos_sub : forall p q, sl_pos q -> (forall x, In x (secLabs p) -> In x (secLabs q)) -> sl_pos p.
Proof.
  unfold sl_pos, pos. intros p q H Hs x1 x2 Hx. apply (H x1 x2). apply Hs; auto.
Qed.

(* ================= post (new entries of replication) ================= *)
Definition g6_post (M : nat) (L : list (name*name)) (e : Env) : Env :=
  fun n => match nwE e L M n with Some v => Some v | None => e n end.

Definition g6_dflt (o : option Ent) : option Ent :=
  match o with Some v => Some v | None => Some (ill, Top) end.

Lemma g6_nwE_Some : forall e L M n v, e n = Some v -> nwE e L M n = None.
Proof.
  intros; unfold nwE. destruct (in_dec pdec n L); auto. rewrite H; auto.
Qed.

Lemma g6_post_Some : forall M L e n v, e n = Some v -> g6_post M L e n = Some v.
Proof.
  intros. unfold g6_post. rewrite (g6_nwE_Some _ _ _ _ _ H). auto.
Qed.

Lemma g6_post_nil : forall M e n, g6_post M nil e n = e n.
Proof. intros. unfold g6_post, nwE. simpl. reflexivity. Qed.

Lemma g6_comb_dflt : forall x y z, comb x y z -> comb (g6_dflt x) (g6_dflt y) (g6_dflt z).
Proof.
  intros x y z H; inversion H; subst; simpl; try (constructor; auto; fail).
  constructor; constructor.
Qed.

Lemma g6_comb_none : forall x y z, comb x y z -> (x = None <-> z = None) /\ (y = None <-> z = None).
Proof.
  intros x y z H; inversion H; subst; split; split; intro; auto; discriminate.
Qed.

Lemma g6_nwE_eq : forall e L M n, nwE e L M n =
  if in_dec pdec n L then (match e n with None => g6_dflt (e (fst n, snd n - M)) | Some _ => None end) else None.
Proof.
  intros e L M n. unfold nwE. destruct (in_dec pdec n L); auto.
  destruct (e n); auto. destruct (e (fst n, snd n - M)); reflexivity.
Qed.

Lemma g6_post_spl : forall M L e1 e2 e, splE e1 e2 e -> splE (g6_post M L e1) (g6_post M L e2) (g6_post M L e).
Proof.
  intros M L e1 e2 e S n. unfold g6_post.
  pose proof (S n) as Sn.
  rewrite !g6_nwE_eq. destruct (in_dec pdec n L); [|exact Sn].
  destruct (g6_comb_none _ _ _ Sn) as [[H1 H1'] [H2 H2']].
  destruct (e n) as [v|] eqn:En.
  - destruct (e1 n) as [v1|] eqn:En1; [|exfalso; pose proof (H1 eq_refl); congruence].
    destruct (e2 n) as [v2|] eqn:En2; [|exfalso; pose proof (H2 eq_refl); congruence].
    exact Sn.
  - rewrite (H1' eq_refl), (H2' eq_refl).
    assert (Hd : forall x, match g6_dflt x with Some v => Some v | None => None end = g6_dflt x) by (intros [|]; reflexivity).
    rewrite !Hd. apply g6_comb_dflt. apply S.
Qed.

Lemma g6_post_agree : forall M L e e' n, e n = e' n ->
  (In n L -> e (fst n, snd n - M) = e' (fst n, snd n - M)) -> g6_post M L e n = g6_post M L e' n.
Proof.
  intros M L e e' n H1 H2. unfold g6_post. rewrite !g6_nwE_eq. destruct (in_dec pdec n L).
  - rewrite H1, (H2 i). reflexivity.
  - auto.
Qed.

(* Raise of the sibling *)
Lemma g6_Raise_post : forall M L e r, TC e r -> bndE M e ->
  (forall n, In n L -> exists h i, n = (h, i+M) /\ i > 0 /\ exists T, e (h,i) = Some (ill,T)) ->
  Raise e (g6_post M L e).
Proof.
  intros M L e r Hr Hb Hl n. unfold g6_post. rewrite g6_nwE_eq.
  destruct (in_dec pdec n L) as [Hin|Hin].
  - destruct (e n) as [[f t]|] eqn:En.
    + split; auto.
    + destruct (Hl n Hin) as [h [i [Hn [Hi [T HT]]]]]. subst n. simpl.
      replace (i + M - M) with i by lia. rewrite HT. simpl.
      repeat split; auto.
      * eapply g6_ill_okt; eauto.
      * intros k Hk. specialize (Hb k Hk). lia.
  - destruct (e n) as [[f t]|] eqn:En; auto.
Qed.

Lemma g6_nwE_agree : forall M L e e' n, e n = e' n ->
  (In n L -> e (fst n, snd n - M) = e' (fst n, snd n - M)) -> nwE e L M n = nwE e' L M n.
Proof.
  intros M L e e' n H1 H2. rewrite !g6_nwE_eq. destruct (in_dec pdec n L).
  - rewrite H1, (H2 i). reflexivity.
  - auto.
Qed.

(* ================= g6_TE ================= *)
Definition g6_TE (M : nat) (L : list (name*name)) (e : Env) (a b : name*name) (e' : Env) : Prop :=
  a <> b /\
  exists fa fb t s s1, fa <> ill /\ fb <> ill /\ type_remove s t s1 /\
    e b = Some (fb, s) /\
    ( (L = nil /\ e a = Some (fa, Chan lin io t) /\
        eqE e' (upd e a (Some (fa, Chan lin empty t))))
    \/ (e a = Some (fa, Chan un io t) /\ eqE e' (g6_post M L e))).

Lemma g6_TE_TauEff : forall M L e a b e', g6_Lok M L a b -> g6_TE M L e a b e' -> TauEff M L e a b e'.
Proof.
  intros M L e a b e' Hlok [Hab (fa & fb & t & s & s1 & Hfa & Hfb & Hr & Hb & H)].
  split; [exact Hab|]. exists fa, fb, t, s, s1. refine (conj Hfa (conj Hfb (conj Hr (conj Hb _)))).
  destruct H as [H | [Ha He]]; [left; exact H | right].
  split; [exact Ha|].
  set (E := upd (upd e a (Some (vis, Chan un io t))) b (Some (vis, s1))).
  assert (HEa : E a = Some (vis, Chan un io t)).
  { unfold E. rewrite g6_upd_ne by (apply not_eq_sym; exact Hab). apply g6_upd_eq. }
  assert (HEb : E b = Some (vis, s1)).
  { unfold E. apply g6_upd_eq. }
  assert (HEn : forall n, n <> a -> n <> b -> E n = e n).
  { intros n H1 H2. unfold E. rewrite g6_upd_ne by (intro; apply H2; auto).
    rewrite g6_upd_ne by (intro; apply H1; auto). reflexivity. }
  exists (fun n => match nwE E L M n with Some v => Some v | None => upd E b (Some (vis, s)) n end).
  split.
  - split; [exact Hab|]. right.
    exists io, t, s1, s, vis. 
    refine (conj (or_intror eq_refl) (conj _ (conj HEa (conj HEb (conj _ _))))).
    + discriminate.
    + destruct Hr as [_ [Hp _]]. apply g6_type_plus_comm; auto.
    + intro n. reflexivity.
  - intro n. rewrite He. unfold g6_post. cbv beta.
    destruct (pdec a n) as [<-|Hna].
    + rewrite g6_upd_eq. rewrite (g6_nwE_Some e L M a _ Ha). exact Ha.
    + rewrite g6_upd_ne by exact Hna.
      destruct (pdec b n) as [<-|Hnb].
      * rewrite g6_upd_eq. rewrite (g6_nwE_Some e L M b _ Hb). exact Hb.
      * rewrite g6_upd_ne by exact Hnb.
        rewrite g6_upd_ne by exact Hnb. 
        rewrite (g6_nwE_agree M L E e n).
        -- destruct (nwE e L M n); auto. unfold E. rewrite g6_upd_ne by exact Hnb.
           rewrite g6_upd_ne by exact Hna. reflexivity.
        -- apply HEn; [intro; apply Hna; auto | intro; apply Hnb; auto].
        -- intro Hin. destruct (Hlok n Hin) as [H1 H2]. apply HEn; auto.
Qed.

(* ================= split helpers ================= *)
Lemma g6_fp_comm : forall f g h, flag_plus f g h -> flag_plus g f h.
Proof. intros f g h H; inversion H; constructor. Qed.

Lemma g6_comb_comm : forall x y z, comb x y z -> comb y x z.
Proof.
  intros x y z H; inversion H; subst; econstructor; eauto using g6_fp_comm, g6_pp_comm.
Qed.

Lemma g6_spl_comm : forall e1 e2 e, splE e1 e2 e -> splE e2 e1 e.
Proof. intros e1 e2 e S n. apply g6_comb_comm, S. Qed.

Lemma g6_spl_some : forall e1 e2 e n f T, splE e1 e2 e -> e1 n = Some (f,T) ->
  exists g T2 f' T3, e2 n = Some (g,T2) /\ e n = Some (f',T3) /\ flag_plus f g f' /\ g6_tcb T T2 T3.
Proof.
  intros e1 e2 e n f T S H. pose proof (S n) as Sn. rewrite H in Sn.
  destruct (e2 n) as [y|] eqn:E2; destruct (e n) as [z|] eqn:E3; try (inversion Sn; fail).
  inversion Sn; subst.
  all: eexists _,_,_,_; split; [reflexivity|]; split; [reflexivity|]; split; [assumption|].
  all: first [apply g6_tcLin; assumption | apply g6_tcUn | apply g6_tcTop].
Qed.

Lemma g6_spl_bnd : forall M e1 e2 e, splE e1 e2 e -> bndE M e -> bndE M e1 /\ bndE M e2.
Proof.
  intros M e1 e2 e S B; split; intros k Hk; apply B; intro H;
    destruct (g6_comb_none _ _ _ (S k)) as [[A1 A2] [B1 B2]]; apply Hk; auto.
Qed.

Lemma g6_Eff_out_flags : forall ex e a b e', Eff_out ex e a b e' ->
  a <> b /\ exists ta fb tb, e a = Some (vis, ta) /\ e b = Some (fb, tb) /\ (if ex then fb = hid else fb = vis).
Proof.
  intros ex e a b e' [Hab H]. split; auto.
  destruct H as [(pa & t & t1 & t' & t2 & f & Hf & Ha & _ & Hb & _) | (pa & t & t' & t2 & f & _ & Hf & Ha & Hb & _)].
  - exists (Chan lin pa t), f, t'; auto.
  - exists (Chan un pa t), f, t'; auto.
Qed.

Lemma g6_comm_Lok : forall M ex e1 e2 e p1 q1 p2 q2 a b L, splE e1 e2 e -> TC e1 p1 -> TC e2 q1 ->
  outS ex p1 a b p2 -> inS M q1 a b q2 L -> g6_Lok M L a b.
Proof.
  intros M ex e1 e2 e p1 q1 p2 q2 a b L S T1 T2 Ho Hi.
  destruct (Out_t _ _ _ _ _ Ho _ T1) as [e1' [Hef _]].
  destruct (g6_Eff_out_flags _ _ _ _ _ Hef) as [Hab [ta [fb [tb [Ha [Hb Hf]]]]]].
  destruct (g6_spl_some _ _ _ _ _ _ S Ha) as [ga [Ta2 [fa' [Ta3 [Ha2 [_ [Hfa _]]]]]]].
  destruct (g6_spl_some _ _ _ _ _ _ S Hb) as [gb [Tb2 [fb' [Tb3 [Hb2 [_ [Hfb _]]]]]]].
  apply g6_fp_vis in Hfa as [? ?]; subst ga.
  assert (Hgb : gb <> hid).
  { destruct ex; subst fb; [apply g6_fp_hid in Hfb as [? ?]; subst; discriminate | apply g6_fp_vis in Hfb as [? ?]; subst; discriminate]. }
  intros n Hn. destruct (g6_inS_Lsh _ _ _ _ _ _ Hi n Hn) as [h [i [Hn' Hin]]]. subst n. simpl.
  replace (i + M - M) with i by lia.
  destruct (g6_sec_hid _ _ T2 _ Hin) as [t Ht].
  split; intro Heq.
  - rewrite <- Heq in Ha2. rewrite Ha2 in Ht. inversion Ht.
  - rewrite <- Heq in Hb2. rewrite Hb2 in Ht. inversion Ht; subst. apply Hgb; reflexivity.
Qed.

Lemma g6_TC_par_inv : forall e p q, TC e (dPar p q) -> exists e1 e2, splE e1 e2 e /\ TC e1 p /\ TC e2 q.
Proof. intros e p q H; inversion H; subst; eauto. Qed.

Lemma g6_TC_nu_inv : forall e c1 c2 p, TC e (dNu c1 c2 p) ->
  exists t, e (c1,c2) = Some (hid,t) /\ TC (upd e (c1,c2) (Some (vis,t))) p.
Proof.
  intros e c1 c2 p H; inversion H; subst. destruct n as [n1 n2]; simpl in *. exists t. split; auto.
Qed.

Lemma g6_TC_par_comm : forall e p q, TC e (dPar p q) -> TC e (dPar q p).
Proof.
  intros e p q H. destruct (g6_TC_par_inv _ _ _ H) as [e1 [e2 [S [T1 T2]]]].
  eapply TC_par; [apply g6_spl_comm; exact S | exact T2 | exact T1].
Qed.

Lemma g6_tau_Lok : forall M p a b p' L, tauS M p a b p' L -> forall e, TC e p -> g6_Lok M L a b.
Proof.
  intros M p a b p' L H. induction H; intros e Te.
  - destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]]. eapply g6_comm_Lok; eauto.
  - destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]].
    apply g6_spl_comm in S. eapply g6_comm_Lok; eauto.
  - destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]]. eapply g6_comm_Lok; eauto.
  - destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]].
    apply g6_spl_comm in S. eapply g6_comm_Lok; eauto.
  - destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]]. eapply IHtauS; eauto.
  - destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]]. eapply IHtauS; eauto.
  - destruct (g6_TC_nu_inv _ _ _ _ Te) as [t [Hc Tc]]. eapply IHtauS; eauto.
Qed.

Lemma g6_bnd_upd : forall M e a x, bndE M e -> e a <> None -> bndE M (upd e a (Some x)).
Proof.
  intros M e a x B Ha k Hk. unfold upd in Hk. destruct (pdec a k).
  - subst. apply B; auto.
  - apply B; auto.
Qed.

Lemma g6_bnd_eqE : forall M e e', bndE M e -> eqE e e' -> bndE M e'.
Proof. intros M e e' B H k Hk. apply B. rewrite H; auto. Qed.

Lemma g6_spl_hid2 : forall e1 e2 e m t, splE e1 e2 e -> e2 m = Some (hid,t) -> exists T, e1 m = Some (ill,T).
Proof.
  intros e1 e2 e m t S H. destruct (g6_spl_some _ _ _ _ _ _ (g6_spl_comm _ _ _ S) H) as [g [T2 [f' [T3 [H1 [_ [Hf _]]]]]]].
  apply g6_fp_hid in Hf as [? ?]; subst. eauto.
Qed.

Lemma g6_core_b : forall e1 e2 e b fo t' t t2, splE e1 e2 e -> e1 b = Some (fo,t') -> (fo = vis \/ fo = hid) ->
  type_remove t' t t2 ->
  exists g T2 f' T3, e2 b = Some (g,T2) /\ e b = Some (f',T3) /\ flag_plus fo g f' /\ g6_tcb t' T2 T3 /\
    g <> hid /\ f' <> ill /\ (fo = vis -> f' = vis) /\ (fo = hid -> f' = hid) /\
    (exists t2', type_plus T2 t t2') /\ exists s1, type_remove T3 t s1.
Proof.
  intros e1 e2 e b fo t' t t2 S H Hfo Hr.
  destruct (g6_spl_some _ _ _ _ _ _ S H) as [g [T2 [f' [T3 [H2 [H3 [Hf Hc]]]]]]].
  exists g, T2, f', T3. repeat (split; [assumption|]).
  destruct Hfo; subst fo.
  - apply g6_fp_vis in Hf as [? ?]; subst. 
    repeat split; try discriminate; auto.
    + eapply g6_A3; eauto.
    + destruct (g6_A_core _ _ _ _ _ Hc Hr) as [s1 [? ?]]; eauto.
  - apply g6_fp_hid in Hf as [? ?]; subst.
    repeat split; try discriminate; auto.
    + eapply g6_A3; eauto.
    + destruct (g6_A_core _ _ _ _ _ Hc Hr) as [s1 [? ?]]; eauto.
Qed.

Ltac g6s :=
  repeat (first [ rewrite g6_upd_eq
                | rewrite g6_upd_ne by (first [assumption | (apply not_eq_sym; assumption)]) ]).

Lemma g6_core_lin : forall M (ex : bool) e e1 e2 p2 q1 q2 a b L e1' pa t t1 t' t2 f,
  splE e1 e2 e -> TC e2 q1 -> TC e1' p2 -> inS M q1 a b q2 L -> bndE M e2 -> sl_pos q1 ->
  a <> b -> (if ex then f = hid else f = vis) ->
  e1 a = Some (vis, Chan lin pa t) -> type_remove (Chan lin pa t) (Chan lin out t) t1 ->
  e1 b = Some (f,t') -> type_remove t' t t2 ->
  eqE e1' (upd (upd e1 b (Some (vis,t2))) a (Some (vis,t1))) ->
  exists e' f' T3, g6_TE M L e a b e' /\ e' b = Some (f',T3) /\ (if ex then f' = hid else f' = vis) /\
    TC (upd e' b (Some (vis,T3))) (dPar p2 q2).
Proof.
  intros M ex e e1 e2 p2 q1 q2 a b L e1' pa t t1 t' t2 f S T2 T1' Hi Hbnd Hpos Hab Hf Ha1 Hr1 Hb1 Hr2 He1.
  assert (Hfo : f = vis \/ f = hid) by (destruct ex; auto).
  destruct (g6_core_b e1 e2 e b f t' t t2 S Hb1 Hfo Hr2) as
    [g [T2b [f' [T3 [Hb2 [Hb [Hfp [Htcb [Hg [Hf' [Hv [Hh [[t2' Htp] [s1 Hrem]]]]]]]]]]]]]].
  destruct (g6_spl_some e1 e2 e a _ _ S Ha1) as [ga [Ta2 [fa' [Ta3 [Ha2 [Ha [Hfa Hca]]]]]]].
  inversion Hca; subst.
  apply g6_fp_vis in Hfa as [? ?]; subst ga fa'.
  assert (HP : PreIn e2 a b).
  { exists g, T2b. split; [exact Hb2|]. split; [exact Hg|].
    intros m pa0 t0 k Hk. rewrite Ha2 in Hk. inversion Hk; subst. exists t2'; exact Htp. }
  destruct (In_t M q1 a b q2 L Hi e2 T2 Hbnd Hpos HP) as [e2' [Hein T2']].
  destruct Hein as [_ [(HL & pa2 & t_ & ta & t1_ & t2_ & f2 & Hf2 & Ha2' & Hr_ & Hb2' & Htp2 & He2)
                      | (pol & t_ & t1_ & t2_ & f2 & Hpol & Hf2 & Ha2' & _)]].
  2: { rewrite Ha2 in Ha2'. discriminate. }
  rewrite Ha2 in Ha2'. inversion Ha2'; subst pa2 t_.
  rewrite Hb2 in Hb2'. inversion Hb2'; subst t1_ f2.
  match goal with Hpp : pol_plus pa _ _ |- _ => 
    destruct (g6_lin_a _ _ _ _ _ _ Hr1 Hr_ Hpp) as [? [? [? [? ?]]]] end.
  subst pa. subst. 
  exists (upd e a (Some (vis, Chan lin empty t))), f', T3. 
  assert (Hba : b <> a) by (apply not_eq_sym; exact Hab).
  split; [|split; [|split]].
  - split; [exact Hab|]. exists vis, f', t, T3, s1.
    refine (conj _ (conj Hf' (conj Hrem (conj Hb _)))); [discriminate|].
    left. split; [reflexivity|]. split; [exact Ha|]. intro n; reflexivity.
  - g6s. exact Hb.
  - destruct ex; [apply Hh | apply Hv]; auto.
  - eapply TC_par; [|exact T1'|exact T2'].
    intro n.
    destruct (pdec a n) as [<-|Hna].
    + rewrite He1, He2. g6s. constructor; constructor.
    + destruct (pdec b n) as [<-|Hnb].
      * rewrite He1, He2. g6s. apply g6_comb_inv. split; [constructor|].
        eapply g6_A1; eauto.
      * rewrite He1, He2. g6s. apply S.
Qed.

Lemma g6_eqE_sym : forall e1 e2, eqE e1 e2 -> eqE e2 e1.
Proof. intros e1 e2 H n; symmetry; apply H. Qed.
Lemma g6_eqE_trans : forall e1 e2 e3, eqE e1 e2 -> eqE e2 e3 -> eqE e1 e3.
Proof. intros e1 e2 e3 H1 H2 n; rewrite H1; apply H2. Qed.

Lemma g6_core_un : forall M (ex : bool) e e1 e2 p2 q1 q2 a b L e1' pa t t' t2 f,
  splE e1 e2 e -> TC e2 q1 -> TC e1' p2 -> inS M q1 a b q2 L -> bndE M e1 -> bndE M e2 -> sl_pos q1 ->
  g6_Lok M L a b ->
  a <> b -> (if ex then f = hid else f = vis) -> (pa = io \/ pa = out) ->
  e1 a = Some (vis, Chan un pa t) ->
  e1 b = Some (f,t') -> type_remove t' t t2 ->
  eqE e1' (upd e1 b (Some (vis,t2))) ->
  exists e' f' T3, g6_TE M L e a b e' /\ e' b = Some (f',T3) /\ (if ex then f' = hid else f' = vis) /\
    TC (upd e' b (Some (vis,T3))) (dPar p2 q2).
Proof.
  intros M ex e e1 e2 p2 q1 q2 a b L e1' pa t t' t2 f S T2 T1' Hi Hbnd1 Hbnd Hpos Hlok Hab Hf Hpa Ha1 Hb1 Hr2 He1.
  assert (Hfo : f = vis \/ f = hid) by (destruct ex; auto).
  destruct (g6_core_b e1 e2 e b f t' t t2 S Hb1 Hfo Hr2) as
    [g [T2b [f' [T3 [Hb2 [Hb [Hfp [Htcb [Hg [Hf' [Hv [Hh [[t2' Htp] [s1 Hrem]]]]]]]]]]]]]].
  destruct (g6_spl_some e1 e2 e a _ _ S Ha1) as [ga [Ta2 [fa' [Ta3 [Ha2 [Ha [Hfa Hca]]]]]]].
  inversion Hca; subst.
  apply g6_fp_vis in Hfa as [? ?]; subst ga fa'.
  assert (HP : PreIn e2 a b).
  { exists g, T2b. split; [exact Hb2|]. split; [exact Hg|].
    intros m pa0 t0 k Hk. rewrite Ha2 in Hk. inversion Hk; subst. exists t2'; exact Htp. }
  destruct (In_t M q1 a b q2 L Hi e2 T2 Hbnd Hpos HP) as [e2' [Hein T2']].
  destruct Hein as [_ [(HL & pa2 & t_ & ta & t1_ & t2_ & f2 & Hf2 & Ha2' & Hr_ & Hb2' & Htp2 & He2)
                      | (pol & t_ & t1_ & t2_ & f2 & Hpol & Hf2 & Ha2' & Hb2' & Htp2 & He2)]].
  1: { rewrite Ha2 in Ha2'. discriminate. }
  rewrite Ha2 in Ha2'. inversion Ha2'; subst pol t_.
  rewrite Hb2 in Hb2'. inversion Hb2'; subst t1_ f2.
  assert (Hpio : pa = io) by (destruct Hpol, Hpa; congruence).
  subst pa.
  assert (Hba : b <> a) by (apply not_eq_sym; exact Hab).
  (* new entries in e1' are ill *)
  assert (Hl : forall n, In n L -> exists h i, n = (h, i+M) /\ i > 0 /\ exists T, e1' (h,i) = Some (ill,T)).
  { intros n Hn. destruct (g6_inS_Lsh _ _ _ _ _ _ Hi n Hn) as [h [i [Hn' Hin]]].
    exists h, i. split; [exact Hn'|]. split.
    - apply (Hpos h i Hin).
    - destruct (g6_sec_hid _ _ T2 _ Hin) as [w Hw].
      destruct (g6_spl_hid2 _ _ _ _ _ S Hw) as [T Hw1].
      exists T. rewrite He1. rewrite g6_upd_ne; [exact Hw1|].
      pose proof (Hlok n Hn) as [_ H2]. subst n. simpl in H2. replace (i + M - M) with i in H2 by lia.
      apply not_eq_sym; exact H2. }
  assert (Hbnd1' : bndE M e1').
  { eapply g6_bnd_eqE; [|apply g6_eqE_sym; exact He1]. apply g6_bnd_upd; [exact Hbnd1|]. rewrite Hb1; discriminate. }
  exists (g6_post M L e), f', T3.
  split; [|split; [|split]].
  - split; [exact Hab|]. exists vis, f', t, T3, s1.
    refine (conj _ (conj Hf' (conj Hrem (conj Hb _)))); [discriminate|].
    right. split; [exact Ha|]. intro n; reflexivity.
  - apply g6_post_Some. exact Hb.
  - destruct ex; [apply Hh | apply Hv]; exact Hf.
  - pose proof (g6_Raise_post M L e1' p2 T1' Hbnd1' Hl) as Hr.
    pose proof (TC_mono _ _ T1' _ Hr) as Tm.
    eapply TC_par; [|exact Tm|exact T2'].
    intro n.
    destruct (pdec b n) as [<-|Hnb].
    + rewrite g6_upd_eq.
      assert (E1 : g6_post M L e1' b = Some (vis,t2)).
      { apply g6_post_Some. rewrite He1. apply g6_upd_eq. }
      rewrite E1. rewrite He2. rewrite (g6_nwE_Some e2 L M b _ Hb2). rewrite g6_upd_eq.
      apply g6_comb_inv. split; [constructor|]. eapply g6_A1; eauto.
    + rewrite g6_upd_ne by exact Hnb.
      assert (E1 : g6_post M L e1' n = g6_post M L e1 n).
      { apply g6_post_agree.
        - rewrite He1. apply g6_upd_ne; exact Hnb.
        - intro Hn. rewrite He1. apply g6_upd_ne. apply not_eq_sym. exact (proj2 (Hlok n Hn)). }
      assert (E2 : e2' n = g6_post M L e2 n).
      { rewrite He2. unfold g6_post. destruct (nwE e2 L M n); auto. apply g6_upd_ne; exact Hnb. }
      rewrite E1, E2. apply g6_post_spl. exact S.
Qed.

Lemma g6_core : forall M (ex : bool) e e1 e2 p1 q1 p2 q2 a b L,
  splE e1 e2 e -> TC e1 p1 -> TC e2 q1 -> outS ex p1 a b p2 -> inS M q1 a b q2 L ->
  bndE M e -> sl_pos q1 ->
  exists e' f' T3, g6_TE M L e a b e' /\ e' b = Some (f',T3) /\ (if ex then f' = hid else f' = vis) /\
    TC (upd e' b (Some (vis,T3))) (dPar p2 q2).
Proof.
  intros M ex e e1 e2 p1 q1 p2 q2 a b L S T1 T2 Ho Hi Hbnd Hpos.
  pose proof (g6_comm_Lok M ex e1 e2 e p1 q1 p2 q2 a b L S T1 T2 Ho Hi) as Hlok.
  destruct (g6_spl_bnd M e1 e2 e S Hbnd) as [Hb1 Hb2].
  destruct (Out_t _ _ _ _ _ Ho _ T1) as [e1' [[Hab Hef] T1']].
  destruct Hef as [(pa & t & t1 & t' & t2 & f & Hf & Ha & Hr1 & Hb & Hr2 & He)
                  | (pa & t & t' & t2 & f & Hp & Hf & Ha & Hb & Hr2 & He)].
  - eapply g6_core_lin; eauto.
  - eapply g6_core_un; eauto.
Qed.

Lemma g6_lift_par : forall M L e e1 e2 p0 q a b e1',
  splE e1 e2 e -> TC e1 p0 -> TC e2 q -> bndE M e2 -> sl_pos p0 -> g6_Lsh M L p0 ->
  g6_TE M L e1 a b e1' ->
  exists e', g6_TE M L e a b e' /\ TC (g6_post M L e2) q /\ splE e1' (g6_post M L e2) e'.
Proof.
  intros M L e e1 e2 p0 q a b e1' S T1 T2 Hbnd Hpos Hlsh [Hab (fa & fb & t & s & s1 & Hfa & Hfb & Hr & Hb1 & H)].
  destruct (g6_spl_some _ _ _ _ _ _ S Hb1) as [g [T2b [f' [T3 [Hb2 [Hb [Hfp Htcb]]]]]]].
  destruct (g6_A_core _ _ _ _ _ Htcb Hr) as [s1' [Hrem' _]].
  assert (Hf' : f' <> ill) by (eapply g6_fp_nill; eauto).
  assert (Hl : forall n, In n L -> exists h i, n = (h, i+M) /\ i > 0 /\ exists T, e2 (h,i) = Some (ill,T)).
  { intros n Hn. destruct (Hlsh n Hn) as [h [i [Hn' Hin]]].
    exists h, i. split; [exact Hn'|]. split.
    - apply (Hpos h i Hin).
    - destruct (g6_sec_hid _ _ T1 _ Hin) as [w Hw].
      apply (g6_spl_hid2 e2 e1 e (h,i) w (g6_spl_comm _ _ _ S) Hw). }
  assert (Tm : TC (g6_post M L e2) q).
  { eapply TC_mono; [exact T2|]. eapply g6_Raise_post; eauto. }
  destruct H as [(HL & Ha & He1) | (Ha & He1)].
  - destruct (g6_spl_some _ _ _ _ _ _ S Ha) as [ga [Ta2 [fa' [Ta3 [Ha2 [Ha3 [Hfq Hca]]]]]]].
    inversion Hca; subst.
    match goal with Hpp : pol_plus io _ _ |- _ => inversion Hpp; subst end.
    exists (upd e a (Some (fa', Chan lin empty t))). split; [|split; [exact Tm|]].
    + split; [exact Hab|]. exists fa', f', t, T3, s1'.
      refine (conj (g6_fp_nill _ _ _ Hfq Hfa) (conj Hf' (conj Hrem' (conj Hb _)))).
      left. split; [reflexivity|]. split; [exact Ha3|]. intro n; reflexivity.
    + intro n.
      destruct (pdec a n) as [<-|Hna].
      * rewrite He1. rewrite g6_upd_eq, g6_upd_eq. rewrite g6_post_nil, Ha2.
        constructor; auto. constructor.
      * rewrite He1. rewrite !g6_upd_ne by exact Hna. rewrite g6_post_nil. apply S.
  - destruct (g6_spl_some _ _ _ _ _ _ S Ha) as [ga [Ta2 [fa' [Ta3 [Ha2 [Ha3 [Hfq Hca]]]]]]].
    inversion Hca; subst.
    exists (g6_post M L e). split; [|split; [exact Tm|]].
    + split; [exact Hab|]. exists fa', f', t, T3, s1'.
      refine (conj (g6_fp_nill _ _ _ Hfq Hfa) (conj Hf' (conj Hrem' (conj Hb _)))).
      right. split; [exact Ha3|]. intro n; reflexivity.
    + intro n. rewrite He1. apply g6_post_spl. exact S.
Qed.

Definition g6_hidd (c : name*name) (e'' : Env) : Env :=
  fun n => if pdec c n then (match e'' c with Some (_,T) => Some (hid,T) | None => None end) else e'' n.

Lemma g6_lift_hide : forall M L e c tc a b e'',
  e c = Some (hid,tc) -> (forall n, In n L -> (fst n, snd n - M) <> c) ->
  g6_TE M L (upd e c (Some (vis,tc))) a b e'' ->
  g6_TE M L e a b (g6_hidd c e'') /\ (exists T, e'' c = Some (vis,T)) /\
  eqE (upd (g6_hidd c e'') c (match e'' c with Some (_,T) => Some (vis,T) | None => None end)) e''.
Proof.
  intros M L e c tc a b e'' Hc HL [Hab (fa & fb & t & s & s1 & Hfa & Hfb & Hr & Hb & H)].
  set (ein := upd e c (Some (vis,tc))) in *.
  assert (L1 : forall n f T, ein n = Some (f,T) -> e n = Some ((if pdec c n then hid else f), T)).
  { intros n f T Hn. unfold ein, upd in Hn. destruct (pdec c n).
    - subst. inversion Hn; subst. exact Hc.
    - exact Hn. }
  assert (Hlf : forall n f, f <> ill -> (if pdec c n then hid else f) <> ill).
  { intros n f Hf. destruct (pdec c n); [discriminate | exact Hf]. }
  assert (Hcvis : exists T, e'' c = Some (vis,T)).
  { destruct H as [(HL0 & Ha & He) | (Ha & He)].
    - rewrite He. unfold upd. destruct (pdec a c).
      + subst. unfold ein in Ha. rewrite g6_upd_eq in Ha. inversion Ha; subst. eauto.
      + unfold ein. rewrite g6_upd_eq. eauto.
    - rewrite He. unfold g6_post. unfold ein. rewrite (g6_nwE_Some _ _ _ c (vis,tc)) by apply g6_upd_eq.
      rewrite g6_upd_eq. eauto. }
  destruct Hcvis as [T Hcv].
  assert (Hback : eqE (upd (g6_hidd c e'') c (Some (vis,T))) e'').
  { intro n. unfold upd, g6_hidd. destruct (pdec c n).
    - subst. symmetry; exact Hcv.
    - destruct (pdec c n); [congruence | reflexivity]. }
  split; [|split; [exists T; exact Hcv|]].
  2: { rewrite Hcv. exact Hback. }
  split; [exact Hab|].
  exists (if pdec c a then hid else fa), (if pdec c b then hid else fb), t, s, s1.
  refine (conj (Hlf _ _ Hfa) (conj (Hlf _ _ Hfb) (conj Hr (conj (L1 _ _ _ Hb) _)))).
  destruct H as [(HL0 & Ha & He) | (Ha & He)].
  - left. split; [exact HL0|]. split; [exact (L1 _ _ _ Ha)|].
    intro n. unfold g6_hidd.
    destruct (pdec c n) as [<-|Hcn].
    + rewrite Hcv. pose proof (He c) as Hq. rewrite Hcv in Hq.
      unfold upd at 1. destruct (pdec a c) as [Hac|Hac].
      * subst a. rewrite g6_upd_eq in Hq. inversion Hq; subst. destruct (pdec c c); [reflexivity|congruence].
      * unfold ein in Hq. rewrite g6_upd_ne in Hq by exact Hac. rewrite g6_upd_eq in Hq.
        inversion Hq; subst. exact (eq_sym Hc).
    + rewrite He. unfold upd. destruct (pdec a n) as [<-|Han].
      * destruct (pdec c a); [congruence|]. reflexivity.
      * unfold ein, upd. destruct (pdec c n); [congruence|]. reflexivity.
  - right. split; [exact (L1 _ _ _ Ha)|].
    intro n. unfold g6_hidd.
    destruct (pdec c n) as [<-|Hcn].
    + rewrite Hcv. pose proof (He c) as Hq. rewrite Hcv in Hq. unfold g6_post in Hq.
      rewrite (g6_nwE_Some ein L M c (vis,tc)) in Hq by apply g6_upd_eq.
      unfold ein in Hq. rewrite g6_upd_eq in Hq. inversion Hq; subst T.
      unfold g6_post. rewrite (g6_nwE_Some e L M c _ Hc). rewrite Hc. reflexivity.
    + rewrite He. apply g6_post_agree.
      * unfold ein. rewrite g6_upd_ne by exact Hcn. reflexivity.
      * intro Hn. unfold ein. rewrite g6_upd_ne by (apply not_eq_sym; exact (HL n Hn)). reflexivity.
Qed.

(* ================= main induction ================= *)
Lemma g6_sl_par : forall p q, sl_pos (dPar p q) -> sl_pos p /\ sl_pos q.
Proof.
  intros p q H; split; eapply g6_sl_pos_sub; eauto; intros x Hx; simpl; apply in_app_iff; auto.
Qed.

Lemma g6_sl_nu : forall c1 c2 p, sl_pos (dNu c1 c2 p) -> sl_pos p.
Proof.
  intros c1 c2 p H; eapply g6_sl_pos_sub; eauto; intros x Hx; simpl; apply in_app_iff; auto.
Qed.

Lemma g6_TC_ext_vis : forall e b T p, e b = Some (vis,T) -> TC (upd e b (Some (vis,T))) p -> TC e p.
Proof.
  intros e b T p Hb H. eapply TC_ext; [exact H|]. intro n. unfold upd. destruct (pdec b n); [subst; auto|reflexivity].
Qed.

Lemma g6_com_case : forall M (ex : bool) e p1 q1 p2 q2 a b L,
  TC e (dPar p1 q1) -> bndE M e -> sl_pos (dPar p1 q1) -> outS ex p1 a b p2 -> inS M q1 a b q2 L ->
  exists e', g6_TE M L e a b e' /\
    TC e' (if ex then dNu (fst b) (snd b) (dPar p2 q2) else dPar p2 q2).
Proof.
  intros M ex e p1 q1 p2 q2 a b L Te Hb Hs Ho Hi.
  destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]].
  destruct (g6_sl_par _ _ Hs) as [_ Hs2].
  destruct (g6_core M ex e e1 e2 p1 q1 p2 q2 a b L S T1 T2 Ho Hi Hb Hs2) as [e' [f' [T3 [HE [Hb' [Hf Tc]]]]]].
  exists e'. split; [exact HE|].
  destruct ex.
  - simpl in Hf. subst f'. eapply TC_new; eauto.
  - simpl in Hf. subst f'. eapply g6_TC_ext_vis; eauto.
Qed.

Lemma g6_tL_case : forall M p0 q a b p0' L,
  (forall e, TC e p0 -> bndE M e -> sl_pos p0 -> exists e', g6_TE M L e a b e' /\ TC e' p0') ->
  g6_Lsh M L p0 ->
  forall e, TC e (dPar p0 q) -> bndE M e -> sl_pos (dPar p0 q) ->
  exists e', g6_TE M L e a b e' /\ TC e' (dPar p0' q).
Proof.
  intros M p0 q a b p0' L IH Hlsh e Te Hb Hs.
  destruct (g6_TC_par_inv _ _ _ Te) as [e1 [e2 [S [T1 T2]]]].
  destruct (g6_sl_par _ _ Hs) as [Hs1 _].
  destruct (g6_spl_bnd M e1 e2 e S Hb) as [Hb1 Hb2].
  destruct (IH e1 T1 Hb1 Hs1) as [e1' [HE T1']].
  destruct (g6_lift_par M L e e1 e2 p0 q a b e1' S T1 T2 Hb2 Hs1 Hlsh HE) as [e' [HE' [Tm Sp]]].
  exists e'. split; [exact HE'|]. eapply TC_par; [exact Sp|exact T1'|exact Tm].
Qed.

Lemma g6_main : forall M p a b p' L, tauS M p a b p' L ->
  forall e, TC e p -> bndE M e -> sl_pos p ->
  exists e', g6_TE M L e a b e' /\ TC e' p'.
Proof.
  intros M p a b p' L H. induction H; intros e Te Hb Hs.
  - destruct (g6_com_case M false e p1 q1 p2 q2 a b L Te Hb Hs H H0) as [e' [HE Tc]]. eauto.
  - apply g6_TC_par_comm in Te. destruct (g6_sl_par _ _ Hs) as [Hs1 Hs2].
    assert (Hs' : sl_pos (dPar p1 q1)) by (eapply g6_sl_pos_sub; [exact Hs|]; intros x Hx; simpl in *; apply in_app_iff in Hx; apply in_app_iff; tauto).
    destruct (g6_com_case M false e p1 q1 p2 q2 a b L Te Hb Hs' H H0) as [e' [HE Tc]].
    exists e'. split; [exact HE|]. apply g6_TC_par_comm. exact Tc.
  - destruct (g6_com_case M true e p1 q1 p2 q2 a b L Te Hb Hs H H0) as [e' [HE Tc]]. eauto.
  - apply g6_TC_par_comm in Te. destruct (g6_sl_par _ _ Hs) as [Hs1 Hs2].
    assert (Hs' : sl_pos (dPar p1 q1)) by (eapply g6_sl_pos_sub; [exact Hs|]; intros x Hx; simpl in *; apply in_app_iff in Hx; apply in_app_iff; tauto).
    destruct (g6_com_case M true e p1 q1 p2 q2 a b L Te Hb Hs' H H0) as [e' [HE Tc]].
    exists e'. split; [exact HE|]. destruct b as [b1 b2]. simpl in Tc. destruct (g6_TC_nu_inv _ _ _ _ Tc) as [t [Hc Tc']].
    eapply TC_new; [exact Hc|]. apply g6_TC_par_comm. exact Tc'.
  - eapply g6_tL_case; eauto. eapply g6_tauS_Lsh; eauto.
  - apply g6_TC_par_comm in Te.
    assert (Hs' : sl_pos (dPar p q)) by (eapply g6_sl_pos_sub; [exact Hs|]; intros x Hx; simpl in *; apply in_app_iff in Hx; apply in_app_iff; tauto).
    destruct (g6_tL_case M p q a b p' L IHtauS (g6_tauS_Lsh _ _ _ _ _ _ H) e Te Hb Hs') as [e' [HE Tc]].
    exists e'. split; [exact HE|]. apply g6_TC_par_comm. exact Tc.
  - destruct c as [c1 c2]. simpl in *.
    destruct (g6_TC_nu_inv _ _ _ _ Te) as [tc [Hc Tc]].
    assert (Hbin : bndE M (upd e (c1,c2) (Some (vis,tc)))).
    { apply g6_bnd_upd; [exact Hb|]. rewrite Hc; discriminate. }
    destruct (IHtauS _ Tc Hbin (g6_sl_nu _ _ _ Hs)) as [e'' [HE Tp]].
    pose proof (secLabs_nodup _ _ Te) as Hnd. simpl in Hnd.
    assert (Hnin : ~ In (c1,c2) (secLabs p)).
    { intro Hin. apply (NoDup_remove_2 (secLabs p) nil (c1,c2) Hnd). rewrite app_nil_r. exact Hin. }
    assert (Hlc : forall n, In n L -> (fst n, snd n - M) <> (c1,c2)).
    { intros n Hn Heq. destruct (g6_tauS_Lsh _ _ _ _ _ _ H n Hn) as [h [i [Hn' Hin]]]. subst n. simpl in Heq.
      replace (i + M - M) with i in Heq by lia. rewrite Heq in Hin. exact (Hnin Hin). }
    destruct (g6_lift_hide M L e (c1,c2) tc a b e'' Hc Hlc HE) as [HE' [[T Hcv] Hback]].
    exists (g6_hidd (c1,c2) e''). split; [exact HE'|].
    rewrite Hcv in Hback.
    eapply (TC_new (g6_hidd (c1,c2) e'') (c1,c2) T p').
    + unfold g6_hidd. destruct (pdec (c1,c2) (c1,c2)); [|congruence]. rewrite Hcv. reflexivity.
    + eapply TC_ext; [exact Tp|]. apply g6_eqE_sym. exact Hback.
Qed.

Lemma Tau_t : forall M p a b p' L, tauS M p a b p' L ->
  forall e, TC e p -> bndE M e -> sl_pos p ->
  exists e', TauEff M L e a b e' /\ TC e' p'.
Proof.
  intros M p a b p' L H e Te Hb Hs.
  destruct (g6_main M p a b p' L H e Te Hb Hs) as [e' [HE Tc]].
  exists e'. split; [|exact Tc].
  eapply g6_TE_TauEff; [|exact HE]. eapply g6_tau_Lok; eauto.
Qed.

(* ===== Main ===== *)

Theorem sr :
  forall g p a g' p' nd_pf pf pf',
    sl_pos p ->
    typeCheck g pf p ->
    lts g p a g' p' nd_pf ->
    typeCheck g' pf' p'.
Proof.
  intros g p a g' p' nd_pf pf pf' Hpos Hty Hlts.
  assert (Hnd : nd g) by exact nd_pf.
  apply (proj1 (tc_iff g pf p Hnd)) in Hty.
  pose proof (secLabs_nodup _ _ Hty) as Hsn.
  destruct (lts_shape _ _ _ _ _ _ Hlts Hnd Hsn Hpos) as [Hnd' Hsh].
  apply (proj2 (tc_iff g' pf' p' Hnd')).
  destruct a as [a1 a2 b1 b2 | a1 a2 b1 b2 | a1 a2].
  - destruct Hsh as [L [Hs He]].
    destruct (In_t _ _ _ _ _ _ Hs _ Hty (bnd_max g) Hpos (Eff_in_pre _ _ _ _ _ _ He)) as [e' [He' Hty']].
    eapply TC_ext; [exact Hty'|]. eapply Eff_in_det; eauto.
  - destruct Hsh as [ex [Hs He]].
    destruct (Out_t _ _ _ _ _ Hs _ Hty) as [e' [He' Hty']].
    eapply TC_ext; [exact Hty'|]. eapply Eff_out_det; eauto.
  - destruct Hsh as [b [L [Hs He]]].
    destruct (Tau_t _ _ _ _ _ _ Hs _ Hty (bnd_max g) Hpos) as [e' [He' Hty']].
    eapply TC_ext; [exact Hty'|]. eapply TauEff_det; eauto.
Qed.
