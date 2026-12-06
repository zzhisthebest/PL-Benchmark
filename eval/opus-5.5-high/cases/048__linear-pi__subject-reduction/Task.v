Require Import pi_syntax type_system type_system_rules semantics.

(* ---------- helper development ---------- *)
From Stdlib Require Import Bool List Lia PeanoNat Arith.
Require Import pi_syntax type_system type_system_rules semantics pairEq.
Import ListNotations.

(* ===== Base ===== *)

Notation pmax := pi_syntax.max.

Definition nm_eq_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma pair_eq_iff : forall x y, pair_eq x y = true <-> x = y.
Proof.
  intros [a b] [c d]; unfold pair_eq; simpl.
  rewrite andb_true_iff, !Nat.eqb_eq; split.
  - intros [-> ->]; auto.
  - intros H; inversion H; auto.
Qed.

Lemma pair_eq_dec : forall x y, pair_eq x y = if nm_eq_dec x y then true else false.
Proof.
  intros x y; destruct (nm_eq_dec x y).
  - apply pair_eq_iff; auto.
  - destruct (pair_eq x y) eqn:E; auto. apply pair_eq_iff in E; contradiction.
Qed.

Lemma pair_eq_refl : forall x, pair_eq x x = true.
Proof. intros; apply pair_eq_iff; auto. Qed.

Fixpoint lk (g : typeEnv) (n : nat * nat) : option (flag * piType) :=
  match g with
  | nil => None
  | (m, f, t) :: r => if nm_eq_dec m n then Some (f, t) else lk r n
  end.

Definition ND (g : typeEnv) := NoDup (domain g).

Lemma lk_cons : forall m f t r n,
  lk ((m, f, t) :: r) n = if nm_eq_dec m n then Some (f, t) else lk r n.
Proof. reflexivity. Qed.

Lemma lk_cons_eq : forall m f t r, lk ((m, f, t) :: r) m = Some (f, t).
Proof. intros; simpl; destruct (nm_eq_dec m m); congruence. Qed.

Lemma lk_cons_neq : forall m f t r n, m <> n -> lk ((m, f, t) :: r) n = lk r n.
Proof. intros; simpl; destruct (nm_eq_dec m n); congruence. Qed.

Lemma lk_In : forall g n f t, lk g n = Some (f, t) -> In (n, f, t) g.
Proof.
  induction g as [|[[m f'] t'] r IH]; simpl; intros n f t H; [discriminate|].
  destruct (nm_eq_dec m n); [inversion H; subst; auto | right; auto].
Qed.

Lemma In_dom : forall g n f t, In (n, f, t) g -> In n (domain g).
Proof.
  induction g as [|[[m f'] t'] r IH]; simpl; intros n f t H; [auto|].
  destruct H as [H|H]; [inversion H; auto | right; eauto].
Qed.

Lemma lk_None : forall g n, lk g n = None <-> ~ In n (domain g).
Proof.
  induction g as [|[[m f'] t'] r IH]; simpl; intros n; [tauto|].
  destruct (nm_eq_dec m n); [subst; split; [discriminate| tauto]|].
  rewrite IH; intuition.
Qed.

Lemma lk_Some_dom : forall g n e, lk g n = Some e -> In n (domain g).
Proof.
  intros g n [f t] H; eapply In_dom, lk_In; eauto.
Qed.

Lemma dom_lk : forall g n, In n (domain g) -> exists e, lk g n = Some e.
Proof.
  intros g n H; destruct (lk g n) eqn:E; eauto.
  apply lk_None in E; contradiction.
Qed.

Lemma In_lk : forall g n f t, ND g -> In (n, f, t) g -> lk g n = Some (f, t).
Proof.
  induction g as [|[[m f'] t'] r IH]; simpl; intros n f t Hnd H; [contradiction|].
  inversion Hnd; subst.
  destruct H as [H|H].
  - inversion H; subst. destruct (nm_eq_dec n n); congruence.
  - destruct (nm_eq_dec m n); [subst; exfalso; apply H2; eapply In_dom; eauto|].
    apply IH; auto.
Qed.

Lemma ND_cons : forall n f t r, ND ((n, f, t) :: r) <-> ~ In n (domain r) /\ ND r.
Proof.
  intros; unfold ND; simpl; split; intros H.
  - inversion H; auto.
  - destruct H; constructor; auto.
Qed.

Lemma ND_isMap : forall g, ND g -> isMap g.
Proof.
  intros g H x f1 t1 f2 t2 [H1 H2].
  apply In_lk in H1; auto. apply In_lk in H2; auto. rewrite H1 in H2; inversion H2; auto.
Qed.

Lemma isMap_sub : forall g h, (forall e, In e h -> In e g) -> isMap g -> isMap h.
Proof.
  intros g h Hs Hm x f1 t1 f2 t2 [H1 H2]; apply (Hm x); split; auto.
Qed.

(* removeEntry *)
Lemma re_cons_eq : forall n f t r, removeEntry n ((n, f, t) :: r) = r.
Proof. intros; simpl; rewrite pair_eq_refl; auto. Qed.

Lemma re_lk_neq : forall g n m, m <> n -> lk (removeEntry n g) m = lk g m.
Proof.
  induction g as [|[[k f] t] r IH]; simpl; intros n m Hne; auto.
  rewrite pair_eq_dec; destruct (nm_eq_dec k n).
  - subst; destruct (nm_eq_dec n m); [congruence|auto].
  - simpl; destruct (nm_eq_dec k m); auto.
Qed.

Lemma re_In : forall g n e, In e (removeEntry n g) -> In e g.
Proof.
  induction g as [|[[k f] t] r IH]; simpl; intros n e H; auto.
  destruct (pair_eq k n); [right; auto|].
  destruct H; [left; auto | right; eauto].
Qed.

Lemma re_dom : forall g n m, In m (domain (removeEntry n g)) -> In m (domain g).
Proof.
  induction g as [|[[k f] t] r IH]; simpl; intros n m H; auto.
  destruct (pair_eq k n); [right; auto|].
  simpl in H; destruct H; [left; auto | right; eauto].
Qed.

Lemma re_ND : forall g n, ND g -> ND (removeEntry n g).
Proof.
  induction g as [|[[k f] t] r IH]; simpl; intros n H; auto.
  apply ND_cons in H as [H1 H2].
  destruct (pair_eq k n); auto.
  apply ND_cons; split; auto.
  intro Hc; apply H1; eapply re_dom; eauto.
Qed.

Lemma re_lk_eq : forall g n, ND g -> lk (removeEntry n g) n = None.
Proof.
  induction g as [|[[k f] t] r IH]; simpl; intros n H; auto.
  apply ND_cons in H as [H1 H2].
  rewrite pair_eq_dec; destruct (nm_eq_dec k n).
  - subst; apply lk_None; auto.
  - simpl; destruct (nm_eq_dec k n); [congruence|auto].
Qed.

Lemma re_dom_neq : forall g n m, m <> n -> In m (domain g) -> In m (domain (removeEntry n g)).
Proof.
  intros g n m Hne H. destruct (dom_lk _ _ H) as [e He].
  rewrite <- (re_lk_neq g n m Hne) in He. eapply lk_Some_dom; eauto.
Qed.

Lemma re_isMap : forall g n, isMap g -> isMap (removeEntry n g).
Proof. intros; eapply isMap_sub; [|eauto]; intros; eapply re_In; eauto. Qed.

Lemma re_In_or : forall g n m f t, In (m, f, t) g -> In (m, f, t) (removeEntry n g) \/ m = n.
Proof.
  induction g as [|[[k f'] t'] r IH]; simpl; intros n m f t H; auto.
  rewrite pair_eq_dec; destruct (nm_eq_dec k n).
  - destruct H as [H|H]; [inversion H; subst; auto| left; auto].
  - destruct H as [H|H]; [left; left; auto|].
    destruct (IH n m f t H); [left; right; auto| auto].
Qed.

Lemma re_ND_back : forall g n, In n (domain g) -> ~ In n (domain (removeEntry n g)) ->
  ND (removeEntry n g) -> ND g.
Proof.
  induction g as [|[[k f] t] r IH]; simpl; intros n H1 H2 H3; [contradiction|].
  rewrite pair_eq_dec in *; destruct (nm_eq_dec k n).
  - subst; apply ND_cons; auto.
  - apply ND_cons in H3 as [H3 H4]. simpl in H2.
    destruct H1 as [H1|H1]; [congruence|].
    apply ND_cons; split.
    + intro Hk; apply H3; apply re_dom_neq; auto.
    + apply (IH n); auto.
Qed.

(* lookup equality *)
Definition ext (g h : typeEnv) := forall n, lk g n = lk h n.

Lemma lk_nil_all : forall g, (forall n, lk g n = None) -> g = nil.
Proof.
  intros [|[[m f] t] r] H; auto. specialize (H m); rewrite lk_cons_eq in H; discriminate.
Qed.

(* environment builder *)
Definition mk (Ns : list (nat * nat)) (h : nat * nat -> flag * piType) : typeEnv :=
  map (fun n => (n, fst (h n), snd (h n))) Ns.

Lemma mk_dom : forall Ns h, domain (mk Ns h) = Ns.
Proof. induction Ns; simpl; intros; f_equal; auto. Qed.

Lemma mk_ND : forall Ns h, NoDup Ns -> ND (mk Ns h).
Proof. intros; unfold ND; rewrite mk_dom; auto. Qed.

Lemma mk_lk_in : forall Ns h n, In n Ns -> lk (mk Ns h) n = Some (h n).
Proof.
  induction Ns as [|m r IH]; simpl; intros h n Hi; [contradiction|].
  destruct (nm_eq_dec m n); [subst; destruct (h n); auto|].
  destruct Hi; [congruence|auto].
Qed.

Lemma mk_lk_out : forall Ns h n, ~ In n Ns -> lk (mk Ns h) n = None.
Proof.
  induction Ns as [|m r IH]; simpl; intros h n Hi; auto.
  destruct (nm_eq_dec m n); [exfalso; auto|].
  apply IH; auto.
Qed.

Lemma mk_lk : forall Ns h n,
  lk (mk Ns h) n = if in_dec nm_eq_dec n Ns then Some (h n) else None.
Proof.
  intros; destruct (in_dec nm_eq_dec n Ns); [apply mk_lk_in|apply mk_lk_out]; auto.
Qed.

Definition dflt : flag * piType := (ill, Top).
Definition getd (o : option (flag * piType)) := match o with Some e => e | None => dflt end.

(* an env with the given lookup function on a domain *)
Lemma env_of : forall (Ns : list (nat*nat)) (h : nat * nat -> option (flag * piType)),
  NoDup Ns -> (forall n, h n <> None <-> In n Ns) ->
  exists L, ND L /\ forall n, lk L n = h n.
Proof.
  intros Ns h Hnd Hd. exists (mk Ns (fun n => getd (h n))). split; [apply mk_ND; auto|].
  intros n; rewrite mk_lk. destruct (in_dec nm_eq_dec n Ns) as [Hi|Hi].
  - apply Hd in Hi. destruct (h n); simpl; congruence.
  - destruct (h n) eqn:E; auto. exfalso; apply Hi, Hd; congruence.
Qed.

(* append *)
Lemma lk_app : forall W g n, lk (W ++ g) n = match lk W n with Some e => Some e | None => lk g n end.
Proof.
  induction W as [|[[m f] t] r IH]; simpl; intros; auto.
  destruct (nm_eq_dec m n); auto.
Qed.

Lemma dom_app : forall W g, domain (W ++ g) = domain W ++ domain g.
Proof. induction W as [|[[m f] t] r IH]; simpl; intros; f_equal; auto. Qed.

(* pmax *)
Lemma pmax_ge : forall l x, In x l -> snd x <= pmax l.
Proof.
  induction l as [|[a b] r IH]; simpl; intros x H; [contradiction|].
  destruct H as [H|H].
  - subst; simpl. destruct (b <? pmax r) eqn:E; [apply Nat.ltb_lt in E; lia| lia].
  - specialize (IH x H). destruct (b <? pmax r) eqn:E; [lia|apply Nat.ltb_ge in E; lia].
Qed.

Lemma pmax_in : forall l, l = nil \/ exists x, In x l /\ snd x = pmax l.
Proof.
  induction l as [|[a b] r IH]; simpl; [auto|right].
  destruct (b <? pmax r) eqn:E.
  - destruct IH as [->|[x [H1 H2]]]; [simpl in E; apply Nat.ltb_lt in E; lia|].
    exists x; auto.
  - exists (a, b); auto.
Qed.

Lemma pmax_sub : forall l1 l2, (forall x, In x l1 -> In x l2) -> pmax l1 <= pmax l2.
Proof.
  intros l1 l2 H. destruct (pmax_in l1) as [->|[x [H1 H2]]]; [simpl; lia|].
  rewrite <- H2; apply pmax_ge; auto.
Qed.

Lemma pmax_eq : forall l1 l2, (forall x, In x l1 <-> In x l2) -> pmax l1 = pmax l2.
Proof.
  intros l1 l2 H; apply Nat.le_antisymm; apply pmax_sub; intros; apply H; auto.
Qed.

Lemma pmax_lt : forall l k, (forall x, In x l -> snd x < k) -> pmax l < k \/ l = nil.
Proof.
  intros l k H. destruct (pmax_in l) as [->|[x [H1 H2]]]; auto.
  left; rewrite <- H2; auto.
Qed.

Lemma pmax_cons_small : forall x l, snd x < pmax l -> pmax (x :: l) = pmax l.
Proof.
  intros [a b] l H; simpl in *. destruct (b <? pmax l) eqn:E; auto. apply Nat.ltb_ge in E; lia.
Qed.

(* domain equivalence of envs with the same keys *)
Definition samedom (g h : typeEnv) := forall n, lk g n = None <-> lk h n = None.

Lemma dom_iff : forall g n, In n (domain g) <-> lk g n <> None.
Proof.
  intros g n; pose proof (lk_None g n) as L; split; intros H.
  - intro E; apply L in E; auto.
  - destruct (In_dec nm_eq_dec n (domain g)) as [|Hn]; auto. exfalso; apply H, L; auto.
Qed.

Lemma samedom_pmax : forall g h, samedom g h -> pmax (domain g) = pmax (domain h).
Proof.
  intros g h H; apply pmax_eq; intros x; rewrite !dom_iff; specialize (H x); tauto.
Qed.

Lemma subdom_pmax : forall g h, (forall n, lk g n <> None -> lk h n <> None) -> pmax (domain g) <= pmax (domain h).
Proof.
  intros g h H; apply pmax_sub; intros x; rewrite !dom_iff; auto.
Qed.

(* ===== Alg ===== *)

Definition ty_eq_dec : forall x y : piType, {x = y} + {x <> y}.
Proof. decide equality; decide equality. Defined.
Definition pol_eq_dec : forall x y : pol, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition ppf (p q : pol) : option pol :=
  match p, q with
  | empty, _ => Some q
  | _, empty => Some p
  | inp, out => Some io
  | out, inp => Some io
  | _, _ => None
  end.

Lemma pp_iff : forall p q r, pol_plus p q r <-> ppf p q = Some r.
Proof.
  intros p q r; split; intro H.
  - destruct p, q; inversion H; reflexivity.
  - destruct p, q; simpl in H; inversion H; subst; constructor.
Qed.

Inductive tc : piType -> piType -> piType -> Prop :=
| tc_top : tc Top Top Top
| tc_lin : forall p q r t, pol_plus p q r -> tc (Chan lin p t) (Chan lin q t) (Chan lin r t)
| tc_un : forall p t, tc (Chan un p t) (Chan un p t) (Chan un p t).

Definition fpf (f g : flag) : option flag :=
  match f, g with
  | hid, ill => Some hid
  | ill, hid => Some hid
  | vis, vis => Some vis
  | ill, ill => Some ill
  | _, _ => None
  end.

Lemma fp_iff : forall f g h, flag_plus f g h <-> fpf f g = Some h.
Proof.
  intros f g h; split; intro H.
  - inversion H; reflexivity.
  - destruct f, g; simpl in H; inversion H; subst; constructor.
Qed.

Definition tcf (a b : piType) : option piType :=
  match a, b with
  | Top, Top => Some Top
  | Chan lin p t, Chan lin q t' =>
      if ty_eq_dec t t' then match ppf p q with Some r => Some (Chan lin r t) | None => None end else None
  | Chan un p t, Chan un q t' =>
      if ty_eq_dec t t' then if pol_eq_dec p q then Some (Chan un p t) else None else None
  | _, _ => None
  end.

Lemma tc_iff : forall a b c, tc a b c <-> tcf a b = Some c.
Proof.
  intros a b c; split; intro H.
  - inversion H; subst; simpl; auto.
    + destruct (ty_eq_dec t t); [|congruence]. apply pp_iff in H0; rewrite H0; auto.
    + destruct (ty_eq_dec t t); [|congruence]. destruct (pol_eq_dec p p); congruence.
  - destruct a as [[|] p t|]; destruct b as [[|] q t'|]; simpl in H; try discriminate.
    + destruct (ty_eq_dec t t'); [subst|discriminate].
      destruct (ppf p q) eqn:E; inversion H; subst. constructor; apply pp_iff; auto.
    + destruct (ty_eq_dec t t'); [subst|discriminate].
      destruct (pol_eq_dec p q); inversion H; subst. constructor.
    + inversion H; constructor.
Qed.

Definition ecomb (e1 e2 e3 : flag * piType) : Prop :=
  flag_plus (fst e1) (fst e2) (fst e3) /\ tc (snd e1) (snd e2) (snd e3).

Definition ecombf (e1 e2 : flag * piType) : option (flag * piType) :=
  match fpf (fst e1) (fst e2), tcf (snd e1) (snd e2) with
  | Some f, Some t => Some (f, t)
  | _, _ => None
  end.

Lemma ecomb_iff : forall a b c, ecomb a b c <-> ecombf a b = Some c.
Proof.
  intros [fa ta] [fb tb] [fc tc']; unfold ecomb, ecombf; simpl.
  rewrite fp_iff, tc_iff. destruct (fpf fa fb), (tcf ta tb); split; intros H;
  try (destruct H; discriminate); try discriminate; try (inversion H; subst; auto; fail).
  destruct H as [H1 H2]; inversion H1; inversion H2; subst; auto.
Qed.

Ltac pols := repeat match goal with
  | H : pol_plus _ _ _ |- _ => apply pp_iff in H
  | H : flag_plus _ _ _ |- _ => apply fp_iff in H
  | |- pol_plus _ _ _ => apply pp_iff
  | |- flag_plus _ _ _ => apply fp_iff
  end.

Ltac dpols := repeat match goal with
  | p : pol |- _ => destruct p
  | f : flag |- _ => destruct f
  | m : mode |- _ => destruct m
  end.

Lemma ecomb_comm : forall a b c, ecomb a b c -> ecomb b a c.
Proof.
  intros [fa ta] [fb tb] [fc tc'] [H1 H2]; split; simpl in *.
  - pols; destruct fa, fb; simpl in *; auto.
  - inversion H2; subst; constructor. pols; destruct p, q; simpl in *; auto.
Qed.

Lemma tc_comm : forall a b c, tc a b c -> tc b a c.
Proof.
  intros a b c H; inversion H; subst; constructor. pols; destruct p, q; simpl in *; auto.
Qed.

Lemma tc_func : forall a b c c', tc a b c -> tc a b c' -> c = c'.
Proof. intros a b c c' H1 H2; apply tc_iff in H1; apply tc_iff in H2; congruence. Qed.

Lemma ecomb_func : forall a b c c', ecomb a b c -> ecomb a b c' -> c = c'.
Proof. intros a b c c' H1 H2; apply ecomb_iff in H1; apply ecomb_iff in H2; congruence. Qed.

Lemma tc_assoc : forall a b x c d, tc a b x -> tc x c d -> exists y, tc b c y /\ tc a y d.
Proof.
  intros a b x c d H1 H2; inversion H1; subst; inversion H2; subst.
  - exists Top; split; constructor.
  - pols. destruct p, q, r, q0, r0; simpl in *; try discriminate;
    match goal with |- exists y, tc (Chan lin ?q _) (Chan lin ?q0 ?t) y /\ _ =>
      destruct (ppf q q0) eqn:E; [exists (Chan lin p t)|]; simpl in E; try discriminate end;
    try (inversion E; subst); split; constructor; pols; simpl; congruence.
  - exists (Chan un p t); split; constructor.
Qed.

Lemma fp_assoc : forall a b x c d, flag_plus a b x -> flag_plus x c d ->
  exists y, flag_plus b c y /\ flag_plus a y d.
Proof.
  intros a b x c d H1 H2; pols. destruct a, b, c; simpl in *; inversion H1; subst; simpl in *;
  inversion H2; subst; eexists; split; pols; simpl; reflexivity.
Qed.

Lemma ecomb_assoc : forall a b x c d, ecomb a b x -> ecomb x c d -> exists y, ecomb b c y /\ ecomb a y d.
Proof.
  intros [fa ta] [fb tb] [fx tx] [fc tc'] [fd td] [H1 H2] [H3 H4]; simpl in *.
  destruct (fp_assoc _ _ _ _ _ H1 H3) as [fy [A B]].
  destruct (tc_assoc _ _ _ _ _ H2 H4) as [ty [C D]].
  exists (fy, ty); split; split; auto.
Qed.

Lemma ecomb_assoc' : forall a b c y d, ecomb b c y -> ecomb a y d -> exists x, ecomb a b x /\ ecomb x c d.
Proof.
  intros a b c y d H1 H2.
  apply ecomb_comm in H1; apply ecomb_comm in H2.
  destruct (ecomb_assoc _ _ _ _ _ H1 H2) as [x [A B]].
  exists x; split; apply ecomb_comm; auto.
Qed.

(* rotate: a + (b + c) = b + (a + c) *)
Lemma ecomb_rot : forall a b c y d, ecomb b c y -> ecomb a y d ->
  exists z, ecomb a c z /\ ecomb b z d.
Proof.
  intros a b c y d H1 H2.
  destruct (ecomb_assoc' _ _ _ _ _ H1 H2) as [x [A B]].
  apply ecomb_comm in A.
  destruct (ecomb_assoc _ _ _ _ _ A B) as [z [C D]]. eauto.
Qed.

(* cons-able types *)
Definition cons_ty (t : piType) : Prop :=
  t = Top \/ (exists p t', t = Chan un p t') \/ (exists t', t = Chan lin empty t').

Definition unit (t : piType) : piType :=
  match t with Chan lin _ T => Chan lin empty T | _ => t end.

Lemma unit_cons : forall t, cons_ty (unit t).
Proof. intros [[|] p t|]; unfold cons_ty; simpl; eauto. Qed.

Lemma cons_unit : forall t, cons_ty t -> unit t = t.
Proof. intros t [->|[[p [t' ->]]|[t' ->]]]; reflexivity. Qed.

Lemma tc_unit : forall t, tc t (unit t) t.
Proof. intros [[|] p t|]; simpl; constructor; pols; destruct p; reflexivity. Qed.

Lemma tc_self : forall c, cons_ty c -> tc c c c.
Proof. intros t [->|[[p [t' ->]]|[t' ->]]]; constructor; pols; reflexivity. Qed.

Lemma tc_cons_eq : forall a c b, tc a c b -> cons_ty c -> b = a.
Proof.
  intros a c b H [->|[[p [t' ->]]|[t' ->]]]; inversion H; subst; auto.
  pols; destruct p; simpl in *; congruence.
Qed.

Lemma tc_cons_eq_l : forall c a b, tc c a b -> cons_ty c -> b = a.
Proof. intros; eapply tc_cons_eq; eauto; apply tc_comm; auto. Qed.

Lemma tc_cons_parts : forall a b c, tc a b c -> cons_ty c -> cons_ty a /\ cons_ty b.
Proof.
  intros a b c H [->|[[p [t' ->]]|[t' ->]]]; inversion H; subst; unfold cons_ty; pols; dpols;
  simpl in *; try discriminate; eauto 10.
Qed.

Lemma tc_cons_sum : forall a b c, tc a b c -> cons_ty a -> cons_ty b -> cons_ty c.
Proof.
  intros a b c H Ha Hb; inversion H; subst; unfold cons_ty in *; eauto.
  destruct Ha as [Ha|[[p' [t' Ha]]|[t' Ha]]]; try discriminate.
  destruct Hb as [Hb|[[p'' [t'' Hb]]|[t'' Hb]]]; try discriminate.
  inversion Ha; inversion Hb; subst. pols; simpl in *. inversion H0; subst; eauto.
Qed.

(* no cycles *)
Lemma ty_neq : forall m p t, t <> Chan m p t.
Proof. induction t; congruence. Qed.

Fixpoint tsize (t : piType) : nat := match t with Chan _ _ t' => S (tsize t') | Top => 0 end.

Lemma sub_size : forall a b, type_sub a b -> tsize a = tsize b.
Proof. intros a b H; inversion H; reflexivity. Qed.

Lemma sub_cyc : forall m p t, type_sub t (Chan m p t) -> False.
Proof. intros m p t H; apply sub_size in H; simpl in H; lia. Qed.

Lemma tr_cyc : forall m p t r, type_remove (Chan m p t) t r -> False.
Proof. intros m p t r [H _]; eapply sub_cyc; eauto. Qed.

Lemma tp_cyc : forall m p t r, type_plus (Chan m p t) t r -> False.
Proof.
  intros m p t r H; inversion H; subst.
  - eapply (ty_neq lin p2); eauto.
  - eapply (ty_neq un p2); eauto.
Qed.

Lemma tp_cyc_r : forall m p t r, type_plus t (Chan m p t) r -> False.
Proof.
  intros m p t r H; inversion H; subst.
  - eapply (ty_neq lin p1); eauto.
  - eapply (ty_neq un p1); eauto.
Qed.

(* pol order *)
Definition pol_le (p q : pol) := pol_cup p q = q.

Lemma pol_le_refl : forall p, pol_le p p.
Proof. destruct p; reflexivity. Qed.

Lemma pol_le_trans : forall p q r, pol_le p q -> pol_le q r -> pol_le p r.
Proof. unfold pol_le; destruct p, q, r; simpl; congruence. Qed.

Lemma pol_le_out : forall p q, pol_le p q -> (p = io \/ p = out) -> (q = io \/ q = out).
Proof. unfold pol_le; destruct p, q; simpl; intuition congruence. Qed.

Lemma pol_le_inp : forall p q, pol_le p q -> (p = io \/ p = inp) -> (q = io \/ q = inp).
Proof. unfold pol_le; destruct p, q; simpl; intuition congruence. Qed.

Lemma pol_le_cup : forall p q, pol_le p (pol_cup p q).
Proof. unfold pol_le; destruct p, q; reflexivity. Qed.

(* inversion of type_remove / type_plus *)
Lemma TR_inv : forall s t r, type_remove s t r ->
  (s = Top /\ t = Top /\ r = Top) \/
  (exists P a R T, s = Chan lin P T /\ t = Chan lin a T /\ r = Chan lin R T /\ pol_plus a R P) \/
  (exists P a T, s = Chan un P T /\ t = Chan un a T /\ r = s /\ pol_le a P).
Proof.
  intros s t r [H1 [H2 H3]].
  inversion H2; subst.
  - left; auto.
  - right; left; do 4 eexists; eauto.
  - right; right. assert (Hr : Chan un p2 t0 = Chan un (pol_cup p1 p2) t0) by (apply H3; unfold is_unrestricted; eauto).
    inversion Hr as [H0]. exists (pol_cup p1 p2), p1, t0. unfold pol_le.
    clear - H0; destruct p1, p2; simpl in *; try discriminate; repeat split; reflexivity.
Qed.

Lemma TR_lin : forall P a R T, pol_plus a R P -> type_remove (Chan lin P T) (Chan lin a T) (Chan lin R T).
Proof.
  intros P a R T H; split; [|split].
  - pols; destruct a, R; simpl in H; inversion H; subst; constructor.
  - constructor; auto.
  - intros [p [t' E]]; discriminate.
Qed.

Lemma TR_un : forall P a T, pol_le a P -> type_remove (Chan un P T) (Chan un a T) (Chan un P T).
Proof.
  intros P a T H; split; [|split]; auto.
  - unfold pol_le in H; destruct a, P; simpl in H; try discriminate; constructor.
  - replace (Chan un P T) with (Chan un (pol_cup a P) T) at 2 by (rewrite H; auto); constructor.
Qed.

Lemma TR_top : type_remove Top Top Top.
Proof. split; [constructor|split; [constructor|auto]]. Qed.

Lemma TP_inv : forall a b c, type_plus a b c ->
  (a = Top /\ b = Top /\ c = Top) \/
  (exists p q r T, a = Chan lin p T /\ b = Chan lin q T /\ c = Chan lin r T /\ pol_plus p q r) \/
  (exists p q T, a = Chan un p T /\ b = Chan un q T /\ c = Chan un (pol_cup p q) T).
Proof.
  intros a b c H; inversion H; subst; [left; auto| right; left; do 4 eexists; eauto | right; right; do 3 eexists; eauto].
Qed.

Lemma TR_func : forall s t r r', type_remove s t r -> type_remove s t r' -> r = r'.
Proof.
  intros s t r r' H1 H2.
  apply TR_inv in H1; apply TR_inv in H2.
  destruct H1 as [[? [? ?]]|[[P [a [R [T [? [? [? ?]]]]]]]|[P [a [T [? [? [? ?]]]]]]]];
  destruct H2 as [[? [? ?]]|[[P' [a' [R' [T' [? [? [? ?]]]]]]]|[P' [a' [T' [? [? [? ?]]]]]]]];
  subst; try discriminate; auto.
  repeat match goal with H : Chan _ _ _ = Chan _ _ _ |- _ => inversion H; clear H end; subst. pols. dpols; simpl in *; congruence.
Qed.

Ltac inv_all := repeat match goal with
  | H : type_remove _ _ _ |- _ =>
      apply TR_inv in H; destruct H as [[? [? ?]]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [? [? [? ?]]]]]]]]
  | H : type_plus _ _ _ |- _ =>
      apply TP_inv in H; destruct H as [[? [? ?]]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [? [? ?]]]]]]]
  | H : tc _ _ _ |- _ => inversion H; clear H
  | H : Chan _ _ _ = Chan _ _ _ |- _ => inversion H; clear H
  | H : Chan _ _ _ = Top |- _ => discriminate H
  | H : Top = Chan _ _ _ |- _ => discriminate H
  end; subst.

Ltac solve_tc := first [ apply tc_top | apply tc_un | (apply tc_lin; apply pp_iff; reflexivity) ].
Ltac solve_tp := first [ apply Tp_Base | (apply Tp_LinPlus; apply pp_iff; reflexivity) | apply Tp_UnPlus ].
Ltac solve_tr := first [ apply TR_top | (apply TR_lin; apply pp_iff; reflexivity) | (apply TR_un; reflexivity) ].

(* frame type update *)
Definition tupd (c t' : piType) : piType := match c with Chan un _ _ => t' | _ => c end.
Definition fupd (f f' : flag) : flag := match f, f' with ill, vis => vis | _, _ => f end.

Definition ungrow (c t' : piType) := forall p T, c = Chan un p T -> exists p', t' = Chan un p' T /\ pol_le p p'.

Ltac fin_some := repeat match goal with H: Some _ = Some _ |- _ => inversion H; clear H end; subst.

Ltac dp1 := match goal with
  | H : ppf ?p _ = _ |- _ => is_var p; destruct p
  | H : ppf _ ?p = _ |- _ => is_var p; destruct p
  | p : pol |- _ => destruct p
  end; simpl in *; try discriminate; fin_some.
Ltac dps := repeat dp1.

Lemma TR_tc : forall s c S t R r, tc s c S -> type_remove S t R -> type_remove s t r ->
  tc r (tupd c R) R /\ ungrow c R.
Proof.
  intros s c S t R r H1 H2 H3; unfold ungrow.
  inv_all; simpl; pols; dps; inv_all; simpl in *; try congruence;
  try (split; [solve_tc | intros; discriminate]);
  (split; [solve_tc | intros p0 T0 E; inversion E; subst; eexists; split; [reflexivity| apply pol_le_refl]]).
Qed.

Lemma TP_tc : forall s c S t T, tc s c S -> type_plus S t T ->
  exists r, type_plus s t r /\ tc r (tupd c T) T /\ ungrow c T.
Proof.
  intros s c S t T H1 H2; unfold ungrow; inv_all; simpl; pols; dps; inv_all; simpl in *; try congruence;
  try (eexists; split; [solve_tp|split; [solve_tc| intros; discriminate]]).
  all: eexists; split; [solve_tp|split; [solve_tc|]];
    intros p0 T0 E; inversion E; subst; eexists; split; [reflexivity| unfold pol_le; reflexivity].
Qed.

(* capabilities *)
Ltac capfin := inv_all; pols; dps; inv_all; simpl in *; try congruence; eauto 10.

Lemma cap_out1 : forall a f t m P T, tc a f (Chan lin out t) -> a = Chan m P T -> (P = out \/ P = io) ->
  a = Chan lin out t /\ f = Chan lin empty t.
Proof. intros a f t m P T H -> [-> | ->]; capfin. Qed.

Lemma cap_inp1 : forall a f t m P T, tc a f (Chan lin inp t) -> a = Chan m P T -> (P = inp \/ P = io) ->
  a = Chan lin inp t /\ f = Chan lin empty t.
Proof. intros a f t m P T H -> [-> | ->]; capfin. Qed.

Lemma cap_io : forall a1 a2 A f t m1 P1 T1 m2 P2 T2, tc a1 a2 A -> tc A f (Chan lin io t) ->
  a1 = Chan m1 P1 T1 -> (P1 = out \/ P1 = io) -> a2 = Chan m2 P2 T2 -> (P2 = inp \/ P2 = io) ->
  a1 = Chan lin out t /\ a2 = Chan lin inp t /\ f = Chan lin empty t.
Proof. intros a1 a2 A f t m1 P1 T1 m2 P2 T2 H1 H2 -> [-> | ->] -> [-> | ->]; capfin. Qed.

Lemma cap_out_sum : forall a b c m P T, tc a b c -> a = Chan m P T -> (P = out \/ P = io) ->
  exists P', c = Chan m P' T /\ (P' = out \/ P' = io).
Proof. intros a b c m P T H -> [-> | ->]; capfin. Qed.

Lemma cap_inp_sum : forall a b c m P T, tc a b c -> a = Chan m P T -> (P = inp \/ P = io) ->
  exists P', c = Chan m P' T /\ (P' = inp \/ P' = io).
Proof. intros a b c m P T H -> [-> | ->]; capfin. Qed.

(* growth *)
Definition tgrow (t t' : piType) := t = t' \/ exists p p' T, t = Chan un p T /\ t' = Chan un p' T /\ pol_le p p'.
Definition fgrow (f f' : flag) := f = f' \/ (f = ill /\ f' = vis).

Lemma tgrow_refl : forall t, tgrow t t.
Proof. left; auto. Qed.

Lemma TR_grow : forall t' t t2 t'', type_remove t' t t2 -> tgrow t' t'' ->
  exists t2'', type_remove t'' t t2'' /\ tgrow t2 t2''.
Proof.
  intros t' t t2 t'' H [<-|[p [p' [T [-> [-> Hle]]]]]]; [exists t2; split; auto; apply tgrow_refl|].
  apply TR_inv in H.
  destruct H as [[? [? ?]]|[[P [a [R [T' [? [? [? ?]]]]]]]|[P [a [T' [E [? [? ?]]]]]]]]; try discriminate.
  inversion E; subst. match goal with |- exists _, type_remove (Chan un ?p2 ?TT) _ _ /\ _ => exists (Chan un p2 TT) end; split.
  - apply TR_un; eapply pol_le_trans; eauto.
  - right; do 3 eexists; split; [reflexivity|split; [reflexivity|eauto]].
Qed.

Lemma tgrow_cons : forall t t', tgrow t t' -> cons_ty t -> cons_ty t'.
Proof.
  intros t t' [<-|[p [p' [T [-> [-> _]]]]]] H; auto. right; left; eauto.
Qed.

Definition gty (a c' : piType) := match c' with Chan un _ _ => c' | _ => a end.
Definition gfl (a c c' : flag) := match c, c' with ill, vis => vis | hid, ill => ill | _, _ => a end.

Lemma tgrow_split : forall a b c c', tc a b c -> tgrow c c' ->
  tc (gty a c') (gty b c') c' /\ tgrow a (gty a c') /\ tgrow b (gty b c').
Proof.
  intros a b c c' H [<-|[p [p' [T [-> [-> Hle]]]]]].
  - inversion H; subst; simpl; (split; [constructor; auto | split; left; auto]).
  - inversion H; subst; simpl; split; [constructor|split; (right; do 3 eexists; split; [reflexivity|split; [reflexivity|eauto]])].
Qed.

(* substitution algebra *)
Lemma S_par : forall tx1 tx2 tx sb1 sb2 sb r, tc tx1 tx2 tx -> tc sb1 sb2 sb -> type_plus sb tx r ->
  exists r1 r2, type_plus sb1 tx1 r1 /\ type_plus sb2 tx2 r2 /\ tc r1 r2 r.
Proof.
  intros tx1 tx2 tx sb1 sb2 sb r H1 H2 H3; inv_all; pols; dps; inv_all; simpl in *; try congruence;
  do 2 eexists; (split; [solve_tp|split; [solve_tp|solve_tc]]).
Qed.

Lemma S_cons : forall sb tx r, cons_ty sb -> cons_ty tx -> type_plus sb tx r -> cons_ty r.
Proof.
  intros sb tx r [->|[[p [t' ->]]|[t' ->]]] [->|[[q [t'' ->]]|[t'' ->]]] H; inv_all; unfold cons_ty; eauto.
  pols; simpl in *; fin_some; eauto.
Qed.

Lemma S_rmx : forall sb tx t t2 r, type_remove tx t t2 -> type_plus sb tx r ->
  exists t2', type_remove r t t2' /\ type_plus sb t2 t2'.
Proof.
  intros sb tx t t2 r H1 H2; inv_all; unfold pol_le in *; pols; dps; inv_all; simpl in *; try congruence;
  (eexists; split; [|solve_tp]; solve_tr).
Qed.

Lemma S_rmb : forall sb tx t t2 r, type_remove sb t t2 -> type_plus sb tx r ->
  exists t2', type_remove r t t2' /\ type_plus t2 tx t2'.
Proof.
  intros sb tx t t2 r H1 H2; inv_all; unfold pol_le in *; pols; dps; inv_all; simpl in *; try congruence;
  (eexists; split; [|solve_tp]; solve_tr).
Qed.

Lemma S_unx : forall sb P T r, type_plus sb (Chan un P T) r -> exists P', r = Chan un P' T /\ pol_le P P'.
Proof.
  intros sb P T r H; inv_all; eexists; split; eauto. unfold pol_le; dpols; reflexivity.
Qed.

Lemma S_unb : forall tx P T r, type_plus (Chan un P T) tx r -> exists P', r = Chan un P' T /\ pol_le P P'.
Proof.
  intros tx P T r H; inv_all; eexists; split; eauto. apply pol_le_cup.
Qed.

Lemma tc_unit_l : forall t1 c2 t, tc t1 c2 t -> cons_ty c2 -> tc (unit t1) c2 (unit t).
Proof.
  intros t1 c2 t H [->|[[p [t' ->]]|[t' ->]]]; inversion H; subst; simpl; try constructor; pols; dpols; simpl in *; congruence.
Qed.

Lemma tc_unit_r : forall c1 t2 t, tc c1 t2 t -> cons_ty c1 -> tc c1 (unit t2) (unit t).
Proof. intros; apply tc_comm, tc_unit_l; auto; apply tc_comm; auto. Qed.

Lemma tc_unit' : forall t, tc (unit t) t t.
Proof. intros; apply tc_comm, tc_unit. Qed.

(* ===== Split ===== *)

Definition ocomb (o1 o2 o3 : option (flag * piType)) : Prop :=
  match o1, o2, o3 with
  | None, None, None => True
  | Some e1, Some e2, Some e3 => ecomb e1 e2 e3
  | _, _, _ => False
  end.

Definition spl g1 g2 g3 := ND g1 /\ ND g2 /\ ND g3 /\ forall n, ocomb (lk g1 n) (lk g2 n) (lk g3 n).

Lemma ft_In : forall g n f t, ND g -> flagOf g n f -> typeOf g n t -> In (n, f, t) g.
Proof.
  intros g n f t Hnd Hf Ht; inversion Hf; inversion Ht; subst.
  apply In_lk in H; auto. apply In_lk in H3; auto. rewrite H in H3; inversion H3; subst; auto.
  apply lk_In; auto.
Qed.

Lemma spl_step : forall g1 g2 g3 n f1 t1 f2 t2 f3 t3, ND g3 ->
  In (n, f1, t1) g1 -> In (n, f2, t2) g2 -> In (n, f3, t3) g3 -> ecomb (f1, t1) (f2, t2) (f3, t3) ->
  spl (removeEntry n g1) (removeEntry n g2) (removeEntry n g3) -> spl g1 g2 g3.
Proof.
  intros g1 g2 g3 n f1 t1 f2 t2 f3 t3 Hnd H1 H2 H3 He [N1 [N2 [N3 HP]]].
  assert (E3 : lk (removeEntry n g3) n = None) by (apply re_lk_eq; auto).
  pose proof (HP n) as Hn. rewrite E3 in Hn.
  destruct (lk (removeEntry n g1) n) eqn:E1; destruct (lk (removeEntry n g2) n) eqn:E2; try contradiction.
  apply lk_None in E1. apply lk_None in E2.
  assert (ND1 : ND g1) by (eapply re_ND_back; eauto; eapply In_dom; eauto).
  assert (ND2 : ND g2) by (eapply re_ND_back; eauto; eapply In_dom; eauto).
  split; [auto|split; [auto|split; [auto|]]].
  intros m; destruct (nm_eq_dec m n).
  - subst. rewrite (In_lk g1 n f1 t1), (In_lk g2 n f2 t2), (In_lk g3 n f3 t3); auto.
  - rewrite <- (re_lk_neq g1 n m), <- (re_lk_neq g2 n m), <- (re_lk_neq g3 n m); auto.
Qed.

Lemma split_spl : forall g1 g2 g3 pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3 -> ND g3 -> spl g1 g2 g3.
Proof.
  intros g1 g2 g3 pf1 pf2 pf3 H; induction H; intros Hnd.
  - subst; split; [constructor|split; [constructor|split; [constructor|]]]; intros n; simpl; auto.
  - subst. apply (spl_step _ _ _ n f (Chan lin p t) g (Chan lin q t) f' (Chan lin p' t)); auto.
    + apply ft_In; auto.
    + split; simpl; auto; constructor; auto.
    + apply IHtEnv_split, re_ND; auto.
  - subst. apply (spl_step _ _ _ n f (Chan un p t) g (Chan un p t) f' (Chan un p t)); auto.
    + apply ft_In; auto.
    + split; simpl; auto; constructor; auto.
    + apply IHtEnv_split, re_ND; auto.
  - subst. apply (spl_step _ _ _ n f Top g Top f' Top); auto.
    + apply ft_In; auto.
    + split; simpl; auto; constructor; auto.
    + apply IHtEnv_split, re_ND; auto.
Qed.
Lemma spl_re : forall g1 g2 g3 n, spl g1 g2 g3 -> spl (removeEntry n g1) (removeEntry n g2) (removeEntry n g3).
Proof.
  intros g1 g2 g3 n [N1 [N2 [N3 HP]]].
  split; [apply re_ND; auto|split; [apply re_ND; auto|split; [apply re_ND; auto|]]].
  intros m; destruct (nm_eq_dec m n).
  - subst; rewrite !re_lk_eq; simpl; auto.
  - rewrite !re_lk_neq; auto.
Qed.

Lemma spl_nil : forall g1 g2, spl g1 g2 nil -> g1 = nil /\ g2 = nil.
Proof.
  intros g1 g2 [_ [_ [_ HP]]]; split; apply lk_nil_all; intros n; specialize (HP n); simpl in HP;
  destruct (lk g1 n), (lk g2 n); auto; contradiction.
Qed.

Lemma spl_split : forall k g1 g2 g3, length g3 <= k -> spl g1 g2 g3 ->
  forall pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3.
Proof.
  induction k as [|k IH]; intros g1 g2 g3 Hl Hs pf1 pf2 pf3.
  - destruct g3; [|simpl in Hl; lia]. destruct (spl_nil _ _ Hs). apply SpNil; auto.
  - destruct g3 as [|[[n f3] t3] r]; [destruct (spl_nil _ _ Hs); apply SpNil; auto|].
    pose proof Hs as [N1 [N2 [N3 HP]]].
    pose proof (HP n) as Hn. rewrite lk_cons_eq in Hn.
    destruct (lk g1 n) as [[f1 t1]|] eqn:E1; destruct (lk g2 n) as [[f2 t2]|] eqn:E2; try contradiction.
    destruct Hn as [Hf Ht]; simpl in *.
    assert (Hr : forall pa pb pc, tEnv_split (removeEntry n g1) (removeEntry n g2) (removeEntry n ((n, f3, t3) :: r)) pa pb pc).
    { intros; apply IH; [rewrite re_cons_eq; simpl in Hl; lia| apply spl_re; auto]. }
    apply lk_In in E1. apply lk_In in E2.
    assert (Hin : In (n, f3, t3) ((n, f3, t3) :: r)) by (left; auto).
    assert (pa : isMap (removeEntry n g1)) by (apply ND_isMap, re_ND; auto).
    assert (pb : isMap (removeEntry n g2)) by (apply ND_isMap, re_ND; auto).
    assert (pc : isMap (removeEntry n ((n, f3, t3) :: r))) by (apply ND_isMap, re_ND; auto).
    inversion Ht; subst.
    + apply (SpTop _ _ _ _ _ _ n f1 f3 f2 _ pa pb pc); auto.
      constructor 1 with (t := Top); auto. constructor 1 with (f := f3); auto.
    + apply (SpLin _ _ _ _ _ _ n f1 f3 f2 p q r0 t _ pa pb pc); auto.
      constructor 1 with (t := Chan lin r0 t); auto. constructor 1 with (f := f3); auto.
    + apply (SpUn _ _ _ _ _ _ n f1 f3 f2 p t _ pa pb pc); auto.
      constructor 1 with (t := Chan un p t); auto. constructor 1 with (f := f3); auto.
Qed.

Lemma spl_tsplit : forall g1 g2 g3 pf1 pf2 pf3, spl g1 g2 g3 -> tEnv_split g1 g2 g3 pf1 pf2 pf3.
Proof. intros; eapply spl_split; eauto. Qed.

(* cons *)
Lemma cons_all : forall g pf, cons g pf -> forall n f t, In (n, f, t) g -> cons_ty t.
Proof.
  intros g pf H; induction H; intros m f0 t0 Hin.
  - subst; contradiction.
  - destruct (re_In_or g n m f0 t0 Hin) as [H' | ->]; [eauto|].
    inversion H; subst. destruct (pf n f0 t0 f Top) as [_ ->]; auto. left; auto.
  - destruct (re_In_or g n m f0 t0 Hin) as [H' | ->]; [eauto|].
    inversion H; subst. destruct (pf n f0 t0 f (Chan un p t)) as [_ ->]; auto. right; left; eauto.
  - destruct (re_In_or g n m f0 t0 Hin) as [H' | ->]; [eauto|].
    inversion H; subst. destruct (pf n f0 t0 f (Chan lin empty t)) as [_ ->]; auto. right; right; eauto.
Qed.

Lemma all_cons : forall k g, length g <= k -> (forall n f t, In (n, f, t) g -> cons_ty t) -> forall pf, cons g pf.
Proof.
  induction k as [|k IH]; intros g Hl Ha pf.
  - destruct g; [apply Co_nil; auto| simpl in Hl; lia].
  - destruct g as [|[[n f] t] r]; [apply Co_nil; auto|].
    assert (Hr : forall pf', cons (removeEntry n ((n, f, t) :: r)) pf').
    { rewrite re_cons_eq. intros; apply IH; [simpl in Hl; lia|]. intros; eapply Ha; right; eauto. }
    assert (Hin : In (n, f, t) ((n, f, t) :: r)) by (left; auto).
    destruct (Ha n f t Hin) as [->|[[p [t' ->]]|[t' ->]]].
    + eapply Co_top; [constructor 1 with (f := f); eauto| apply Hr]. Unshelve. apply re_isMap; auto.
    + eapply Co_un; [constructor 1 with (f := f); eauto| apply Hr]. Unshelve. apply re_isMap; auto.
    + eapply Co_lin; [constructor 1 with (f := f); eauto| apply Hr]. Unshelve. apply re_isMap; auto.
Qed.

Lemma all_cons' : forall g, (forall n f t, In (n, f, t) g -> cons_ty t) -> forall pf, cons g pf.
Proof. intros; eapply all_cons; eauto. Qed.

Lemma cons_lk : forall g pf, cons g pf -> forall n f t, lk g n = Some (f, t) -> cons_ty t.
Proof. intros; eapply cons_all; eauto; apply lk_In; eauto. Qed.

Lemma lk_cons_all : forall g, ND g -> (forall n f t, lk g n = Some (f, t) -> cons_ty t) -> forall pf, cons g pf.
Proof. intros; apply all_cons'; intros; eapply H0; apply In_lk; eauto. Qed.

Lemma vp_In : forall g n f t, In (n, f, t) (vis_proj g) <-> In (n, f, t) g /\ f = vis.
Proof.
  induction g as [|[[[a1 a2] f'] t'] r IH]; simpl; intros n f t; [tauto|].
  destruct f'; simpl; rewrite IH; intuition (try congruence); inversion H0; subst; auto.
Qed.

Lemma ip_In : forall g n f t, In (n, f, t) (ill_proj g) <-> In (n, f, t) g /\ f = ill.
Proof.
  induction g as [|[[[a1 a2] f'] t'] r IH]; simpl; intros n f t; [tauto|].
  destruct f'; simpl; rewrite IH; intuition (try congruence); inversion H0; subst; auto.
Qed.

Lemma cons_vi : forall g pf, cons (vis_proj g ++ ill_proj g) pf ->
  forall n f t, lk g n = Some (f, t) -> f <> hid -> cons_ty t.
Proof.
  intros g pf H n f t Hl Hf. apply lk_In in Hl. apply (cons_all _ pf H n f t). apply in_app_iff.
  destruct f; [congruence| right; apply ip_In; auto | left; apply vp_In; auto].
Qed.

Lemma vi_cons : forall g, (forall n f t, lk g n = Some (f, t) -> f <> hid -> cons_ty t) -> ND g ->
  forall pf, cons (vis_proj g ++ ill_proj g) pf.
Proof.
  intros g H Hnd pf; apply all_cons'; intros n f t Hin. apply in_app_iff in Hin.
  destruct Hin as [Hin|Hin]; [apply vp_In in Hin|apply ip_In in Hin]; destruct Hin as [Hin ->];
  eapply H; try (apply In_lk; eauto); congruence.
Qed.

(* proof irrelevance *)
Lemma cons_pf : forall g pf, cons g pf -> forall pf', cons g pf'.
Proof. intros g pf H pf'; destruct H; [apply Co_nil|eapply Co_top|eapply Co_un|eapply Co_lin]; eauto. Qed.

Lemma split_pf : forall g1 g2 g3 pf1 pf2 pf3, tEnv_split g1 g2 g3 pf1 pf2 pf3 ->
  forall pf1' pf2' pf3', tEnv_split g1 g2 g3 pf1' pf2' pf3'.
Proof.
  intros g1 g2 g3 pf1 pf2 pf3 H pf1' pf2' pf3'; destruct H;
  [apply SpNil|eapply SpLin|eapply SpUn|eapply SpTop]; eauto.
Qed.

Lemma tc_pf : forall g pf p, typeCheck g pf p -> forall pf', typeCheck g pf' p.
Proof.
  intros g pf p H pf'; destruct H.
  - apply TNil; eapply cons_pf; eauto.
  - eapply TNew; eauto.
  - eapply TPar; eauto using split_pf.
  - eapply TOutL; eauto.
  - eapply TOutUn; eauto.
  - eapply TInL; eauto.
  - eapply TInUn; eauto.
  - eapply TInU; eauto.
Qed.

(* spl algebra *)
Lemma ocomb_none3 : forall o1 o2, ocomb o1 o2 None -> o1 = None /\ o2 = None.
Proof. intros [|] [|]; simpl; tauto. Qed.

Lemma spl_dom1 : forall g1 g2 g3 n, spl g1 g2 g3 -> (lk g1 n = None <-> lk g3 n = None).
Proof.
  intros g1 g2 g3 n [_ [_ [_ HP]]]; specialize (HP n);
  destruct (lk g1 n), (lk g2 n), (lk g3 n); simpl in HP; split; intros; try contradiction; congruence.
Qed.

Lemma spl_dom2 : forall g1 g2 g3 n, spl g1 g2 g3 -> (lk g2 n = None <-> lk g3 n = None).
Proof.
  intros g1 g2 g3 n [_ [_ [_ HP]]]; specialize (HP n);
  destruct (lk g1 n), (lk g2 n), (lk g3 n); simpl in HP; split; intros; try contradiction; congruence.
Qed.

Lemma spl_comm : forall g1 g2 g3, spl g1 g2 g3 -> spl g2 g1 g3.
Proof.
  intros g1 g2 g3 [N1 [N2 [N3 HP]]]; split; [auto|split; [auto|split; [auto|]]].
  intros n; specialize (HP n); destruct (lk g1 n), (lk g2 n), (lk g3 n); simpl in *; auto.
  apply ecomb_comm; auto.
Qed.

Lemma spl_ext : forall g1 g2 g3 h1 h2 h3, spl g1 g2 g3 -> ND h1 -> ND h2 -> ND h3 ->
  ext g1 h1 -> ext g2 h2 -> ext g3 h3 -> spl h1 h2 h3.
Proof.
  intros g1 g2 g3 h1 h2 h3 [_ [_ [_ HP]]] N1 N2 N3 E1 E2 E3; split; [auto|split; [auto|split; [auto|]]].
  intros n; rewrite <- E1, <- E2, <- E3; auto.
Qed.

Lemma spl_ex : forall A B, ND A -> ND B -> (forall n, lk A n = None <-> lk B n = None) ->
  (forall n ea eb, lk A n = Some ea -> lk B n = Some eb -> exists ec, ecomb ea eb ec) ->
  exists C, spl A B C.
Proof.
  intros A B NA NB Hd Hc.
  destruct (env_of (domain A) (fun n => match lk A n, lk B n with Some ea, Some eb => ecombf ea eb | _, _ => None end))
    as [C [NC HC]]; auto.
  - intros n; rewrite dom_iff. destruct (lk A n) as [ea|] eqn:EA.
    + destruct (lk B n) as [eb|] eqn:EB; [|apply Hd in EB; congruence].
      destruct (Hc n ea eb) as [ec Hec]; auto. apply ecomb_iff in Hec; rewrite Hec. split; congruence.
    + split; congruence.
  - exists C; split; [auto|split; [auto|split; [auto|]]].
    intros n; rewrite HC. destruct (lk A n) as [ea|] eqn:EA.
    + destruct (lk B n) as [eb|] eqn:EB; [|apply Hd in EB; congruence].
      destruct (Hc n ea eb) as [ec Hec]; auto. pose proof Hec as Hec'. apply ecomb_iff in Hec; rewrite Hec. simpl; auto.
    + destruct (lk B n) eqn:EB; [apply Hd in EA; congruence|]. simpl; auto.
Qed.

Lemma spl_assoc : forall A B X C D, spl A B X -> spl X C D -> exists Y, spl B C Y /\ spl A Y D.
Proof.
  intros A B X C D H1 H2.
  destruct (spl_ex B C) as [Y HY].
  - destruct H1 as [_ [? _]]; auto.
  - destruct H2 as [_ [? _]]; auto.
  - intros n; rewrite (spl_dom2 _ _ _ n H1), (spl_dom1 _ _ _ n H2), (spl_dom2 _ _ _ n H2); tauto.
  - intros n ea eb Ea Eb. destruct H1 as [_ [_ [_ P1]]]; destruct H2 as [_ [_ [_ P2]]].
    specialize (P1 n); specialize (P2 n). rewrite Ea in P1; rewrite Eb in P2.
    destruct (lk A n), (lk X n), (lk D n); simpl in *; try contradiction.
    destruct (ecomb_assoc _ _ _ _ _ P1 P2) as [y [Y1 Y2]]; eauto.
  - exists Y; split; auto.
    destruct H1 as [NA [NB [NX P1]]]; destruct H2 as [_ [NC [ND' P2]]]; destruct HY as [_ [_ [NY PY]]].
    split; [auto|split; [auto|split; [auto|]]].
    intros n; specialize (P1 n); specialize (P2 n); specialize (PY n).
    destruct (lk A n), (lk B n), (lk X n), (lk C n), (lk D n), (lk Y n); simpl in *; try contradiction; auto.
    destruct (ecomb_assoc _ _ _ _ _ P1 P2) as [y [Y1 Y2]].
    rewrite (ecomb_func _ _ _ _ PY Y1); auto.
Qed.

Lemma spl_assoc' : forall A B C Y D, spl B C Y -> spl A Y D -> exists X, spl A B X /\ spl X C D.
Proof.
  intros A B C Y D H1 H2.
  apply spl_comm in H1; apply spl_comm in H2.
  destruct (spl_assoc _ _ _ _ _ H1 H2) as [X [X1 X2]].
  exists X; split; apply spl_comm; auto.
Qed.

Lemma spl_rot : forall A B C Y D, spl B C Y -> spl A Y D -> exists Z, spl A C Z /\ spl B Z D.
Proof.
  intros A B C Y D H1 H2.
  destruct (spl_assoc' _ _ _ _ _ H1 H2) as [X [X1 X2]].
  apply spl_comm in X1.
  destruct (spl_assoc _ _ _ _ _ X1 X2) as [Z [Z1 Z2]]; eauto.
Qed.

Lemma spl_lk : forall g1 g2 g3 n e1 e2 e3, spl g1 g2 g3 ->
  lk g1 n = Some e1 -> lk g2 n = Some e2 -> lk g3 n = Some e3 -> ecomb e1 e2 e3.
Proof.
  intros g1 g2 g3 n e1 e2 e3 [_ [_ [_ HP]]] E1 E2 E3; specialize (HP n); rewrite E1, E2, E3 in HP; auto.
Qed.

Lemma spl_lk3 : forall g1 g2 g3 n e3, spl g1 g2 g3 -> lk g3 n = Some e3 ->
  exists e1 e2, lk g1 n = Some e1 /\ lk g2 n = Some e2 /\ ecomb e1 e2 e3.
Proof.
  intros g1 g2 g3 n e3 [_ [_ [_ HP]]] E3; specialize (HP n); rewrite E3 in HP.
  destruct (lk g1 n), (lk g2 n); simpl in *; try contradiction; eauto.
Qed.

Lemma spl_lk1 : forall g1 g2 g3 n e1, spl g1 g2 g3 -> lk g1 n = Some e1 ->
  exists e2 e3, lk g2 n = Some e2 /\ lk g3 n = Some e3 /\ ecomb e1 e2 e3.
Proof.
  intros g1 g2 g3 n e1 [_ [_ [_ HP]]] E1; specialize (HP n); rewrite E1 in HP.
  destruct (lk g2 n), (lk g3 n); simpl in *; try contradiction; eauto.
Qed.

Lemma spl_lk2 : forall g1 g2 g3 n e2, spl g1 g2 g3 -> lk g2 n = Some e2 ->
  exists e1 e3, lk g1 n = Some e1 /\ lk g3 n = Some e3 /\ ecomb e1 e2 e3.
Proof.
  intros g1 g2 g3 n e2 [_ [_ [_ HP]]] E2; specialize (HP n); rewrite E2 in HP.
  destruct (lk g1 n), (lk g3 n); simpl in *; try contradiction; eauto.
Qed.

(* ===== TyLem ===== *)

Fixpoint binders (p : dproc) : list (nat * nat) :=
  match p with
  | dZero => nil
  | dBang _ _ y1 y2 q => (y1, y2) :: binders q
  | dInp _ _ y1 y2 q => (y1, y2) :: binders q
  | dOut _ _ _ _ q => binders q
  | dPar p q => binders p ++ binders q
  | dNu _ _ q => binders q
  end.

(* lookups in the environments built by the typing rules *)
Lemma lk_upd : forall n f t g m,
  lk ((n, f, t) :: removeEntry n g) m = if nm_eq_dec n m then Some (f, t) else lk g m.
Proof.
  intros; rewrite lk_cons; destruct (nm_eq_dec n m); auto. rewrite re_lk_neq; auto.
Qed.

Lemma ND_upd : forall n f t g, ND g -> ND ((n, f, t) :: removeEntry n g).
Proof.
  intros; apply ND_cons; split; [apply lk_None, re_lk_eq; auto| apply re_ND; auto].
Qed.

Lemma lk_upd2 : forall u f1 t1 v f2 t2 g m, u <> v ->
  lk ((u, f1, t1) :: (v, f2, t2) :: removeEntry v (removeEntry u g)) m =
  if nm_eq_dec u m then Some (f1, t1) else if nm_eq_dec v m then Some (f2, t2) else lk g m.
Proof.
  intros; rewrite !lk_cons; destruct (nm_eq_dec u m); auto; destruct (nm_eq_dec v m); auto.
  rewrite !re_lk_neq; auto.
Qed.

Lemma ND_upd2 : forall u f1 t1 v f2 t2 g, u <> v -> ND g ->
  ND ((u, f1, t1) :: (v, f2, t2) :: removeEntry v (removeEntry u g)).
Proof.
  intros; apply ND_cons; split.
  - simpl. intros [E|Hin]; [congruence|]. apply re_dom in Hin. apply lk_None in Hin; auto.
    apply re_lk_eq; auto.
  - apply ND_upd. apply re_ND; auto.
Qed.

Lemma lk_inl : forall u f1 t1 x f2 t2 g m, u <> x ->
  lk ((u, f1, t1) :: (x, f2, t2) :: removeEntry u g) m =
  if nm_eq_dec u m then Some (f1, t1) else if nm_eq_dec x m then Some (f2, t2) else lk g m.
Proof.
  intros; rewrite !lk_cons; destruct (nm_eq_dec u m); auto; destruct (nm_eq_dec x m); auto.
  rewrite !re_lk_neq; auto.
Qed.

Lemma ND_inl : forall u f1 t1 x f2 t2 g, u <> x -> ND g -> lk g x = None ->
  ND ((u, f1, t1) :: (x, f2, t2) :: removeEntry u g).
Proof.
  intros; apply ND_cons; split.
  - simpl. intros [E|Hin]; [congruence|]. apply lk_None in Hin; auto. apply re_lk_eq; auto.
  - apply ND_cons; split; [|apply re_ND; auto].
    intro Hin; apply re_dom in Hin; apply lk_None in Hin; auto.
Qed.

Lemma ND_add : forall x f t g, ND g -> lk g x = None -> ND ((x, f, t) :: g).
Proof. intros; apply ND_cons; split; auto; apply lk_None; auto. Qed.

Lemma uv_neq : forall g u v p t t' t2, ND g -> In (u, vis, Chan lin p t) g -> In (v, vis, t') g ->
  type_remove t' t t2 -> u <> v.
Proof.
  intros g u v p t t' t2 Hnd H1 H2 H3 ->.
  apply In_lk in H1; auto; apply In_lk in H2; auto. rewrite H1 in H2; inversion H2; subst.
  eapply tr_cyc; eauto.
Qed.

Lemma In_lk' : forall g n f t, ND g -> In (n, f, t) g -> lk g n = Some (f, t).
Proof. intros; apply In_lk; auto. Qed.

(* domain of inner envs *)
Lemma pmax_upd : forall n f t g, lk g n <> None -> pmax (domain ((n, f, t) :: removeEntry n g)) = pmax (domain g).
Proof.
  intros n f t g H; apply samedom_pmax; intros m; rewrite lk_upd.
  destruct (nm_eq_dec n m); subst; split; congruence.
Qed.

Lemma pmax_add_small : forall x f t g, snd x < pmax (domain g) -> pmax (domain ((x, f, t) :: g)) = pmax (domain g).
Proof. intros; simpl; apply pmax_cons_small; auto. Qed.

(* general transport lemma *)
Definition egrow (L : list (nat * nat)) (n : nat * nat) (e e' : flag * piType) : Prop :=
  (fgrow (fst e) (fst e') /\ tgrow (snd e) (snd e')) \/
  (fst e = hid /\ fst e' = ill /\ snd e = snd e' /\ cons_ty (snd e) /\ ~ In n L).

Definition orel (p : dproc) (n : nat * nat) (o o' : option (flag * piType)) : Prop :=
  match o, o' with
  | None, None => True
  | None, Some (f', t') => f' = ill /\ cons_ty t' /\ ~ In n (binders p)
  | Some e, Some e' => egrow (secLabs p) n e e'
  | Some _, None => False
  end.

Lemma egrow_refl : forall L n e, egrow L n e e.
Proof. intros; left; split; [left; auto| apply tgrow_refl]. Qed.

Lemma orel_mono : forall p p0 n o o', (forall x, In x (binders p0) -> In x (binders p)) ->
  (forall x, In x (secLabs p0) -> In x (secLabs p)) -> orel p n o o' -> orel p0 n o o'.
Proof.
  intros p p0 n [[f t]|] [[f' t']|] Hb Hl H; simpl in *; auto.
  - destruct H as [H|[? [? [? [? H]]]]]; [left; auto| right; repeat split; auto].
  - destruct H as [? [? H]]; repeat split; auto.
Qed.

Lemma orel_dom : forall p g h, (forall n, orel p n (lk g n) (lk h n)) -> forall n, lk g n <> None -> lk h n <> None.
Proof.
  intros p g h H n Hn; specialize (H n); destruct (lk g n), (lk h n); simpl in *; congruence.
Qed.

Lemma orel_vis_lin : forall p n P t o', orel p n (Some (vis, Chan lin P t)) o' -> o' = Some (vis, Chan lin P t).
Proof.
  intros p n P t [[f' t']|] H; simpl in H; [|contradiction].
  destruct H as [[Hf Ht]|[? _]]; [|discriminate].
  destruct Hf as [Hf|[? _]]; [|discriminate]. simpl in *; subst.
  destruct Ht as [Ht|[? [? [? [? _]]]]]; [subst; auto|discriminate].
Qed.

Lemma orel_vis : forall p n t o', orel p n (Some (vis, t)) o' -> exists t', o' = Some (vis, t') /\ tgrow t t'.
Proof.
  intros p n t [[f' t']|] H; simpl in H; [|contradiction].
  destruct H as [[Hf Ht]|[? _]]; [|discriminate].
  destruct Hf as [Hf|[? _]]; [|discriminate]. simpl in *; subst; eauto.
Qed.

Lemma gty_tc : forall a b c, tc a b c -> gty a c = a /\ gty b c = b.
Proof. intros a b c H; inversion H; subst; simpl; auto. Qed.

Lemma GW : forall g pf p, typeCheck g pf p -> ND g -> forall h pfh, ND h ->
  (forall n, orel p n (lk g n) (lk h n)) -> typeCheck h pfh p.
Proof.
  intros g pf p H; induction H; intros Hnd h pfh Hndh Hr.
  - (* TNil *)
    apply TNil. apply lk_cons_all; auto. intros n f t Hl. specialize (Hr n); rewrite Hl in Hr.
    destruct (lk g n) as [[f0 t0]|] eqn:E; simpl in Hr; [|tauto].
    destruct Hr as [[_ Ht]|[_ [_ [He [Hc _]]]]]; simpl in *.
    + eapply tgrow_cons; eauto. eapply cons_lk; eauto.
    + subst; auto.
  - (* TNew *)
    pose proof (Hr n) as Hn. rewrite (In_lk g n hid t) in Hn; auto.
    destruct (lk h n) as [[f' t']|] eqn:E; simpl in Hn; [|contradiction].
    destruct Hn as [[Hf Ht]|[_ [_ [_ [_ Hl]]]]]; [simpl in Hf, Ht|simpl in Hl].
    + destruct Hf as [Hf|[? _]]; [|discriminate]. subst f'.
      eapply TNew with (t := t'); [apply lk_In; auto|].
      apply IHtypeCheck. apply ND_upd; auto. apply ND_upd; auto.
      intros m; rewrite !lk_upd. destruct (nm_eq_dec n m).
      * subst; simpl; left; split; [left; auto| auto].
      * rewrite ?re_lk_neq by auto. eapply orel_mono; [| |apply Hr]; simpl; intros; auto. apply in_app_iff; auto.
    + exfalso; apply Hl. destruct n; simpl; apply in_app_iff; right; left; auto.
      Unshelve. apply ND_isMap, ND_upd; auto.
  - (* TPar *)
    pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    pose proof Hs as [N1 [N2 [_ HP]]].
    set (mkh := fun gi : typeEnv => mk (domain h) (fun n => match lk g n, lk gi n, lk h n with
       | Some (f, t), Some (fi, ti), Some (f', t') => (gfl fi f f', gty ti t')
       | _, _, Some e' => e'
       | _, _, None => dflt end)).
    assert (Hmk : forall gi n, lk (mkh gi) n = match lk h n with None => None | Some (f', t') =>
       Some (match lk g n, lk gi n with Some (f, t), Some (fi, ti) => (gfl fi f f', gty ti t') | _, _ => (f', t') end) end).
    { intros gi n; unfold mkh; rewrite mk_lk. destruct (in_dec nm_eq_dec n (domain h)) as [Hi|Hi].
      - apply dom_iff in Hi. destruct (lk h n) as [[f' t']|]; [|congruence].
        destruct (lk g n) as [[f t]|]; destruct (lk gi n) as [[fi ti]|]; auto.
      - rewrite dom_iff in Hi. destruct (lk h n); auto. exfalso; apply Hi; congruence. }
    assert (NM : forall gi, ND (mkh gi)) by (intros; apply mk_ND; auto).
    assert (Hsp : spl (mkh g1) (mkh g2) h /\ (forall n, orel p1 n (lk g1 n) (lk (mkh g1) n)) /\
                  (forall n, orel p2 n (lk g2 n) (lk (mkh g2) n))).
    { split; [split; [auto|split; [auto|split; [auto|]]]|split]; intros n; rewrite !Hmk;
      specialize (Hr n); specialize (HP n);
      destruct (lk g n) as [[f t]|] eqn:E; destruct (lk g1 n) as [[f1 t1]|] eqn:E1;
      destruct (lk g2 n) as [[f2 t2]|] eqn:E2; destruct (lk h n) as [[f' t']|] eqn:Eh;
      simpl in HP; try contradiction; simpl in Hr; simpl; auto;
      try (destruct Hr as [-> [Hc Hb]]; try (split; [apply fp_iff; reflexivity| apply tc_self; auto]);
           try (repeat split; auto; intro; apply Hb; simpl; apply in_app_iff; auto); fail);
      destruct HP as [Hf Ht]; simpl in Hf, Ht.
      - destruct Hr as [[Hfg Htg]|[Hh [Hi [He [Hc Hl]]]]]; simpl in *; subst.
        + destruct (tgrow_split _ _ _ _ Ht Htg) as [A [B C]]. split; simpl; auto.
          destruct Hfg as [<-|[-> ->]]; pols; [destruct f1, f2, f; simpl in *; congruence|].
          destruct f1, f2; simpl in *; congruence.
        + destruct (gty_tc _ _ _ Ht) as [G1 G2]; rewrite ?G1, ?G2. split; simpl; auto.
          pols; destruct f1, f2; simpl in *; try congruence.
      - destruct Hr as [[Hfg Htg]|[Hh [Hi [He [Hc Hl]]]]]; simpl in *; subst.
        + destruct (tgrow_split _ _ _ _ Ht Htg) as [A [B C]]. left; simpl; split; auto.
          destruct Hfg as [<-|[-> ->]]; pols; [destruct f1, f2, f; simpl in *; try congruence; left; auto|].
          destruct f1, f2; simpl in *; try congruence; right; auto.
        + destruct (gty_tc _ _ _ Ht) as [G1 G2]; rewrite ?G1, ?G2. destruct (tc_cons_parts _ _ _ Ht Hc) as [Hc1 Hc2].
          pols; destruct f1, f2; simpl in *; try congruence.
          * right; repeat split; auto. intro; apply Hl; simpl; apply in_app_iff; auto.
          * left; split; [left; auto| apply tgrow_refl].
      - destruct Hr as [[Hfg Htg]|[Hh [Hi [He [Hc Hl]]]]]; simpl in *; subst.
        + destruct (tgrow_split _ _ _ _ Ht Htg) as [A [B C]]. left; simpl; split; auto.
          destruct Hfg as [<-|[-> ->]]; pols; [destruct f1, f2, f; simpl in *; try congruence; left; auto|].
          destruct f1, f2; simpl in *; try congruence; right; auto.
        + destruct (gty_tc _ _ _ Ht) as [G1 G2]; rewrite ?G1, ?G2. destruct (tc_cons_parts _ _ _ Ht Hc) as [Hc1 Hc2].
          pols; destruct f1, f2; simpl in *; try congruence.
          * left; split; [left; auto| apply tgrow_refl].
          * right; repeat split; auto. intro; apply Hl; simpl; apply in_app_iff; auto. }
    destruct Hsp as [Hsp [Hr1 Hr2]].
    eapply TPar with (g1 := mkh g1) (g2 := mkh g2).
    + apply spl_tsplit; eauto.
    + eapply IHtypeCheck1; eauto.
    + eapply IHtypeCheck2; eauto.
    Unshelve. all: apply ND_isMap; auto.
  - (* TOutL *)
    assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    pose proof (Hr u) as Hu. rewrite (In_lk g u vis (Chan lin p t)) in Hu; auto. apply orel_vis_lin in Hu.
    pose proof (Hr v) as Hv. rewrite (In_lk g v vis t') in Hv; auto. apply orel_vis in Hv as [t'' [Hv Hg]].
    destruct (TR_grow _ _ _ _ H0 Hg) as [t2'' [Htr Hg2]].
    eapply TOutL with (t' := t'') (t2 := t2''); eauto; try (apply lk_In; auto).
    apply IHtypeCheck. apply ND_upd2; auto. apply ND_upd2; auto.
    intros m; rewrite !lk_upd2; auto. destruct (nm_eq_dec u m); [apply egrow_refl|].
    destruct (nm_eq_dec v m); [left; simpl; split; auto; left; auto|].
    eapply orel_mono; [| |apply Hr]; simpl; auto.
    Unshelve. apply ND_isMap, ND_upd2; auto.
  - (* TOutUn *)
    pose proof (Hr u) as Hu. rewrite (In_lk g u vis (Chan un p t)) in Hu; auto. apply orel_vis in Hu as [tu [Hu Hgu]].
    pose proof (Hr v) as Hv. rewrite (In_lk g v vis t') in Hv; auto. apply orel_vis in Hv as [t'' [Hv Hg]].
    destruct (TR_grow _ _ _ _ H0 Hg) as [t2'' [Htr Hg2]].
    destruct Hgu as [<-|[p0 [p' [T [E1 [-> Hle]]]]]].
    + eapply TOutUn with (t' := t'') (t2 := t2''); eauto; try (apply lk_In; auto).
      apply IHtypeCheck. apply ND_upd; auto. apply ND_upd; auto.
      intros m; rewrite !lk_upd. destruct (nm_eq_dec v m); [left; simpl; split; auto; left; auto|].
      eapply orel_mono; [| |apply Hr]; simpl; auto.
    + inversion E1; subst.
      eapply TOutUn with (p := p') (t' := t'') (t2 := t2''); eauto; try (apply lk_In; auto).
      eapply pol_le_out; eauto.
      apply IHtypeCheck. apply ND_upd; auto. apply ND_upd; auto.
      intros m; rewrite !lk_upd. destruct (nm_eq_dec v m); [left; simpl; split; auto; left; auto|].
      eapply orel_mono; [| |apply Hr]; simpl; auto.
    Unshelve. all: apply ND_isMap, ND_upd; auto.
  - (* TInL *)
    destruct x as [x1 x2]; cbn [fst snd] in *.
    assert (Hx : lk g (x1, x2) = None) by (apply lk_None; auto).
    assert (Hux : u <> (x1, x2)) by (intro E; subst; apply H1; eapply In_dom; eauto).
    pose proof (Hr u) as Hu. rewrite (In_lk g u vis (Chan lin p t)) in Hu; auto. apply orel_vis_lin in Hu.
    assert (Hxh : lk h (x1, x2) = None).
    { pose proof (Hr (x1, x2)) as Hx'. rewrite Hx in Hx'. destruct (lk h (x1, x2)) as [[f' t']|]; auto.
      destruct Hx' as [_ [_ Hb]]; exfalso; apply Hb; left; auto. }
    eapply TInL with (x := (x1, x2)); eauto; try (apply lk_In; auto).
    + apply lk_None; auto.
    + eapply Nat.lt_le_trans; eauto. apply subdom_pmax. eapply orel_dom; eauto.
    + apply IHtypeCheck. apply ND_inl; auto. apply ND_inl; auto.
      intros m; rewrite !lk_inl; auto. destruct (nm_eq_dec u m); [apply egrow_refl|].
      destruct (nm_eq_dec (x1, x2) m); [apply egrow_refl|].
      eapply orel_mono; [| |apply Hr]; simpl; auto.
    Unshelve. apply ND_isMap, ND_inl; auto.
  - (* TInUn *)
    destruct x as [x1 x2]; cbn [fst snd] in *.
    assert (Hx : lk g (x1, x2) = None) by (apply lk_None; auto).
    pose proof (Hr u) as Hu. rewrite (In_lk g u vis (Chan un p t)) in Hu; auto. apply orel_vis in Hu as [tu [Hu Hgu]].
    assert (Hxh : lk h (x1, x2) = None).
    { pose proof (Hr (x1, x2)) as Hx'. rewrite Hx in Hx'. destruct (lk h (x1, x2)) as [[f' t']|]; auto.
      destruct Hx' as [_ [_ Hb]]; exfalso; apply Hb; left; auto. }
    assert (Hin : forall pf', typeCheck ((x1, x2, vis, t) :: h) pf' q).
    { intros; apply IHtypeCheck. apply ND_add; auto. apply ND_add; auto.
      intros m; rewrite !lk_cons. destruct (nm_eq_dec (x1, x2) m); [apply egrow_refl|].
      eapply orel_mono; [| |apply Hr]; simpl; auto. }
    destruct Hgu as [<-|[p0 [p' [T [E1 [-> Hle]]]]]].
    + eapply TInUn with (x := (x1, x2)); eauto; try (apply lk_In; auto).
      * apply lk_None; auto.
      * eapply Nat.lt_le_trans; eauto. apply subdom_pmax. eapply orel_dom; eauto.
    + inversion E1; subst.
      eapply TInUn with (p := p') (x := (x1, x2)); eauto; try (apply lk_In; auto).
      * eapply pol_le_inp; eauto.
      * apply lk_None; auto.
      * eapply Nat.lt_le_trans; eauto. apply subdom_pmax. eapply orel_dom; eauto.
    Unshelve. all: apply ND_isMap, ND_add; auto.
  - (* TInU *)
    destruct x as [x1 x2]; cbn [fst snd] in *.
    assert (Hx : lk g (x1, x2) = None) by (apply lk_None; auto).
    pose proof (Hr u) as Hu. rewrite (In_lk g u vis (Chan un p t)) in Hu; auto. apply orel_vis in Hu as [tu [Hu Hgu]].
    assert (Hxh : lk h (x1, x2) = None).
    { pose proof (Hr (x1, x2)) as Hx'. rewrite Hx in Hx'. destruct (lk h (x1, x2)) as [[f' t']|]; auto.
      destruct Hx' as [_ [_ Hb]]; exfalso; apply Hb; left; auto. }
    assert (Hin : forall pf', typeCheck ((x1, x2, vis, t) :: h) pf' q).
    { intros; apply IHtypeCheck. apply ND_add; auto. apply ND_add; auto.
      intros m; rewrite !lk_cons. destruct (nm_eq_dec (x1, x2) m); [apply egrow_refl|].
      eapply orel_mono; [| |apply Hr]; simpl; auto. }
    assert (Hc : forall pf', cons (vis_proj h ++ ill_proj h) pf').
    { apply vi_cons; auto. intros n f t0 Hl Hf. specialize (Hr n); rewrite Hl in Hr.
      destruct (lk g n) as [[f0 t1]|] eqn:E; simpl in Hr; [|tauto].
      destruct Hr as [[Hfg Ht]|[_ [_ [He [Hc _]]]]]; simpl in *; [|subst; auto].
      eapply tgrow_cons; eauto. eapply cons_vi; eauto. destruct Hfg as [<-|[-> _]]; congruence. }
    destruct Hgu as [<-|[p0 [p' [T [E1 [-> Hle]]]]]].
    + eapply TInU with (x := (x1, x2)); eauto; try (apply lk_In; auto).
      * apply lk_None; auto.
      * eapply Nat.lt_le_trans; eauto. apply subdom_pmax. eapply orel_dom; eauto.
    + inversion E1; subst.
      eapply TInU with (p := p') (x := (x1, x2)); eauto; try (apply lk_In; auto).
      * eapply pol_le_inp; eauto.
      * apply lk_None; auto.
      * eapply Nat.lt_le_trans; eauto. apply subdom_pmax. eapply orel_dom; eauto.
    Unshelve. all: try (apply ND_isMap, ND_add; auto). all: eapply isMap_sub; [|exact pfh]; intros [[n0 f0] t0] He; apply in_app_iff in He; destruct He as [He|He]; [apply vp_In in He|apply ip_In in He]; tauto.
Qed.

Lemma TC_ext : forall g pf p, typeCheck g pf p -> ND g -> forall h pfh, ND h -> ext g h -> typeCheck h pfh p.
Proof.
  intros g pf p H Hnd h pfh Hndh He; eapply GW; eauto.
  intros n; rewrite He; destruct (lk h n); simpl; auto; apply egrow_refl.
Qed.

Lemma TC_weak : forall g pf p, typeCheck g pf p -> ND g -> forall h pfh, ND h ->
  (forall n e, lk g n = Some e -> lk h n = Some e) ->
  (forall n f t, lk g n = None -> lk h n = Some (f, t) -> f = ill /\ cons_ty t /\ ~ In n (binders p)) ->
  typeCheck h pfh p.
Proof.
  intros g pf p H Hnd h pfh Hndh H1 H2; eapply GW; eauto.
  intros n; destruct (lk g n) as [e|] eqn:E.
  - rewrite (H1 n e E); simpl; apply egrow_refl.
  - destruct (lk h n) as [[f t]|] eqn:E'; simpl; auto.
Qed.

Lemma NoDup_app' : forall (l1 l2 : list (nat * nat)), NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a r IH]; simpl; intros l2 H1 H2 H3; auto.
  inversion H1; subst. constructor.
  - rewrite in_app_iff; intros [A|A]; [contradiction| eapply H3; eauto].
  - apply IH; auto.
Qed.

Lemma pmax_upd2 : forall u f1 t1 v f2 t2 g, u <> v -> lk g u <> None -> lk g v <> None ->
  pmax (domain ((u, f1, t1) :: (v, f2, t2) :: removeEntry v (removeEntry u g))) = pmax (domain g).
Proof.
  intros; apply samedom_pmax; intros m; rewrite lk_upd2; auto.
  destruct (nm_eq_dec u m); [subst; split; congruence|].
  destruct (nm_eq_dec v m); [subst; split; congruence| tauto].
Qed.

Lemma pmax_inl : forall u f1 t1 x f2 t2 g, u <> x -> lk g u <> None -> snd x < pmax (domain g) ->
  pmax (domain ((u, f1, t1) :: (x, f2, t2) :: removeEntry u g)) = pmax (domain g).
Proof.
  intros. rewrite <- (pmax_add_small x f2 t2 g); auto. apply samedom_pmax; intros m.
  rewrite lk_inl, lk_cons; auto.
  destruct (nm_eq_dec u m); [subst; destruct (nm_eq_dec x m); [congruence|]; split; congruence|].
  destruct (nm_eq_dec x m); tauto.
Qed.

Ltac lkfacts := repeat match goal with
  | H : In (?n, ?f, ?t) ?g, Hnd : ND ?g |- _ => apply (In_lk g n f t Hnd) in H
  end.

Lemma LAB : forall g pf p, typeCheck g pf p -> ND g ->
  NoDup (secLabs p) /\ forall l, In l (secLabs p) -> exists t, lk g l = Some (hid, t).
Proof.
  intros g pf p H; induction H; intros Hnd.
  - simpl; split; [constructor| tauto].
  - destruct IHtypeCheck as [N L]; [apply ND_upd; auto|].
    lkfacts. destruct n as [n1 n2]; cbn [fst snd secLabs] in *.
    assert (Hn : ~ In (n1, n2) (secLabs p)).
    { intro Hi; destruct (L _ Hi) as [t' Ht']. rewrite lk_upd in Ht'.
      destruct (nm_eq_dec (n1, n2) (n1, n2)); congruence. }
    split.
    + apply NoDup_app'; auto. repeat constructor; auto. intros x Hx [<-|[]]; auto.
    + intros l Hl; apply in_app_iff in Hl; destruct Hl as [Hl|[<-|[]]]; eauto.
      destruct (L _ Hl) as [t' Ht']. rewrite lk_upd in Ht'.
      destruct (nm_eq_dec (n1, n2) l); [congruence|eauto].
  - pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    destruct IHtypeCheck1 as [N1 L1]; [destruct Hs as [? _]; auto|].
    destruct IHtypeCheck2 as [N2 L2]; [destruct Hs as [_ [? _]]; auto|].
    simpl; split.
    + apply NoDup_app'; auto. intros x Hx2 Hx1.
      destruct (L1 _ Hx1) as [t1 E1]; destruct (L2 _ Hx2) as [t2 E2].
      destruct (spl_lk1 _ _ _ _ _ Hs E1) as [e2 [e3 [E2' [E3 [Hf _]]]]]. rewrite E2 in E2'; inversion E2'; subst.
      simpl in Hf; pols; simpl in Hf; discriminate.
    + intros l Hl; apply in_app_iff in Hl; destruct Hl as [Hl|Hl].
      * destruct (L2 _ Hl) as [t2 E2]. destruct (spl_lk2 _ _ _ _ _ Hs E2) as [[f1 t1] [[f3 t3] [_ [E3 [Hf _]]]]].
        simpl in Hf; pols; destruct f1; simpl in Hf; inversion Hf; subst; eauto.
      * destruct (L1 _ Hl) as [t1 E1]. destruct (spl_lk1 _ _ _ _ _ Hs E1) as [[f2 t2] [[f3 t3] [_ [E3 [Hf _]]]]].
        simpl in Hf; pols; destruct f2; simpl in Hf; inversion Hf; subst; eauto.
  - assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    destruct IHtypeCheck as [N L]; [apply ND_upd2; auto|].
    simpl; split; auto. intros l Hl; destruct (L _ Hl) as [t0 E]. rewrite lk_upd2 in E; auto.
    destruct (nm_eq_dec u l); [congruence|]. destruct (nm_eq_dec v l); [congruence|eauto].
  - destruct IHtypeCheck as [N L]; [apply ND_upd; auto|].
    simpl; split; auto. intros l Hl; destruct (L _ Hl) as [t0 E]. rewrite lk_upd in E; auto.
    destruct (nm_eq_dec v l); [congruence|eauto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hux : u <> x) by (intro E; subst; apply H1; eapply In_dom; eauto).
    destruct IHtypeCheck as [N L]; [apply ND_inl; auto|].
    simpl; split; auto. intros l Hl; destruct (L _ Hl) as [t0 E]. rewrite lk_inl in E; auto.
    destruct (nm_eq_dec u l); [congruence|]. destruct (nm_eq_dec x l); [congruence|eauto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    destruct IHtypeCheck as [N L]; [apply ND_add; auto|].
    simpl; split; auto. intros l Hl; destruct (L _ Hl) as [t0 E]. rewrite lk_cons in E; auto.
    destruct (nm_eq_dec x l); [congruence|eauto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    destruct IHtypeCheck as [N L]; [apply ND_add; auto|].
    simpl; split; auto. intros l Hl; destruct (L _ Hl) as [t0 E]. rewrite lk_cons in E; auto.
    destruct (nm_eq_dec x l); [congruence|eauto].
Qed.

Lemma BIND : forall g pf p, typeCheck g pf p -> ND g ->
  forall y, In y (binders p) -> lk g y = None /\ snd y < pmax (domain g).
Proof.
  intros g pf p H; induction H; intros Hnd y Hy.
  - contradiction.
  - destruct (IHtypeCheck (ND_upd _ _ _ _ Hnd) y Hy) as [A B].
    rewrite lk_upd in A. destruct (nm_eq_dec n y); [congruence|].
    rewrite pmax_upd in B; auto. apply In_lk in H; auto; congruence.
  - pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    simpl in Hy; apply in_app_iff in Hy; destruct Hy as [Hy|Hy].
    + destruct (IHtypeCheck1 ltac:(destruct Hs as [? _]; auto) y Hy) as [A B].
      split; [apply (spl_dom1 _ _ _ y Hs); auto|]. rewrite <- (samedom_pmax g1 g); auto.
      intros m; apply (spl_dom1 _ _ _ m Hs).
    + destruct (IHtypeCheck2 ltac:(destruct Hs as [_ [? _]]; auto) y Hy) as [A B].
      split; [apply (spl_dom2 _ _ _ y Hs); auto|]. rewrite <- (samedom_pmax g2 g); auto.
      intros m; apply (spl_dom2 _ _ _ m Hs).
  - assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    destruct (IHtypeCheck (ND_upd2 _ _ _ _ _ _ _ Huv Hnd) y Hy) as [A B].
    rewrite lk_upd2 in A; auto. destruct (nm_eq_dec u y); [congruence|]. destruct (nm_eq_dec v y); [congruence|].
    rewrite pmax_upd2 in B; auto; lkfacts; congruence.
  - destruct (IHtypeCheck (ND_upd _ _ _ _ Hnd) y Hy) as [A B].
    rewrite lk_upd in A. destruct (nm_eq_dec v y); [congruence|].
    rewrite pmax_upd in B; auto. apply In_lk in H2; auto; congruence.
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hux : u <> x) by (intro E; subst; apply H1; eapply In_dom; eauto).
    destruct x as [x1 x2]; simpl in Hy. destruct Hy as [<-|Hy]; [split; auto|].
    destruct (IHtypeCheck (ND_inl _ _ _ _ _ _ _ Hux Hnd Hx) y Hy) as [A B].
    rewrite lk_inl in A; auto. destruct (nm_eq_dec u y); [congruence|]. destruct (nm_eq_dec (x1, x2) y); [congruence|].
    rewrite pmax_inl in B; auto. apply In_lk in H0; auto; congruence.
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    destruct x as [x1 x2]; simpl in Hy. destruct Hy as [<-|Hy]; [split; auto|].
    destruct (IHtypeCheck (ND_add _ _ _ _ Hnd Hx) y Hy) as [A B].
    rewrite lk_cons in A; auto. destruct (nm_eq_dec (x1, x2) y); [congruence|].
    rewrite pmax_add_small in B; auto.
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    destruct x as [x1 x2]; simpl in Hy. destruct Hy as [<-|Hy]; [split; auto|].
    destruct (IHtypeCheck (ND_add _ _ _ _ Hnd Hx) y Hy) as [A B].
    rewrite lk_cons in A; auto. destruct (nm_eq_dec (x1, x2) y); [congruence|].
    rewrite pmax_add_small in B; auto.
Qed.

Lemma ILL : forall g pf p, typeCheck g pf p -> ND g -> forall n t, lk g n = Some (ill, t) -> cons_ty t.
Proof.
  intros g pf p H; induction H; intros Hnd m t0 Hm.
  - eapply cons_lk; eauto.
  - apply (IHtypeCheck (ND_upd _ _ _ _ Hnd) m). rewrite lk_upd.
    destruct (nm_eq_dec n m); auto. subst. apply In_lk in H; auto; congruence.
  - pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    destruct (spl_lk3 _ _ _ _ _ Hs Hm) as [[f1 t1] [[f2 t2] [E1 [E2 [Hf Ht]]]]]; simpl in Hf, Ht.
    pols; destruct f1, f2; simpl in Hf; try discriminate.
    eapply tc_cons_sum; eauto; [eapply IHtypeCheck1|eapply IHtypeCheck2]; eauto;
    [destruct Hs as [? _]|destruct Hs as [_ [? _]]]; auto.
  - assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    apply (IHtypeCheck (ND_upd2 _ _ _ _ _ _ _ Huv Hnd) m). rewrite lk_upd2; auto. lkfacts.
    destruct (nm_eq_dec u m); [subst; congruence|]. destruct (nm_eq_dec v m); [subst; congruence|auto].
  - apply (IHtypeCheck (ND_upd _ _ _ _ Hnd) m). rewrite lk_upd. lkfacts.
    destruct (nm_eq_dec v m); [subst; congruence|auto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hux : u <> x) by (intro E; subst; apply H1; eapply In_dom; eauto).
    apply (IHtypeCheck (ND_inl _ _ _ _ _ _ _ Hux Hnd Hx) m). rewrite lk_inl; auto. lkfacts.
    destruct (nm_eq_dec u m); [subst; congruence|]. destruct (nm_eq_dec x m); [subst; congruence|auto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    apply (IHtypeCheck (ND_add _ _ _ _ Hnd Hx) m). rewrite lk_cons.
    destruct (nm_eq_dec x m); [subst; congruence|auto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    apply (IHtypeCheck (ND_add _ _ _ _ Hnd Hx) m). rewrite lk_cons.
    destruct (nm_eq_dec x m); [subst; congruence|auto].
Qed.

Lemma HID : forall g pf p, typeCheck g pf p -> ND g -> forall n t, lk g n = Some (hid, t) ->
  ~ In n (secLabs p) -> cons_ty t.
Proof.
  intros g pf p H; induction H; intros Hnd m t0 Hm Hl.
  - eapply cons_lk; eauto.
  - destruct (nm_eq_dec n m).
    + exfalso; apply Hl; subst; destruct m; simpl; apply in_app_iff; right; left; auto.
    + apply (IHtypeCheck (ND_upd _ _ _ _ Hnd) m); [rewrite lk_upd; destruct (nm_eq_dec n m); auto; congruence|].
      intro; apply Hl; simpl; apply in_app_iff; auto.
  - pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    destruct (spl_lk3 _ _ _ _ _ Hs Hm) as [[f1 t1] [[f2 t2] [E1 [E2 [Hf Ht]]]]]; simpl in Hf, Ht.
    assert (N1 : ND g1) by (destruct Hs as [? _]; auto).
    assert (N2 : ND g2) by (destruct Hs as [_ [? _]]; auto).
    pols; destruct f1, f2; simpl in Hf; try discriminate; apply (tc_cons_sum _ _ _ Ht).
    + apply (IHtypeCheck1 N1 m t1 E1). intro; apply Hl; simpl; apply in_app_iff; auto.
    + apply (ILL _ _ _ H1 N2 m t2 E2).
    + apply (ILL _ _ _ H0 N1 m t1 E1).
    + apply (IHtypeCheck2 N2 m t2 E2). intro; apply Hl; simpl; apply in_app_iff; auto.
  - assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    apply (IHtypeCheck (ND_upd2 _ _ _ _ _ _ _ Huv Hnd) m); [|simpl in Hl; auto]. rewrite lk_upd2; auto. lkfacts.
    destruct (nm_eq_dec u m); [subst; congruence|]. destruct (nm_eq_dec v m); [subst; congruence|auto].
  - apply (IHtypeCheck (ND_upd _ _ _ _ Hnd) m); [|simpl in Hl; auto]. rewrite lk_upd. lkfacts.
    destruct (nm_eq_dec v m); [subst; congruence|auto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hux : u <> x) by (intro E; subst; apply H1; eapply In_dom; eauto).
    apply (IHtypeCheck (ND_inl _ _ _ _ _ _ _ Hux Hnd Hx) m); [|simpl in Hl; auto]. rewrite lk_inl; auto. lkfacts.
    destruct (nm_eq_dec u m); [subst; congruence|]. destruct (nm_eq_dec x m); [subst; congruence|auto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    apply (IHtypeCheck (ND_add _ _ _ _ Hnd Hx) m); [|simpl in Hl; auto]. rewrite lk_cons.
    destruct (nm_eq_dec x m); [subst; congruence|auto].
  - assert (Hx : lk g x = None) by (apply lk_None; auto).
    apply (IHtypeCheck (ND_add _ _ _ _ Hnd Hx) m); [|simpl in Hl; auto]. rewrite lk_cons.
    destruct (nm_eq_dec x m); [subst; congruence|auto].
Qed.

(* ===== Subst ===== *)

Definition ren (x b y : nat * nat) := if nm_eq_dec y x then b else y.

Lemma mv_eq : forall y z v, mv y z v = if nm_eq_dec y z then v else y.
Proof.
  intros [y1 y2] [z1 z2] [v1 v2]; destruct (nm_eq_dec (y1, y2) (z1, z2)) as [E|E]; unfold mv; cbn [fst snd].
  - inversion E; subst; rewrite !Nat.eqb_refl; reflexivity.
  - destruct (y1 =? z1) eqn:E1; destruct (y2 =? z2) eqn:E2; cbn [andb]; auto.
    apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; subst; congruence.
Qed.
Lemma pmap_Out : forall u v q x b,
  pmap (dOut (fst u) (snd u) (fst v) (snd v) q) (fst x) (snd x) (fst b) (snd b) =
  dOut (fst (ren x b u)) (snd (ren x b u)) (fst (ren x b v)) (snd (ren x b v)) (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof.
  intros [u1 u2] [v1 v2] q [x1 x2] [b1 b2]. cbn [pmap fst snd].
  rewrite !mv_eq. unfold ren. destruct (nm_eq_dec (u1, u2) (x1, x2)), (nm_eq_dec (v1, v2) (x1, x2)); auto.
Qed.

Lemma pmap_Inp : forall u y1 y2 q x b,
  pmap (dInp (fst u) (snd u) y1 y2 q) (fst x) (snd x) (fst b) (snd b) =
  dInp (fst (ren x b u)) (snd (ren x b u)) y1 y2 (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof.
  intros [u1 u2] y1 y2 q [x1 x2] [b1 b2]. cbn [pmap fst snd].
  rewrite !mv_eq. unfold ren. destruct (nm_eq_dec (u1, u2) (x1, x2)); auto.
Qed.

Lemma pmap_Bang : forall u y1 y2 q x b,
  pmap (dBang (fst u) (snd u) y1 y2 q) (fst x) (snd x) (fst b) (snd b) =
  dBang (fst (ren x b u)) (snd (ren x b u)) y1 y2 (pmap q (fst x) (snd x) (fst b) (snd b)).
Proof.
  intros [u1 u2] y1 y2 q [x1 x2] [b1 b2]. cbn [pmap fst snd].
  rewrite !mv_eq. unfold ren. destruct (nm_eq_dec (u1, u2) (x1, x2)); auto.
Qed.

Lemma binders_pmap : forall p z1 z2 v1 v2, binders (pmap p z1 z2 v1 v2) = binders p.
Proof. induction p; intros; simpl; rewrite ?IHp, ?IHp1, ?IHp2; auto. Qed.

Lemma secLabs_pmap : forall p z1 z2 v1 v2, secLabs (pmap p z1 z2 v1 v2) = secLabs p.
Proof. induction p; intros; simpl; rewrite ?IHp, ?IHp1, ?IHp2; auto. Qed.

Lemma ren_z : forall z w, ren z w z = w.
Proof. intros; unfold ren; destruct (nm_eq_dec z z); congruence. Qed.

Lemma ren_o : forall z w y, y <> z -> ren z w y = y.
Proof. intros; unfold ren; destruct (nm_eq_dec y z); congruence. Qed.

Definition BR (ob : option (flag * piType)) (tz r : piType) : Prop :=
  (ob = None /\ r = tz) \/ (exists fb sb, ob = Some (fb, sb) /\ fb <> hid /\ type_plus sb tz r).

Definition SubSpec (E E' : typeEnv) (z w : nat * nat) (tz : piType) : Prop :=
  lk E' z = None /\ (forall n, n <> z -> n <> w -> lk E' n = lk E n) /\
  exists r, BR (lk E w) tz r /\ lk E' w = Some (vis, r).

Lemma BR_rmx : forall ob tz r t t2, BR ob tz r -> type_remove tz t t2 ->
  exists r2, BR ob t2 r2 /\ type_remove r t r2.
Proof.
  intros ob tz r t t2 [[-> ->]|[fb [sb [-> [Hf Hp]]]]] H.
  - exists t2; split; auto; left; auto.
  - destruct (S_rmx _ _ _ _ _ H Hp) as [t2' [A B]]. exists t2'; split; auto. right; eauto.
Qed.

Lemma BR_unx : forall ob P T r, BR ob (Chan un P T) r -> exists P', r = Chan un P' T /\ pol_le P P'.
Proof.
  intros ob P T r [[-> ->]|[fb [sb [-> [Hf Hp]]]]].
  - exists P; split; auto; apply pol_le_refl.
  - eapply S_unx; eauto.
Qed.

Lemma BR_cons : forall ob tz r, BR ob tz r -> cons_ty tz -> (forall fb sb, ob = Some (fb, sb) -> cons_ty sb) -> cons_ty r.
Proof.
  intros ob tz r [[-> ->]|[fb [sb [-> [Hf Hp]]]]] H1 H2; auto. apply (S_cons sb tz r); eauto.
Qed.

Lemma lin_of_rm : forall r c t r2, type_remove r (Chan lin c t) r2 -> exists P, r = Chan lin P t.
Proof.
  intros r c t r2 H; apply TR_inv in H.
  destruct H as [[? [? ?]]|[[P [a [R [T [? [? [? ?]]]]]]]|[P [a [T [? [? [? ?]]]]]]]]; try discriminate.
  inversion H0; subst; eauto.
Qed.

Lemma tp_lin_cyc : forall P t tz r t2 t', type_plus (Chan lin P t) tz r -> tz = t' -> type_remove t' t t2 -> False.
Proof.
  intros P t tz r t2 t' H -> H2. apply TP_inv in H.
  destruct H as [[? [? ?]]|[[p [q [r' [T [E1 [E2 [E3 _]]]]]]]|[p [q [T [E1 [E2 E3]]]]]]]; try discriminate.
  inversion E1; subst. eapply tr_cyc; eauto.
Qed.

Lemma tp_cyc2 : forall m P t sb r t2, type_plus sb (Chan m P t) r -> type_remove sb t t2 -> False.
Proof.
  intros m P t sb r t2 H H2. apply TP_inv in H.
  destruct H as [[? [? ?]]|[[p [q [r' [T [E1 [E2 [E3 _]]]]]]]|[p [q [T [E1 [E2 E3]]]]]]]; try discriminate;
  inversion E2; subst; eapply tr_cyc; eauto.
Qed.

Lemma tp_cyc3 : forall m P t tz r t2, type_plus (Chan m P t) tz r -> type_remove tz t t2 -> False.
Proof.
  intros m P t tz r t2 H H2. apply TP_inv in H.
  destruct H as [[? [? ?]]|[[p [q [r' [T [E1 [E2 [E3 _]]]]]]]|[p [q [T [E1 [E2 E3]]]]]]]; try discriminate;
  inversion E1; subst; eapply tr_cyc; eauto.
Qed.

Lemma lk_dom_some : forall g n e, lk g n = Some e -> lk g n <> None.
Proof. congruence. Qed.

Ltac lkd := repeat match goal with
  | |- context [nm_eq_dec ?a ?b] => destruct (nm_eq_dec a b); subst; try congruence
  end.

Lemma SUB : forall E pf p, typeCheck E pf p -> ND E -> forall z w tz E' pf', ND E' ->
  lk E z = Some (vis, tz) -> z <> w -> ~ In w (binders p) ->
  pmax (domain E) <= pmax (domain E') -> SubSpec E E' z w tz ->
  typeCheck E' pf' (pmap p (fst z) (snd z) (fst w) (snd w)).
Proof.
  intros E pf p H; induction H; intros Hnd z w tz E' pf' Hnd' Hz Hzw Hwb Hmax HS;
  pose proof HS as [Sz [So [r [Hbr Sw]]]].
  - (* TNil *)
    simpl. apply TNil. apply lk_cons_all; auto. intros n f t Hl.
    destruct (nm_eq_dec n z); [subst; congruence|]. destruct (nm_eq_dec n w).
    + subst. rewrite Sw in Hl; inversion Hl; subst. apply (BR_cons _ _ _ Hbr).
      * eapply cons_lk; eauto.
      * intros fb sb E1; eapply cons_lk; eauto.
    + rewrite So in Hl; auto. eapply cons_lk; eauto.
  - (* TNew *)
    lkfacts.
    assert (Hnz : n <> z) by congruence.
    assert (Hnw : n <> w).
    { intro; subst. destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf _]]]]]; congruence. }
    change (pmap (dNu (fst n) (snd n) p) (fst z) (snd z) (fst w) (snd w)) with
      (dNu (fst n) (snd n) (pmap p (fst z) (snd z) (fst w) (snd w))).
    eapply TNew with (t := t); [apply lk_In; rewrite So; auto|].
    apply IHtypeCheck with (tz := tz); auto.
    + apply ND_upd; auto.
    + apply ND_upd; auto.
    + rewrite lk_upd; lkd.
    + rewrite !pmax_upd; auto; [rewrite So; auto|]; congruence.
    + split; [|split].
      * rewrite lk_upd; lkd.
      * intros m Hm1 Hm2; rewrite !lk_upd; destruct (nm_eq_dec n m); auto.
      * exists r; rewrite !lk_upd; destruct (nm_eq_dec n w); [congruence|auto].
    Unshelve. apply ND_isMap, ND_upd; auto.
  - (* TPar *)
    pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    assert (N1 : ND g1) by (destruct Hs as [? _]; auto).
    assert (N2 : ND g2) by (destruct Hs as [_ [? _]]; auto).
    destruct (spl_lk3 _ _ _ _ _ Hs Hz) as [[fz1 tz1] [[fz2 tz2] [Ez1 [Ez2 [Hfz Htz]]]]]; simpl in Hfz, Htz.
    assert (Fz : fz1 = vis /\ fz2 = vis) by (pols; destruct fz1, fz2; simpl in Hfz; split; congruence).
    destruct Fz; subst fz1 fz2.
    assert (Hr12 : exists r1 r2, BR (lk g1 w) tz1 r1 /\ BR (lk g2 w) tz2 r2 /\ tc r1 r2 r).
    { destruct Hbr as [[E1 ->]|[fb [sb [E1 [Hf Hp]]]]].
      - exists tz1, tz2; split; [left; split; auto; apply (spl_dom1 _ _ _ w Hs); auto|].
        split; [left; split; auto; apply (spl_dom2 _ _ _ w Hs); auto| auto].
      - destruct (spl_lk3 _ _ _ _ _ Hs E1) as [[fb1 sb1] [[fb2 sb2] [Eb1 [Eb2 [Hfb Hsb]]]]]; simpl in Hfb, Hsb.
        destruct (S_par _ _ _ _ _ _ _ Htz Hsb Hp) as [r1 [r2 [A [B C]]]].
        exists r1, r2. rewrite Eb1, Eb2.
        assert (fb1 <> hid /\ fb2 <> hid) as [F1 F2] by (pols; destruct fb1, fb2, fb; simpl in Hfb; split; congruence).
        split; [right; eauto|split; [right; eauto|auto]]. }
    destruct Hr12 as [r1 [r2 [B1 [B2 Hr12]]]].
    assert (Hmk : forall gi ri, (forall n, lk gi n = None <-> lk g n = None) -> lk gi z <> None ->
      exists Ei, ND Ei /\ forall n, lk Ei n = if nm_eq_dec n w then Some (vis, ri) else if nm_eq_dec n z then None else lk gi n).
    { intros gi ri Hd Hgz. apply (env_of (domain E')); [exact Hnd'|]. intros n; rewrite dom_iff.
      destruct (nm_eq_dec n w); [subst; rewrite Sw; split; congruence|].
      destruct (nm_eq_dec n z); [subst; rewrite Sz; split; congruence|].
      rewrite So; auto. specialize (Hd n). split; intros A B; apply A; [apply Hd|apply Hd]; auto. }
    destruct (Hmk g1 r1) as [E1' [NE1 HE1]]; [intros; apply (spl_dom1 _ _ _ n Hs)|congruence|].
    destruct (Hmk g2 r2) as [E2' [NE2 HE2]]; [intros; apply (spl_dom2 _ _ _ n Hs)|congruence|].
    change (pmap (dPar p1 p2) (fst z) (snd z) (fst w) (snd w)) with
      (dPar (pmap p1 (fst z) (snd z) (fst w) (snd w)) (pmap p2 (fst z) (snd z) (fst w) (snd w))).
    eapply TPar with (g1 := E1') (g2 := E2').
    + apply spl_tsplit. split; [auto|split; [auto|split; [auto|]]]. intros n; rewrite HE1, HE2.
      destruct (nm_eq_dec n w); [subst; rewrite Sw; split; simpl; auto; pols; reflexivity|].
      destruct (nm_eq_dec n z); [subst; rewrite Sz; simpl; auto|].
      rewrite So; auto. destruct Hs as [_ [_ [_ HP]]]; apply HP.
    + eapply IHtypeCheck1; eauto.
      * intro; apply Hwb; simpl; apply in_app_iff; auto.
      * rewrite (samedom_pmax g1 g), (samedom_pmax E1' E'); auto.
        -- intros n; rewrite HE1. destruct (nm_eq_dec n w); [subst; rewrite Sw; split; congruence|].
           destruct (nm_eq_dec n z); [subst; rewrite Sz; split; congruence|]. rewrite So; auto.
           split; intros A; [apply (spl_dom1 _ _ _ n Hs)|apply (spl_dom1 _ _ _ n Hs)]; auto.
        -- intros n; apply (spl_dom1 _ _ _ n Hs).
      * split; [rewrite HE1; lkd|split; [intros m Hm1 Hm2; rewrite HE1; lkd|exists r1; rewrite HE1; lkd; split; auto]].
    + eapply IHtypeCheck2; eauto.
      * intro; apply Hwb; simpl; apply in_app_iff; auto.
      * rewrite (samedom_pmax g2 g), (samedom_pmax E2' E'); auto.
        -- intros n; rewrite HE2. destruct (nm_eq_dec n w); [subst; rewrite Sw; split; congruence|].
           destruct (nm_eq_dec n z); [subst; rewrite Sz; split; congruence|]. rewrite So; auto.
           split; intros A; [apply (spl_dom2 _ _ _ n Hs)|apply (spl_dom2 _ _ _ n Hs)]; auto.
        -- intros n; apply (spl_dom2 _ _ _ n Hs).
      * split; [rewrite HE2; lkd|split; [intros m Hm1 Hm2; rewrite HE2; lkd|exists r2; rewrite HE2; lkd; split; auto]].
    Unshelve. all: apply ND_isMap; auto.
  - (* TOutL *)
    assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    lkfacts. rewrite pmap_Out.
    assert (Hwb' : ~ In w (binders q)) by (simpl in Hwb; auto).
    assert (Pm : pmax (domain ((u, vis, t1) :: (v, vis, t2) :: removeEntry v (removeEntry u g))) = pmax (domain g))
      by (apply pmax_upd2; congruence).
    destruct (nm_eq_dec u z) as [Euz|Nuz].
    + (* subject is z *)
      subst u. rewrite H1 in Hz; inversion Hz; subst tz.
      assert (Hvw : v <> w).
      { intro; subst v. destruct Hbr as [[E1 _]|[fb [sb [E1 [_ Hp]]]]]; [congruence|].
        rewrite H2 in E1; inversion E1; subst. eapply tp_cyc2; eauto. }
      destruct (BR_rmx _ _ _ _ _ Hbr H) as [r2 [Br2 Hr2]].
      destruct (lin_of_rm _ _ _ _ Hr2) as [P' ->].
      rewrite ren_z, (ren_o z w v); auto.
      eapply TOutL with (p := P') (t' := t') (t1 := r2) (t2 := t2); eauto.
      * apply lk_In; auto.
      * apply lk_In; rewrite So; auto.
      * apply IHtypeCheck with (tz := t1); auto.
        -- apply ND_upd2; auto.
        -- apply ND_upd2; auto.
        -- rewrite lk_upd2; auto; lkd.
        -- rewrite Pm, pmax_upd2; auto; try congruence; rewrite So; congruence.
        -- split; [rewrite lk_upd2; auto; lkd|split].
           ++ intros m Hm1 Hm2; rewrite !lk_upd2; auto; lkd. rewrite So; auto.
           ++ exists r2; rewrite !lk_upd2; auto; lkd; split; auto.
    + destruct (nm_eq_dec u w) as [Euw|Nuw].
      * (* subject is w *)
        subst u.
        destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
        rewrite H1 in E1; inversion E1; subst fb sb.
        assert (Hvz : v <> z).
        { intro; subst v. rewrite H2 in Hz; inversion Hz; subst. eapply tp_cyc3; eauto. }
        destruct (S_rmb _ _ _ _ _ H Hp) as [r2 [Hr2 Hp2]].
        destruct (lin_of_rm _ _ _ _ Hr2) as [P' ->].
        rewrite (ren_o z w w), (ren_o z w v); auto.
        eapply TOutL with (p := P') (t' := t') (t1 := r2) (t2 := t2); eauto.
        -- apply lk_In; auto.
        -- apply lk_In; rewrite So; auto.
        -- apply IHtypeCheck with (tz := tz); auto.
           ++ apply ND_upd2; auto.
           ++ apply ND_upd2; auto.
           ++ rewrite lk_upd2; auto; lkd.
           ++ rewrite Pm, pmax_upd2; auto; try congruence; rewrite So; congruence.
           ++ split; [rewrite lk_upd2; auto; lkd|split].
              ** intros m Hm1 Hm2; rewrite !lk_upd2; auto; lkd. rewrite So; auto.
              ** exists r2; rewrite !lk_upd2; auto; lkd; split; auto. right; eauto.
      * (* subject is another name *)
        rewrite (ren_o z w u); auto.
        destruct (nm_eq_dec v z) as [Evz|Nvz].
        -- subst v. rewrite H2 in Hz; inversion Hz; subst tz.
           destruct (BR_rmx _ _ _ _ _ Hbr H0) as [r2 [Br2 Hr2]].
           rewrite ren_z.
           eapply TOutL with (p := p) (t' := r) (t1 := t1) (t2 := r2); eauto.
           ++ apply lk_In; rewrite So; auto.
           ++ apply lk_In; auto.
           ++ apply IHtypeCheck with (tz := t2); auto.
              ** apply ND_upd2; auto.
              ** apply ND_upd2; auto.
              ** rewrite lk_upd2; auto; lkd.
              ** rewrite Pm, pmax_upd2; auto; try congruence; rewrite So; congruence.
              ** split; [rewrite lk_upd2; auto; lkd|split].
                 --- intros m Hm1 Hm2; rewrite !lk_upd2; auto; lkd. rewrite So; auto.
                 --- exists r2; rewrite !lk_upd2; auto; lkd; split; auto.
        -- destruct (nm_eq_dec v w) as [Evw|Nvw].
           ++ subst v.
              destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
              rewrite H2 in E1; inversion E1; subst fb sb.
              destruct (S_rmb _ _ _ _ _ H0 Hp) as [r2 [Hr2 Hp2]].
              rewrite (ren_o z w w); auto.
              eapply TOutL with (p := p) (t' := r) (t1 := t1) (t2 := r2); eauto.
              ** apply lk_In; rewrite So; auto.
              ** apply lk_In; auto.
              ** apply IHtypeCheck with (tz := tz); auto.
                 --- apply ND_upd2; auto.
                 --- apply ND_upd2; auto.
                 --- rewrite lk_upd2; auto; lkd.
                 --- rewrite Pm, pmax_upd2; auto; try congruence; rewrite So; congruence.
                 --- split; [rewrite lk_upd2; auto; lkd|split].
                     +++ intros m Hm1 Hm2; rewrite !lk_upd2; auto; lkd. rewrite So; auto.
                     +++ exists r2; rewrite !lk_upd2; auto; lkd; split; auto. right; eauto.
           ++ rewrite (ren_o z w v); auto.
              eapply TOutL with (p := p) (t' := t') (t1 := t1) (t2 := t2); eauto.
              ** apply lk_In; rewrite So; auto.
              ** apply lk_In; rewrite So; auto.
              ** apply IHtypeCheck with (tz := tz); auto.
                 --- apply ND_upd2; auto.
                 --- apply ND_upd2; auto.
                 --- rewrite lk_upd2; auto; lkd.
                 --- rewrite Pm, pmax_upd2; auto; rewrite So; congruence.
                 --- split; [rewrite lk_upd2; auto; lkd|split].
                     +++ intros m Hm1 Hm2; rewrite !lk_upd2; auto; lkd. rewrite So; auto.
                     +++ exists r; rewrite !lk_upd2; auto; lkd; split; auto.
    Unshelve. all: apply ND_isMap, ND_upd2; auto.
  - (* TOutUn *)
    lkfacts. rewrite pmap_Out.
    assert (Hwb' : ~ In w (binders q)) by (simpl in Hwb; auto).
    assert (Pm : pmax (domain ((v, vis, t2) :: removeEntry v g)) = pmax (domain g)) by (apply pmax_upd; congruence).
    assert (Hsub : exists P', lk E' (ren z w u) = Some (vis, Chan un P' t) /\ (P' = io \/ P' = out)).
    { destruct (nm_eq_dec u z) as [Euz|Nuz].
      - subst u. rewrite ren_z. rewrite H1 in Hz; inversion Hz; subst tz.
        destruct (BR_unx _ _ _ _ Hbr) as [P' [-> Hle]]. exists P'; split; auto.
        eapply pol_le_out; eauto.
      - rewrite ren_o; auto. destruct (nm_eq_dec u w) as [Euw|Nuw].
        + subst u. destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
          rewrite H1 in E1; inversion E1; subst fb sb.
          destruct (S_unb _ _ _ _ Hp) as [P' [-> Hle]]. exists P'; split; auto. eapply pol_le_out; eauto.
        + exists p; split; auto. rewrite So; auto. }
    destruct Hsub as [P' [Hs1 Hs2]].
    destruct (nm_eq_dec v z) as [Evz|Nvz].
    + subst v. rewrite H2 in Hz; inversion Hz; subst tz.
      destruct (BR_rmx _ _ _ _ _ Hbr H0) as [r2 [Br2 Hr2]].
      rewrite ren_z.
      eapply TOutUn with (p := P') (t' := r) (t2 := r2); eauto.
      * apply lk_In; auto.
      * apply lk_In; auto.
      * apply IHtypeCheck with (tz := t2); auto.
        -- apply ND_upd; auto.
        -- apply ND_upd; auto.
        -- rewrite lk_upd; lkd.
        -- rewrite Pm, pmax_upd; auto; congruence.
        -- split; [rewrite lk_upd; lkd|split].
           ++ intros m Hm1 Hm2; rewrite !lk_upd; lkd. rewrite So; auto.
           ++ exists r2; rewrite !lk_upd; lkd; split; auto.
    + destruct (nm_eq_dec v w) as [Evw|Nvw].
      * subst v.
        destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
        rewrite H2 in E1; inversion E1; subst fb sb.
        destruct (S_rmb _ _ _ _ _ H0 Hp) as [r2 [Hr2 Hp2]].
        rewrite (ren_o z w w); auto.
        eapply TOutUn with (p := P') (t' := r) (t2 := r2); eauto.
        -- apply lk_In; auto.
        -- apply lk_In; auto.
        -- apply IHtypeCheck with (tz := tz); auto.
           ++ apply ND_upd; auto.
           ++ apply ND_upd; auto.
           ++ rewrite lk_upd; lkd.
           ++ rewrite Pm, pmax_upd; auto; congruence.
           ++ split; [rewrite lk_upd; lkd|split].
              ** intros m Hm1 Hm2; rewrite !lk_upd; lkd. rewrite So; auto.
              ** exists r2; rewrite !lk_upd; lkd; split; auto. right; eauto.
      * rewrite (ren_o z w v); auto.
        eapply TOutUn with (p := P') (t' := t') (t2 := t2); eauto.
        -- apply lk_In; auto.
        -- apply lk_In; rewrite So; auto.
        -- apply IHtypeCheck with (tz := tz); auto.
           ++ apply ND_upd; auto.
           ++ apply ND_upd; auto.
           ++ rewrite lk_upd; lkd.
           ++ rewrite Pm, pmax_upd; auto; rewrite So; congruence.
           ++ split; [rewrite lk_upd; lkd|split].
              ** intros m Hm1 Hm2; rewrite !lk_upd; lkd. rewrite So; auto.
              ** exists r; rewrite !lk_upd; lkd; split; auto.
    Unshelve. all: apply ND_isMap, ND_upd; auto.
  - (* TInL *)
    lkfacts. rewrite pmap_Inp.
    assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hux : u <> x) by congruence.
    assert (Hxz : x <> z) by congruence.
    assert (Hxw : x <> w) by (intro; subst; apply Hwb; destruct w; simpl; auto).
    assert (Hwb' : ~ In w (binders q)) by (destruct x; simpl in Hwb; auto).
    assert (Hx' : lk E' x = None) by (rewrite So; auto).
    assert (Hlt : snd x < pmax (domain E')) by lia.
    assert (Pm : pmax (domain ((u, vis, t1) :: (x, vis, t) :: removeEntry u g)) = pmax (domain g))
      by (apply pmax_inl; auto; congruence).
    destruct (nm_eq_dec u z) as [Euz|Nuz].
    + subst u. rewrite H0 in Hz; inversion Hz; subst tz.
      destruct (BR_rmx _ _ _ _ _ Hbr H) as [r2 [Br2 Hr2]].
      destruct (lin_of_rm _ _ _ _ Hr2) as [P' ->].
      rewrite ren_z.
      eapply TInL with (p := P') (t1 := r2); eauto.
      * apply lk_In; auto.
      * apply lk_None; auto.
      * apply IHtypeCheck with (tz := t1); auto.
        -- apply ND_inl; auto.
        -- apply ND_inl; auto.
        -- rewrite lk_inl; auto; lkd.
        -- rewrite Pm, pmax_inl; auto; congruence.
        -- split; [rewrite lk_inl; auto; lkd|split].
           ++ intros m Hm1 Hm2; rewrite !lk_inl; auto; lkd. rewrite So; auto.
           ++ exists r2; rewrite !lk_inl; auto; lkd; split; auto.
    + destruct (nm_eq_dec u w) as [Euw|Nuw].
      * subst u.
        destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
        rewrite H0 in E1; inversion E1; subst fb sb.
        destruct (S_rmb _ _ _ _ _ H Hp) as [r2 [Hr2 Hp2]].
        destruct (lin_of_rm _ _ _ _ Hr2) as [P' ->].
        rewrite (ren_o z w w); auto.
        eapply TInL with (p := P') (t1 := r2); eauto.
        -- apply lk_In; auto.
        -- apply lk_None; auto.
        -- apply IHtypeCheck with (tz := tz); auto.
           ++ apply ND_inl; auto.
           ++ apply ND_inl; auto.
           ++ rewrite lk_inl; auto; lkd.
           ++ rewrite Pm, pmax_inl; auto; congruence.
           ++ split; [rewrite lk_inl; auto; lkd|split].
              ** intros m Hm1 Hm2; rewrite !lk_inl; auto; lkd. rewrite So; auto.
              ** exists r2; rewrite !lk_inl; auto; lkd; split; auto. right; eauto.
      * rewrite (ren_o z w u); auto.
        eapply TInL with (p := p) (t1 := t1); eauto.
        -- apply lk_In; rewrite So; auto.
        -- apply lk_None; auto.
        -- apply IHtypeCheck with (tz := tz); auto.
           ++ apply ND_inl; auto.
           ++ apply ND_inl; auto.
           ++ rewrite lk_inl; auto; lkd.
           ++ rewrite Pm, pmax_inl; auto; rewrite So; congruence.
           ++ split; [rewrite lk_inl; auto; lkd|split].
              ** intros m Hm1 Hm2; rewrite !lk_inl; auto; lkd. rewrite So; auto.
              ** exists r; rewrite !lk_inl; auto; lkd; split; auto.
    Unshelve. all: apply ND_isMap, ND_inl; auto.
  - (* TInUn *)
    lkfacts. rewrite pmap_Inp.
    assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hxz : x <> z) by congruence.
    assert (Hxw : x <> w) by (intro; subst; apply Hwb; destruct w; simpl; auto).
    assert (Hwb' : ~ In w (binders q)) by (destruct x; simpl in Hwb; auto).
    assert (Hx' : lk E' x = None) by (rewrite So; auto).
    assert (Hlt : snd x < pmax (domain E')) by lia.
    assert (Hsub : exists P', lk E' (ren z w u) = Some (vis, Chan un P' t) /\ (P' = io \/ P' = inp)).
    { destruct (nm_eq_dec u z) as [Euz|Nuz].
      - subst u. rewrite ren_z. rewrite H0 in Hz; inversion Hz; subst tz.
        destruct (BR_unx _ _ _ _ Hbr) as [P' [-> Hle]]. exists P'; split; auto.
        eapply pol_le_inp; eauto.
      - rewrite ren_o; auto. destruct (nm_eq_dec u w) as [Euw|Nuw].
        + subst u. destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
          rewrite H0 in E1; inversion E1; subst fb sb.
          destruct (S_unb _ _ _ _ Hp) as [P' [-> Hle]]. exists P'; split; auto. eapply pol_le_inp; eauto.
        + exists p; split; auto. rewrite So; auto. }
    destruct Hsub as [P' [Hs1 Hs2]].
    eapply TInUn with (p := P') (t := t); eauto.
    + apply lk_In; auto.
    + apply lk_None; auto.
    + apply IHtypeCheck with (tz := tz); auto.
      * apply ND_add; auto.
      * apply ND_add; auto.
      * rewrite lk_cons; lkd.
      * rewrite !pmax_add_small; auto.
      * split; [rewrite lk_cons; lkd|split].
        -- intros m Hm1 Hm2; rewrite !lk_cons; lkd. rewrite So; auto.
        -- exists r; rewrite !lk_cons; lkd; split; auto.
    Unshelve. apply ND_isMap, ND_add; auto.
  - (* TInU *)
    lkfacts. rewrite pmap_Bang.
    assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hxz : x <> z) by congruence.
    assert (Hxw : x <> w) by (intro; subst; apply Hwb; destruct w; simpl; auto).
    assert (Hwb' : ~ In w (binders q)) by (destruct x; simpl in Hwb; auto).
    assert (Hx' : lk E' x = None) by (rewrite So; auto).
    assert (Hlt : snd x < pmax (domain E')) by lia.
    assert (Hsub : exists P', lk E' (ren z w u) = Some (vis, Chan un P' t) /\ (P' = io \/ P' = inp)).
    { destruct (nm_eq_dec u z) as [Euz|Nuz].
      - subst u. rewrite ren_z. rewrite H0 in Hz; inversion Hz; subst tz.
        destruct (BR_unx _ _ _ _ Hbr) as [P' [-> Hle]]. exists P'; split; auto.
        eapply pol_le_inp; eauto.
      - rewrite ren_o; auto. destruct (nm_eq_dec u w) as [Euw|Nuw].
        + subst u. destruct Hbr as [[E1 _]|[fb [sb [E1 [Hf Hp]]]]]; [congruence|].
          rewrite H0 in E1; inversion E1; subst fb sb.
          destruct (S_unb _ _ _ _ Hp) as [P' [-> Hle]]. exists P'; split; auto. eapply pol_le_inp; eauto.
        + exists p; split; auto. rewrite So; auto. }
    destruct Hsub as [P' [Hs1 Hs2]].
    eapply TInU with (p := P') (t := t); eauto.
    + apply lk_In; auto.
    + apply lk_None; auto.
    + apply vi_cons; auto. intros n f t0 Hl Hf.
      destruct (nm_eq_dec n z); [subst; congruence|]. destruct (nm_eq_dec n w).
      * subst. rewrite Sw in Hl; inversion Hl; subst. apply (BR_cons _ _ _ Hbr).
        -- eapply cons_vi; eauto; congruence.
        -- intros fb sb E1. eapply cons_vi; eauto. destruct Hbr as [[E2 _]|[fb' [sb' [E2 [Hf' _]]]]]; congruence.
      * rewrite So in Hl; auto. eapply cons_vi; eauto.
    + apply IHtypeCheck with (tz := tz); auto.
      * apply ND_add; auto.
      * apply ND_add; auto.
      * rewrite lk_cons; lkd.
      * rewrite !pmax_add_small; auto.
      * split; [rewrite lk_cons; lkd|split].
        -- intros m Hm1 Hm2; rewrite !lk_cons; lkd. rewrite So; auto.
        -- exists r; rewrite !lk_cons; lkd; split; auto.
    Unshelve. all: try (apply ND_isMap, ND_add; auto).
    all: eapply isMap_sub; [|exact pf']; intros [[n0 f0] t0] He; apply in_app_iff in He;
      destruct He as [He|He]; [apply vp_In in He|apply ip_In in He]; tauto.
Qed.

(* ===== Relabel ===== *)

Definition shift (M : nat) (l : nat * nat) : nat * nat := (fst l, snd l + M).

Lemma shift_inj : forall M a b, shift M a = shift M b -> a = b.
Proof. intros M [a1 a2] [b1 b2] H; unfold shift in H; simpl in H; inversion H; f_equal; lia. Qed.

Lemma dep_relabel_Nu : forall h i p s nd,
  dep_relabel (dNu h i p) s nd = dNu h (i + pmax s) (pmap (dep_relabel p s nd) h i h (i + pmax s)).
Proof. reflexivity. Qed.

Lemma binders_relabel : forall p s nd, binders (dep_relabel p s nd) = binders p.
Proof. induction p; intros; simpl; rewrite ?binders_pmap, ?IHp, ?IHp1, ?IHp2; auto. Qed.

Lemma secLabs_relabel : forall p s nd, secLabs (dep_relabel p s nd) = map (shift (pmax s)) (secLabs p).
Proof. induction p; intros; simpl; rewrite ?secLabs_pmap, ?IHp, ?IHp1, ?IHp2, ?map_app; auto. Qed.

Lemma slpos_lab : forall p, sl_pos p -> forall l, In l (secLabs p) -> snd l > 0.
Proof. intros p H [l1 l2] Hl; apply (H l1 l2 Hl). Qed.

Lemma slpos_sub : forall p q, sl_pos p -> (forall l, In l (secLabs q) -> In l (secLabs p)) -> sl_pos q.
Proof. intros p q H Hs x1 x2 Hi; apply (H x1 x2); auto. Qed.

Definition tyof (g : typeEnv) (l : nat * nat) : piType := match lk g l with Some (_, t) => t | None => Top end.

Ltac lkdn := repeat match goal with
  | H : context [nm_eq_dec ?a ?b] |- _ => destruct (nm_eq_dec a b); try congruence
  | |- context [nm_eq_dec ?a ?b] => destruct (nm_eq_dec a b); try congruence
  end.

Ltac lkdh := repeat match goal with
  | H : context [nm_eq_dec ?a ?b] |- _ => destruct (nm_eq_dec a b); subst; try congruence
  | |- context [nm_eq_dec ?a ?b] => destruct (nm_eq_dec a b); subst; try congruence
  end.

Lemma vi_isMap : forall g, isMap g -> isMap (vis_proj g ++ ill_proj g).
Proof.
  intros g H; eapply isMap_sub; [|exact H]; intros [[n0 f0] t0] He; apply in_app_iff in He;
  destruct He as [He|He]; [apply vp_In in He|apply ip_In in He]; tauto.
Qed.

Definition RSPEC (M : nat) (L : list (nat * nat)) (E E' : typeEnv) :=
  (forall l, In l L -> exists t, lk E l = Some (hid, t) /\ lk E' l = Some (ill, unit t) /\ lk E' (shift M l) = Some (hid, t)) /\
  (forall n, ~ In n L -> (forall l, In l L -> n <> shift M l) -> lk E' n = lk E n).

Lemma big_none : forall g y, pmax (domain g) < snd y -> lk g y = None.
Proof.
  intros g y H. destruct (lk g y) eqn:E; auto. apply lk_Some_dom in E. apply pmax_ge in E; lia.
Qed.

Lemma lk_small : forall g y e, lk g y = Some e -> snd y <= pmax (domain g).
Proof. intros g y e E; apply lk_Some_dom in E; apply pmax_ge; auto. Qed.

(* the list of fresh entries *)
Definition Wl (M : nat) (g : typeEnv) (L : list (nat * nat)) : typeEnv :=
  map (fun l => (shift M l, ill, unit (tyof g l))) L.

Lemma Wl_in : forall M g L l, In l L -> lk (Wl M g L) (shift M l) = Some (ill, unit (tyof g l)).
Proof.
  intros M g; unfold Wl; induction L as [|a r IH]; intros l Hl; [contradiction|].
  cbn [map]; rewrite lk_cons.
  destruct (nm_eq_dec (shift M a) (shift M l)) as [E|E].
  - apply shift_inj in E; subst; auto.
  - destruct Hl as [->|Hl]; [congruence|auto].
Qed.

Lemma Wl_out : forall M g L n, (forall l, In l L -> n <> shift M l) -> lk (Wl M g L) n = None.
Proof.
  intros M g; unfold Wl; induction L as [|a r IH]; intros n Hn; auto.
  cbn [map]; rewrite lk_cons.
  destruct (nm_eq_dec (shift M a) n) as [E|E]; [exfalso; apply (Hn a); simpl; auto|].
  apply IH; intros; apply Hn; simpl; auto.
Qed.

Lemma Wl_ND : forall M g L, NoDup L -> ND (Wl M g L).
Proof.
  induction L as [|a r IH]; simpl; intros H; [constructor|].
  inversion H; subst. apply ND_cons; split; auto.
  intro Hi. unfold Wl in Hi. clear -Hi H2.
  induction r; simpl in *; auto. destruct Hi as [Hi|Hi]; [apply shift_inj in Hi; subst; auto|].
  apply IHr; auto.
Qed.

Lemma shift_dec : forall M L n, {l | In l L /\ n = shift M l} + {forall l, In l L -> n <> shift M l}.
Proof.
  intros M L n. induction L as [|a r IH].
  - right; simpl; tauto.
  - destruct (nm_eq_dec n (shift M a)) as [E|E]; [left; exists a; simpl; auto|].
    destruct IH as [[l [H1 H2]]|H]; [left; exists l; simpl; auto|right].
    intros l [<-|Hl]; auto.
Qed.

Lemma pmax_le_dom : forall l1 l2, (forall y, In y l1 -> exists y', In y' l2 /\ snd y <= snd y') -> pmax l1 <= pmax l2.
Proof.
  intros l1 l2 H. destruct (pmax_in l1) as [->|[x [H1 H2]]]; [simpl; lia|].
  destruct (H x H1) as [y' [A B]]. pose proof (pmax_ge l2 y' A). lia.
Qed.

Lemma ocomb_func : forall o1 o2 o3 o3', ocomb o1 o2 o3 -> ocomb o1 o2 o3' -> o3 = o3'.
Proof.
  intros [e1|] [e2|] [e3|] [e3'|]; simpl; intros; try contradiction; auto.
  f_equal; eapply ecomb_func; eauto.
Qed.

Lemma RSPEC_dom : forall M L g E', RSPEC M L g E' -> (forall l, In l L -> snd l > 0) -> pmax (domain g) <= M ->
  forall n, lk g n <> None -> lk E' n <> None.
Proof.
  intros M L g E' [R1 R2] Hp Hm n Hn.
  destruct (in_dec nm_eq_dec n L) as [Hi|Hi].
  - destruct (R1 n Hi) as [t [_ [A _]]]; congruence.
  - rewrite R2; auto. intros l Hl E. subst n. destruct (lk g (shift M l)) eqn:E; [|congruence].
    apply lk_small in E. unfold shift in E; simpl in E. specialize (Hp l Hl). lia.
Qed.

Lemma REL : forall E pf p, typeCheck E pf p -> ND E -> forall s (nd : NoDup s),
  pmax (domain E) <= pmax s -> sl_pos p ->
  exists E', ND E' /\ RSPEC (pmax s) (secLabs p) E E' /\ forall pf', typeCheck E' pf' (dep_relabel p s nd).
Proof.
  intros E pf p H; induction H; intros Hnd s nd Hm Hsl.
  - (* TNil *)
    exists g; split; auto. split; [split; [simpl; tauto| auto]|].
    intros pf'; simpl; apply TNil; eapply cons_pf; eauto.
  - (* TNew *)
    destruct n as [n1 n2]; cbn [fst snd] in *.
    assert (Hn : lk g (n1, n2) = Some (hid, t)) by (apply In_lk; auto).
    assert (Hsl0 : sl_pos p) by (eapply slpos_sub; eauto; intros; simpl; apply in_app_iff; auto).
    assert (Hn2 : n2 > 0) by (apply (Hsl n1 n2); simpl; apply in_app_iff; right; left; auto).
    assert (Hnd0 : ND ((n1, n2, vis, t) :: removeEntry (n1, n2) g)) by (apply ND_upd; auto).
    assert (Pm0 : pmax (domain ((n1, n2, vis, t) :: removeEntry (n1, n2) g)) = pmax (domain g))
      by (apply pmax_upd; congruence).
    destruct (IHtypeCheck Hnd0 s nd ltac:(lia) Hsl0) as [E0' [N0' [[R1 R2] T0]]].
    destruct (LAB _ _ _ H0 Hnd0) as [NL0 L0h].
    assert (HnL : ~ In (n1, n2) (secLabs p)).
    { intro Hi; destruct (L0h _ Hi) as [t' E]. rewrite lk_upd in E. destruct (nm_eq_dec (n1, n2) (n1, n2)); congruence. }
    assert (Lsm : forall l, In l (secLabs p) -> snd l <= pmax (domain g)).
    { intros l Hl; destruct (L0h _ Hl) as [t' E]. rewrite <- Pm0. eapply lk_small; eauto. }
    assert (Hn2M : n2 <= pmax (domain g)) by (apply lk_small in Hn; simpl in Hn; lia).
    rewrite dep_relabel_Nu.
    remember (pmax s) as M.
    set (nn := (n1, n2 + M)).
    assert (Hnn : nn = shift M (n1, n2)) by reflexivity.
    assert (Hnn_n : (n1, n2) <> nn) by (unfold nn; intro E; inversion E; lia).
    assert (HnnL : ~ In nn (secLabs p)) by (intro Hi; apply Lsm in Hi; unfold nn in Hi; simpl in Hi; lia).
    assert (HnnS : forall l, In l (secLabs p) -> nn <> shift M l)
      by (intros l Hl E; rewrite Hnn in E; apply shift_inj in E; subst; auto).
    assert (HnS : forall l, In l (secLabs p) -> (n1, n2) <> shift M l).
    { intros l Hl E. assert (snd l > 0) by (eapply slpos_lab; eauto). unfold shift in E; inversion E. lia. }
    assert (E0nn : lk E0' nn = None).
    { rewrite R2; auto. rewrite lk_upd. destruct (nm_eq_dec (n1, n2) nn); [congruence|].
      apply big_none. unfold nn; simpl. lia. }
    assert (E0n : lk E0' (n1, n2) = Some (vis, t)).
    { rewrite R2; auto. rewrite lk_upd. destruct (nm_eq_dec (n1, n2) (n1, n2)); congruence. }
    set (S := (nn, vis, t) :: removeEntry (n1, n2) E0').
    assert (lkS : forall m, lk S m = if nm_eq_dec nn m then Some (vis, t) else if nm_eq_dec (n1, n2) m then None else lk E0' m).
    { intros m; unfold S; rewrite lk_cons. destruct (nm_eq_dec nn m); auto.
      destruct (nm_eq_dec (n1, n2) m); [subst; apply re_lk_eq; auto| rewrite re_lk_neq; auto]. }
    assert (NS : ND S).
    { apply ND_cons; split; [|apply re_ND; auto]. apply lk_None. rewrite re_lk_neq; auto. }
    assert (TS : forall pfS, typeCheck S pfS (pmap (dep_relabel p s nd) n1 n2 n1 (n2 + M))).
    { intros pfS.
      change (pmap (dep_relabel p s nd) n1 n2 n1 (n2 + M)) with
        (pmap (dep_relabel p s nd) (fst (n1, n2)) (snd (n1, n2)) (fst nn) (snd nn)).
      apply (SUB E0' (ND_isMap _ N0') _ (T0 _) N0' (n1, n2) nn t S pfS NS E0n Hnn_n).
      - rewrite binders_relabel. intro Hb. destruct (BIND _ _ _ H0 Hnd0 _ Hb) as [_ Hlt].
        rewrite Pm0 in Hlt. unfold nn in Hlt; simpl in Hlt; lia.
      - apply pmax_le_dom. intros y Hy.
        destruct (nm_eq_dec y (n1, n2)).
        + subst; exists nn; split; [unfold S; simpl; auto| unfold nn; simpl; lia].
        + exists y; split; auto. apply dom_iff. rewrite lkS.
          destruct (nm_eq_dec nn y); [congruence|]. destruct (nm_eq_dec (n1, n2) y); [congruence|].
          apply dom_iff; auto.
      - split; [rewrite lkS; lkd|split].
        + intros m Hm1 Hm2; rewrite lkS; lkd.
        + exists t; split; [left; auto| rewrite lkS; lkd]. }
    set (S' := (n1, n2, ill, unit t) :: S).
    assert (NS' : ND S') by (apply ND_add; auto; rewrite lkS; lkd).
    assert (TS' : forall pf', typeCheck S' pf' (pmap (dep_relabel p s nd) n1 n2 n1 (n2 + M))).
    { intros pf'. apply (TC_weak S (ND_isMap _ NS) _ (TS _) NS S' pf' NS').
      - intros m e Hm'. unfold S'; rewrite lk_cons. destruct (nm_eq_dec (n1, n2) m); auto.
        subst; rewrite lkS in Hm'; revert Hm'; lkd.
      - intros m f t0 Hm1 Hm2. unfold S' in Hm2; rewrite lk_cons in Hm2. destruct (nm_eq_dec (n1, n2) m); [|congruence].
        subst; inversion Hm2; subst. split; auto. split; [apply unit_cons|].
        rewrite binders_pmap, binders_relabel. intro Hb. destruct (BIND _ _ _ H0 Hnd0 _ Hb) as [A _].
        rewrite lk_upd in A. destruct (nm_eq_dec (n1, n2) (n1, n2)); congruence. }
    set (E' := (nn, hid, t) :: (n1, n2, ill, unit t) :: removeEntry (n1, n2) E0').
    assert (lkE' : forall m, lk E' m = if nm_eq_dec nn m then Some (hid, t) else if nm_eq_dec (n1, n2) m then Some (ill, unit t) else lk E0' m).
    { intros m; unfold E'; rewrite !lk_cons. destruct (nm_eq_dec nn m); auto.
      destruct (nm_eq_dec (n1, n2) m); auto. rewrite re_lk_neq; auto. }
    assert (NE' : ND E').
    { apply ND_cons; split.
      * simpl. intros [E|Hi]; [congruence|]. apply re_dom in Hi. apply lk_None in Hi; auto.
      * apply ND_add; [apply re_ND; auto| apply re_lk_eq; auto]. }
    exists E'. split; [exact NE'|split].
    + split.
      * intros l Hl. apply in_app_iff in Hl. destruct Hl as [Hl|[<-|[]]].
        -- destruct (R1 l Hl) as [tl [A [B C]]]. exists tl.
           assert (l <> (n1, n2)) by (intro; subst; auto).
           rewrite lk_upd in A. destruct (nm_eq_dec (n1, n2) l); [congruence|].
           split; auto. rewrite !lkE'. pose proof (HnnS l Hl). pose proof (HnS l Hl).
           destruct (nm_eq_dec nn l); [subst; contradiction|]. destruct (nm_eq_dec (n1, n2) l); [congruence|].
           split; auto. destruct (nm_eq_dec nn (shift M l)); [congruence|].
           destruct (nm_eq_dec (n1, n2) (shift M l)); [congruence|auto].
        -- exists t; split; auto. rewrite !lkE'. destruct (nm_eq_dec nn (n1, n2)); [congruence|].
           destruct (nm_eq_dec (n1, n2) (n1, n2)); [|congruence]. split; auto.
           rewrite <- Hnn. destruct (nm_eq_dec nn nn); congruence.
      * intros m Hm1 Hm2. rewrite lkE'.
        destruct (nm_eq_dec nn m). { exfalso; apply (Hm2 (n1, n2)); [apply in_app_iff; right; left; auto| subst; auto]. }
        destruct (nm_eq_dec (n1, n2) m). { exfalso; apply Hm1; apply in_app_iff; right; left; auto. }
        rewrite R2. rewrite lk_upd. destruct (nm_eq_dec (n1, n2) m); [congruence|auto].
        intro; apply Hm1; apply in_app_iff; auto.
        intros l Hl; apply Hm2; apply in_app_iff; auto.
    + intros pf'.
      apply (TNew E' pf' _ nn t (ND_isMap _ (ND_upd _ _ _ _ NE'))); [unfold E'; left; auto|].
      apply TC_ext with (g := S') (pf := ND_isMap _ NS'); [apply TS'|auto| apply ND_upd; auto |].
      intros m. rewrite lk_upd. unfold S'; rewrite lk_cons, lkS, lkE'.
      destruct (nm_eq_dec nn m); destruct (nm_eq_dec (n1, n2) m); subst; try congruence.
  - (* TPar *)
    pose proof (split_spl _ _ _ _ _ _ H Hnd) as Hs.
    assert (N1 : ND g1) by (destruct Hs as [? _]; auto).
    assert (N2 : ND g2) by (destruct Hs as [_ [? _]]; auto).
    assert (P1 : pmax (domain g1) = pmax (domain g)) by (apply samedom_pmax; intros m; apply (spl_dom1 _ _ _ m Hs)).
    assert (P2 : pmax (domain g2) = pmax (domain g)) by (apply samedom_pmax; intros m; apply (spl_dom2 _ _ _ m Hs)).
    assert (Hsl1 : sl_pos p1) by (apply (slpos_sub (dPar p1 p2)); auto; intros; simpl; apply in_app_iff; auto).
    assert (Hsl2 : sl_pos p2) by (apply (slpos_sub (dPar p1 p2)); auto; intros; simpl; apply in_app_iff; auto).
    destruct (IHtypeCheck1 N1 s nd ltac:(lia) Hsl1) as [E1 [NE1 [[R11 R12] T1]]].
    destruct (IHtypeCheck2 N2 s nd ltac:(lia) Hsl2) as [E2 [NE2 [[R21 R22] T2]]].
    destruct (LAB _ _ _ H0 N1) as [NL1 L1h]. destruct (LAB _ _ _ H1 N2) as [NL2 L2h].
    remember (pmax s) as M.
    assert (Pos1 : forall l, In l (secLabs p1) -> snd l > 0) by (apply slpos_lab; auto).
    assert (Pos2 : forall l, In l (secLabs p2) -> snd l > 0) by (apply slpos_lab; auto).
    assert (Sm1 : forall l, In l (secLabs p1) -> snd l <= M).
    { intros l Hl; destruct (L1h l Hl) as [t E]; apply lk_small in E; lia. }
    assert (Sm2 : forall l, In l (secLabs p2) -> snd l <= M).
    { intros l Hl; destruct (L2h l Hl) as [t E]; apply lk_small in E; lia. }
    assert (Disj : forall l, In l (secLabs p1) -> ~ In l (secLabs p2)).
    { intros l H1l H2l. destruct (L1h l H1l) as [t1 E1']. destruct (L2h l H2l) as [t2 E2'].
      destruct (spl_lk1 _ _ _ _ _ Hs E1') as [e2 [e3 [A [_ [Hf _]]]]]. rewrite E2' in A; inversion A; subst.
      simpl in Hf; pols; simpl in Hf; discriminate. }
    (* facts about labels of p1 *)
    assert (Lab1 : forall l, In l (secLabs p1) -> exists t c, lk g1 l = Some (hid, t) /\ lk g2 l = Some (ill, c) /\
                     cons_ty c /\ lk g l = Some (hid, t) /\ tc t c t).
    { intros l Hl. destruct (L1h l Hl) as [t1 E1'].
      destruct (spl_lk1 _ _ _ _ _ Hs E1') as [[f2 c] [[f3 t3] [A [B [Hf Ht]]]]]; simpl in Hf, Ht.
      pols; destruct f2; simpl in Hf; inversion Hf; subst.
      assert (cons_ty c) by (eapply ILL; eauto).
      assert (t3 = t1) by (eapply tc_cons_eq; eauto). subst t3. exists t1, c; repeat split; auto. }
    assert (Lab2 : forall l, In l (secLabs p2) -> exists t c, lk g2 l = Some (hid, t) /\ lk g1 l = Some (ill, c) /\
                     cons_ty c /\ lk g l = Some (hid, t) /\ tc c t t).
    { intros l Hl. destruct (L2h l Hl) as [t2 E2'].
      destruct (spl_lk2 _ _ _ _ _ Hs E2') as [[f1 c] [[f3 t3] [A [B [Hf Ht]]]]]; simpl in Hf, Ht.
      pols; destruct f1; simpl in Hf; inversion Hf; subst.
      assert (cons_ty c) by (apply (ILL _ _ _ H0 N1 l c A)).
      assert (t3 = t2) by (eapply tc_cons_eq_l; eauto). subst t3. exists t2, c; repeat split; auto. }
    set (E1' := Wl M g2 (secLabs p2) ++ E1).
    set (E2' := Wl M g1 (secLabs p1) ++ E2).
    assert (lkE1' : forall n, lk E1' n = match lk (Wl M g2 (secLabs p2)) n with Some e => Some e | None => lk E1 n end)
      by (intros; apply lk_app).
    assert (lkE2' : forall n, lk E2' n = match lk (Wl M g1 (secLabs p1)) n with Some e => Some e | None => lk E2 n end)
      by (intros; apply lk_app).
    (* classification of names *)
    assert (Cls : forall n,
      (exists l t, In l (secLabs p1) /\ n = shift M l /\ lk E1' n = Some (hid, t) /\ lk E2' n = Some (ill, unit t) /\ lk g l = Some (hid, t)) \/
      (exists l t, In l (secLabs p2) /\ n = shift M l /\ lk E1' n = Some (ill, unit t) /\ lk E2' n = Some (hid, t) /\ lk g l = Some (hid, t)) \/
      (exists t c, In n (secLabs p1) /\ lk E1' n = Some (ill, unit t) /\ lk E2' n = Some (ill, c) /\ cons_ty c /\ lk g n = Some (hid, t) /\ tc t c t) \/
      (exists t c, In n (secLabs p2) /\ lk E1' n = Some (ill, c) /\ lk E2' n = Some (ill, unit t) /\ cons_ty c /\ lk g n = Some (hid, t) /\ tc c t t) \/
      (~ In n (secLabs p1) /\ ~ In n (secLabs p2) /\ (forall l, In l (secLabs p1) -> n <> shift M l) /\
       (forall l, In l (secLabs p2) -> n <> shift M l) /\ lk E1' n = lk g1 n /\ lk E2' n = lk g2 n)).
    { intros n. rewrite lkE1', lkE2'.
      destruct (shift_dec M (secLabs p1) n) as [[l [Hl ->]]|NS1].
      - left. destruct (Lab1 l Hl) as [t [c [A [B [C [D F]]]]]].
        destruct (R11 l Hl) as [t' [A' [B' C']]]. rewrite A in A'; inversion A'; subst t'.
        exists l, t; split; auto; split; auto.
        rewrite (Wl_in M g1 (secLabs p1) l Hl), (Wl_out M g2 (secLabs p2) (shift M l)); [unfold tyof; rewrite A; auto|].
        intros l2 Hl2 E; apply shift_inj in E; subst; apply (Disj l2); auto.
      - destruct (shift_dec M (secLabs p2) n) as [[l [Hl ->]]|NS2].
        + right; left. destruct (Lab2 l Hl) as [t [c [A [B [C [D F]]]]]].
          destruct (R21 l Hl) as [t' [A' [B' C']]]. rewrite A in A'; inversion A'; subst t'.
          exists l, t; split; auto; split; auto.
          rewrite (Wl_in M g2 (secLabs p2) l Hl), (Wl_out M g1 (secLabs p1) (shift M l)); [unfold tyof; rewrite A; auto|]. intros l1 Hl1 E; apply shift_inj in E; subst; apply (Disj l1); auto.
        + rewrite !Wl_out; auto.
          destruct (in_dec nm_eq_dec n (secLabs p1)) as [I1|I1].
          * right; right; left. destruct (Lab1 n I1) as [t [c [A [B [C [D F]]]]]].
            destruct (R11 n I1) as [t' [A' [B' C']]]. rewrite A in A'; inversion A'; subst t'.
            exists t, c; split; auto; split; auto. split; auto.
            rewrite R22; auto; try (intros l Hl E; subst; specialize (Pos2 l Hl); specialize (Sm1 _ I1); unfold shift in Sm1; simpl in Sm1; lia).
          * destruct (in_dec nm_eq_dec n (secLabs p2)) as [I2|I2].
            -- right; right; right; left. destruct (Lab2 n I2) as [t [c [A [B [C [D F]]]]]].
               destruct (R21 n I2) as [t' [A' [B' C']]]. rewrite A in A'; inversion A'; subst t'.
               exists t, c; split; auto. split; [|split; auto].
               rewrite R12; auto; try (intros l Hl E; subst; specialize (Pos1 l Hl); specialize (Sm2 _ I2); unfold shift in Sm2; simpl in Sm2; lia).
            -- right; right; right; right. repeat split; auto. }
    assert (NW1 : ND (Wl M g1 (secLabs p1))) by (apply Wl_ND; auto).
    assert (NW2 : ND (Wl M g2 (secLabs p2))) by (apply Wl_ND; auto).
    assert (NE1' : ND E1').
    { unfold E1', ND; rewrite dom_app. apply NoDup_app'; auto. intros y Hy Hy'.
      apply dom_iff in Hy. apply dom_iff in Hy'.
      destruct (shift_dec M (secLabs p2) y) as [[l [Hl ->]]|NS]; [|rewrite Wl_out in Hy; auto].
      apply Hy'. rewrite R12. apply big_none. unfold shift; simpl. specialize (Pos2 l Hl). lia.
      intro Hi; apply Sm1 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos2 l Hl); lia.
      intros l1 Hl1 E; apply shift_inj in E; subst; apply (Disj l1); auto. }
    assert (NE2' : ND E2').
    { unfold E2', ND; rewrite dom_app. apply NoDup_app'; auto. intros y Hy Hy'.
      apply dom_iff in Hy. apply dom_iff in Hy'.
      destruct (shift_dec M (secLabs p1) y) as [[l [Hl ->]]|NS]; [|rewrite Wl_out in Hy; auto].
      apply Hy'. rewrite R22. apply big_none. unfold shift; simpl. specialize (Pos1 l Hl). lia.
      intro Hi; apply Sm2 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos1 l Hl); lia.
      intros l2 Hl2 E; apply shift_inj in E; subst l2; apply (Disj l); auto. }
    assert (HS : exists E', spl E1' E2' E').
    { apply spl_ex; auto.
      - intros n; destruct (Cls n) as [[l [t [_ [_ [A [B _]]]]]]|[[l [t [_ [_ [A [B _]]]]]]|[[t [c [_ [A [B _]]]]]|[[t [c [_ [A [B _]]]]]|[_ [_ [_ [_ [A B]]]]]]]]];
        rewrite A, B; try (split; congruence). rewrite (spl_dom1 _ _ _ n Hs), (spl_dom2 _ _ _ n Hs); tauto.
      - intros n ea eb Ea Eb.
        destruct (Cls n) as [[l [t [_ [_ [A [B _]]]]]]|[[l [t [_ [_ [A [B _]]]]]]|[[t [c [_ [A [B [C [_ F]]]]]]]|[[t [c [_ [A [B [C [_ F]]]]]]]|[_ [_ [_ [_ [A B]]]]]]]]];
        rewrite Ea in A; rewrite Eb in B; inversion A; inversion B; subst.
        + exists (hid, t); split; simpl; [pols; reflexivity| apply tc_unit].
        + exists (hid, t); split; simpl; [pols; reflexivity| apply tc_unit'].
        + exists (ill, unit t); split; simpl; [pols; reflexivity| apply tc_unit_l; auto].
        + exists (ill, unit t); split; simpl; [pols; reflexivity| apply tc_unit_r; auto].
        + destruct (spl_lk1 _ _ _ _ _ Hs (eq_sym A)) as [e2 [e3 [X [Y Z]]]]. rewrite <- B in X; inversion X; subst. eauto. }
    destruct HS as [E' HS].
    assert (HSp := HS). destruct HSp as [_ [_ [NE' HP]]].
    exists E'; split; [auto|split].
    + split.
      * intros l Hl. simpl in Hl; apply in_app_iff in Hl.
        destruct Hl as [Hl|Hl].
        -- destruct (Cls l) as [[l' [t [Hl' [E _]]]]|[[l' [t [Hl' [E _]]]]|[[t [c [H1l _]]]|[[t [c [_ [A [B [C [D F]]]]]]]|[_ [I2 _]]]]]];
           [subst l; specialize (Sm2 _ Hl); specialize (Pos1 _ Hl'); unfold shift in Sm2; simpl in Sm2; lia
           |subst l; specialize (Sm2 _ Hl); specialize (Pos2 _ Hl'); unfold shift in Sm2; simpl in Sm2; lia
           |exfalso; apply (Disj l); auto| |contradiction].
           exists t; split; auto. split.
           ++ specialize (HP l); rewrite A, B in HP. destruct (lk E' l); [|contradiction]. f_equal.
              eapply ecomb_func; eauto. split; simpl; [pols; reflexivity| apply tc_unit_r; auto].
           ++ destruct (Cls (shift M l)) as [[l' [t' [Hl' [E [A' [B' D']]]]]]|[[l' [t' [Hl' [E [A' [B' D']]]]]]|[[t' [c' [Hi _]]]|[[t' [c' [Hi _]]]|[_ [_ [_ [S2 _]]]]]]]].
              ** apply shift_inj in E; subst l'. exfalso; apply (Disj l); auto.
              ** apply shift_inj in E; subst l'. rewrite D in D'; inversion D'; subst t'.
                 specialize (HP (shift M l)); rewrite A', B' in HP. destruct (lk E' (shift M l)); [|contradiction]. f_equal.
                 eapply ecomb_func; eauto. split; simpl; [pols; reflexivity| apply tc_unit'].
              ** apply Sm1 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos2 _ Hl); lia.
              ** apply Sm2 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos2 _ Hl); lia.
              ** exfalso; apply (S2 l); auto.
        -- destruct (Cls l) as [[l' [t [Hl' [E _]]]]|[[l' [t [Hl' [E _]]]]|[[t [c [_ [A [B [C [D F]]]]]]]|[[t [c [H2l _]]]|[I1 _]]]]];
           [subst l; specialize (Sm1 _ Hl); specialize (Pos1 _ Hl'); unfold shift in Sm1; simpl in Sm1; lia
           |subst l; specialize (Sm1 _ Hl); specialize (Pos2 _ Hl'); unfold shift in Sm1; simpl in Sm1; lia
           | |exfalso; apply (Disj l); auto|contradiction].
           exists t; split; auto. split.
           ++ specialize (HP l); rewrite A, B in HP. destruct (lk E' l); [|contradiction]. f_equal.
              eapply ecomb_func; eauto. split; simpl; [pols; reflexivity| apply tc_unit_l; auto].
           ++ destruct (Cls (shift M l)) as [[l' [t' [Hl' [E [A' [B' D']]]]]]|[[l' [t' [Hl' [E [A' [B' D']]]]]]|[[t' [c' [Hi _]]]|[[t' [c' [Hi _]]]|[_ [_ [S1 _]]]]]]].
              ** apply shift_inj in E; subst l'. rewrite D in D'; inversion D'; subst t'.
                 specialize (HP (shift M l)); rewrite A', B' in HP. destruct (lk E' (shift M l)); [|contradiction]. f_equal.
                 eapply ecomb_func; eauto. split; simpl; [pols; reflexivity| apply tc_unit].
              ** apply shift_inj in E; subst l'. exfalso; apply (Disj l); auto.
              ** apply Sm1 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos1 _ Hl); lia.
              ** apply Sm2 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos1 _ Hl); lia.
              ** exfalso; apply (S1 l); auto.
      * intros n Hn1 Hn2.
        destruct (Cls n) as [[l [t [Hl [E _]]]]|[[l [t [Hl [E _]]]]|[[t [c [Hi _]]]|[[t [c [Hi _]]]|[_ [_ [_ [_ [A B]]]]]]]]];
        [exfalso; apply (Hn2 l); [simpl; apply in_app_iff; auto|auto]
        |exfalso; apply (Hn2 l); [simpl; apply in_app_iff; auto|auto]
        |exfalso; apply Hn1; simpl; apply in_app_iff; auto
        |exfalso; apply Hn1; simpl; apply in_app_iff; auto|].
        apply (ocomb_func (lk E1' n) (lk E2' n)); auto. rewrite A, B. destruct Hs as [_ [_ [_ HPg]]]; apply HPg.
    + intros pf'. simpl. eapply TPar with (g1 := E1') (g2 := E2').
      * apply spl_tsplit; eauto.
      * apply (TC_weak E1 (ND_isMap _ NE1) _ (T1 _) NE1 E1' _ NE1').
        -- intros n e En. rewrite lkE1'. rewrite Wl_out; auto. intros l Hl E. subst.
           rewrite R12 in En. rewrite big_none in En; [congruence|]. unfold shift; simpl; specialize (Pos2 _ Hl); lia.
           intro Hi; apply Sm1 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos2 _ Hl); lia.
           intros l1 Hl1 E; apply shift_inj in E; subst; apply (Disj l1); auto.
        -- intros n f t En En'. rewrite lkE1' in En'.
           destruct (shift_dec M (secLabs p2) n) as [[l [Hl ->]]|NS]; [|rewrite Wl_out, En in En'; auto; congruence].
           rewrite Wl_in in En'; auto. inversion En'; subst. split; auto. split; [apply unit_cons|].
           rewrite binders_relabel. intro Hb. destruct (BIND _ _ _ H0 N1 _ Hb) as [_ Hlt].
           unfold shift in Hlt; simpl in Hlt. specialize (Pos2 _ Hl). lia.
      * apply (TC_weak E2 (ND_isMap _ NE2) _ (T2 _) NE2 E2' _ NE2').
        -- intros n e En. rewrite lkE2'. rewrite Wl_out; auto. intros l Hl E. subst.
           rewrite R22 in En. rewrite big_none in En; [congruence|]. unfold shift; simpl; specialize (Pos1 _ Hl); lia.
           intro Hi; apply Sm2 in Hi; unfold shift in Hi; simpl in Hi; specialize (Pos1 _ Hl); lia.
           intros l2 Hl2 E; apply shift_inj in E; subst l2; apply (Disj l); auto.
        -- intros n f t En En'. rewrite lkE2' in En'.
           destruct (shift_dec M (secLabs p1) n) as [[l [Hl ->]]|NS]; [|rewrite Wl_out, En in En'; auto; congruence].
           rewrite Wl_in in En'; auto. inversion En'; subst. split; auto. split; [apply unit_cons|].
           rewrite binders_relabel. intro Hb. destruct (BIND _ _ _ H1 N2 _ Hb) as [_ Hlt].
           unfold shift in Hlt; simpl in Hlt. specialize (Pos1 _ Hl). lia.
    Unshelve. all: apply ND_isMap; auto.
  - (* TOutL *)
    assert (Huv : u <> v) by (apply (uv_neq g u v p t t' t2); auto).
    lkfacts.
    assert (NEu : ND ((u, vis, t1) :: (v, vis, t2) :: removeEntry v (removeEntry u g))) by (apply ND_upd2; auto).
    assert (Pu : pmax (domain ((u, vis, t1) :: (v, vis, t2) :: removeEntry v (removeEntry u g))) = pmax (domain g))
      by (apply pmax_upd2; congruence).
    destruct (IHtypeCheck NEu s nd ltac:(lia) Hsl) as [Eu' [NEu' [[R1 R2] T0]]].
    destruct (LAB _ _ _ H3 NEu) as [NL Lh].
    remember (pmax s) as M.
    assert (Pos : forall l, In l (secLabs q) -> snd l > 0) by (apply slpos_lab; auto).
    assert (uL : ~ In u (secLabs q)) by (intro Hi; destruct (Lh u Hi) as [? E]; rewrite lk_upd2 in E; auto; lkdh).
    assert (vL : ~ In v (secLabs q)) by (intro Hi; destruct (Lh v Hi) as [? E]; rewrite lk_upd2 in E; auto; lkdh).
    assert (uS : forall l, In l (secLabs q) -> u <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H1) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (vS : forall l, In l (secLabs q) -> v <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H2) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (Eu_u : lk Eu' u = Some (vis, t1)) by (rewrite R2; auto; rewrite lk_upd2; auto; lkd).
    assert (Eu_v : lk Eu' v = Some (vis, t2)) by (rewrite R2; auto; rewrite lk_upd2; auto; lkd).
    set (E' := (u, vis, Chan lin p t) :: (v, vis, t') :: removeEntry v (removeEntry u Eu')).
    assert (NE' : ND E') by (apply ND_upd2; auto).
    assert (lkE' : forall m, lk E' m = if nm_eq_dec u m then Some (vis, Chan lin p t) else if nm_eq_dec v m then Some (vis, t') else lk Eu' m)
      by (intros; unfold E'; apply lk_upd2; auto).
    exists E'; split; [auto|split].
    + split.
      * intros l Hl. destruct (R1 l Hl) as [tl [A [B C]]]. exists tl.
        assert (u <> l) by (intro; subst; auto). assert (v <> l) by (intro; subst; auto).
        pose proof (uS l Hl). pose proof (vS l Hl). rewrite lk_upd2 in A; auto. rewrite !lkE'. lkdn; repeat split; auto.
      * intros m Hm1 Hm2. rewrite lkE', R2; auto. rewrite lk_upd2; auto. lkd.
    + intros pf'. simpl.
      apply (TOutL E' pf' u p t v t' (dep_relabel q s nd) t1 t2 (ND_isMap _ (ND_upd2 _ _ _ _ _ _ _ Huv NE'))); auto.
      * apply lk_In; rewrite lkE'; lkd.
      * apply lk_In; rewrite lkE'; lkd.
      * apply TC_ext with (g := Eu') (pf := ND_isMap _ NEu'); auto. apply ND_upd2; auto.
        intros m; rewrite lk_upd2, lkE'; auto. lkd.
  - (* TOutUn *)
    lkfacts.
    assert (NEu : ND ((v, vis, t2) :: removeEntry v g)) by (apply ND_upd; auto).
    assert (Pu : pmax (domain ((v, vis, t2) :: removeEntry v g)) = pmax (domain g)) by (apply pmax_upd; congruence).
    destruct (IHtypeCheck NEu s nd ltac:(lia) Hsl) as [Eu' [NEu' [[R1 R2] T0]]].
    destruct (LAB _ _ _ H3 NEu) as [NL Lh].
    remember (pmax s) as M.
    assert (Pos : forall l, In l (secLabs q) -> snd l > 0) by (apply slpos_lab; auto).
    assert (uL : ~ In u (secLabs q)) by (intro Hi; destruct (Lh u Hi) as [? E]; rewrite lk_upd in E; auto; lkdh).
    assert (vL : ~ In v (secLabs q)) by (intro Hi; destruct (Lh v Hi) as [? E]; rewrite lk_upd in E; auto; lkdh).
    assert (uS : forall l, In l (secLabs q) -> u <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H1) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (vS : forall l, In l (secLabs q) -> v <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H2) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (Eu_v : lk Eu' v = Some (vis, t2)) by (rewrite R2; auto; rewrite lk_upd; auto; lkd).
    set (E' := (v, vis, t') :: removeEntry v Eu').
    assert (NE' : ND E') by (apply ND_upd; auto).
    assert (lkE' : forall m, lk E' m = if nm_eq_dec v m then Some (vis, t') else lk Eu' m)
      by (intros; unfold E'; apply lk_upd; auto).
    assert (RS : RSPEC M (secLabs q) g E').
    { split.
      * intros l Hl. destruct (R1 l Hl) as [tl [A [B C]]]. exists tl.
        assert (v <> l) by (intro; subst; auto).
        pose proof (vS l Hl). rewrite lk_upd in A; auto. rewrite !lkE'. lkdn; repeat split; auto.
      * intros m Hm1 Hm2. rewrite lkE', R2; auto. rewrite lk_upd; auto. lkd. }
    exists E'; split; [auto|split; [auto|]].
    intros pf'. simpl.
    apply (TOutUn E' pf' u p t v t' (dep_relabel q s nd) t2 (ND_isMap _ (ND_upd _ _ _ _ NE'))); auto.
    + apply lk_In. destruct RS as [_ RS2]. rewrite RS2; auto.
    + apply lk_In; rewrite lkE'; lkd.
    + apply TC_ext with (g := Eu') (pf := ND_isMap _ NEu'); auto. apply ND_upd; auto.
      intros m; rewrite lk_upd, lkE'; auto. lkd.
  - (* TInL *)
    lkfacts.
    assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (Hux : u <> x) by congruence.
    assert (NEu : ND ((u, vis, t1) :: (x, vis, t) :: removeEntry u g)) by (apply ND_inl; auto).
    assert (Pu : pmax (domain ((u, vis, t1) :: (x, vis, t) :: removeEntry u g)) = pmax (domain g))
      by (apply pmax_inl; auto; congruence).
    destruct (IHtypeCheck NEu s nd ltac:(lia) Hsl) as [Eu' [NEu' [[R1 R2] T0]]].
    destruct (LAB _ _ _ H3 NEu) as [NL Lh].
    remember (pmax s) as M.
    assert (Pos : forall l, In l (secLabs q) -> snd l > 0) by (apply slpos_lab; auto).
    assert (uL : ~ In u (secLabs q)) by (intro Hi; destruct (Lh u Hi) as [? E]; rewrite lk_inl in E; auto; lkdh).
    assert (xL : ~ In x (secLabs q)) by (intro Hi; destruct (Lh x Hi) as [? E]; rewrite lk_inl in E; auto; lkdh).
    assert (uS : forall l, In l (secLabs q) -> u <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H0) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (xS : forall l, In l (secLabs q) -> x <> shift M l).
    { intros l Hl E; rewrite E in H2; unfold shift in H2; simpl in H2; specialize (Pos l Hl); lia. }
    assert (Eu_u : lk Eu' u = Some (vis, t1)) by (rewrite R2; auto; rewrite lk_inl; auto; lkd).
    assert (Eu_x : lk Eu' x = Some (vis, t)) by (rewrite R2; auto; rewrite lk_inl; auto; lkd).
    set (E' := (u, vis, Chan lin p t) :: removeEntry x (removeEntry u Eu')).
    assert (lkE' : forall m, lk E' m = if nm_eq_dec u m then Some (vis, Chan lin p t) else if nm_eq_dec x m then None else lk Eu' m).
    { intros m; unfold E'; rewrite lk_cons. destruct (nm_eq_dec u m); auto.
      destruct (nm_eq_dec x m); [subst; apply re_lk_eq; apply re_ND; auto|]. rewrite !re_lk_neq; auto. }
    assert (NE' : ND E').
    { apply ND_cons; split; [|apply re_ND, re_ND; auto].
      intro Hi; apply re_dom in Hi; apply lk_None in Hi; auto. apply re_lk_eq; auto. }
    assert (RS : RSPEC M (secLabs q) g E').
    { split.
      * intros l Hl. destruct (R1 l Hl) as [tl [A [B C]]]. exists tl.
        assert (u <> l) by (intro; subst; auto). assert (x <> l) by (intro; subst; auto).
        pose proof (uS l Hl). pose proof (xS l Hl). rewrite lk_inl in A; auto. rewrite !lkE'. lkdn; repeat split; auto.
      * intros m Hm1 Hm2. rewrite lkE'. lkd. rewrite R2; auto. rewrite lk_inl; auto. lkd. }
    exists E'; split; [auto|split; [auto|]].
    intros pf'. simpl.
    assert (Ex' : lk E' x = None) by (rewrite lkE'; lkdn).
    apply (TInL E' pf' u p t x (dep_relabel q s nd) t1 (ND_isMap _ (ND_inl _ _ _ _ _ _ _ Hux NE' Ex'))).
    + exact H.
    + apply lk_In; rewrite lkE'; lkd.
    + apply lk_None; rewrite lkE'; lkd.
    + eapply Nat.lt_le_trans; eauto. apply subdom_pmax. apply (RSPEC_dom M (secLabs q)); auto; lia.
    + apply TC_ext with (g := Eu') (pf := ND_isMap _ NEu'); auto. apply ND_inl; auto.
      intros m; rewrite lk_inl, lkE'; auto. lkd.
  - (* TInUn *)
    lkfacts.
    assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (NEu : ND ((x, vis, t) :: g)) by (apply ND_add; auto).
    assert (Pu : pmax (domain ((x, vis, t) :: g)) = pmax (domain g)) by (apply pmax_add_small; auto).
    destruct (IHtypeCheck NEu s nd ltac:(lia) Hsl) as [Eu' [NEu' [[R1 R2] T0]]].
    destruct (LAB _ _ _ H3 NEu) as [NL Lh].
    remember (pmax s) as M.
    assert (Pos : forall l, In l (secLabs q) -> snd l > 0) by (apply slpos_lab; auto).
    assert (uL : ~ In u (secLabs q)) by (intro Hi; destruct (Lh u Hi) as [? E]; rewrite lk_cons in E; auto; lkdh).
    assert (xL : ~ In x (secLabs q)) by (intro Hi; destruct (Lh x Hi) as [? E]; rewrite lk_cons in E; auto; lkdh).
    assert (uS : forall l, In l (secLabs q) -> u <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H0) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (xS : forall l, In l (secLabs q) -> x <> shift M l).
    { intros l Hl E; rewrite E in H2; unfold shift in H2; simpl in H2; specialize (Pos l Hl); lia. }
    assert (Eu_x : lk Eu' x = Some (vis, t)) by (rewrite R2; auto; rewrite lk_cons; auto; lkd).
    set (E' := removeEntry x Eu').
    assert (lkE' : forall m, lk E' m = if nm_eq_dec x m then None else lk Eu' m).
    { intros m; unfold E'. destruct (nm_eq_dec x m); [subst; apply re_lk_eq; auto|]. rewrite !re_lk_neq; auto. }
    assert (NE' : ND E') by (apply re_ND; auto).
    assert (RS : RSPEC M (secLabs q) g E').
    { split.
      * intros l Hl. destruct (R1 l Hl) as [tl [A [B C]]]. exists tl.
        assert (x <> l) by (intro; subst; auto).
        pose proof (xS l Hl). rewrite lk_cons in A; auto. rewrite !lkE'. lkdn; repeat split; auto.
      * intros m Hm1 Hm2. rewrite lkE'. lkd. rewrite R2; auto. rewrite lk_cons; auto. lkd. }
    exists E'; split; [auto|split; [auto|]].
    assert (Ex' : lk E' x = None) by (rewrite lkE'; lkdn).
    intros pf'. simpl.
    apply (TInUn E' pf' u p t x (dep_relabel q s nd) (ND_isMap _ (ND_add _ _ _ _ NE' Ex'))).
    + exact H.
    + apply lk_In. destruct RS as [_ RS2]. rewrite RS2; auto.
    + apply lk_None; rewrite lkE'; lkd.
    + eapply Nat.lt_le_trans; eauto. apply subdom_pmax. apply (RSPEC_dom M (secLabs q)); auto; lia.
    + apply TC_ext with (g := Eu') (pf := ND_isMap _ NEu'); auto. apply ND_add; auto.
      intros m; rewrite lk_cons, lkE'; auto. lkd.
  - (* TInU *)
    lkfacts.
    assert (Hx : lk g x = None) by (apply lk_None; auto).
    assert (NEu : ND ((x, vis, t) :: g)) by (apply ND_add; auto).
    assert (Pu : pmax (domain ((x, vis, t) :: g)) = pmax (domain g)) by (apply pmax_add_small; auto).
    destruct (IHtypeCheck NEu s nd ltac:(lia) Hsl) as [Eu' [NEu' [[R1 R2] T0]]].
    destruct (LAB _ _ _ H4 NEu) as [NL Lh].
    remember (pmax s) as M.
    assert (Pos : forall l, In l (secLabs q) -> snd l > 0) by (apply slpos_lab; auto).
    assert (uL : ~ In u (secLabs q)) by (intro Hi; destruct (Lh u Hi) as [? E]; rewrite lk_cons in E; auto; lkdh).
    assert (xL : ~ In x (secLabs q)) by (intro Hi; destruct (Lh x Hi) as [? E]; rewrite lk_cons in E; auto; lkdh).
    assert (uS : forall l, In l (secLabs q) -> u <> shift M l).
    { intros l Hl E; pose proof (lk_small _ _ _ H0) as Q; rewrite E in Q; unfold shift in Q; simpl in Q; specialize (Pos l Hl); lia. }
    assert (xS : forall l, In l (secLabs q) -> x <> shift M l).
    { intros l Hl E; rewrite E in H2; unfold shift in H2; simpl in H2; specialize (Pos l Hl); lia. }
    assert (Eu_x : lk Eu' x = Some (vis, t)) by (rewrite R2; auto; rewrite lk_cons; auto; lkd).
    set (E' := removeEntry x Eu').
    assert (lkE' : forall m, lk E' m = if nm_eq_dec x m then None else lk Eu' m).
    { intros m; unfold E'. destruct (nm_eq_dec x m); [subst; apply re_lk_eq; auto|]. rewrite !re_lk_neq; auto. }
    assert (NE' : ND E') by (apply re_ND; auto).
    assert (RS : RSPEC M (secLabs q) g E').
    { split.
      * intros l Hl. destruct (R1 l Hl) as [tl [A [B C]]]. exists tl.
        assert (x <> l) by (intro; subst; auto).
        pose proof (xS l Hl). rewrite lk_cons in A; auto. rewrite !lkE'. lkdn; repeat split; auto.
      * intros m Hm1 Hm2. rewrite lkE'. lkd. rewrite R2; auto. rewrite lk_cons; auto. lkd. }
    exists E'; split; [auto|split; [auto|]].
    intros pf'. simpl.
    assert (Hc : forall pfc, cons (vis_proj E' ++ ill_proj E') pfc).
    { apply vi_cons; auto. intros n f t0 Hl Hf. destruct RS as [RS1 RS2].
      destruct (in_dec nm_eq_dec n (secLabs q)) as [Hi|Hi].
      - destruct (RS1 n Hi) as [tl [_ [B _]]]. rewrite Hl in B; inversion B; subst. apply unit_cons.
      - destruct (shift_dec M (secLabs q) n) as [[l [Hl' ->]]|NS].
        + destruct (RS1 l Hl') as [tl [_ [_ C]]]. rewrite Hl in C; inversion C; subst; congruence.
        + rewrite RS2 in Hl; auto. eapply cons_vi; eauto. }
    assert (Ex' : lk E' x = None) by (rewrite lkE'; lkdn).
    apply (TInU E' pf' u p t x (dep_relabel q s nd) (ND_isMap _ (ND_add _ _ _ _ NE' Ex')) (vi_isMap _ pf')).
    + exact H.
    + apply lk_In. destruct RS as [_ RS2]. rewrite RS2; auto.
    + apply lk_None; rewrite lkE'; lkd.
    + eapply Nat.lt_le_trans; eauto. apply subdom_pmax. apply (RSPEC_dom M (secLabs q)); auto; lia.
    + apply Hc.
    + apply TC_ext with (g := Eu') (pf := ND_isMap _ NEu'); auto. apply ND_add; auto.
      intros m; rewrite lk_cons, lkE'; auto. lkd.
Qed.

(* ===== Lts ===== *)

(* typing inversions *)
Lemma inv_Nu : forall G pf h i q, typeCheck G pf (dNu h i q) -> ND G ->
  exists t pf1, lk G (h, i) = Some (hid, t) /\ typeCheck (((h, i), vis, t) :: removeEntry (h, i) G) pf1 q.
Proof.
  intros G pf h i q H Hnd; inversion H; subst.
  destruct n as [n1 n2]; simpl in *; subst. exists t, pf1; split; auto. apply In_lk; auto.
Qed.

Lemma inv_Par : forall G pf p q, typeCheck G pf (dPar p q) -> ND G ->
  exists G1 G2 pf1 pf2, spl G1 G2 G /\ typeCheck G1 pf1 p /\ typeCheck G2 pf2 q.
Proof.
  intros G pf p q H Hnd; inversion H; subst. exists g1, g2, pf1, pf2; split; auto. eapply split_spl; eauto.
Qed.

Lemma inv_Out : forall G pf a1 a2 b1 b2 q, typeCheck G pf (dOut a1 a2 b1 b2 q) -> ND G ->
  (exists P t t1 t' t2 pf1, type_remove (Chan lin P t) (Chan lin out t) t1 /\ type_remove t' t t2 /\
     lk G (a1, a2) = Some (vis, Chan lin P t) /\ lk G (b1, b2) = Some (vis, t') /\
     typeCheck (((a1, a2), vis, t1) :: ((b1, b2), vis, t2) :: removeEntry (b1, b2) (removeEntry (a1, a2) G)) pf1 q) \/
  (exists P t t' t2 pf1, (P = io \/ P = out) /\ type_remove t' t t2 /\
     lk G (a1, a2) = Some (vis, Chan un P t) /\ lk G (b1, b2) = Some (vis, t') /\
     typeCheck (((b1, b2), vis, t2) :: removeEntry (b1, b2) G) pf1 q).
Proof.
  intros G pf a1 a2 b1 b2 q H Hnd; inversion H; subst.
  - destruct u as [u1 u2]; destruct v as [v1 v2]; simpl in *; subst.
    left; exists p, t, t1, t', t2, pf1; split; [auto|split; [auto|split; [apply In_lk; auto|split; [apply In_lk; auto|auto]]]].
  - destruct u as [u1 u2]; destruct v as [v1 v2]; simpl in *; subst.
    right; exists p, t, t', t2, pf1; split; [auto|split; [auto|split; [apply In_lk; auto|split; [apply In_lk; auto|auto]]]].
Qed.

Lemma inv_Inp : forall G pf a1 a2 x1 x2 q, typeCheck G pf (dInp a1 a2 x1 x2 q) -> ND G ->
  (exists P t t1 pf1, type_remove (Chan lin P t) (Chan lin inp t) t1 /\ lk G (a1, a2) = Some (vis, Chan lin P t) /\
     lk G (x1, x2) = None /\ x2 < pmax (domain G) /\
     typeCheck (((a1, a2), vis, t1) :: ((x1, x2), vis, t) :: removeEntry (a1, a2) G) pf1 q) \/
  (exists P t pf1, (P = io \/ P = inp) /\ lk G (a1, a2) = Some (vis, Chan un P t) /\
     lk G (x1, x2) = None /\ x2 < pmax (domain G) /\
     typeCheck (((x1, x2), vis, t) :: G) pf1 q).
Proof.
  intros G pf a1 a2 x1 x2 q H Hnd; inversion H; subst.
  - destruct u as [u1 u2]; destruct x as [y1 y2]; simpl in *; subst.
    left; exists p, t, t1, pf1; split; [auto|split; [apply In_lk; auto|split; [apply lk_None; auto|split; auto]]].
  - destruct u as [u1 u2]; destruct x as [y1 y2]; simpl in *; subst.
    right; exists p, t, pf1; split; [auto|split; [apply In_lk; auto|split; [apply lk_None; auto|split; auto]]].
Qed.

Lemma inv_Bang : forall G pf a1 a2 x1 x2 q, typeCheck G pf (dBang a1 a2 x1 x2 q) -> ND G ->
  exists P t pf1, (P = io \/ P = inp) /\ lk G (a1, a2) = Some (vis, Chan un P t) /\
     lk G (x1, x2) = None /\ x2 < pmax (domain G) /\
     (forall pf2, cons (vis_proj G ++ ill_proj G) pf2) /\
     typeCheck (((x1, x2), vis, t) :: G) pf1 q.
Proof.
  intros G pf a1 a2 x1 x2 q H Hnd; inversion H; subst.
  destruct u as [u1 u2]; destruct x as [y1 y2]; simpl in *; subst.
  exists p, t, pf1; split; [auto|split; [apply In_lk; auto|split; [apply lk_None; auto|split; [auto|split; [intros; eapply cons_pf; eauto|auto]]]]].
Qed.

(* lts facts *)
Lemma OutNeq : forall g p a g' p' pf, lts g p a g' p' pf ->
  forall a1 a2 b1 b2, a = aOut a1 a2 b1 b2 -> (a1, a2) <> (b1, b2).
Proof.
  intros g p a g' p' pf H; induction H; intros c1 c2 d1 d2 Ea; try discriminate; eauto.
  - inversion Ea; subst. intro E; inversion E; subst.
    apply In_lk in H0; auto; apply In_lk in H1; auto. rewrite H0 in H1; inversion H1; subst.
    eapply tr_cyc; eauto.
  - inversion Ea; subst. intro E; inversion E; subst.
    apply In_lk in H1; auto; apply In_lk in H2; auto. rewrite H1 in H2; inversion H2; subst.
    eapply tr_cyc; eauto.
Qed.

Lemma OutCap : forall g p a g' p' pf, lts g p a g' p' pf ->
  forall a1 a2 b1 b2, a = aOut a1 a2 b1 b2 -> forall G pfG, typeCheck G pfG p -> ND G ->
  exists m P T, lk G (a1, a2) = Some (vis, Chan m P T) /\ (P = out \/ P = io).
Proof.
  intros g p a g' p' pf H; induction H; intros c1 c2 d1 d2 Ea G pfG HT HG; try discriminate.
  - destruct (inv_Par _ _ _ _ HT HG) as [G1 [G2 [pf1 [pf2 [Hs [T1 T2]]]]]].
    destruct (IHlts _ _ _ _ Ea _ _ T1 ltac:(destruct Hs as [? _]; auto)) as [m [P [T [E HP]]]].
    destruct (spl_lk1 _ _ _ _ _ Hs E) as [[f2 t2] [[f3 t3] [_ [E3 [Hf Ht]]]]]; simpl in Hf, Ht.
    destruct (cap_out_sum _ _ _ _ _ _ Ht eq_refl HP) as [P' [-> HP']].
    pols; simpl in Hf; destruct f2; simpl in Hf; inversion Hf; subst; eauto.
  - inversion Ea; subst. destruct (inv_Out _ _ _ _ _ _ _ HT HG) as [[P [t' [t1' [t'' [t2' [pf1 [A [B [C _]]]]]]]]]|[P [t' [t'' [t2' [pf1 [A [B [C _]]]]]]]]].
    + exists lin, P, t'; split; auto. apply TR_inv in A.
      destruct A as [[? [? ?]]|[[P0 [a [R [T [E1 [E2 [E3 E4]]]]]]]|[P0 [a [T [E1 [E2 [E3 E4]]]]]]]]; try discriminate.
      inversion E1; inversion E2; subst. pols; dpols; simpl in *; try discriminate; auto.
    + exists un, P, t'; split; auto. destruct A; auto.
  - inversion Ea; subst. destruct (inv_Out _ _ _ _ _ _ _ HT HG) as [[P [t' [t1' [t'' [t2' [pf1 [A [B [C _]]]]]]]]]|[P [t' [t'' [t2' [pf1 [A [B [C _]]]]]]]]].
    + exists lin, P, t'; split; auto. apply TR_inv in A.
      destruct A as [[? [? ?]]|[[P0 [a [R [T [E1 [E2 [E3 E4]]]]]]]|[P0 [a [T [E1 [E2 [E3 E4]]]]]]]]; try discriminate.
      inversion E1; inversion E2; subst. pols; dpols; simpl in *; try discriminate; auto.
    + exists un, P, t'; split; auto. destruct A; auto.
  - (* open *)
    inversion Ea; subst.
    destruct (inv_Nu _ _ _ _ _ HT HG) as [t0 [pf2 [E T0]]].
    destruct (IHlts _ _ _ _ eq_refl _ _ T0 ltac:(apply ND_upd; auto)) as [m [P [T [E1 HP]]]].
    pose proof (OutNeq _ _ _ _ _ _ H0 _ _ _ _ eq_refl) as Hne.
    rewrite lk_upd in E1. destruct (nm_eq_dec (d1, d2) (c1, c2)); [congruence|]. eauto.
  - (* hide *)
    subst. destruct (inv_Nu _ _ _ _ _ HT HG) as [t0 [pf2 [E T0]]].
    destruct (IHlts _ _ _ _ eq_refl _ _ T0 ltac:(apply ND_upd; auto)) as [m [P [T [E1 HP]]]].
    simpl in H0. destruct H0 as [Hne _].
    rewrite lk_upd in E1. destruct (nm_eq_dec (b1, b2) (c1, c2)); [congruence|]. eauto.
  - destruct (inv_Par _ _ _ _ HT HG) as [G1 [G2 [pf1 [pf2 [Hs [T1 T2]]]]]].
    destruct (IHlts _ _ _ _ Ea _ _ T2 ltac:(destruct Hs as [_ [? _]]; auto)) as [m [P [T [E HP]]]].
    destruct (spl_lk2 _ _ _ _ _ Hs E) as [[f1 t1] [[f3 t3] [_ [E3 [Hf Ht]]]]]; simpl in Hf, Ht.
    apply tc_comm in Ht.
    destruct (cap_out_sum _ _ _ _ _ _ Ht eq_refl HP) as [P' [-> HP']].
    pols; simpl in Hf; destruct f1; simpl in Hf; inversion Hf; subst; eauto.
Qed.

Lemma InCap : forall g p a g' p' pf, lts g p a g' p' pf ->
  forall a1 a2 b1 b2, a = aIn a1 a2 b1 b2 -> forall G pfG, typeCheck G pfG p -> ND G ->
  exists m P T, lk G (a1, a2) = Some (vis, Chan m P T) /\ (P = inp \/ P = io).
Proof.
  intros g p a g' p' pf H; induction H; intros c1 c2 d1 d2 Ea G pfG HT HG; try discriminate.
  - destruct (inv_Par _ _ _ _ HT HG) as [G1 [G2 [pf1 [pf2 [Hs [T1 T2]]]]]].
    destruct (IHlts _ _ _ _ Ea _ _ T1 ltac:(destruct Hs as [? _]; auto)) as [m [P [T [E HP]]]].
    destruct (spl_lk1 _ _ _ _ _ Hs E) as [[f2 t2] [[f3 t3] [_ [E3 [Hf Ht]]]]]; simpl in Hf, Ht.
    destruct (cap_inp_sum _ _ _ _ _ _ Ht eq_refl HP) as [P' [-> HP']].
    pols; simpl in Hf; destruct f2; simpl in Hf; inversion Hf; subst; eauto.
  - inversion Ea; subst. destruct (inv_Inp _ _ _ _ _ _ _ HT HG) as [[P [t' [t1' [pf1 [A [B _]]]]]]|[P [t' [pf1 [A [B _]]]]]].
    + exists lin, P, t'; split; auto. apply TR_inv in A.
      destruct A as [[? [? ?]]|[[P0 [a [R [T [E1 [E2 [E3 E4]]]]]]]|[P0 [a [T [E1 [E2 [E3 E4]]]]]]]]; try discriminate.
      inversion E1; inversion E2; subst. pols; dpols; simpl in *; try discriminate; auto.
    + exists un, P, t'; split; auto. destruct A; auto.
  - inversion Ea; subst. destruct (inv_Inp _ _ _ _ _ _ _ HT HG) as [[P [t' [t1' [pf1 [A [B _]]]]]]|[P [t' [pf1 [A [B _]]]]]].
    + exists lin, P, t'; split; auto. apply TR_inv in A.
      destruct A as [[? [? ?]]|[[P0 [a [R [T [E1 [E2 [E3 E4]]]]]]]|[P0 [a [T [E1 [E2 [E3 E4]]]]]]]]; try discriminate.
      inversion E1; inversion E2; subst. pols; dpols; simpl in *; try discriminate; auto.
    + exists un, P, t'; split; auto. destruct A; auto.
  - inversion Ea; subst. destruct (inv_Bang _ _ _ _ _ _ _ HT HG) as [P [t' [pf1 [A [B _]]]]].
    exists un, P, t'; split; auto. destruct A; auto.
  - (* hide *)
    subst. destruct (inv_Nu _ _ _ _ _ HT HG) as [t0 [pf2 [E T0]]].
    destruct (IHlts _ _ _ _ eq_refl _ _ T0 ltac:(apply ND_upd; auto)) as [m [P [T [E1 HP]]]].
    simpl in H0. destruct H0 as [Hne _].
    rewrite lk_upd in E1. destruct (nm_eq_dec (b1, b2) (c1, c2)); [congruence|]. eauto.
  - destruct (inv_Par _ _ _ _ HT HG) as [G1 [G2 [pf1 [pf2 [Hs [T1 T2]]]]]].
    destruct (IHlts _ _ _ _ Ea _ _ T2 ltac:(destruct Hs as [_ [? _]]; auto)) as [m [P [T [E HP]]]].
    destruct (spl_lk2 _ _ _ _ _ Hs E) as [[f1 t1] [[f3 t3] [_ [E3 [Hf Ht]]]]]; simpl in Hf, Ht.
    apply tc_comm in Ht.
    destruct (cap_inp_sum _ _ _ _ _ _ Ht eq_refl HP) as [P' [-> HP']].
    pols; simpl in Hf; destruct f1; simpl in Hf; inversion Hf; subst; eauto.
Qed.

Lemma OutObj : forall g p a g' p' pf, lts g p a g' p' pf ->
  forall a1 a2 b1 b2, a = aOut a1 a2 b1 b2 -> forall G pfG, typeCheck G pfG p -> ND G ->
  exists f T, lk G (b1, b2) = Some (f, T) /\ (f = vis \/ f = hid).
Proof.
  intros g p a g' p' pf H; induction H; intros c1 c2 d1 d2 Ea G pfG HT HG; try discriminate.
  - destruct (inv_Par _ _ _ _ HT HG) as [G1 [G2 [pf1 [pf2 [Hs [T1 T2]]]]]].
    destruct (IHlts _ _ _ _ Ea _ _ T1 ltac:(destruct Hs as [? _]; auto)) as [f [T [E HP]]].
    destruct (spl_lk1 _ _ _ _ _ Hs E) as [[f2 t2] [[f3 t3] [_ [E3 [Hf Ht]]]]]; simpl in Hf, Ht.
    pols; destruct HP; subst; destruct f2; simpl in Hf; inversion Hf; subst; eauto.
  - inversion Ea; subst. destruct (inv_Out _ _ _ _ _ _ _ HT HG) as [[P [t' [t1' [t'' [t2' [pf1 [A [B [C [D _]]]]]]]]]]|[P [t' [t'' [t2' [pf1 [A [B [C [D _]]]]]]]]]]; eauto.
  - inversion Ea; subst. destruct (inv_Out _ _ _ _ _ _ _ HT HG) as [[P [t' [t1' [t'' [t2' [pf1 [A [B [C [D _]]]]]]]]]]|[P [t' [t'' [t2' [pf1 [A [B [C [D _]]]]]]]]]]; eauto.
  - (* open *)
    inversion Ea; subst. destruct (inv_Nu _ _ _ _ _ HT HG) as [t0 [pf2 [E T0]]]. eauto.
  - (* hide *)
    subst. destruct (inv_Nu _ _ _ _ _ HT HG) as [t0 [pf2 [E T0]]].
    destruct (IHlts _ _ _ _ eq_refl _ _ T0 ltac:(apply ND_upd; auto)) as [f [T [E1 HP]]].
    simpl in H0. destruct H0 as [_ Hne].
    rewrite lk_upd in E1. destruct (nm_eq_dec (b1, b2) (d1, d2)); [congruence|]. eauto.
  - destruct (inv_Par _ _ _ _ HT HG) as [G1 [G2 [pf1 [pf2 [Hs [T1 T2]]]]]].
    destruct (IHlts _ _ _ _ Ea _ _ T2 ltac:(destruct Hs as [_ [? _]]; auto)) as [f [T [E HP]]].
    destruct (spl_lk2 _ _ _ _ _ Hs E) as [[f1 t1] [[f3 t3] [_ [E3 [Hf Ht]]]]]; simpl in Hf, Ht.
    pols; destruct HP; subst; destruct f1; simpl in Hf; inversion Hf; subst; eauto.
Qed.

(* ===== Frame ===== *)

Definition frame_ok (G F : typeEnv) := forall n t c, lk G n = Some (hid, t) -> lk F n = Some (ill, c) -> cons_ty c.

Definition FU (F g' F' : typeEnv) :=
  ND F' /\
  (forall n, lk F n = None -> match lk g' n with
     | None => lk F' n = None
     | Some (f', t') => lk F' n = Some (ill, unit t') /\ pmax (domain F) < snd n end) /\
  (forall n f c, lk F n = Some (f, c) -> exists f' t', lk g' n = Some (f', t') /\
     lk F' n = Some (fupd f f', tupd c t') /\ ungrow c t').

Lemma FU_ex : forall F g', ND F -> ND g' ->
  (forall n e, lk F n = Some e -> lk g' n <> None) ->
  (forall n f c f' t', lk F n = Some (f, c) -> lk g' n = Some (f', t') -> ungrow c t') ->
  (forall n e, lk F n = None -> lk g' n = Some e -> pmax (domain F) < snd n) ->
  exists F', FU F g' F'.
Proof.
  intros F g' NF Ng H1 H2 H3.
  destruct (env_of (domain g') (fun n => match lk g' n with None => None | Some (f', t') =>
      Some (match lk F n with Some (f, c) => (fupd f f', tupd c t') | None => (ill, unit t') end) end)) as [F' [NF' HF']]; auto.
  - intros n; rewrite dom_iff. destruct (lk g' n) as [[f' t']|]; split; congruence.
  - exists F'; split; [auto|split].
    + intros n En. rewrite HF', En. destruct (lk g' n) as [[f' t']|] eqn:E; auto.
      split; auto. eapply H3; eauto.
    + intros n f c En. rewrite HF', En. destruct (lk g' n) as [[f' t']|] eqn:E.
      * exists f', t'; split; auto; split; auto. eapply H2; eauto.
      * exfalso; eapply H1; eauto.
Qed.

Lemma fgrow_fupd : forall f f', fgrow f (fupd f f').
Proof. intros [] []; simpl; try (left; auto; fail); right; auto. Qed.

Lemma tgrow_tupd : forall c t', ungrow c t' -> tgrow c (tupd c t').
Proof.
  intros [[|] p T|] t' H; simpl; try (left; auto; fail).
  destruct (H p T eq_refl) as [p' [-> Hle]]. right; do 3 eexists; split; [reflexivity|split; [reflexivity|eauto]].
Qed.

Lemma FU_grow : forall A pf q, typeCheck A pf q -> ND A -> forall g' A', FU A g' A' -> forall pf', typeCheck A' pf' q.
Proof.
  intros A pf q H NA g' A' [NA' [F2 F3]] pf'. eapply GW; eauto. intros n.
  destruct (lk A n) as [[f c]|] eqn:E.
  - destruct (F3 n f c E) as [f' [t' [_ [E' U]]]]. rewrite E'. simpl. left; split; simpl.
    + apply fgrow_fupd.
    + apply tgrow_tupd; auto.
  - specialize (F2 n E). destruct (lk g' n) as [[f' t']|]; [destruct F2 as [E' Hlt]|]; rewrite ?F2, ?E'; simpl; auto.
    split; auto. split; [apply unit_cons|]. intro Hb. destruct (BIND _ _ _ H NA _ Hb) as [_ Hlt']. lia.
Qed.

Lemma FU_split : forall A B C g' A' B' C', spl A B C -> FU A g' A' -> FU B g' B' -> FU C g' C' ->
  (forall n t f' t', lk C n = Some (hid, t) -> lk g' n = Some (f', t') -> f' <> vis) ->
  spl A' B' C'.
Proof.
  intros A B C g' A' B' C' Hs [NA' [A2 A3]] [NB' [B2 B3]] [NC' [C2 C3]] Hh.
  split; [auto|split; [auto|split; [auto|]]]. intros n.
  destruct (lk C n) as [[fc cc]|] eqn:EC.
  - destruct (spl_lk3 _ _ _ _ _ Hs EC) as [[fa ca] [[fb cb] [EA [EB [Hf Ht]]]]]; simpl in Hf, Ht.
    destruct (A3 n fa ca EA) as [f' [t' [G1 [EA' UA]]]].
    destruct (B3 n fb cb EB) as [f'' [t'' [G2 [EB' UB]]]].
    destruct (C3 n fc cc EC) as [f3 [t3 [G3 [EC' UC]]]].
    rewrite G1 in G2, G3; inversion G2; inversion G3; subst.
    rewrite EA', EB', EC'. split; simpl.
    + pols. destruct fa, fb; simpl in Hf; inversion Hf; subst;
      match goal with |- context [fupd _ ?x] => destruct x end; simpl; auto;
      exfalso; eapply Hh; eauto.
    + inversion Ht; subst; simpl; try (constructor; auto; fail).
      match goal with U : ungrow (Chan un ?p ?t) _ |- _ => destruct (U p t eq_refl) as [p' [-> _]] end. constructor.
  - destruct (spl_dom1 _ _ _ n Hs) as [_ HA]. destruct (spl_dom2 _ _ _ n Hs) as [_ HB].
    specialize (A2 n (HA EC)); specialize (B2 n (HB EC)); specialize (C2 n EC).
    destruct (lk g' n) as [[f' t']|].
    + destruct A2 as [-> _]; destruct B2 as [-> _]; destruct C2 as [-> _]. simpl. split; simpl; [pols; reflexivity|].
      apply tc_self, unit_cons.
    + rewrite A2, B2, C2; simpl; auto.
Qed.

Lemma FU_hid : forall C g' C' X, FU C g' C' -> spl X C' g' ->
  forall n t f' t', lk C n = Some (hid, t) -> lk g' n = Some (f', t') -> f' <> vis.
Proof.
  intros C g' C' X [_ [_ C3]] Hs n t f' t' E E' ->.
  destruct (C3 n hid t E) as [f'' [t'' [G [E2 _]]]]. rewrite E' in G; inversion G; subst.
  simpl in E2. destruct (spl_lk2 _ _ _ _ _ Hs E2) as [[fx tx] [e3 [_ [E3 [Hf _]]]]].
  rewrite E' in E3; inversion E3; subst. simpl in Hf; pols; destruct fx; simpl in Hf; discriminate.
Qed.

Lemma FU_distr : forall A B C g' C' X, spl A B C -> FU C g' C' -> spl X C' g' ->
  exists A' B', FU A g' A' /\ FU B g' B' /\ spl A' B' C'.
Proof.
  intros A B C g' C' X Hs HC HX.
  assert (Ng : ND g') by (destruct HX as [_ [_ [? _]]]; auto).
  pose proof HC as [NC' [C2 C3]].
  assert (PA : pmax (domain A) = pmax (domain C)) by (apply samedom_pmax; intros m; apply (spl_dom1 _ _ _ m Hs)).
  assert (PB : pmax (domain B) = pmax (domain C)) by (apply samedom_pmax; intros m; apply (spl_dom2 _ _ _ m Hs)).
  assert (D1 : forall n e, lk A n = Some e -> exists ec, lk C n = Some ec) by
    (intros n e E; destruct (spl_lk1 _ _ _ _ _ Hs E) as [? [? [_ [? _]]]]; eauto).
  assert (D2 : forall n e, lk B n = Some e -> exists ec, lk C n = Some ec) by
    (intros n e E; destruct (spl_lk2 _ _ _ _ _ Hs E) as [? [? [_ [? _]]]]; eauto).
  destruct (FU_ex A g') as [A' HA']; [destruct Hs as [? _]; auto|auto| | | |].
  { intros n e E. destruct (D1 n e E) as [[fc cc] EC]. destruct (C3 n fc cc EC) as [? [? [G _]]]; congruence. }
  { intros n f c f' t' E E'. destruct (spl_lk1 _ _ _ _ _ Hs E) as [[fb cb] [[fc cc] [EB [EC [_ Ht]]]]].
    destruct (C3 n fc cc EC) as [f'' [t'' [G [_ U]]]]. rewrite E' in G; inversion G; subst.
    simpl in Ht. intros p T ->. inversion Ht; subst. apply U; auto. }
  { intros n e E E'. rewrite PA. apply (spl_dom1 _ _ _ n Hs) in E. specialize (C2 n E). rewrite E' in C2.
    destruct e; destruct C2; auto. }
  destruct (FU_ex B g') as [B' HB']; [destruct Hs as [_ [? _]]; auto|auto| | | |].
  { intros n e E. destruct (D2 n e E) as [[fc cc] EC]. destruct (C3 n fc cc EC) as [? [? [G _]]]; congruence. }
  { intros n f c f' t' E E'. destruct (spl_lk2 _ _ _ _ _ Hs E) as [[fa ca] [[fc cc] [EA [EC [_ Ht]]]]].
    destruct (C3 n fc cc EC) as [f'' [t'' [G [_ U]]]]. rewrite E' in G; inversion G; subst.
    simpl in Ht. intros p T ->. inversion Ht; subst. apply U; auto. }
  { intros n e E E'. rewrite PB. apply (spl_dom2 _ _ _ n Hs) in E. specialize (C2 n E). rewrite E' in C2.
    destruct e; destruct C2; auto. }
  exists A', B'; split; [auto|split; [auto|]].
  apply (FU_split A B C g' A' B' C' Hs HA' HB' HC). intros n t f' t' E1 E2; eapply (FU_hid C g' C' X HC HX); eauto.
Qed.

Lemma ill_frame : forall G1 G2 G F F1 g pf2 q, spl G1 G2 G -> spl G F g -> spl G2 F F1 ->
  typeCheck G2 pf2 q -> frame_ok G F -> frame_ok G1 F1.
Proof.
  intros G1 G2 G F F1 g pf2 q H12 HG HF1 T2 Hok n t c E1 EF.
  assert (N2 : ND G2) by (destruct H12 as [_ [? _]]; auto).
  destruct (spl_lk3 _ _ _ _ _ HF1 EF) as [[f2 c2] [[fF cF] [E2 [EF' [Hf Ht]]]]]; simpl in Hf, Ht.
  pols; destruct f2, fF; simpl in Hf; inversion Hf; subst.
  assert (cons_ty c2) by (eapply ILL; eauto).
  destruct (spl_lk1 _ _ _ _ _ H12 E1) as [e2 [[fG tG] [E2' [EG [Hf' _]]]]].
  rewrite E2 in E2'; inversion E2'; subst. simpl in Hf'; pols; simpl in Hf'; inversion Hf'; subst.
  assert (cons_ty cF) by (eapply Hok; eauto).
  eapply tc_cons_sum; eauto.
Qed.

(* ===== Cases1 ===== *)

Definition MLP (g : typeEnv) (p : dproc) (g' : typeEnv) (p' : dproc) : Prop :=
  sl_pos p -> forall G F pfG, spl G F g -> frame_ok G F -> typeCheck G pfG p ->
  exists G' F', spl G' F' g' /\ FU F g' F' /\ forall pf, typeCheck G' pf p'.

Lemma lk_upd2r : forall u f1 t1 v f2 t2 g m, u <> v ->
  lk ((u, f1, t1) :: (v, f2, t2) :: removeEntry u (removeEntry v g)) m =
  if nm_eq_dec u m then Some (f1, t1) else if nm_eq_dec v m then Some (f2, t2) else lk g m.
Proof.
  intros; rewrite !lk_cons; destruct (nm_eq_dec u m); auto; destruct (nm_eq_dec v m); auto.
  rewrite !re_lk_neq; auto.
Qed.

Lemma ND_upd2r : forall u f1 t1 v f2 t2 g, u <> v -> ND g ->
  ND ((u, f1, t1) :: (v, f2, t2) :: removeEntry u (removeEntry v g)).
Proof.
  intros; apply ND_cons; split.
  - simpl. intros [E|Hin]; [congruence|]. apply lk_None in Hin; auto. apply re_lk_eq, re_ND; auto.
  - apply ND_cons; split; [|apply re_ND, re_ND; auto].
    intro Hin; apply re_dom in Hin. apply lk_None in Hin; auto. apply re_lk_eq; auto.
Qed.

Lemma slpos_parL : forall p q, sl_pos (dPar p q) -> sl_pos p.
Proof. intros; apply (slpos_sub (dPar p q)); auto; intros; simpl; apply in_app_iff; auto. Qed.
Lemma slpos_parR : forall p q, sl_pos (dPar p q) -> sl_pos q.
Proof. intros; apply (slpos_sub (dPar p q)); auto; intros; simpl; apply in_app_iff; auto. Qed.
Lemma slpos_nu : forall h i p, sl_pos (dNu h i p) -> sl_pos p.
Proof. intros; apply (slpos_sub (dNu h i p)); auto; intros; simpl; apply in_app_iff; auto. Qed.

Lemma case_parL : forall g p1 q g' p2, MLP g p1 g' p2 -> MLP g (dPar p1 q) g' (dPar p2 q).
Proof.
  intros g p1 q g' p2 IH Hsl G F pfG Hs Hok HT.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pf1 [pf2 [H12 [T1 T2]]]]]].
  destruct (spl_assoc _ _ _ _ _ H12 Hs) as [F1 [HF1 HG1]].
  assert (Hok1 : frame_ok G1 F1) by (apply (ill_frame G1 G2 G F F1 g pf2 q H12 Hs HF1 T2 Hok)).
  destruct (IH (slpos_parL _ _ Hsl) G1 F1 pf1 HG1 Hok1 T1) as [G1' [F1' [HS1 [HFU1 HT1]]]].
  destruct (FU_distr _ _ _ _ _ _ HF1 HFU1 HS1) as [G2' [F' [HG2 [HF' HS2]]]].
  destruct (spl_assoc' _ _ _ _ _ HS2 HS1) as [X [HX1 HX2]].
  exists X, F'; split; [auto|split; [auto|]].
  intros pf. assert (N2 : ND G2) by (destruct H12 as [_ [? _]]; auto).
  assert (N1' : ND G1') by (destruct HX1 as [? _]; auto).
  assert (N2' : ND G2') by (destruct HX1 as [_ [? _]]; auto).
  apply (TPar X pf G1' G2' p2 q (ND_isMap _ N1') (ND_isMap _ N2')).
  - apply spl_tsplit; auto.
  - apply HT1.
  - eapply FU_grow; eauto.
Qed.

Lemma case_parR : forall g p1 q g' p2, MLP g p1 g' p2 -> MLP g (dPar q p1) g' (dPar q p2).
Proof.
  intros g p1 q g' p2 IH Hsl G F pfG Hs Hok HT.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pf1 [pf2 [H12 [T1 T2]]]]]].
  apply spl_comm in H12.
  destruct (spl_assoc _ _ _ _ _ H12 Hs) as [F2 [HF2 HG2]].
  assert (Hok2 : frame_ok G2 F2) by (apply (ill_frame G2 G1 G F F2 g pf1 q H12 Hs HF2 T1 Hok)).
  destruct (IH (slpos_parR _ _ Hsl) G2 F2 pf2 HG2 Hok2 T2) as [G2' [F2' [HS2 [HFU2 HT2]]]].
  destruct (FU_distr _ _ _ _ _ _ HF2 HFU2 HS2) as [G1' [F' [HG1 [HF' HS1]]]].
  destruct (spl_assoc' _ _ _ _ _ HS1 HS2) as [X [HX1 HX2]].
  exists X, F'; split; [auto|split; [auto|]].
  intros pf. assert (N1 : ND G1) by (destruct H12 as [_ [? _]]; auto).
  assert (N2' : ND G2') by (destruct HX1 as [? _]; auto).
  assert (N1' : ND G1') by (destruct HX1 as [_ [? _]]; auto).
  apply (TPar X pf G1' G2' q p2 (ND_isMap _ N1') (ND_isMap _ N2')).
  - apply spl_tsplit; apply spl_comm; auto.
  - eapply FU_grow; eauto.
  - apply HT2.
Qed.

(* the frame entry of a restricted name *)
Lemma nu_frame : forall G F g b tG, spl G F g -> lk G b = Some (hid, tG) ->
  exists cF t, lk F b = Some (ill, cF) /\ lk g b = Some (hid, t) /\ tc tG cF t.
Proof.
  intros G F g b tG Hs E. destruct (spl_lk1 _ _ _ _ _ Hs E) as [[fF cF] [[f t] [EF [Eg [Hf Ht]]]]].
  simpl in Hf, Ht. pols; destruct fF; simpl in Hf; inversion Hf; subst. eauto.
Qed.

Lemma spl_upd : forall G F g b eG eF e, spl G F g -> ecomb eG eF e ->
  lk G b <> None ->
  spl ((b, fst eG, snd eG) :: removeEntry b G) ((b, fst eF, snd eF) :: removeEntry b F) ((b, fst e, snd e) :: removeEntry b g).
Proof.
  intros G F g b eG eF e Hs He Hb. pose proof Hs as [NG [NF [Ng HP]]].
  split; [apply ND_upd; auto|split; [apply ND_upd; auto|split; [apply ND_upd; auto|]]].
  intros m; rewrite !lk_upd. destruct (nm_eq_dec b m); auto. all: try (destruct eG, eF, e; simpl; auto).
Qed.

Lemma frame_ok_upd : forall G F b eG eF, frame_ok G F -> fst eG <> hid ->
  frame_ok ((b, fst eG, snd eG) :: removeEntry b G) ((b, fst eF, snd eF) :: removeEntry b F).
Proof.
  intros G F b [fG tG] [fF cF] Hok Hf n t c E1 E2. rewrite lk_upd in E1, E2. simpl in Hf.
  destruct (nm_eq_dec b n); [inversion E1; congruence|]. eapply Hok; eauto.
Qed.

Lemma case_open : forall g p b1 b2 g' p' t, In ((b1, b2), hid, t) g -> ND g ->
  MLP (((b1, b2), vis, t) :: removeEntry (b1, b2) g) p g' p' ->
  MLP g (dNu b1 b2 p) g' p'.
Proof.
  intros g p b1 b2 g' p' t Hin Hnd IH Hsl G F pfG Hs Hok HT.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (inv_Nu _ _ _ _ _ HT NG) as [tG [pf2 [EG T0]]].
  destruct (nu_frame _ _ _ _ _ Hs EG) as [cF [t0 [EF [Eg Ht]]]].
  apply In_lk in Hin; auto. rewrite Hin in Eg; inversion Eg; subst t0.
  assert (Hs' := spl_upd G F g (b1, b2) (vis, tG) (vis, cF) (vis, t) Hs ltac:(split; simpl; [pols; reflexivity|auto]) ltac:(congruence)).
  simpl in Hs'.
  assert (Hok' := frame_ok_upd G F (b1, b2) (vis, tG) (vis, cF) Hok ltac:(simpl; congruence)). simpl in Hok'.
  destruct (IH (slpos_nu _ _ _ Hsl) _ _ pf2 Hs' Hok' T0) as [G' [Fi' [HS' [[NFi' [U2 U3]] HT']]]].
  exists G', Fi'; split; [auto|split; [|auto]].
  assert (Pm : pmax (domain ((b1, b2, vis, cF) :: removeEntry (b1, b2) F)) = pmax (domain F))
    by (apply pmax_upd; congruence).
  split; [auto|split].
  - intros n En. assert (n <> (b1, b2)) by congruence.
    specialize (U2 n). rewrite lk_upd in U2. destruct (nm_eq_dec (b1, b2) n); [congruence|].
    specialize (U2 En). rewrite Pm in U2. auto.
  - intros n f c En. destruct (nm_eq_dec (b1, b2) n).
    + subst n. rewrite EF in En; inversion En; subst.
      destruct (U3 (b1, b2) vis c) as [f' [t' [G1 [E2 U]]]]; [rewrite lk_upd; destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence|].
      simpl in E2. destruct (spl_lk2 _ _ _ _ _ HS' E2) as [[fx tx] [e3 [_ [E3 [Hf _]]]]].
      rewrite G1 in E3; inversion E3; subst. simpl in Hf. pols; destruct fx; simpl in Hf; inversion Hf; subst.
      exists vis, t'; split; auto.
    + apply U3. rewrite lk_upd. destruct (nm_eq_dec (b1, b2) n); [congruence|auto].
Qed.

Lemma lk_mid_neq : forall h1 h2 b f t f' t' n, b <> n ->
  lk (h1 ++ (b, f, t) :: h2) n = lk (h1 ++ (b, f', t') :: h2) n.
Proof. intros; rewrite !lk_app, !lk_cons; destruct (lk h1 n); auto; destruct (nm_eq_dec b n); congruence. Qed.

Lemma dom_mid : forall h1 h2 b f t f' t', domain (h1 ++ (b, f, t) :: h2) = domain (h1 ++ (b, f', t') :: h2).
Proof. intros; rewrite !dom_app; reflexivity. Qed.

Lemma lk_mid_b : forall h1 h2 b f t, ND (h1 ++ (b, f, t) :: h2) -> lk (h1 ++ (b, f, t) :: h2) b = Some (f, t).
Proof. intros; apply In_lk; auto; apply in_app_iff; right; left; auto. Qed.

Lemma case_hide : forall g b1 b2 t p h1 h2 h' h'' t' p', ND g -> g = h1 ++ (b1, b2, hid, t) :: h2 ->
  MLP (h1 ++ (b1, b2, vis, t) :: h2) p (h' ++ (b1, b2, vis, t') :: h'') p' ->
  MLP g (dNu b1 b2 p) (h' ++ (b1, b2, hid, t') :: h'') (dNu b1 b2 p').
Proof.
  intros g b1 b2 t p h1 h2 h' h'' t' p' Hnd -> IH Hsl G F pfG Hs Hok HT.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  assert (NEi : ND (h1 ++ (b1, b2, vis, t) :: h2)) by (unfold ND in *; erewrite dom_mid; eauto).
  destruct (inv_Nu _ _ _ _ _ HT NG) as [tG [pf2 [EG T0]]].
  destruct (nu_frame _ _ _ _ _ Hs EG) as [cF [t0 [EF [Eg Ht]]]].
  rewrite lk_mid_b in Eg; auto. inversion Eg; subst t0.
  assert (Hs0 := spl_upd _ _ _ (b1, b2) (vis, tG) (vis, cF) (vis, t) Hs ltac:(split; simpl; [pols; reflexivity|auto]) ltac:(congruence)).
  simpl in Hs0.
  assert (Hs' : spl ((b1, b2, vis, tG) :: removeEntry (b1, b2) G) ((b1, b2, vis, cF) :: removeEntry (b1, b2) F)
                    (h1 ++ (b1, b2, vis, t) :: h2)).
  { eapply spl_ext; eauto; try (apply ND_upd; auto); try (intros m; reflexivity).
    intros m; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [subst; rewrite lk_mid_b; auto|].
    apply lk_mid_neq; auto. }
  assert (Hok' := frame_ok_upd G F (b1, b2) (vis, tG) (vis, cF) Hok ltac:(simpl; congruence)). simpl in Hok'.
  destruct (IH (slpos_nu _ _ _ Hsl) _ _ pf2 Hs' Hok' T0) as [Gi' [Fi' [HS' [[NFi' [U2 U3]] HT']]]].
  assert (NEi' : ND (h' ++ (b1, b2, vis, t') :: h'')) by (destruct HS' as [_ [_ [? _]]]; auto).
  assert (Ng' : ND (h' ++ (b1, b2, hid, t') :: h'')) by (unfold ND in *; erewrite dom_mid; eauto).
  destruct (U3 (b1, b2) vis cF) as [f' [t'' [G1 [E2 U]]]]; [rewrite lk_upd; destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence|].
  rewrite lk_mid_b in G1; auto. inversion G1; subst f' t''. simpl in E2.
  destruct (spl_lk2 _ _ _ _ _ HS' E2) as [[fx Tb] [e3 [EGi [E3 [Hf Htb]]]]].
  rewrite lk_mid_b in E3; auto. inversion E3; subst e3. simpl in Hf, Htb. pols; destruct fx; simpl in Hf; inversion Hf; subst.
  set (G' := (b1, b2, hid, Tb) :: removeEntry (b1, b2) Gi').
  set (F' := (b1, b2, ill, tupd cF t') :: removeEntry (b1, b2) Fi').
  assert (NGi' : ND Gi') by (destruct HS' as [? _]; auto).
  exists G', F'. split; [|split].
  - assert (Hs1 := spl_upd _ _ _ (b1, b2) (hid, Tb) (ill, tupd cF t') (hid, t') HS' ltac:(split; simpl; [pols; reflexivity|auto]) ltac:(congruence)).
    simpl in Hs1. eapply spl_ext; eauto; try (apply ND_upd; auto); try (intros m; reflexivity).
    intros m; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [subst; rewrite lk_mid_b; auto|].
    apply lk_mid_neq; auto.
  - assert (Pm : pmax (domain ((b1, b2, vis, cF) :: removeEntry (b1, b2) F)) = pmax (domain F))
      by (apply pmax_upd; congruence).
    split; [apply ND_upd; auto|split].
    + intros n En. assert (n <> (b1, b2)) by congruence.
      specialize (U2 n). rewrite lk_upd in U2. destruct (nm_eq_dec (b1, b2) n); [congruence|].
      specialize (U2 En). rewrite Pm in U2. unfold F'. rewrite lk_upd. destruct (nm_eq_dec (b1, b2) n); [congruence|].
      rewrite (lk_mid_neq h' h'' (b1, b2) hid t' vis t'); auto.
    + intros n f c En. destruct (nm_eq_dec (b1, b2) n).
      * subst n. rewrite EF in En; inversion En; subst.
        exists hid, t'; split; [apply lk_mid_b; auto|]. split; auto. unfold F'; rewrite lk_upd.
        destruct (nm_eq_dec (b1, b2) (b1, b2)); simpl; congruence.
      * destruct (U3 n f c) as [f'' [t3 [G2 [E4 U']]]]; [rewrite lk_upd; destruct (nm_eq_dec (b1, b2) n); [congruence|auto]|].
        exists f'', t3; split; [rewrite (lk_mid_neq h' h'' (b1, b2) hid t' vis t'); auto|].
        split; auto. unfold F'; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) n); [congruence|auto].
  - intros pf. unfold G'.
    apply (TNew _ pf p' (b1, b2) Tb (ND_isMap _ (ND_upd _ _ _ _ (ND_upd _ _ _ _ NGi')))); [left; auto|].
    apply TC_ext with (g := Gi') (pf := ND_isMap _ NGi'); auto. apply ND_upd, ND_upd; auto.
    intros m; rewrite !lk_upd. destruct (nm_eq_dec (b1, b2) m); [subst; auto|].
    unfold G'; rewrite lk_upd; destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
Qed.

Lemma fu_noop : forall G F g n f c f' t', spl G F g -> lk F n = Some (f, c) -> lk g n = Some (f', t') ->
  fupd f f' = f /\ tupd c t' = c /\ ungrow c t'.
Proof.
  intros G F g n f c f' t' Hs EF Eg. destruct (spl_lk2 _ _ _ _ _ Hs EF) as [[fG tG] [e3 [EG [Eg' [Hf Ht]]]]].
  rewrite Eg in Eg'; inversion Eg'; subst. simpl in Hf, Ht.
  split; [pols; destruct fG, f, f'; simpl in *; try discriminate; reflexivity|].
  unfold ungrow. inversion Ht; subst; simpl; split; auto; try (intros; discriminate).
  intros p0 T E; inversion E; subst; exists p0; split; auto; apply pol_le_refl.
Qed.

Lemma frame_base : forall G F g G' g', spl G F g -> ND G' -> ND g' ->
  (forall n, lk F n = None -> lk G' n = None /\ lk g' n = None) ->
  (forall n fF cF, lk F n = Some (fF, cF) -> exists eG f' t', lk G' n = Some eG /\ lk g' n = Some (f', t') /\
       ecomb eG (fupd fF f', tupd cF t') (f', t') /\ ungrow cF t') ->
  exists F', FU F g' F' /\ spl G' F' g'.
Proof.
  intros G F g G' g' Hs NG' Ng' H1 H2.
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (FU_ex F g') as [F' HF']; auto.
  - intros n [fF cF] E. destruct (H2 n fF cF E) as [eG [f' [t' [_ [E' _]]]]]; congruence.
  - intros n f c f' t' E E'. destruct (H2 n f c E) as [eG [f'' [t'' [_ [E'' [_ U]]]]]].
    rewrite E' in E''; inversion E''; subst; auto.
  - intros n e E E'. destruct (H1 n E) as [_ X]; congruence.
  - exists F'; split; auto. pose proof HF' as [NF' [U2 U3]].
    split; [auto|split; [auto|split; [auto|]]]. intros n.
    destruct (lk F n) as [[fF cF]|] eqn:EF.
    + destruct (H2 n fF cF EF) as [eG [f' [t' [A [B [C _]]]]]].
      destruct (U3 n fF cF EF) as [f'' [t'' [B' [D _]]]]. rewrite B in B'; inversion B'; subst.
      rewrite A, B, D; auto.
    + destruct (H1 n EF) as [A B]. specialize (U2 n EF). rewrite B in U2. rewrite A, B, U2; simpl; auto.
Qed.

(* ===== Cases2 ===== *)

Lemma ungrow_lin : forall P T t', ungrow (Chan lin P T) t'.
Proof. intros P T t' p0 T0 E; discriminate. Qed.

Lemma ungrow_top : forall t', ungrow Top t'.
Proof. intros t' p0 T0 E; discriminate. Qed.

Lemma lin_out_cap : forall P t t1, type_remove (Chan lin P t) (Chan lin out t) t1 -> P = out \/ P = io.
Proof.
  intros P t t1 A. apply TR_inv in A.
  destruct A as [[? [? ?]]|[[P0 [a [R [T [E1 [E2 [E3 E4]]]]]]]|[P0 [a [T [E1 [E2 [E3 E4]]]]]]]]; try discriminate.
  inversion E1; inversion E2; subst. pols; dpols; simpl in *; try discriminate; auto.
Qed.

Lemma lin_inp_cap : forall P t t1, type_remove (Chan lin P t) (Chan lin inp t) t1 -> P = inp \/ P = io.
Proof.
  intros P t t1 A. apply TR_inv in A.
  destruct A as [[? [? ?]]|[[P0 [a [R [T [E1 [E2 [E3 E4]]]]]]]|[P0 [a [T [E1 [E2 [E3 E4]]]]]]]]; try discriminate.
  inversion E1; inversion E2; subst. pols; dpols; simpl in *; try discriminate; auto.
Qed.

Lemma vis_part : forall f1 f2, flag_plus f1 f2 vis -> f1 = vis /\ f2 = vis.
Proof. intros f1 f2 H; pols; destruct f1, f2; simpl in H; inversion H; auto. Qed.

Lemma case_lOut : forall g p a1 a2 b1 b2 t t1 t2, ND g -> type_remove t1 t t2 ->
  In ((a1, a2), vis, Chan lin out t) g -> In ((b1, b2), vis, t1) g ->
  MLP g (dOut a1 a2 b1 b2 p)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, t2) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p.
Proof.
  intros g p a1 a2 b1 b2 t t1 t2 Hnd Htr Ha Hb Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (Hab : (a1, a2) <> (b1, b2)) by (intro E; rewrite E in Ha; rewrite Ha in Hb; inversion Hb; subst; eapply tr_cyc; eauto).
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Out _ _ _ _ _ _ _ HT NG) as [[P [tG [t1G [t'G [t2G [pf1 [A [B [C [D T0]]]]]]]]]]|[P [tG [t'G [t2G [pf1 [A [B [C [D T0]]]]]]]]]].
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hfa, Hta.
    destruct (cap_out1 _ _ _ _ _ _ Hta eq_refl (lin_out_cap _ _ _ A)) as [E1 E2]. inversion E1; subst.
    assert (t1G = Chan lin empty t) by (eapply TR_func; eauto; apply TR_lin; pols; reflexivity). subst t1G.
    destruct (vis_part _ _ Hfa) as [_ ->].
    destruct (spl_lk1 _ _ _ _ _ Hs D) as [[fFb cFb] [eb [EFb [Eb [Hfb Htb]]]]]. rewrite Hb in Eb; inversion Eb; subst eb.
    simpl in Hfb, Htb. destruct (vis_part _ _ Hfb) as [_ ->].
    destruct (TR_tc _ _ _ _ _ _ Htb Htr B) as [Htc Ung].
    destruct (frame_base G F g ((a1, a2, vis, Chan lin empty t) :: (b1, b2, vis, t2G) :: removeEntry (b1, b2) (removeEntry (a1, a2) G))
      ((a1, a2, vis, Chan lin empty t) :: (b1, b2, vis, t2) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)))
      as [F' [HF' HS']]; auto.
    + apply ND_upd2; auto.
    + apply ND_upd2r; auto.
    + intros n En. rewrite lk_upd2, lk_upd2r; auto.
      destruct (nm_eq_dec (a1, a2) n); [subst; congruence|]. destruct (nm_eq_dec (b1, b2) n); [subst; congruence|].
      assert (Eg : lk g n = None) by (apply (proj1 (spl_dom2 _ _ _ n Hs)); auto).
      split; [apply (proj2 (spl_dom2 _ _ _ n (spl_comm _ _ _ Hs))); auto| auto].
    + intros n fF cF En. rewrite lk_upd2, lk_upd2r; auto.
      destruct (nm_eq_dec (a1, a2) n); [subst; rewrite EFa in En; inversion En; subst|].
      { do 3 eexists; split; [reflexivity|split; [reflexivity|]]. simpl. split; [split; simpl; [pols; reflexivity| constructor; pols; reflexivity]|apply ungrow_lin]. }
      destruct (nm_eq_dec (b1, b2) n); [subst; rewrite EFb in En; inversion En; subst|].
      { do 3 eexists; split; [reflexivity|split; [reflexivity|]]. simpl. split; [split; simpl; [pols; reflexivity| auto]|auto]. }
      destruct (spl_lk2 _ _ _ _ _ Hs En) as [eG [[f' t'] [EG [Eg He]]]].
      destruct (fu_noop _ _ _ _ _ _ _ _ Hs En Eg) as [X1 [X2 X3]].
      exists eG, f', t'; rewrite X1, X2; auto.
    + exists ((a1, a2, vis, Chan lin empty t) :: (b1, b2, vis, t2G) :: removeEntry (b1, b2) (removeEntry (a1, a2) G)), F'.
      split; [auto|split; [auto|]]. intros pf; eapply tc_pf; eauto.
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hta. inversion Hta.
Qed.

Lemma case_uOut : forall g p pol a1 a2 b1 b2 t t1 t2, ND g -> type_remove t1 t t2 ->
  In ((a1, a2), vis, Chan un pol t) g -> In ((b1, b2), vis, t1) g ->
  MLP g (dOut a1 a2 b1 b2 p) (((b1, b2), vis, t2) :: removeEntry (b1, b2) g) p.
Proof.
  intros g p pl a1 a2 b1 b2 t t1 t2 Hnd Htr Ha Hb Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Out _ _ _ _ _ _ _ HT NG) as [[P [tG [t1G [t'G [t2G [pf1 [A [B [C [D T0]]]]]]]]]]|[P [tG [t'G [t2G [pf1 [A [B [C [D T0]]]]]]]]]].
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hta. inversion Hta.
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hta. inversion Hta; subst.
    destruct (spl_lk1 _ _ _ _ _ Hs D) as [[fFb cFb] [eb [EFb [Eb [Hfb Htb]]]]]. rewrite Hb in Eb; inversion Eb; subst eb.
    simpl in Hfb, Htb. destruct (vis_part _ _ Hfb) as [_ ->].
    destruct (TR_tc _ _ _ _ _ _ Htb Htr B) as [Htc Ung].
    destruct (frame_base G F g ((b1, b2, vis, t2G) :: removeEntry (b1, b2) G) ((b1, b2, vis, t2) :: removeEntry (b1, b2) g))
      as [F' [HF' HS']]; auto.
    + apply ND_upd; auto.
    + apply ND_upd; auto.
    + intros n En. rewrite !lk_upd.
      destruct (nm_eq_dec (b1, b2) n); [subst; congruence|].
      assert (Eg : lk g n = None) by (apply (proj1 (spl_dom2 _ _ _ n Hs)); auto).
      split; [apply (proj2 (spl_dom2 _ _ _ n (spl_comm _ _ _ Hs))); auto| auto].
    + intros n fF cF En. rewrite !lk_upd.
      destruct (nm_eq_dec (b1, b2) n); [subst; rewrite EFb in En; inversion En; subst|].
      { do 3 eexists; split; [reflexivity|split; [reflexivity|]]. simpl. split; [split; simpl; [pols; reflexivity| auto]|auto]. }
      destruct (spl_lk2 _ _ _ _ _ Hs En) as [eG [[f' t'] [EG [Eg He]]]].
      destruct (fu_noop _ _ _ _ _ _ _ _ Hs En Eg) as [X1 [X2 X3]].
      exists eG, f', t'; rewrite X1, X2; auto.
    + exists ((b1, b2, vis, t2G) :: removeEntry (b1, b2) G), F'.
      split; [auto|split; [auto|]]. intros pf; eapply tc_pf; eauto.
Qed.

Lemma recv_frame : forall G F g b f t1 t t2, spl G F g -> lk g b = Some (f, t1) -> f <> hid -> type_plus t1 t t2 ->
  exists fG sb fF cF r, lk G b = Some (fG, sb) /\ lk F b = Some (fF, cF) /\ fG <> hid /\ fupd fF vis = vis /\
    type_plus sb t r /\ tc r (tupd cF t2) t2 /\ ungrow cF t2.
Proof.
  intros G F g b f t1 t t2 Hs Eb Hf Htp.
  destruct (spl_lk3 _ _ _ _ _ Hs Eb) as [[fG sb] [[fF cF] [EG [EF [Hfl Ht]]]]]. simpl in Hfl, Ht.
  destruct (TP_tc _ _ _ _ _ Ht Htp) as [r [A [B C]]].
  exists fG, sb, fF, cF, r. pols; destruct fG, fF; simpl in Hfl; inversion Hfl; subst; try congruence;
  repeat split; auto; discriminate.
Qed.

Lemma case_lIn : forall g p a1 a2 x1 x2 b1 b2 f t t1 t2, ND g -> type_plus t1 t t2 -> f <> hid ->
  In ((a1, a2), vis, Chan lin inp t) g -> In ((b1, b2), f, t1) g ->
  MLP g (dInp a1 a2 x1 x2 p)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, t2) :: removeEntry (a1, a2) (removeEntry (b1, b2) g))
      (pmap p x1 x2 b1 b2).
Proof.
  intros g p a1 a2 x1 x2 b1 b2 f t t1 t2 Hnd Htp Hf Ha Hb Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (Hab : (a1, a2) <> (b1, b2)) by (intro E; rewrite E in Ha; rewrite Ha in Hb; inversion Hb; subst; eapply tp_cyc; eauto).
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Inp _ _ _ _ _ _ _ HT NG) as [[P [tG [t1G [pf1 [A [C [X [Xlt T0]]]]]]]]|[P [tG [pf1 [A [C [X [Xlt T0]]]]]]]].
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hfa, Hta.
    destruct (cap_inp1 _ _ _ _ _ _ Hta eq_refl (lin_inp_cap _ _ _ A)) as [E1 E2]. inversion E1; subst.
    assert (t1G = Chan lin empty t) by (eapply TR_func; eauto; apply TR_lin; pols; reflexivity). subst t1G.
    destruct (vis_part _ _ Hfa) as [_ ->].
    destruct (recv_frame _ _ _ _ _ _ _ _ Hs Hb Hf Htp) as [fG [sb [fF [cF [r [EGb [EFb [HfG [HfF [Hp [Htc Ung]]]]]]]]]]].
    assert (Hxb : (x1, x2) <> (b1, b2)) by congruence.
    assert (Hxa : (a1, a2) <> (x1, x2)) by congruence.
    set (B := (a1, a2, vis, Chan lin empty t) :: (x1, x2, vis, t) :: removeEntry (a1, a2) G).
    set (G' := (a1, a2, vis, Chan lin empty t) :: (b1, b2, vis, r) :: removeEntry (b1, b2) (removeEntry (a1, a2) G)).
    assert (NB : ND B) by (apply ND_inl; auto).
    assert (NG' : ND G') by (apply ND_upd2; auto).
    assert (lkB : forall m, lk B m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin empty t) else if nm_eq_dec (x1, x2) m then Some (vis, t) else lk G m)
      by (intros; unfold B; apply lk_inl; auto).
    assert (lkG' : forall m, lk G' m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin empty t) else if nm_eq_dec (b1, b2) m then Some (vis, r) else lk G m)
      by (intros; unfold G'; apply lk_upd2; auto).
    destruct (frame_base G F g G' ((a1, a2, vis, Chan lin empty t) :: (b1, b2, vis, t2) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)))
      as [F' [HF' HS']]; auto.
    + apply ND_upd2r; auto.
    + intros n En. rewrite lkG', lk_upd2r; auto.
      destruct (nm_eq_dec (a1, a2) n); [subst; congruence|]. destruct (nm_eq_dec (b1, b2) n); [subst; congruence|].
      assert (Eg : lk g n = None) by (apply (proj1 (spl_dom2 _ _ _ n Hs)); auto).
      split; [apply (proj2 (spl_dom2 _ _ _ n (spl_comm _ _ _ Hs))); auto| auto].
    + intros n fF' cF' En. rewrite lkG', lk_upd2r; auto.
      destruct (nm_eq_dec (a1, a2) n); [subst; rewrite EFa in En; inversion En; subst|].
      { do 3 eexists; split; [reflexivity|split; [reflexivity|]]. simpl. split; [split; simpl; [pols; reflexivity| constructor; pols; reflexivity]|apply ungrow_lin]. }
      destruct (nm_eq_dec (b1, b2) n); [subst; rewrite EFb in En; inversion En; subst|].
      { do 3 eexists; split; [reflexivity|split; [reflexivity|]]. rewrite HfF. split; [split; simpl; [pols; reflexivity| auto]|auto]. }
      destruct (spl_lk2 _ _ _ _ _ Hs En) as [eG [[f' t'] [EG [Eg He]]]].
      destruct (fu_noop _ _ _ _ _ _ _ _ Hs En Eg) as [X1 [X2 X3]].
      exists eG, f', t'; rewrite X1, X2; auto.
    + exists G', F'. split; [auto|split; [auto|]]. intros pf.
      change (pmap p x1 x2 b1 b2) with (pmap p (fst (x1, x2)) (snd (x1, x2)) (fst (b1, b2)) (snd (b1, b2))).
      apply (SUB B pf1 p T0 NB (x1, x2) (b1, b2) t G' pf NG').
      * rewrite lkB. destruct (nm_eq_dec (a1, a2) (x1, x2)); [congruence|]. destruct (nm_eq_dec (x1, x2) (x1, x2)); congruence.
      * auto.
      * intro Hbi. destruct (BIND _ _ _ T0 NB _ Hbi) as [Hn _]. rewrite lkB in Hn.
        destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (x1, x2) (b1, b2)); congruence.
      * unfold B, G'. rewrite pmax_inl, pmax_upd2; auto; congruence.
      * split; [|split].
        -- rewrite lkG'. destruct (nm_eq_dec (a1, a2) (x1, x2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (x1, x2)); congruence.
        -- intros m Hm1 Hm2. rewrite lkG', lkB. destruct (nm_eq_dec (a1, a2) m); auto.
           destruct (nm_eq_dec (b1, b2) m); [congruence|]. destruct (nm_eq_dec (x1, x2) m); [congruence|auto].
        -- exists r; split.
           ++ right. exists fG, sb. rewrite lkB. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|].
              destruct (nm_eq_dec (x1, x2) (b1, b2)); [congruence|]. auto.
           ++ rewrite lkG'. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence.
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hta. inversion Hta.
Qed.

Lemma case_uIn : forall g p pol a1 a2 x1 x2 b1 b2 f t t1 t2, ND g -> type_plus t1 t t2 -> f <> hid ->
  In ((a1, a2), vis, Chan un pol t) g -> In ((b1, b2), f, t1) g ->
  MLP g (dInp a1 a2 x1 x2 p) (((b1, b2), vis, t2) :: removeEntry (b1, b2) g) (pmap p x1 x2 b1 b2).
Proof.
  intros g p pl a1 a2 x1 x2 b1 b2 f t t1 t2 Hnd Htp Hf Ha Hb Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Inp _ _ _ _ _ _ _ HT NG) as [[P [tG [t1G [pf1 [A [C [X [Xlt T0]]]]]]]]|[P [tG [pf1 [A [C [X [Xlt T0]]]]]]]].
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hta. inversion Hta.
  - destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
    simpl in Hta. inversion Hta; subst.
    destruct (recv_frame _ _ _ _ _ _ _ _ Hs Hb Hf Htp) as [fG [sb [fF [cF [r [EGb [EFb [HfG [HfF [Hp [Htc Ung]]]]]]]]]]].
    assert (Hxb : (x1, x2) <> (b1, b2)) by congruence.
    set (B := (x1, x2, vis, t) :: G).
    set (G' := (b1, b2, vis, r) :: removeEntry (b1, b2) G).
    assert (NB : ND B) by (apply ND_add; auto).
    assert (NG' : ND G') by (apply ND_upd; auto).
    assert (lkG' : forall m, lk G' m = if nm_eq_dec (b1, b2) m then Some (vis, r) else lk G m)
      by (intros; unfold G'; apply lk_upd; auto).
    destruct (frame_base G F g G' ((b1, b2, vis, t2) :: removeEntry (b1, b2) g)) as [F' [HF' HS']]; auto.
    + apply ND_upd; auto.
    + intros n En. rewrite lkG', lk_upd; auto.
      destruct (nm_eq_dec (b1, b2) n); [subst; congruence|].
      assert (Eg : lk g n = None) by (apply (proj1 (spl_dom2 _ _ _ n Hs)); auto).
      split; [apply (proj2 (spl_dom2 _ _ _ n (spl_comm _ _ _ Hs))); auto| auto].
    + intros n fF' cF' En. rewrite lkG', lk_upd; auto.
      destruct (nm_eq_dec (b1, b2) n); [subst; rewrite EFb in En; inversion En; subst|].
      { do 3 eexists; split; [reflexivity|split; [reflexivity|]]. rewrite HfF. split; [split; simpl; [pols; reflexivity| auto]|auto]. }
      destruct (spl_lk2 _ _ _ _ _ Hs En) as [eG [[f' t'] [EG [Eg He]]]].
      destruct (fu_noop _ _ _ _ _ _ _ _ Hs En Eg) as [X1 [X2 X3]].
      exists eG, f', t'; rewrite X1, X2; auto.
    + exists G', F'. split; [auto|split; [auto|]]. intros pf.
      change (pmap p x1 x2 b1 b2) with (pmap p (fst (x1, x2)) (snd (x1, x2)) (fst (b1, b2)) (snd (b1, b2))).
      apply (SUB B pf1 p T0 NB (x1, x2) (b1, b2) t G' pf NG').
      * unfold B; apply lk_cons_eq.
      * auto.
      * intro Hbi. destruct (BIND _ _ _ T0 NB _ Hbi) as [Hn _]. unfold B in Hn; rewrite lk_cons in Hn.
        destruct (nm_eq_dec (x1, x2) (b1, b2)); congruence.
      * unfold B, G'. rewrite pmax_add_small, pmax_upd; auto; congruence.
      * split; [|split].
        -- rewrite lkG'. destruct (nm_eq_dec (b1, b2) (x1, x2)); congruence.
        -- intros m Hm1 Hm2. rewrite lkG'. unfold B; rewrite lk_cons. destruct (nm_eq_dec (b1, b2) m); [congruence|].
           destruct (nm_eq_dec (x1, x2) m); [congruence|auto].
        -- exists r; split.
           ++ right. exists fG, sb. unfold B; rewrite lk_cons. destruct (nm_eq_dec (x1, x2) (b1, b2)); [congruence|]. auto.
           ++ rewrite lkG'. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence.
Qed.

(* ===== Cases3 ===== *)

Lemma InB_lk : forall g a, InB a g = match lk g a with Some (f, t) => ((f, t), true) | None => ((ill, Top), false) end.
Proof.
  induction g as [|[[m f] t] r IH]; intros a; simpl; auto.
  rewrite pair_eq_dec. destruct (nm_eq_dec a m); destruct (nm_eq_dec m a); subst; try congruence; auto.
Qed.

Definition WG (M : nat) (L : list (nat * nat)) (h : nat * nat -> flag * piType) : typeEnv :=
  map (fun l => (shift M l, fst (h l), snd (h l))) L.

Lemma WG_in : forall M L h l, In l L -> lk (WG M L h) (shift M l) = Some (h l).
Proof.
  intros M L h; unfold WG; induction L as [|a r IH]; intros l Hl; [contradiction|].
  cbn [map]; rewrite lk_cons.
  destruct (nm_eq_dec (shift M a) (shift M l)) as [E|E].
  - apply shift_inj in E; subst; destruct (h l); auto.
  - destruct Hl as [->|Hl]; [congruence|auto].
Qed.

Lemma WG_out : forall M L h n, (forall l, In l L -> n <> shift M l) -> lk (WG M L h) n = None.
Proof.
  intros M L h; unfold WG; induction L as [|a r IH]; intros n Hn; auto.
  cbn [map]; rewrite lk_cons.
  destruct (nm_eq_dec (shift M a) n) as [E|E]; [exfalso; apply (Hn a); simpl; auto|].
  apply IH; intros; apply Hn; simpl; auto.
Qed.

Lemma WG_ND : forall M L h, NoDup L -> ND (WG M L h).
Proof.
  intros M L h; induction L as [|a r IH]; simpl; intros H; [constructor|].
  inversion H; subst. apply ND_cons; split; auto.
  intro Hi. unfold WG in Hi. clear -Hi H2.
  induction r; simpl in *; auto. destruct Hi as [Hi|Hi]; [apply shift_inj in Hi; subst; auto|].
  apply IHr; auto.
Qed.

Lemma WG_dom : forall M L h n, In n (domain (WG M L h)) -> exists l, In l L /\ n = shift M l.
Proof.
  intros M L h; induction L as [|a r IH]; simpl; intros n Hn; [contradiction|].
  destruct Hn as [<-|Hn]; [exists a; auto|]. destruct (IH n Hn) as [l [A B]]; eauto.
Qed.

Lemma newEntries_WG : forall g M L, (forall l, In l L -> lk g (shift M l) = None) ->
  newEntries g (map (shift M) L) M = WG M L (fun l => getd (lk g l)).
Proof.
  intros g M L H; induction L as [|[l1 l2] r IH]; simpl; auto.
  assert (E : lk g (l1, l2 + M) = None) by (apply (H (l1, l2)); left; auto).
  unfold shift at 1; simpl. rewrite InB_lk, E, InB_lk. replace (l2 + M - M) with l2 by lia.
  rewrite IH by (intros; apply H; right; auto).
  unfold WG; simpl. destruct (lk g (l1, l2)) as [[f t]|]; reflexivity.
Qed.

Lemma frame_base2 : forall G F g G' g', spl G F g -> ND G' -> ND g' ->
  (forall n, lk F n = None -> match lk g' n with
       | None => lk G' n = None
       | Some (f', t') => exists eG, lk G' n = Some eG /\ ecomb eG (ill, unit t') (f', t') /\ pmax (domain F) < snd n end) ->
  (forall n fF cF, lk F n = Some (fF, cF) -> exists eG f' t', lk G' n = Some eG /\ lk g' n = Some (f', t') /\
       ecomb eG (fupd fF f', tupd cF t') (f', t') /\ ungrow cF t') ->
  exists F', FU F g' F' /\ spl G' F' g'.
Proof.
  intros G F g G' g' Hs NG' Ng' H1 H2.
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (FU_ex F g') as [F' HF']; auto.
  - intros n [fF cF] E. destruct (H2 n fF cF E) as [eG [f' [t' [_ [E' _]]]]]; congruence.
  - intros n f c f' t' E E'. destruct (H2 n f c E) as [eG [f'' [t'' [_ [E'' [_ U]]]]]].
    rewrite E' in E''; inversion E''; subst; auto.
  - intros n [f' t'] E E'. specialize (H1 n E); rewrite E' in H1. destruct H1 as [? [_ [_ ?]]]; auto.
  - exists F'; split; auto. pose proof HF' as [NF' [U2 U3]].
    split; [auto|split; [auto|split; [auto|]]]. intros n.
    destruct (lk F n) as [[fF cF]|] eqn:EF.
    + destruct (H2 n fF cF EF) as [eG [f' [t' [A [B [C _]]]]]].
      destruct (U3 n fF cF EF) as [f'' [t'' [B' [D _]]]]. rewrite B in B'; inversion B'; subst.
      rewrite A, B, D; auto.
    + specialize (H1 n EF); specialize (U2 n EF). destruct (lk g' n) as [[f' t']|].
      * destruct H1 as [eG [A [C _]]]. destruct U2 as [U2 _]. rewrite A, U2; auto.
      * rewrite H1, U2; simpl; auto.
Qed.

Lemma tc_rR : forall sb t r, cons_ty sb -> type_plus sb t r -> tc r (tupd sb r) r.
Proof.
  intros sb t r [->|[[p [t' ->]]|[t' ->]]] H; inv_all; simpl; try constructor; pols; dpols; simpl in *; congruence.
Qed.

Lemma rR_cons : forall sb t r, cons_ty sb -> type_plus sb t r -> cons_ty (tupd sb r).
Proof.
  intros sb t r [->|[[p [t' ->]]|[t' ->]]] H; simpl; unfold cons_ty; eauto.
  apply TP_inv in H. destruct H as [[? [? ?]]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [? [? ?]]]]]]]; try discriminate; subst; eauto.
Qed.

Lemma rR_grow : forall sb t r, cons_ty sb -> type_plus sb t r -> tgrow sb (tupd sb r).
Proof.
  intros sb t r [->|[[p [t' ->]]|[t' ->]]] H; simpl; try (left; auto; fail).
  destruct (S_unb _ _ _ _ H) as [P' [-> Hle]]. right; do 3 eexists; split; [reflexivity|split; [reflexivity|eauto]].
Qed.

Lemma case_uRin : forall g p pol a1 a2 x1 x2 b1 b2 (pf : NoDup (domain g)) f t t1 t2,
  type_plus t1 t t2 -> f <> hid ->
  In ((a1, a2), vis, Chan un pol t) g -> In ((b1, b2), f, t1) g ->
  MLP g (dBang a1 a2 x1 x2 p)
      ((newEntries g (secLabs (dep_relabel p (domain g) pf)) (pmax (domain g))) ++ (((b1, b2), vis, t2) :: removeEntry (b1, b2) g))
      (dPar (pmap p x1 x2 b1 b2) (dBang a1 a2 x1 x2 (dep_relabel p (domain g) pf))).
Proof.
  intros g p pl a1 a2 x1 x2 b1 b2 pf f t t1 t2 Htp Hf Ha Hb Hsl G F pfG Hs Hok HT.
  assert (Hnd : ND g) by exact pf.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (Hab : (a1, a2) <> (b1, b2)) by (intro E; rewrite E in Ha; rewrite Ha in Hb; inversion Hb; subst; eapply tp_cyc; eauto).
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  assert (PG : pmax (domain G) = pmax (domain g)) by (apply samedom_pmax; intros m; apply (spl_dom1 _ _ _ m Hs)).
  assert (PF : pmax (domain F) = pmax (domain g)) by (apply samedom_pmax; intros m; apply (spl_dom2 _ _ _ m Hs)).
  destruct (inv_Bang _ _ _ _ _ _ _ HT NG) as [P [tG [pf1 [HP [C [X [Xlt [Hcons T0]]]]]]]].
  destruct (spl_lk1 _ _ _ _ _ Hs C) as [[fFa cFa] [ea [EFa [Ea [Hfa Hta]]]]]. rewrite Ha in Ea; inversion Ea; subst ea.
  simpl in Hta. inversion Hta; subst.
  destruct (recv_frame _ _ _ _ _ _ _ _ Hs Hb Hf Htp) as [fG [sb [fF [cF [r [EGb [EFb [HfG [HfF [Hp [Htc Ung]]]]]]]]]]].
  assert (Hc : forall n f0 c0, lk G n = Some (f0, c0) -> f0 <> hid -> cons_ty c0)
    by (intros; eapply cons_vi; [apply (Hcons (vi_isMap _ pfG))| eauto| auto]).
  assert (Hsb : cons_ty sb) by (eapply Hc; eauto).
  assert (Hxb : (x1, x2) <> (b1, b2)) by congruence.
  assert (Hxa : (x1, x2) <> (a1, a2)) by congruence.
  remember (pmax (domain g)) as M.
  set (B := (x1, x2, vis, t) :: G).
  assert (NB : ND B) by (apply ND_add; auto).
  assert (PB : pmax (domain B) = M) by (unfold B; rewrite pmax_add_small; auto).
  assert (lkB : forall m, lk B m = if nm_eq_dec (x1, x2) m then Some (vis, t) else lk G m) by (intros; reflexivity).
  destruct (LAB _ _ _ T0 NB) as [NL Lh].
  assert (Pos : forall l, In l (secLabs p) -> snd l > 0) by (apply slpos_lab; auto).
  assert (LG : forall l, In l (secLabs p) -> exists tl, lk G l = Some (hid, tl) /\ (x1, x2) <> l).
  { intros l Hl. destruct (Lh l Hl) as [tl E]. rewrite lkB in E. destruct (nm_eq_dec (x1, x2) l); [congruence|]. eauto. }
  assert (Lsm : forall l, In l (secLabs p) -> snd l <= M).
  { intros l Hl; destruct (LG l Hl) as [tl [E _]]; apply lk_small in E; lia. }
  assert (Lg : forall l, In l (secLabs p) -> lk g l = lk G l).
  { intros l Hl. destruct (LG l Hl) as [tl [E _]]. destruct (nu_frame _ _ _ _ _ Hs E) as [cl [t' [EF [Eg Ht]]]].
    assert (cons_ty cl) by (eapply Hok; eauto). rewrite Eg, E. rewrite (tc_cons_eq _ _ _ Ht); auto. }
  assert (Gsm : forall n e, lk G n = Some e -> snd n <= M) by (intros n e E; apply lk_small in E; lia).
  assert (NotSh : forall n e, lk G n = Some e -> forall l, In l (secLabs p) -> n <> shift M l).
  { intros n e E l Hl ->. apply Gsm in E. unfold shift in E; simpl in E. specialize (Pos l Hl); lia. }
  assert (Hx2 : x2 <= M) by lia.
  assert (xNotSh : forall l, In l (secLabs p) -> (x1, x2) <> shift M l).
  { intros l Hl E. unfold shift in E; inversion E. specialize (Pos l Hl). lia. }
  (* relabelling *)
  destruct (REL B pf1 p T0 NB (domain g) pf ltac:(rewrite PB; lia) Hsl) as [RB [NRB [[R1 R2] TR]]].
  rewrite <- HeqM in R1, R2.
  assert (RBo : forall n, ~ In n (secLabs p) -> (forall l, In l (secLabs p) -> n <> shift M l) -> lk RB n = lk B n) by exact R2.
  set (shL := map (shift M) (secLabs p)).
  assert (shL_iff : forall n, In n shL <-> exists l, In l (secLabs p) /\ n = shift M l).
  { intros n; unfold shL; rewrite in_map_iff; split; intros [l [A1 A2]]; eauto. }
  destruct (env_of (domain RB) (fun n => match lk RB n with None => None | Some (f0, c0) =>
        Some (if nm_eq_dec n (b1, b2) then (vis, tupd sb r)
              else if in_dec nm_eq_dec n shL then (f0, c0)
              else match f0 with hid => (ill, c0) | _ => (f0, c0) end) end)) as [GRB [NGRB HGRB]]; [exact NRB| |].
  { intros n; rewrite dom_iff. destruct (lk RB n) as [[f0 c0]|]; split; congruence. }
  (* facts about RB *)
  assert (bL : ~ In (b1, b2) (secLabs p)) by (intro Hi; destruct (LG _ Hi) as [tl [E _]]; congruence).
  assert (RBb : lk RB (b1, b2) = Some (fG, sb)).
  { rewrite RBo; auto. rewrite lkB. destruct (nm_eq_dec (x1, x2) (b1, b2)); [congruence|auto]. eapply NotSh; eauto. }
  assert (aL : ~ In (a1, a2) (secLabs p)) by (intro Hi; destruct (LG _ Hi) as [tl [E _]]; congruence).
  assert (RBa : lk RB (a1, a2) = Some (vis, Chan un pl t)).
  { rewrite RBo; auto. rewrite lkB. destruct (nm_eq_dec (x1, x2) (a1, a2)); [congruence|auto]. eapply NotSh; eauto. }
  assert (xL : ~ In (x1, x2) (secLabs p)) by (intro Hi; destruct (LG _ Hi) as [tl [_ E]]; congruence).
  assert (RBx : lk RB (x1, x2) = Some (vis, t)).
  { rewrite RBo; auto. rewrite lkB. destruct (nm_eq_dec (x1, x2) (x1, x2)); congruence. }
  assert (secq : secLabs (dep_relabel p (domain g) pf) = shL) by (rewrite secLabs_relabel; rewrite <- HeqM; reflexivity).
  (* typing of the relabelled copy *)
  assert (TGRB : forall pfx, typeCheck GRB pfx (dep_relabel p (domain g) pf)).
  { intros pfx. apply (GW RB (ND_isMap _ NRB) _ (TR _) NRB GRB pfx NGRB). intros n. rewrite HGRB.
    destruct (lk RB n) as [[f0 c0]|] eqn:E; simpl; auto.
    destruct (nm_eq_dec n (b1, b2)).
    - subst. rewrite RBb in E; inversion E; subst. left; split; simpl.
      + match goal with |- fgrow ?ff vis => destruct ff; [congruence|right; auto|left; auto] end.
      + eapply rR_grow; eauto.
    - destruct (in_dec nm_eq_dec n shL); [apply egrow_refl|].
      destruct f0; try apply egrow_refl.
      right; simpl; split; auto; split; auto; split; auto. split.
      + assert (nL : ~ In n (secLabs p)).
        { intro Hi. destruct (R1 n Hi) as [tl [_ [E2 _]]]. congruence. }
        rewrite RBo in E; auto.
        * rewrite lkB in E. destruct (nm_eq_dec (x1, x2) n); [congruence|].
          eapply (HID _ _ _ T0 NB n); auto. rewrite lkB. destruct (nm_eq_dec (x1, x2) n); [congruence|auto].
        * intros l Hl E'. apply n1. apply shL_iff; eauto.
      + rewrite secq; auto. }
  set (GR := removeEntry (x1, x2) GRB).
  assert (NGR : ND GR) by (apply re_ND; auto).
  assert (lkGR : forall n, lk GR n = if nm_eq_dec (x1, x2) n then None else lk GRB n).
  { intros n; unfold GR. destruct (nm_eq_dec (x1, x2) n); [subst; apply re_lk_eq; auto| apply re_lk_neq; auto]. }
  assert (GRx : lk GRB (x1, x2) = Some (vis, t)).
  { rewrite HGRB, RBx. destruct (nm_eq_dec (x1, x2) (b1, b2)); [congruence|].
    destruct (in_dec nm_eq_dec (x1, x2) shL) as [Hi|Hi]; auto. }
  assert (Ex' : lk GR (x1, x2) = None) by (rewrite lkGR; destruct (nm_eq_dec (x1, x2) (x1, x2)); congruence).
  (* the right component *)
  assert (TRt : forall pfx, typeCheck GR pfx (dBang a1 a2 x1 x2 (dep_relabel p (domain g) pf))).
  { intros pfx.
    assert (GRa : lk GR (a1, a2) = Some (vis, Chan un pl t)).
    { rewrite lkGR. destruct (nm_eq_dec (x1, x2) (a1, a2)); [congruence|]. rewrite HGRB, RBa.
      destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|].
      destruct (in_dec nm_eq_dec (a1, a2) shL) as [Hi|Hi]; auto. }
    assert (GRdom : forall n, lk G n <> None -> lk GR n <> None).
    { intros n Hn. rewrite lkGR. destruct (nm_eq_dec (x1, x2) n); [subst; congruence|].
      rewrite HGRB. destruct (lk RB n) as [[f0 c0]|] eqn:E; [congruence|].
      exfalso. apply (RSPEC_dom M (secLabs p) B RB (conj R1 R2) Pos ltac:(lia) n); auto.
      rewrite lkB. destruct (nm_eq_dec (x1, x2) n); [congruence| auto]. }
    apply (TInU GR pfx (a1, a2) pl t (x1, x2) _ (ND_isMap _ (ND_add _ _ _ _ NGR Ex')) (vi_isMap _ pfx)).
    - auto.
    - apply lk_In; auto.
    - apply lk_None; auto.
    - simpl. eapply Nat.lt_le_trans; [exact Xlt|]. apply subdom_pmax; auto.
    - apply vi_cons; auto. intros n f1 c1 E1 Hf1.
      rewrite lkGR in E1. destruct (nm_eq_dec (x1, x2) n); [congruence|]. rewrite HGRB in E1.
      destruct (lk RB n) as [[f0 c0]|] eqn:E; [|congruence]. injection E1 as E1'.
      destruct (nm_eq_dec n (b1, b2)); [inversion E1'; subst; eapply rR_cons; eauto|].
      destruct (in_dec nm_eq_dec n shL) as [Hi|Hi].
      + apply shL_iff in Hi. destruct Hi as [l [Hl ->]]. destruct (R1 l Hl) as [tl [_ [_ E3]]].
        rewrite E in E3; inversion E3; subst. inversion E1'; subst; congruence.
      + destruct (in_dec nm_eq_dec n (secLabs p)) as [HL|HL].
        * destruct (R1 n HL) as [tl [_ [E3 _]]]. rewrite E in E3; inversion E3; subst. inversion E1'; subst. apply unit_cons.
        * assert (EB : lk RB n = lk B n) by (apply RBo; auto; intros l Hl E'; apply Hi, shL_iff; eauto).
          rewrite E, lkB in EB. destruct (nm_eq_dec (x1, x2) n); [congruence|].
          destruct f0; inversion E1'; subst.
          -- eapply (HID _ _ _ T0 NB n); [rewrite lkB; destruct (nm_eq_dec (x1, x2) n); [congruence|eauto] | auto].
          -- eapply Hc; eauto; congruence.
          -- eapply Hc; eauto; congruence.
    - apply TC_ext with (g := GRB) (pf := ND_isMap _ NGRB); auto.
      apply ND_add; auto.
      intros m. rewrite lk_cons, lkGR. destruct (nm_eq_dec (x1, x2) m); subst; auto. }
  (* the left component *)
  set (S := (b1, b2, vis, r) :: removeEntry (b1, b2) G).
  assert (NS : ND S) by (apply ND_upd; auto).
  assert (lkS : forall m, lk S m = if nm_eq_dec (b1, b2) m then Some (vis, r) else lk G m) by (intros; unfold S; apply lk_upd).
  assert (TS : forall pfx, typeCheck S pfx (pmap p x1 x2 b1 b2)).
  { intros pfx. change (pmap p x1 x2 b1 b2) with (pmap p (fst (x1, x2)) (snd (x1, x2)) (fst (b1, b2)) (snd (b1, b2))).
    apply (SUB B pf1 p T0 NB (x1, x2) (b1, b2) t S pfx NS).
    - rewrite lkB; destruct (nm_eq_dec (x1, x2) (x1, x2)); congruence.
    - auto.
    - intro Hbi. destruct (BIND _ _ _ T0 NB _ Hbi) as [Hn _]. rewrite lkB in Hn.
      destruct (nm_eq_dec (x1, x2) (b1, b2)); congruence.
    - unfold S. rewrite pmax_upd by congruence. lia.
    - split; [|split].
      + rewrite lkS. destruct (nm_eq_dec (b1, b2) (x1, x2)); congruence.
      + intros m Hm1 Hm2. rewrite lkS, lkB. destruct (nm_eq_dec (b1, b2) m); [congruence|]. destruct (nm_eq_dec (x1, x2) m); [congruence|auto].
      + exists r; split.
        * right. exists fG, sb. rewrite lkB. destruct (nm_eq_dec (x1, x2) (b1, b2)); [congruence|]. auto.
        * rewrite lkS. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence. }
  assert (ShS : forall l, In l (secLabs p) -> lk S (shift M l) = None).
  { intros l Hl. rewrite lkS. destruct (nm_eq_dec (b1, b2) (shift M l)); [exfalso; eapply NotSh; eauto|].
    apply big_none. unfold shift; simpl. specialize (Pos l Hl). lia. }
  assert (SnotSh : forall n e, lk S n = Some e -> forall l, In l (secLabs p) -> n <> shift M l).
  { intros n e E l Hl ->. rewrite ShS in E; auto; congruence. }
  set (WL := WG M (secLabs p) (fun l => (ill, unit (tyof G l)))).
  set (GL := WL ++ S).
  assert (NGL : ND GL).
  { unfold GL, ND; rewrite dom_app. apply NoDup_app'; [apply WG_ND; auto| exact NS|].
    intros y Hy Hy'. apply WG_dom in Hy. destruct Hy as [l [Hl ->]].
    apply dom_iff in Hy'. apply Hy'; auto. }
  assert (TL : forall pfx, typeCheck GL pfx (pmap p x1 x2 b1 b2)).
  { intros pfx. apply (TC_weak S (ND_isMap _ NS) _ (TS _) NS GL pfx NGL).
    - intros n e En. unfold GL, WL; rewrite lk_app. rewrite WG_out; auto. eapply SnotSh; eauto.
    - intros n f1 c1 En En'. unfold GL in En'; rewrite lk_app in En'.
      destruct (lk WL n) eqn:EW; [|congruence]. inversion En'; subst.
      assert (Hd : In n (domain WL)) by (eapply lk_Some_dom; eauto). apply WG_dom in Hd. destruct Hd as [l [Hl ->]].
      unfold WL in EW; rewrite WG_in in EW; auto. inversion EW; subst.
      split; auto. split; [apply unit_cons|]. rewrite binders_pmap. intro Hbi.
      destruct (BIND _ _ _ T0 NB _ Hbi) as [_ Hlt]. pose proof PB as PB'; unfold B in PB'; rewrite ?PB, ?PB' in Hlt. unfold shift in Hlt; simpl in Hlt. specialize (Pos l Hl); lia. }
  set (WH := WG M (secLabs p) (fun l => (hid, tyof G l))).
  set (G' := WH ++ S).
  assert (NG' : ND G').
  { unfold G', ND; rewrite dom_app. apply NoDup_app'; [apply WG_ND; auto| exact NS|].
    intros y Hy Hy'. apply WG_dom in Hy. destruct Hy as [l [Hl ->]].
    apply dom_iff in Hy'. apply Hy'; auto. }
  assert (HS' : spl GL GR G').
  { split; [auto|split; [auto|split; [auto|]]]. intros n. unfold GL, G'. rewrite !lk_app.
    destruct (shift_dec M (secLabs p) n) as [[l [Hl ->]]|NSh].
    - unfold WL, WH; rewrite !WG_in; auto.
      destruct (R1 l Hl) as [tl [E1 [_ E3]]]. rewrite lkB in E1. destruct (nm_eq_dec (x1, x2) l); [congruence|].
      unfold tyof; rewrite E1. rewrite lkGR. destruct (nm_eq_dec (x1, x2) (shift M l)); [exfalso; eapply xNotSh; eauto|].
      rewrite HGRB, E3. destruct (nm_eq_dec (shift M l) (b1, b2)); [exfalso; apply (NotSh (b1, b2) (fG, sb) EGb l Hl); congruence|].
      destruct (in_dec nm_eq_dec (shift M l) shL) as [Hi|Hi]; [|exfalso; apply Hi, shL_iff; exists l; split; auto].
      split; simpl; [pols; reflexivity| apply tc_unit'].
    - unfold WL, WH; rewrite !WG_out; auto. rewrite lkGR, lkS.
      destruct (nm_eq_dec (x1, x2) n).
      { subst. destruct (nm_eq_dec (b1, b2) (x1, x2)); [congruence|]. rewrite X; simpl; auto. }
      rewrite HGRB. destruct (nm_eq_dec (b1, b2) n).
      { subst. rewrite RBb. destruct (nm_eq_dec (b1, b2) (b1, b2)); [|congruence].
        split; simpl; [pols; reflexivity| eapply tc_rR; eauto]. }
      destruct (nm_eq_dec n (b1, b2)); [congruence|].
      destruct (in_dec nm_eq_dec n shL) as [Hi|Hi]; [exfalso; apply shL_iff in Hi; destruct Hi as [l [Hl E]]; eapply NSh; eauto|].
      destruct (in_dec nm_eq_dec n (secLabs p)) as [HL|HL].
      + destruct (R1 n HL) as [tl [E1 [E2 _]]]. rewrite lkB in E1. destruct (nm_eq_dec (x1, x2) n); [congruence|].
        rewrite E1, E2. split; simpl; [pols; reflexivity| apply tc_unit].
      + assert (EB : lk RB n = lk B n) by (apply RBo; auto).
        rewrite EB, lkB. destruct (nm_eq_dec (x1, x2) n); [congruence|].
        destruct (lk G n) as [[f0 c0]|] eqn:EG; simpl; auto.
        destruct f0; split; simpl; try (pols; reflexivity); apply tc_self.
        * eapply (HID _ _ _ T0 NB n); auto. rewrite lkB. destruct (nm_eq_dec (x1, x2) n); [congruence|auto].
        * eapply Hc; eauto; congruence.
        * eapply Hc; eauto; congruence. }
  (* the frame *)
  assert (ShG : forall l, In l (secLabs p) -> lk g (shift M l) = None).
  { intros l Hl. apply big_none. unfold shift; simpl. specialize (Pos l Hl). lia. }
  rewrite secq. unfold shL. rewrite (newEntries_WG g M (secLabs p) ShG).
  set (WGg := WG M (secLabs p) (fun l => getd (lk g l))).
  set (g' := WGg ++ (b1, b2, vis, t2) :: removeEntry (b1, b2) g).
  assert (lkg' : forall n, lk g' n = match lk WGg n with Some e => Some e | None => if nm_eq_dec (b1, b2) n then Some (vis, t2) else lk g n end).
  { intros n; unfold g'; rewrite lk_app, lk_upd; auto. }
  assert (Ng' : ND g').
  { unfold g', ND; rewrite dom_app. apply NoDup_app'; [apply WG_ND; auto| apply ND_upd; auto|].
    intros y Hy Hy'. apply WG_dom in Hy. destruct Hy as [l [Hl ->]].
    apply dom_iff in Hy'. apply Hy'. rewrite lk_upd. destruct (nm_eq_dec (b1, b2) (shift M l)); [exfalso; eapply NotSh; eauto|].
    auto. }
  destruct (frame_base2 G F g G' g' Hs NG' Ng') as [F' [HF' HSF]].
  - intros n En. rewrite lkg'. unfold G'; rewrite lk_app.
    destruct (shift_dec M (secLabs p) n) as [[l [Hl ->]]|NSh].
    + unfold WGg, WH; rewrite !WG_in; auto. rewrite Lg; auto.
      destruct (LG l Hl) as [tl [E1 _]]. unfold tyof; rewrite E1; simpl.
      exists (hid, tl); split; auto. split; [split; simpl; [pols; reflexivity| apply tc_unit]|].
      rewrite PF. unfold shift; simpl. specialize (Pos l Hl). lia.
    + unfold WGg, WH; rewrite !WG_out; auto.
      assert (Eg : lk g n = None) by (apply (proj1 (spl_dom2 _ _ _ n Hs)); auto).
      destruct (nm_eq_dec (b1, b2) n); [subst; congruence|]. rewrite Eg, lkS.
      destruct (nm_eq_dec (b1, b2) n); [congruence|]. apply (proj2 (spl_dom1 _ _ _ n Hs)); auto.
  - intros n fF' cF' En. rewrite lkg'. unfold G'; rewrite lk_app.
    assert (NSh : forall l, In l (secLabs p) -> n <> shift M l).
    { intros l Hl ->. assert (lk g (shift M l) <> None) by (rewrite <- (spl_dom2 _ _ _ (shift M l) Hs); congruence).
      rewrite ShG in H; auto. }
    unfold WGg, WH; rewrite !WG_out; auto. rewrite lkS.
    destruct (nm_eq_dec (b1, b2) n).
    + subst. rewrite EFb in En; inversion En; subst. exists (vis, r), vis, t2. split; auto. split; auto.
      rewrite HfF. split; [split; simpl; [pols; reflexivity| auto]| auto].
    + destruct (spl_lk2 _ _ _ _ _ Hs En) as [eG [[f' t'] [EG [Eg He]]]].
      destruct (fu_noop _ _ _ _ _ _ _ _ Hs En Eg) as [X1 [X2 X3]].
      exists eG, f', t'; rewrite X1, X2; auto.
  - exists G', F'. split; [auto|split; [auto|]]. intros pfx.
    apply (TPar G' pfx GL GR _ _ (ND_isMap _ NGL) (ND_isMap _ NGR)).
    + apply spl_tsplit; auto.
    + apply TL.
    + apply TRt.
Qed.

(* ===== Cases4 ===== *)

Lemma spl_pw : forall A B C A' B' C', spl A B C -> ND A' -> ND B' -> ND C' ->
  (forall m, (lk A' m = lk A m /\ lk B' m = lk B m /\ lk C' m = lk C m) \/ ocomb (lk A' m) (lk B' m) (lk C' m)) ->
  spl A' B' C'.
Proof.
  intros A B C A' B' C' [_ [_ [_ HP]]] N1 N2 N3 H. split; [auto|split; [auto|split; [auto|]]].
  intros m; destruct (H m) as [[-> [-> ->]]|X]; auto.
Qed.

Lemma ext_FU_noop : forall GP F1 E1 E1' F1', spl GP F1 E1 -> FU F1 E1' F1' ->
  (forall m, lk E1' m = None <-> lk E1 m = None) ->
  (forall m f c, lk F1 m = Some (f, c) -> exists f' t', lk E1' m = Some (f', t') /\ fupd f f' = f /\ tupd c t' = c) ->
  ext F1 F1'.
Proof.
  intros GP F1 E1 E1' F1' Hs [_ [U2 U3]] Hd H m.
  destruct (lk F1 m) as [[f c]|] eqn:E.
  - destruct (U3 m f c E) as [f' [t' [A [B _]]]]. destruct (H m f c E) as [f'' [t'' [A' [B' C']]]].
    rewrite A in A'; inversion A'; subst. rewrite B, B', C'; auto.
  - specialize (U2 m E). assert (lk E1' m = None).
    { apply Hd. apply (proj1 (spl_dom2 _ _ _ m Hs)); auto. }
    rewrite H0 in U2; auto.
Qed.

Lemma FU_swap : forall F g' F' F2 b f1 f2 c t', FU F g' F' -> ND F2 ->
  (forall m, m <> b -> lk F2 m = lk F m) -> lk F b = Some (f1, c) -> lk F2 b = Some (f2, c) ->
  lk g' b = Some (vis, t') -> f1 <> hid -> f2 <> hid -> FU F2 g' F'.
Proof.
  intros F g' F' F2 b f1 f2 c t' [NF' [U2 U3]] N2 Ho E1 E2 Eg H1 H2.
  assert (Pm : pmax (domain F2) = pmax (domain F)).
  { apply samedom_pmax; intros m. destruct (nm_eq_dec m b); [subst; rewrite E1, E2; split; congruence|].
    rewrite Ho; auto; tauto. }
  split; [auto|split].
  - intros n En. assert (n <> b) by congruence. rewrite Ho in En; auto. rewrite Pm; apply U2; auto.
  - intros n f c0 En. destruct (nm_eq_dec n b).
    + subst. rewrite E2 in En; inversion En; subst.
      destruct (U3 b f1 c0 E1) as [f' [t'' [A [B C]]]]. rewrite Eg in A; inversion A; subst.
      exists vis, t''; split; auto. split; [rewrite B; destruct f1, f; simpl; congruence| auto].
    + rewrite Ho in En; auto.
Qed.

Lemma ill_frame' : forall GP GQ G F Y g pfQ q, spl GP GQ G -> spl G F g -> spl GQ F Y ->
  typeCheck GQ pfQ q -> frame_ok G F -> frame_ok GP Y.
Proof. intros; eapply ill_frame; eauto. Qed.

Lemma frame_ok_ext : forall G F G' F', frame_ok G F -> (forall m, lk G' m = Some (hid, Top) \/ True -> True) ->
  (forall m t, lk G' m = Some (hid, t) -> lk G m = Some (hid, t) /\ lk F' m = lk F m) -> frame_ok G' F'.
Proof.
  intros G F G' F' Hok _ H n t c E1 E2. destruct (H n t E1) as [A B]. rewrite B in E2. eapply Hok; eauto.
Qed.

Lemma frame_ok_typed : forall GQ Z GP' F E1' g G GP pfQ q1 pfP' p2,
  spl GP' F Z -> spl GQ Z E1' -> spl GP GQ G -> spl G F g ->
  typeCheck GP' pfP' p2 -> frame_ok G F ->
  (forall n t, lk GQ n = Some (hid, t) -> exists e, lk GP n = Some e /\ fst e = ill) ->
  typeCheck GQ pfQ q1 -> frame_ok GQ Z.
Proof.
  intros GQ Z GP' F E1' g G GP pfQ q1 pfP' p2 HZ HQ HPQ HG TP' Hok HP TQ n t c E1 E2.
  assert (NP' : ND GP') by (destruct HZ as [? _]; auto).
  destruct (spl_lk3 _ _ _ _ _ HZ E2) as [[f1 c1] [[fF cF] [A [B [Hf Ht]]]]]. simpl in Hf, Ht.
  pols; destruct f1, fF; simpl in Hf; inversion Hf; subst.
  destruct (HP n t E1) as [[fp cp] [EP Fp]]. simpl in Fp; subst.
  destruct (spl_lk1 _ _ _ _ _ HPQ EP) as [e2 [[fG tG] [E2' [EG [HfG _]]]]]. rewrite E1 in E2'; inversion E2'; subst.
  simpl in HfG; pols; simpl in HfG; inversion HfG; subst.
  apply (tc_cons_sum _ _ _ Ht).
  - apply (ILL _ _ _ TP' NP' n c1 A).
  - apply (Hok n tG cF EG B).
Qed.

Lemma hid_other : forall GP GQ G n t, spl GP GQ G -> lk GQ n = Some (hid, t) -> exists e, lk GP n = Some e /\ fst e = ill.
Proof.
  intros GP GQ G n t Hs E. destruct (spl_lk2 _ _ _ _ _ Hs E) as [[f1 t1] [e3 [E1 [_ [Hf _]]]]].
  simpl in Hf; pols; destruct f1; simpl in Hf; inversion Hf; eauto.
Qed.

Lemma core_lcom : forall g GP GQ G F pfP pfQ p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2,
  ND g -> type_remove s t s1 -> lk g (a1, a2) = Some (vis, Chan lin io t) -> lk g (b1, b2) = Some (vis, s) ->
  spl GP GQ G -> spl G F g -> frame_ok G F -> typeCheck GP pfP p1 -> typeCheck GQ pfQ q1 -> sl_pos p1 -> sl_pos q1 ->
  lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1 (aOut a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 pf1 ->
  MLP (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 ->
  lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 pf2 ->
  MLP (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 ->
  exists GP' GQ' X F', spl GP' GQ' X /\
    spl X F' (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) /\
    FU F (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) F' /\
    (forall pf, typeCheck GP' pf p2) /\ (forall pf, typeCheck GQ' pf q2).
Proof.
  intros g GP GQ G F pfP pfQ p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb HPQ HG Hok TP TQ SP SQ L1 IH1 L2 IH2.
  assert (Hab : (a1, a2) <> (b1, b2)) by (intro E; rewrite E in Ha; rewrite Ha in Hb; inversion Hb; subst; eapply tr_cyc; eauto).
  assert (NG : ND G) by (destruct HG as [? _]; auto).
  assert (NF : ND F) by (destruct HG as [_ [? _]]; auto).
  assert (NP : ND GP) by (destruct HPQ as [? _]; auto).
  assert (NQ : ND GQ) by (destruct HPQ as [_ [? _]]; auto).
  destruct (OutCap _ _ _ _ _ _ L1 _ _ _ _ eq_refl _ _ TP NP) as [m1 [P1 [T1 [EP1 HP1]]]].
  destruct (InCap _ _ _ _ _ _ L2 _ _ _ _ eq_refl _ _ TQ NQ) as [m2 [P2 [T2 [EQ2 HP2]]]].
  destruct (spl_lk1 _ _ _ _ _ HPQ EP1) as [eQ [[fG tG] [EQ' [EG' [Hf1 Ht1]]]]]. rewrite EQ2 in EQ'; inversion EQ'; subst eQ.
  destruct (spl_lk1 _ _ _ _ _ HG EG') as [[fF cF] [eg [EF' [Eg' [Hf2 Ht2]]]]]. rewrite Ha in Eg'; inversion Eg'; subst eg.
  simpl in Hf1, Ht1, Hf2, Ht2.
  destruct (cap_io _ _ _ _ _ _ _ _ _ _ _ Ht1 Ht2 eq_refl HP1 eq_refl HP2) as [Ea1 [Ea2 Ea3]].
  inversion Ea1; inversion Ea2; subst.
  pols; destruct fG; simpl in Hf1; inversion Hf1; subst. destruct fF; simpl in Hf2; inversion Hf2; subst.
  (* the frame of p1 *)
  destruct (spl_assoc _ _ _ _ _ HPQ HG) as [Y [HY1 HY2]].
  set (GQa := ((a1, a2), vis, Chan lin empty t) :: removeEntry (a1, a2) GQ).
  set (F1 := ((a1, a2), vis, Chan lin empty t) :: removeEntry (a1, a2) Y).
  set (E1 := ((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  set (E1' := ((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  set (E2 := ((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  set (E2' := ((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  assert (NY : ND Y) by (destruct HY1 as [_ [_ [? _]]]; auto).
  assert (lkE1 : forall m, lk E1 m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin out t) else lk g m).
  { intros m; unfold E1; rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) m); auto. destruct (nm_eq_dec (b1, b2) m); subst; auto. }
  assert (lkE1' : forall m, lk E1' m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin empty t) else if nm_eq_dec (b1, b2) m then Some (vis, s1) else lk g m)
    by (intros; unfold E1'; apply lk_upd2r; auto).
  assert (lkE2 : forall m, lk E2 m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin inp t) else if nm_eq_dec (b1, b2) m then Some (vis, s1) else lk g m)
    by (intros; unfold E2; apply lk_upd2r; auto).
  assert (NE1 : ND E1) by (apply ND_upd2r; auto).
  assert (NE1' : ND E1') by (apply ND_upd2r; auto).
  assert (NE2 : ND E2) by (apply ND_upd2r; auto).
  assert (HF1 : spl GQa F F1).
  { apply (spl_pw GQ F Y); auto; try (apply ND_upd; auto). intros m. unfold GQa, F1; rewrite !lk_upd.
    destruct (nm_eq_dec (a1, a2) m); [right; subst; rewrite EF'; split; simpl; [pols; reflexivity|constructor; pols; reflexivity]|left; auto]. }
  assert (HS1 : spl GP F1 E1).
  { apply (spl_pw GP Y g); auto; try (apply ND_upd; auto). intros m. unfold F1; rewrite lk_upd, lkE1.
    destruct (nm_eq_dec (a1, a2) m); [right; subst; rewrite EP1; split; simpl; [pols; reflexivity|constructor; pols; reflexivity]|left; auto]. }
  assert (Hok1 : frame_ok GP F1).
  { intros n t0 c E1h E2h. unfold F1 in E2h; rewrite lk_upd in E2h. destruct (nm_eq_dec (a1, a2) n); [subst; congruence|].
    eapply (ill_frame' GP GQ G F Y g pfQ q1); eauto. }
  destruct (IH1 SP GP F1 pfP HS1 Hok1 TP) as [GP' [F1' [HS1' [HFU1 TP']]]].
  assert (Hext : ext F1 F1').
  { apply (ext_FU_noop GP F1 E1 E1' F1'); auto.
    - intros m; rewrite lkE1, lkE1'. destruct (nm_eq_dec (a1, a2) m); [split; congruence|].
      destruct (nm_eq_dec (b1, b2) m); [subst; rewrite Hb; split; congruence|tauto].
    - intros m f c E. rewrite lkE1'. unfold F1 in E; rewrite lk_upd in E.
      destruct (nm_eq_dec (a1, a2) m); [inversion E; subst; exists vis, (Chan lin empty t); auto|].
      destruct (nm_eq_dec (b1, b2) m).
      + subst. destruct (spl_lk2 _ _ _ _ _ HY2 E) as [[fp tp] [e3 [_ [E3 [Hf Ht]]]]]. rewrite Hb in E3; inversion E3; subst.
        simpl in Hf, Ht. exists vis, s1. pols; destruct fp, f; simpl in Hf; inversion Hf; subst. split; auto. split; auto.
        inversion Ht; subst; simpl; auto. apply TR_inv in Htr.
        destruct Htr as [[? [? ?]]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [E4 [? [E5 ?]]]]]]]]; try discriminate. congruence.
      + destruct (spl_lk2 _ _ _ _ _ HY2 E) as [eG [[f' t'] [_ [Eg _]]]].
        destruct (fu_noop _ _ _ _ _ _ _ _ HY2 E Eg) as [X1 [X2 _]].
        exists f', t'; auto. }
  assert (HS1e : spl GP' F1 E1').
  { apply (spl_ext GP' F1' E1' GP' F1 E1' HS1'); [destruct HS1' as [? _]; auto|apply ND_upd; auto|auto| |intros m; symmetry; apply Hext|]; intros m; reflexivity. }
  destruct (spl_rot _ _ _ _ _ HF1 HS1e) as [Z [HZ1 HZ2]].
  assert (NZ : ND Z) by (destruct HZ1 as [_ [_ [? _]]]; auto).
  assert (Za : lk Z (a1, a2) = Some (vis, Chan lin empty t)).
  { destruct (spl_lk1 _ _ _ _ _ HZ2 (lk_cons_eq _ _ _ _)) as [ez [e3 [Ez [E3 [Hf Ht]]]]].
    unfold E1' in E3; rewrite lk_cons_eq in E3; inversion E3; subst. destruct ez as [fz cz]; simpl in Hf, Ht.
    pols; destruct fz; simpl in Hf; inversion Hf; inversion Ht; subst; pols; destruct q; simpl in *; try congruence. }
  assert (HQZ : spl GQ Z E2).
  { apply (spl_pw GQa Z E1'); auto. intros m. unfold GQa; rewrite lk_upd, lkE2. rewrite lkE1' in *.
    destruct (nm_eq_dec (a1, a2) m); [right; subst; rewrite EQ2, Za; split; simpl; [pols; reflexivity|constructor; pols; reflexivity]|].
    left; auto. }
  assert (Hok2 : frame_ok GQ Z).
  { apply (frame_ok_typed GQ Z GP' F E2 g G GP pfQ q1 (ND_isMap _ (proj1 HS1')) p2 HZ1 HQZ HPQ HG (TP' _) Hok); auto.
    intros n0 t0 Eh. apply (hid_other GP GQ G n0 t0 HPQ Eh). }
  destruct (IH2 SQ GQ Z pfQ HQZ Hok2 TQ) as [GQ' [Z' [HS2 [HFU2 TQ']]]].
  destruct (FU_distr _ _ _ _ _ _ HZ1 HFU2 HS2) as [GP'' [F' [HFUP [HFUF HS3]]]].
  destruct (spl_assoc' _ _ _ _ _ HS3 HS2) as [X [HX1 HX2]].
  exists GP'', GQ', X, F'. split; [apply spl_comm; auto|split; [auto|split; [auto|split]]].
  - intros pf. apply (FU_grow GP' (ND_isMap _ (proj1 HS1')) p2 (TP' _) (proj1 HS1') _ GP'' HFUP pf).
  - auto.
Qed.

Lemma case_lcomL : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2, ND g ->
  type_remove s t s1 -> In ((a1, a2), vis, Chan lin io t) g -> In ((b1, b2), vis, s) g ->
  lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1 (aOut a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 pf1 ->
  MLP (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 ->
  lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 pf2 ->
  MLP (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 ->
  MLP g (dPar p1 q1) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) (dPar p2 q2).
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb L1 IH1 L2 IH2 Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_lcom g G1 G2 G F pfa pfb p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb H12 Hs Hok T1 T2
    (slpos_parL _ _ Hsl) (slpos_parR _ _ Hsl) L1 IH1 L2 IH2) as [GP' [GQ' [X [F' [HX [HXF [HFU [TP TQ]]]]]]]].
  exists X, F'; split; [auto|split; [auto|]]. intros pf.
  apply (TPar X pf GP' GQ' p2 q2 (ND_isMap _ (proj1 HX)) (ND_isMap _ (proj1 (proj2 HX)))); auto. apply spl_tsplit; auto.
Qed.

Lemma case_lcomR : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2, ND g ->
  type_remove s t s1 -> In ((a1, a2), vis, Chan lin io t) g -> In ((b1, b2), vis, s) g ->
  lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1 (aOut a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 pf1 ->
  MLP (((a1, a2), vis, Chan lin out t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 ->
  lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 pf2 ->
  MLP (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 ->
  MLP g (dPar q1 p1) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) (dPar q2 p2).
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb L1 IH1 L2 IH2 Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_lcom g G2 G1 G F pfb pfa p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb (spl_comm _ _ _ H12) Hs Hok T2 T1
    (slpos_parR _ _ Hsl) (slpos_parL _ _ Hsl) L1 IH1 L2 IH2) as [GP' [GQ' [X [F' [HX [HXF [HFU [TP TQ]]]]]]]].
  exists X, F'; split; [auto|split; [auto|]]. intros pf.
  apply (TPar X pf GQ' GP' q2 p2 (ND_isMap _ (proj1 (proj2 HX))) (ND_isMap _ (proj1 HX))); auto.
  apply spl_tsplit; apply spl_comm; auto.
Qed.

Lemma FU_cls : forall F Fv E2' Fv'' g3 b cF s, FU Fv E2' Fv'' -> ND F -> ND g3 ->
  lk F b = Some (ill, cF) -> (forall m, m <> b -> lk Fv m = lk F m) -> lk Fv b = Some (vis, cF) ->
  lk E2' b = Some (vis, s) -> lk g3 b = Some (hid, s) -> (forall m, m <> b -> lk g3 m = lk E2' m) ->
  FU F g3 ((b, ill, tupd cF s) :: removeEntry b Fv'').
Proof.
  intros F Fv E2' Fv'' g3 b cF s [NFv'' [U2 U3]] NF Ng3 EF Ho EFv EE Eg Hog.
  assert (Pm : pmax (domain Fv) = pmax (domain F)).
  { apply samedom_pmax; intros m. destruct (nm_eq_dec m b); [subst; rewrite EF, EFv; split; congruence|].
    rewrite Ho; auto; tauto. }
  split; [apply ND_upd; auto|split].
  - intros n En. assert (n <> b) by congruence. rewrite Hog, lk_upd; auto.
    destruct (nm_eq_dec b n); [congruence|]. rewrite <- Pm. apply U2. rewrite Ho; auto.
  - intros n f c En. rewrite lk_upd. destruct (nm_eq_dec b n).
    + subst. rewrite EF in En; inversion En; subst.
      destruct (U3 n vis c EFv) as [f' [t' [A [_ U]]]]. rewrite EE in A; inversion A; subst.
      exists hid, t'; split; auto.
    + rewrite Hog; auto. apply U3. rewrite Ho; auto.
Qed.

Lemma frame_ok_from : forall GQ Z GP' Fv GP G F g pfP' p2, spl GP' Fv Z -> spl GP GQ G -> spl G F g ->
  typeCheck GP' pfP' p2 -> frame_ok G F ->
  (forall n t, lk GQ n = Some (hid, t) -> lk Fv n = lk F n) -> frame_ok GQ Z.
Proof.
  intros GQ Z GP' Fv GP G F g pfP' p2 HZ HPQ HG TP' Hok HF n t c E1 E2.
  assert (NP' : ND GP') by (destruct HZ as [? _]; auto).
  destruct (spl_lk3 _ _ _ _ _ HZ E2) as [[f1 c1] [[fF cF] [A [B [Hf Ht]]]]]. simpl in Hf, Ht.
  pols; destruct f1, fF; simpl in Hf; inversion Hf; subst.
  rewrite (HF n t E1) in B.
  destruct (hid_other _ _ _ _ _ HPQ E1) as [[fp cp] [EP Fp]]. simpl in Fp; subst.
  destruct (spl_lk1 _ _ _ _ _ HPQ EP) as [e2 [[fG tG] [E2' [EG [HfG _]]]]]. rewrite E1 in E2'; inversion E2'; subst.
  simpl in HfG; pols; simpl in HfG; inversion HfG; subst.
  apply (tc_cons_sum _ _ _ Ht).
  - apply (ILL _ _ _ TP' NP' n c1 A).
  - apply (Hok n tG cF EG B).
Qed.

(* ===== Cases5 ===== *)

Lemma extr_flags : forall GP GQ G F g b eP, spl GP GQ G -> spl G F g -> lk g b = Some (hid, snd eP) \/ True ->
  forall s, lk g b = Some (hid, s) -> lk GP b = Some eP -> (fst eP = vis \/ fst eP = hid) ->
  exists sP sQ cF sG, eP = (hid, sP) /\ lk GQ b = Some (ill, sQ) /\ lk F b = Some (ill, cF) /\ lk G b = Some (hid, sG) /\
     tc sP sQ sG /\ tc sG cF s.
Proof.
  intros GP GQ G F g b [fP sP] HPQ HG _ s Eg EP HfP. simpl in HfP.
  destruct (spl_lk1 _ _ _ _ _ HPQ EP) as [[fQ sQ] [[fG sG] [EQ [EG [Hf1 Ht1]]]]].
  destruct (spl_lk1 _ _ _ _ _ HG EG) as [[fF cF] [e3 [EF [Eg' [Hf2 Ht2]]]]]. rewrite Eg in Eg'; inversion Eg'; subst.
  simpl in *. pols. destruct HfP; subst; destruct fQ; simpl in Hf1; inversion Hf1; subst;
  destruct fF; simpl in Hf2; inversion Hf2; subst; eauto 20.
Qed.

Lemma core_lcls : forall g GP GQ G F pfP pfQ p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2,
  ND g -> type_remove s t s1 -> lk g (a1, a2) = Some (vis, Chan lin io t) -> lk g (b1, b2) = Some (hid, s) ->
  spl GP GQ G -> spl G F g -> frame_ok G F -> typeCheck GP pfP p1 -> typeCheck GQ pfQ q1 -> sl_pos p1 -> sl_pos q1 ->
  lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1 (aOut a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 pf1 ->
  MLP (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 ->
  lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 pf2 ->
  MLP (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 ->
  exists GP' GQ' X Fv'' cF, lk F (b1, b2) = Some (ill, cF) /\ spl GP' GQ' X /\
    spl X Fv'' (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) /\
    FU (((b1, b2), vis, cF) :: removeEntry (b1, b2) F) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) Fv'' /\
    (forall pf, typeCheck GP' pf p2) /\ (forall pf, typeCheck GQ' pf q2).
Proof.
  intros g GP GQ G F pfP pfQ p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb HPQ HG Hok TP TQ SP SQ L1 IH1 L2 IH2.
  assert (Hab : (a1, a2) <> (b1, b2)) by congruence.
  assert (NG : ND G) by (destruct HG as [? _]; auto).
  assert (NF : ND F) by (destruct HG as [_ [? _]]; auto).
  assert (NP : ND GP) by (destruct HPQ as [? _]; auto).
  assert (NQ : ND GQ) by (destruct HPQ as [_ [? _]]; auto).
  destruct (OutCap _ _ _ _ _ _ L1 _ _ _ _ eq_refl _ _ TP NP) as [m1 [P1 [T1 [EP1 HP1]]]].
  destruct (InCap _ _ _ _ _ _ L2 _ _ _ _ eq_refl _ _ TQ NQ) as [m2 [P2 [T2 [EQ2 HP2]]]].
  destruct (spl_lk1 _ _ _ _ _ HPQ EP1) as [eQ [[fG tG] [EQ' [EG' [Hf1 Ht1]]]]]. rewrite EQ2 in EQ'; inversion EQ'; subst eQ.
  destruct (spl_lk1 _ _ _ _ _ HG EG') as [[fF cF] [eg [EF' [Eg' [Hf2 Ht2]]]]]. rewrite Ha in Eg'; inversion Eg'; subst eg.
  simpl in Hf1, Ht1, Hf2, Ht2.
  destruct (cap_io _ _ _ _ _ _ _ _ _ _ _ Ht1 Ht2 eq_refl HP1 eq_refl HP2) as [Ea1 [Ea2 Ea3]].
  inversion Ea1; inversion Ea2; subst.
  pols; destruct fG; simpl in Hf1; inversion Hf1; subst. destruct fF; simpl in Hf2; inversion Hf2; subst.
  destruct (OutObj _ _ _ _ _ _ L1 _ _ _ _ eq_refl _ _ TP NP) as [fb [Tb [EPb Hfb]]].
  destruct (extr_flags GP GQ G F g (b1, b2) (fb, Tb) HPQ HG (or_intror I) s Hb EPb Hfb) as [sP [sQ [cb [sG [Eb [EQb [EFb [EGb [Htb1 Htb2]]]]]]]]].
  inversion Eb; subst fb Tb.
  destruct (spl_assoc _ _ _ _ _ HPQ HG) as [Y [HY1 HY2]].
  assert (NY : ND Y) by (destruct HY1 as [_ [_ [? _]]]; auto).
  destruct (spl_lk1 _ _ _ _ _ HY1 EQb) as [eF' [[fY cY] [EFb' [EYb [HfY HtY]]]]]. rewrite EFb in EFb'; inversion EFb'; subst eF'.
  simpl in HfY, HtY. pols; simpl in HfY; inversion HfY; subst fY.
  set (GQa := ((a1, a2), vis, Chan lin empty t) :: removeEntry (a1, a2) GQ).
  set (F1 := ((a1, a2), vis, Chan lin empty t) :: removeEntry (a1, a2) Y).
  set (E1 := ((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  set (E1' := ((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  set (E2 := ((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  set (E2' := ((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)).
  assert (lkE1 : forall m, lk E1 m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin out t) else lk g m).
  { intros m; unfold E1; rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) m); auto. destruct (nm_eq_dec (b1, b2) m); subst; auto. }
  assert (lkE1' : forall m, lk E1' m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin empty t) else if nm_eq_dec (b1, b2) m then Some (vis, s1) else lk g m)
    by (intros; unfold E1'; apply lk_upd2r; auto).
  assert (lkE2 : forall m, lk E2 m = if nm_eq_dec (a1, a2) m then Some (vis, Chan lin inp t) else if nm_eq_dec (b1, b2) m then Some (ill, s1) else lk g m)
    by (intros; unfold E2; apply lk_upd2r; auto).
  assert (NE1 : ND E1) by (apply ND_upd2r; auto).
  assert (NE1' : ND E1') by (apply ND_upd2r; auto).
  assert (NE2 : ND E2) by (apply ND_upd2r; auto).
  assert (HF1 : spl GQa F F1).
  { apply (spl_pw GQ F Y); auto; try (apply ND_upd; auto). intros m. unfold GQa, F1; rewrite !lk_upd.
    destruct (nm_eq_dec (a1, a2) m); [right; subst; rewrite EF'; split; simpl; [pols; reflexivity|constructor; pols; reflexivity]|left; auto]. }
  assert (HS1 : spl GP F1 E1).
  { apply (spl_pw GP Y g); auto; try (apply ND_upd; auto). intros m. unfold F1; rewrite lk_upd, lkE1.
    destruct (nm_eq_dec (a1, a2) m); [right; subst; rewrite EP1; split; simpl; [pols; reflexivity|constructor; pols; reflexivity]|left; auto]. }
  assert (Hok1 : frame_ok GP F1).
  { intros n t0 c E1h E2h. unfold F1 in E2h; rewrite lk_upd in E2h. destruct (nm_eq_dec (a1, a2) n); [subst; congruence|].
    eapply (ill_frame' GP GQ G F Y g pfQ q1); eauto. }
  destruct (IH1 SP GP F1 pfP HS1 Hok1 TP) as [GP' [F1' [HS1' [HFU1 TP']]]].
  assert (NP' : ND GP') by (destruct HS1' as [? _]; auto).
  assert (F1b : lk F1 (b1, b2) = Some (ill, cY)) by (unfold F1; rewrite lk_upd; destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|auto]).
  assert (Htd : tupd cY s1 = cY).
  { destruct (spl_lk1 _ _ _ _ _ HS1 EPb) as [e2 [e3 [E2x [E3x [_ Htx]]]]]. rewrite F1b in E2x; inversion E2x; subst e2.
    rewrite lkE1 in E3x. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. rewrite Hb in E3x; inversion E3x; subst e3.
    simpl in Htx. destruct cY as [[|] pc Tc|]; simpl; auto. inversion Htx; subst.
    apply TR_inv in Htr. destruct Htr as [[? [? ?]]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [E4 [? [E5 ?]]]]]]]]; try discriminate. congruence. }
  set (F1v := ((b1, b2), vis, cY) :: removeEntry (b1, b2) F1).
  assert (NF1 : ND F1) by (apply ND_upd; auto).
  assert (Hext : ext F1v F1').
  { intros m. destruct HFU1 as [NF1' [U2 U3]]. unfold F1v; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m).
    - subst. destruct (U3 _ _ _ F1b) as [f' [t' [A [B _]]]]. rewrite lkE1' in A.
      destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); [|congruence].
      inversion A; subst. rewrite B, Htd; auto.
    - destruct (lk F1 m) as [[f c]|] eqn:E.
      + destruct (U3 _ _ _ E) as [f' [t' [A [B _]]]]. rewrite B. rewrite lkE1' in A.
        unfold F1 in E; rewrite lk_upd in E. destruct (nm_eq_dec (a1, a2) m); [inversion E; inversion A; subst; auto|].
        destruct (nm_eq_dec (b1, b2) m); [congruence|].
        destruct (fu_noop _ _ _ _ _ _ _ _ HY2 E A) as [X1 [X2 _]]. rewrite X1, X2; auto.
      + specialize (U2 m E). rewrite lkE1' in U2. destruct (nm_eq_dec (a1, a2) m).
        { subst. unfold F1 in E; rewrite lk_upd in E. destruct (nm_eq_dec (a1, a2) (a1, a2)); congruence. }
        destruct (nm_eq_dec (b1, b2) m); [congruence|].
        assert (lk g m = None).
        { apply (proj1 (spl_dom2 _ _ _ m HS1)) in E. rewrite lkE1 in E. destruct (nm_eq_dec (a1, a2) m); [congruence|auto]. }
        rewrite H in U2; auto. }
  assert (NF1v : ND F1v) by (apply ND_upd; auto).
  assert (HS1v : spl GP' F1v E1').
  { apply (spl_ext GP' F1' E1' GP' F1v E1' HS1'); auto; [intros m; reflexivity| intros m; symmetry; apply Hext| intros m; reflexivity]. }
  set (Fv := ((b1, b2), vis, cb) :: removeEntry (b1, b2) F).
  set (GQv := ((b1, b2), vis, sQ) :: removeEntry (b1, b2) GQa).
  assert (NFv : ND Fv) by (apply ND_upd; auto).
  assert (NGQa : ND GQa) by (apply ND_upd; auto).
  assert (NGQv : ND GQv) by (apply ND_upd; auto).
  assert (HFv : spl GQv Fv F1v).
  { apply (spl_pw GQa F F1); auto. intros m. unfold GQv, Fv, F1v; rewrite !lk_upd.
    destruct (nm_eq_dec (b1, b2) m); [right; split; simpl; [pols; reflexivity| auto]|left; auto]. }
  destruct (spl_rot _ _ _ _ _ HFv HS1v) as [Z [HZ1 HZ2]].
  assert (NZ : ND Z) by (destruct HZ1 as [_ [_ [? _]]]; auto).
  assert (GQva : lk GQv (a1, a2) = Some (vis, Chan lin empty t)).
  { unfold GQv, GQa; rewrite !lk_upd. destruct (nm_eq_dec (b1, b2) (a1, a2)); [congruence|].
    destruct (nm_eq_dec (a1, a2) (a1, a2)); congruence. }
  assert (Za : lk Z (a1, a2) = Some (vis, Chan lin empty t)).
  { destruct (spl_lk1 _ _ _ _ _ HZ2 GQva) as [[fz cz] [e3 [Ez [E3 [Hf Ht]]]]].
    rewrite lkE1' in E3. destruct (nm_eq_dec (a1, a2) (a1, a2)); [|congruence]. inversion E3; subst. simpl in Hf, Ht.
    pols; destruct fz; simpl in Hf; inversion Hf; inversion Ht; subst; pols; destruct q; simpl in *; try congruence. }
  assert (GQvb : lk GQv (b1, b2) = Some (vis, sQ)) by (unfold GQv; apply lk_cons_eq).
  destruct (spl_lk1 _ _ _ _ _ HZ2 GQvb) as [[fz zb] [e3 [Zb [E3 [Hfz Htz]]]]].
  rewrite lkE1' in E3. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); [|congruence].
  inversion E3; subst e3. simpl in Hfz, Htz. pols; destruct fz; simpl in Hfz; inversion Hfz; subst.
  set (Q := ((b1, b2), ill, zb) :: removeEntry (b1, b2) Z).
  assert (NQ' : ND Q) by (apply ND_upd; auto).
  assert (HQ : spl GQ Q E2).
  { apply (spl_pw GQv Z E1'); auto. intros m. unfold Q, GQv, GQa; rewrite !lk_upd, lkE2, lkE1'.
    destruct (nm_eq_dec (b1, b2) m); [right; subst; destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]; rewrite EQb; split; simpl; [pols; reflexivity|auto]|].
    destruct (nm_eq_dec (a1, a2) m); [right; subst; rewrite EQ2, Za; split; simpl; [pols; reflexivity|constructor; pols; reflexivity]|].
    left; auto. }
  assert (Hok2 : frame_ok GQ Q).
  { assert (HokZ : frame_ok GQ Z).
    { apply (frame_ok_from GQ Z GP' Fv GP G F g (ND_isMap _ NP') p2 HZ1 HPQ HG (TP' _) Hok).
      intros n0 t0 E. unfold Fv; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) n0); [subst; congruence|auto]. }
    intros n0 t0 c E1h E2h. unfold Q in E2h; rewrite lk_upd in E2h. destruct (nm_eq_dec (b1, b2) n0); [subst; congruence|].
    eapply HokZ; eauto. }
  destruct (IH2 SQ GQ Q pfQ HQ Hok2 TQ) as [GQ' [Q' [HS2 [HFU2 TQ']]]].
  assert (E2'b : lk E2' (b1, b2) = Some (vis, s)).
  { unfold E2'; rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|].
    destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence. }
  assert (HFU2' : FU Z E2' Q').
  { apply (FU_swap Q E2' Q' Z (b1, b2) ill vis zb s HFU2 NZ); auto; try congruence.
    - intros m Hm. unfold Q; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
    - unfold Q; apply lk_cons_eq. }
  destruct (FU_distr _ _ _ _ _ _ HZ1 HFU2' HS2) as [GP'' [Fv'' [HFUP [HFUF HS3]]]].
  destruct (spl_assoc' _ _ _ _ _ HS3 HS2) as [X [HX1 HX2]].
  exists GP'', GQ', X, Fv'', cb. split; [auto|split; [apply spl_comm; auto|split; [auto|split; [auto|split]]]].
  - intros pf. apply (FU_grow GP' (ND_isMap _ NP') p2 (TP' _) NP' _ GP'' HFUP pf).
  - auto.
Qed.

Lemma cls_final : forall X Fv'' E2' F b1 b2 cF s g3 P,
  spl X Fv'' E2' -> FU (((b1, b2), vis, cF) :: removeEntry (b1, b2) F) E2' Fv'' -> ND F -> lk F (b1, b2) = Some (ill, cF) ->
  lk E2' (b1, b2) = Some (vis, s) -> ND g3 -> lk g3 (b1, b2) = Some (hid, s) -> (forall m, m <> (b1, b2) -> lk g3 m = lk E2' m) ->
  (forall pf, typeCheck X pf P) ->
  exists G' F', spl G' F' g3 /\ FU F g3 F' /\ forall pf, typeCheck G' pf (dNu b1 b2 P).
Proof.
  intros X Fv'' E2' F b1 b2 cF s g3 P HX HFU NF EF E2b Ng3 g3b Hog TX.
  pose proof HFU as [NFv'' [_ U3]].
  destruct (U3 (b1, b2) vis cF (lk_cons_eq _ _ _ _)) as [f' [t' [A [B U]]]]. rewrite E2b in A; inversion A; subst f' t'.
  simpl in B.
  destruct (spl_lk2 _ _ _ _ _ HX B) as [[fx Tb] [e3 [EX [E3 [Hf Ht]]]]]. rewrite E2b in E3; inversion E3; subst e3.
  simpl in Hf, Ht. pols; destruct fx; simpl in Hf; inversion Hf; subst.
  assert (NX : ND X) by (destruct HX as [? _]; auto).
  assert (NE2' : ND E2') by (destruct HX as [_ [_ [? _]]]; auto).
  exists ((b1, b2, hid, Tb) :: removeEntry (b1, b2) X), ((b1, b2, ill, tupd cF s) :: removeEntry (b1, b2) Fv'').
  split; [|split].
  - apply (spl_pw X Fv'' E2'); auto; try (apply ND_upd; auto). intros m. rewrite !lk_upd.
    destruct (nm_eq_dec (b1, b2) m); [right; subst; rewrite g3b; split; simpl; [pols; reflexivity|auto]|].
    left; split; [auto|split; [auto|apply Hog; auto]].
  - eapply FU_cls; eauto.
    + intros m Hm; rewrite lk_upd; destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
    + apply lk_cons_eq.
  - intros pf. apply (TNew _ pf P (b1, b2) Tb (ND_isMap _ (ND_upd _ _ _ _ (ND_upd _ _ _ _ NX)))); [left; auto|].
    apply TC_ext with (g := X) (pf := ND_isMap _ NX); auto. apply ND_upd, ND_upd; auto.
    intros m; rewrite !lk_upd. destruct (nm_eq_dec (b1, b2) m); [subst; auto|auto].
Qed.

Lemma case_lclsL : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2, ND g ->
  type_remove s t s1 -> In ((a1, a2), vis, Chan lin io t) g -> In ((b1, b2), hid, s) g ->
  lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1 (aOut a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 pf1 ->
  MLP (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 ->
  lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 pf2 ->
  MLP (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 ->
  MLP g (dPar p1 q1) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g))
      (dNu b1 b2 (dPar p2 q2)).
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb L1 IH1 L2 IH2 Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (Hab : (a1, a2) <> (b1, b2)) by congruence.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_lcls g G1 G2 G F pfa pfb p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb H12 Hs Hok T1 T2
    (slpos_parL _ _ Hsl) (slpos_parR _ _ Hsl) L1 IH1 L2 IH2) as [GP' [GQ' [X [Fv'' [cF [EF [HX [HXF [HFU [TP TQ]]]]]]]]]].
  apply (cls_final X Fv'' _ F b1 b2 cF s _ (dPar p2 q2) HXF HFU NF EF).
  - rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence.
  - apply ND_upd2r; auto.
  - rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence.
  - intros m Hm. rewrite !lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) m); auto. destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
  - intros pf. apply (TPar X pf GP' GQ' p2 q2 (ND_isMap _ (proj1 HX)) (ND_isMap _ (proj1 (proj2 HX)))); auto. apply spl_tsplit; auto.
Qed.

Lemma case_lclsR : forall g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2, ND g ->
  type_remove s t s1 -> In ((a1, a2), vis, Chan lin io t) g -> In ((b1, b2), hid, s) g ->
  lts (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1 (aOut a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 pf1 ->
  MLP (((a1, a2), vis, Chan lin out t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) p2 ->
  lts (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1 (aIn a1 a2 b1 b2)
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 pf2 ->
  MLP (((a1, a2), vis, Chan lin inp t) :: ((b1, b2), ill, s1) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q1
      (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), vis, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g)) q2 ->
  MLP g (dPar q1 p1) (((a1, a2), vis, Chan lin empty t) :: ((b1, b2), hid, s) :: removeEntry (a1, a2) (removeEntry (b1, b2) g))
      (dNu b1 b2 (dPar q2 p2)).
Proof.
  intros g p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb L1 IH1 L2 IH2 Hsl G F pfG Hs Hok HT.
  apply In_lk in Ha; auto. apply In_lk in Hb; auto.
  assert (Hab : (a1, a2) <> (b1, b2)) by congruence.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_lcls g G2 G1 G F pfb pfa p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 pf2 Hnd Htr Ha Hb (spl_comm _ _ _ H12) Hs Hok T2 T1
    (slpos_parR _ _ Hsl) (slpos_parL _ _ Hsl) L1 IH1 L2 IH2) as [GP' [GQ' [X [Fv'' [cF [EF [HX [HXF [HFU [TP TQ]]]]]]]]]].
  apply (cls_final X Fv'' _ F b1 b2 cF s _ (dPar q2 p2) HXF HFU NF EF).
  - rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence.
  - apply ND_upd2r; auto.
  - rewrite lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) (b1, b2)); [congruence|]. destruct (nm_eq_dec (b1, b2) (b1, b2)); congruence.
  - intros m Hm. rewrite !lk_upd2r; auto. destruct (nm_eq_dec (a1, a2) m); auto. destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
  - intros pf. apply (TPar X pf GQ' GP' q2 p2 (ND_isMap _ (proj1 (proj2 HX))) (ND_isMap _ (proj1 HX))); auto.
    apply spl_tsplit; apply spl_comm; auto.
Qed.

(* ===== Cases6 ===== *)

Lemma tupd_rm : forall sP cY s t s1, tc sP cY s -> type_remove s t s1 -> tupd cY s1 = cY.
Proof.
  intros sP cY s t s1 Htx Htr. destruct cY as [[|] pc Tc|]; simpl; auto. inversion Htx; subst.
  apply TR_inv in Htr. destruct Htr as [[? [? ?]]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [E4 [? [E5 ?]]]]]]]]; try discriminate. congruence.
Qed.

Lemma core_ucom : forall g GP GQ G F pfP pfQ p1 p2 q1 q2 b1 b2 s s1 t g3,
  ND g -> type_remove s t s1 -> lk g (b1, b2) = Some (vis, s) ->
  spl GP GQ G -> spl G F g -> frame_ok G F -> typeCheck GP pfP p1 -> typeCheck GQ pfQ q1 -> sl_pos p1 -> sl_pos q1 ->
  MLP g p1 (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 ->
  MLP (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) q1 g3 q2 ->
  exists GP' GQ' X F', spl GP' GQ' X /\ spl X F' g3 /\ FU F g3 F' /\ (forall pf, typeCheck GP' pf p2) /\ (forall pf, typeCheck GQ' pf q2).
Proof.
  intros g GP GQ G F pfP pfQ p1 p2 q1 q2 b1 b2 s s1 t g3 Hnd Htr Hb HPQ HG Hok TP TQ SP SQ IH1 IH2.
  assert (NG : ND G) by (destruct HG as [? _]; auto).
  assert (NF : ND F) by (destruct HG as [_ [? _]]; auto).
  assert (NQ : ND GQ) by (destruct HPQ as [_ [? _]]; auto).
  destruct (spl_assoc _ _ _ _ _ HPQ HG) as [Y [HY1 HY2]].
  assert (NY : ND Y) by (destruct HY1 as [_ [_ [? _]]]; auto).
  assert (Hok1 : frame_ok GP Y) by (eapply (ill_frame' GP GQ G F Y g pfQ q1); eauto).
  destruct (IH1 SP GP Y pfP HY2 Hok1 TP) as [GP' [F1' [HS1 [HFU1 TP']]]].
  assert (NP' : ND GP') by (destruct HS1 as [? _]; auto).
  assert (Hext : ext Y F1').
  { apply (ext_FU_noop GP Y g _ F1' HY2 HFU1).
    - intros m; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [subst; rewrite Hb; split; congruence|tauto].
    - intros m f c E. rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m).
      + subst. destruct (spl_lk2 _ _ _ _ _ HY2 E) as [[fp sp] [e3 [_ [E3 [Hf Ht]]]]]. rewrite Hb in E3; inversion E3; subst.
        simpl in Hf, Ht. exists vis, s1. pols; destruct fp, f; simpl in Hf; inversion Hf; subst. split; auto. split; auto.
        eapply tupd_rm; eauto.
      + destruct (spl_lk2 _ _ _ _ _ HY2 E) as [eG [[f' t'] [_ [Eg _]]]].
        destruct (fu_noop _ _ _ _ _ _ _ _ HY2 E Eg) as [X1 [X2 _]]. exists f', t'; auto. }
  assert (HS1e : spl GP' Y (((b1, b2), vis, s1) :: removeEntry (b1, b2) g)).
  { apply (spl_ext _ _ _ GP' Y _ HS1); auto; [destruct HS1 as [_ [_ [? _]]]; auto|intros m; reflexivity| intros m; symmetry; apply Hext| intros m; reflexivity]. }
  destruct (spl_rot _ _ _ _ _ HY1 HS1e) as [Z [HZ1 HZ2]].
  assert (Hok2 : frame_ok GQ Z).
  { apply (frame_ok_from GQ Z GP' F GP G F g (ND_isMap _ NP') p2 HZ1 HPQ HG (TP' _) Hok). auto. }
  destruct (IH2 SQ GQ Z pfQ HZ2 Hok2 TQ) as [GQ' [Z' [HS2 [HFU2 TQ']]]].
  destruct (FU_distr _ _ _ _ _ _ HZ1 HFU2 HS2) as [GP'' [F' [HFUP [HFUF HS3]]]].
  destruct (spl_assoc' _ _ _ _ _ HS3 HS2) as [X [HX1 HX2]].
  exists GP'', GQ', X, F'. split; [apply spl_comm; auto|split; [auto|split; [auto|split]]].
  - intros pf. apply (FU_grow GP' (ND_isMap _ NP') p2 (TP' _) NP' _ GP'' HFUP pf).
  - auto.
Qed.

Lemma core_ucls : forall g GP GQ G F pfP pfQ p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g3 pf1,
  ND g -> type_remove s t s1 -> lk g (b1, b2) = Some (hid, s) ->
  spl GP GQ G -> spl G F g -> frame_ok G F -> typeCheck GP pfP p1 -> typeCheck GQ pfQ q1 -> sl_pos p1 -> sl_pos q1 ->
  lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 pf1 ->
  MLP g p1 (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 ->
  MLP (((b1, b2), ill, s1) :: removeEntry (b1, b2) g) q1 g3 q2 ->
  In ((b1, b2), vis, s) g3 ->
  exists GP' GQ' X Fv'' cF, lk F (b1, b2) = Some (ill, cF) /\ spl GP' GQ' X /\ spl X Fv'' g3 /\
    FU (((b1, b2), vis, cF) :: removeEntry (b1, b2) F) g3 Fv'' /\
    (forall pf, typeCheck GP' pf p2) /\ (forall pf, typeCheck GQ' pf q2).
Proof.
  intros g GP GQ G F pfP pfQ p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g3 pf1 Hnd Htr Hb HPQ HG Hok TP TQ SP SQ L1 IH1 IH2 Hg3.
  assert (NG : ND G) by (destruct HG as [? _]; auto).
  assert (NF : ND F) by (destruct HG as [_ [? _]]; auto).
  assert (NP : ND GP) by (destruct HPQ as [? _]; auto).
  assert (NQ : ND GQ) by (destruct HPQ as [_ [? _]]; auto).
  destruct (OutObj _ _ _ _ _ _ L1 _ _ _ _ eq_refl _ _ TP NP) as [fb [Tb [EPb Hfb]]].
  destruct (extr_flags GP GQ G F g (b1, b2) (fb, Tb) HPQ HG (or_intror I) s Hb EPb Hfb) as [sP [sQ [cb [sG [Eb [EQb [EFb [EGb [Htb1 Htb2]]]]]]]]].
  inversion Eb; subst fb Tb.
  destruct (spl_assoc _ _ _ _ _ HPQ HG) as [Y [HY1 HY2]].
  assert (NY : ND Y) by (destruct HY1 as [_ [_ [? _]]]; auto).
  destruct (spl_lk1 _ _ _ _ _ HY1 EQb) as [eF' [[fY cY] [EFb' [EYb [HfY HtY]]]]]. rewrite EFb in EFb'; inversion EFb'; subst eF'.
  simpl in HfY, HtY. pols; simpl in HfY; inversion HfY; subst fY.
  assert (Hok1 : frame_ok GP Y) by (eapply (ill_frame' GP GQ G F Y g pfQ q1); eauto).
  destruct (IH1 SP GP Y pfP HY2 Hok1 TP) as [GP' [F1' [HS1 [HFU1 TP']]]].
  assert (NP' : ND GP') by (destruct HS1 as [? _]; auto).
  assert (Htd : tupd cY s1 = cY).
  { destruct (spl_lk1 _ _ _ _ _ HY2 EPb) as [e2 [e3 [E2x [E3x [_ Htx]]]]]. rewrite EYb in E2x; inversion E2x; subst e2.
    rewrite Hb in E3x; inversion E3x; subst e3. eapply tupd_rm; eauto. }
  set (Yv := ((b1, b2), vis, cY) :: removeEntry (b1, b2) Y).
  set (E1' := ((b1, b2), vis, s1) :: removeEntry (b1, b2) g).
  assert (Hext : ext Yv F1').
  { intros m. destruct HFU1 as [NF1' [U2 U3]]. unfold Yv; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m).
    - subst. destruct (U3 _ _ _ EYb) as [f' [t' [A [B _]]]]. rewrite lk_upd in A.
      destruct (nm_eq_dec (b1, b2) (b1, b2)); [|congruence]. inversion A; subst. rewrite B, Htd; auto.
    - destruct (lk Y m) as [[f c]|] eqn:E.
      + destruct (U3 _ _ _ E) as [f' [t' [A [B _]]]]. rewrite B. rewrite lk_upd in A.
        destruct (nm_eq_dec (b1, b2) m); [congruence|].
        destruct (fu_noop _ _ _ _ _ _ _ _ HY2 E A) as [X1 [X2 _]]. rewrite X1, X2; auto.
      + specialize (U2 m E). rewrite lk_upd in U2. destruct (nm_eq_dec (b1, b2) m); [congruence|].
        assert (lk g m = None) by (apply (proj1 (spl_dom2 _ _ _ m HY2)) in E; auto).
        rewrite H in U2; auto. }
  assert (NYv : ND Yv) by (apply ND_upd; auto).
  assert (HS1v : spl GP' Yv E1').
  { apply (spl_ext _ _ _ GP' Yv E1' HS1); auto; [destruct HS1 as [_ [_ [? _]]]; auto|intros m; reflexivity| intros m; symmetry; apply Hext| intros m; reflexivity]. }
  set (Fv := ((b1, b2), vis, cb) :: removeEntry (b1, b2) F).
  set (GQv := ((b1, b2), vis, sQ) :: removeEntry (b1, b2) GQ).
  assert (NFv : ND Fv) by (apply ND_upd; auto).
  assert (NGQv : ND GQv) by (apply ND_upd; auto).
  assert (HFv : spl GQv Fv Yv).
  { apply (spl_pw GQ F Y); auto. intros m. unfold GQv, Fv, Yv; rewrite !lk_upd.
    destruct (nm_eq_dec (b1, b2) m); [right; split; simpl; [pols; reflexivity| auto]|left; auto]. }
  destruct (spl_rot _ _ _ _ _ HFv HS1v) as [Z [HZ1 HZ2]].
  assert (NZ : ND Z) by (destruct HZ1 as [_ [_ [? _]]]; auto).
  assert (GQvb : lk GQv (b1, b2) = Some (vis, sQ)) by (unfold GQv; apply lk_cons_eq).
  destruct (spl_lk1 _ _ _ _ _ HZ2 GQvb) as [[fz zb] [e3 [Zb [E3 [Hfz Htz]]]]].
  unfold E1' in E3; rewrite lk_cons_eq in E3. inversion E3; subst e3. simpl in Hfz, Htz. pols; destruct fz; simpl in Hfz; inversion Hfz; subst.
  set (Q := ((b1, b2), ill, zb) :: removeEntry (b1, b2) Z).
  assert (NQ' : ND Q) by (apply ND_upd; auto).
  assert (HQ : spl GQ Q (((b1, b2), ill, s1) :: removeEntry (b1, b2) g)).
  { apply (spl_pw GQv Z E1'); auto; [apply ND_upd; auto|]. intros m. unfold Q, GQv, E1'; rewrite !lk_upd.
    destruct (nm_eq_dec (b1, b2) m); [right; subst; rewrite EQb; split; simpl; [pols; reflexivity|auto]|].
    left; auto. }
  assert (Hok2 : frame_ok GQ Q).
  { assert (HokZ : frame_ok GQ Z).
    { apply (frame_ok_from GQ Z GP' Fv GP G F g (ND_isMap _ NP') p2 HZ1 HPQ HG (TP' _) Hok).
      intros n0 t0 E. unfold Fv; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) n0); [subst; congruence|auto]. }
    intros n0 t0 c E1h E2h. unfold Q in E2h; rewrite lk_upd in E2h. destruct (nm_eq_dec (b1, b2) n0); [subst; congruence|].
    eapply HokZ; eauto. }
  destruct (IH2 SQ GQ Q pfQ HQ Hok2 TQ) as [GQ' [Q' [HS2 [HFU2 TQ']]]].
  assert (Ng3 : ND g3) by (destruct HS2 as [_ [_ [? _]]]; auto).
  apply In_lk in Hg3; auto.
  assert (HFU2' : FU Z g3 Q').
  { apply (FU_swap Q g3 Q' Z (b1, b2) ill vis zb s HFU2 NZ); auto; try congruence.
    - intros m Hm. unfold Q; rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
    - unfold Q; apply lk_cons_eq. }
  destruct (FU_distr _ _ _ _ _ _ HZ1 HFU2' HS2) as [GP'' [Fv'' [HFUP [HFUF HS3]]]].
  destruct (spl_assoc' _ _ _ _ _ HS3 HS2) as [X [HX1 HX2]].
  exists GP'', GQ', X, Fv'', cb. split; [auto|split; [apply spl_comm; auto|split; [auto|split; [auto|split]]]].
  - intros pf. apply (FU_grow GP' (ND_isMap _ NP') p2 (TP' _) NP' _ GP'' HFUP pf).
  - auto.
Qed.

Lemma case_ucomL : forall g g3 p1 p2 q1 q2 b1 b2 s s1 t, ND g -> type_remove s t s1 -> In ((b1, b2), vis, s) g ->
  MLP g p1 (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 ->
  MLP (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) q1 g3 q2 ->
  MLP g (dPar p1 q1) g3 (dPar p2 q2).
Proof.
  intros g g3 p1 p2 q1 q2 b1 b2 s s1 t Hnd Htr Hb IH1 IH2 Hsl G F pfG Hs Hok HT.
  apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_ucom g G1 G2 G F pfa pfb p1 p2 q1 q2 b1 b2 s s1 t g3 Hnd Htr Hb H12 Hs Hok T1 T2
    (slpos_parL _ _ Hsl) (slpos_parR _ _ Hsl) IH1 IH2) as [GP' [GQ' [X [F' [HX [HXF [HFU [TP TQ]]]]]]]].
  exists X, F'; split; [auto|split; [auto|]]. intros pf.
  apply (TPar X pf GP' GQ' p2 q2 (ND_isMap _ (proj1 HX)) (ND_isMap _ (proj1 (proj2 HX)))); auto. apply spl_tsplit; auto.
Qed.

Lemma case_ucomR : forall g g3 p1 p2 q1 q2 b1 b2 s s1 t, ND g -> type_remove s t s1 -> In ((b1, b2), vis, s) g ->
  MLP g p1 (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 ->
  MLP (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) q1 g3 q2 ->
  MLP g (dPar q1 p1) g3 (dPar q2 p2).
Proof.
  intros g g3 p1 p2 q1 q2 b1 b2 s s1 t Hnd Htr Hb IH1 IH2 Hsl G F pfG Hs Hok HT.
  apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_ucom g G2 G1 G F pfb pfa p1 p2 q1 q2 b1 b2 s s1 t g3 Hnd Htr Hb (spl_comm _ _ _ H12) Hs Hok T2 T1
    (slpos_parR _ _ Hsl) (slpos_parL _ _ Hsl) IH1 IH2) as [GP' [GQ' [X [F' [HX [HXF [HFU [TP TQ]]]]]]]].
  exists X, F'; split; [auto|split; [auto|]]. intros pf.
  apply (TPar X pf GQ' GP' q2 p2 (ND_isMap _ (proj1 (proj2 HX))) (ND_isMap _ (proj1 HX))); auto.
  apply spl_tsplit; apply spl_comm; auto.
Qed.

Lemma case_uclsL : forall g g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1, ND g -> type_remove s t s1 -> In ((b1, b2), hid, s) g ->
  lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 pf1 ->
  MLP g p1 (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 ->
  MLP (((b1, b2), ill, s1) :: removeEntry (b1, b2) g) q1 g3 q2 -> In ((b1, b2), vis, s) g3 ->
  MLP g (dPar p1 q1) (((b1, b2), hid, s) :: removeEntry (b1, b2) g3) (dNu b1 b2 (dPar p2 q2)).
Proof.
  intros g g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 Hnd Htr Hb L1 IH1 IH2 Hg3 Hsl G F pfG Hs Hok HT.
  apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_ucls g G1 G2 G F pfa pfb p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g3 pf1 Hnd Htr Hb H12 Hs Hok T1 T2
    (slpos_parL _ _ Hsl) (slpos_parR _ _ Hsl) L1 IH1 IH2 Hg3) as [GP' [GQ' [X [Fv'' [cF [EF [HX [HXF [HFU [TP TQ]]]]]]]]]].
  assert (Ng3 : ND g3) by (destruct HXF as [_ [_ [? _]]]; auto).
  apply In_lk in Hg3; auto.
  apply (cls_final X Fv'' g3 F b1 b2 cF s _ (dPar p2 q2) HXF HFU NF EF Hg3).
  - apply ND_upd; auto.
  - apply lk_cons_eq.
  - intros m Hm. rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
  - intros pf. apply (TPar X pf GP' GQ' p2 q2 (ND_isMap _ (proj1 HX)) (ND_isMap _ (proj1 (proj2 HX)))); auto. apply spl_tsplit; auto.
Qed.

Lemma case_uclsR : forall g g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1, ND g -> type_remove s t s1 -> In ((b1, b2), hid, s) g ->
  lts g p1 (aOut a1 a2 b1 b2) (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 pf1 ->
  MLP g p1 (((b1, b2), vis, s1) :: removeEntry (b1, b2) g) p2 ->
  MLP (((b1, b2), ill, s1) :: removeEntry (b1, b2) g) q1 g3 q2 -> In ((b1, b2), vis, s) g3 ->
  MLP g (dPar q1 p1) (((b1, b2), hid, s) :: removeEntry (b1, b2) g3) (dNu b1 b2 (dPar q2 p2)).
Proof.
  intros g g3 p1 p2 q1 q2 a1 a2 b1 b2 s s1 t pf1 Hnd Htr Hb L1 IH1 IH2 Hg3 Hsl G F pfG Hs Hok HT.
  apply In_lk in Hb; auto.
  assert (NG : ND G) by (destruct Hs as [? _]; auto).
  assert (NF : ND F) by (destruct Hs as [_ [? _]]; auto).
  destruct (inv_Par _ _ _ _ HT NG) as [G1 [G2 [pfa [pfb [H12 [T1 T2]]]]]].
  destruct (core_ucls g G2 G1 G F pfb pfa p1 p2 q1 q2 a1 a2 b1 b2 s s1 t g3 pf1 Hnd Htr Hb (spl_comm _ _ _ H12) Hs Hok T2 T1
    (slpos_parR _ _ Hsl) (slpos_parL _ _ Hsl) L1 IH1 IH2 Hg3) as [GP' [GQ' [X [Fv'' [cF [EF [HX [HXF [HFU [TP TQ]]]]]]]]]].
  assert (Ng3 : ND g3) by (destruct HXF as [_ [_ [? _]]]; auto).
  apply In_lk in Hg3; auto.
  apply (cls_final X Fv'' g3 F b1 b2 cF s _ (dPar q2 p2) HXF HFU NF EF Hg3).
  - apply ND_upd; auto.
  - apply lk_cons_eq.
  - intros m Hm. rewrite lk_upd. destruct (nm_eq_dec (b1, b2) m); [congruence|auto].
  - intros pf. apply (TPar X pf GQ' GP' q2 p2 (ND_isMap _ (proj1 (proj2 HX))) (ND_isMap _ (proj1 HX))); auto.
    apply spl_tsplit; apply spl_comm; auto.
Qed.

(* ===== Main ===== *)

Lemma ML : forall g p a g' p' nd, lts g p a g' p' nd -> MLP g p g' p'.
Proof.
  intros g p a g' p' nd H; induction H.
  - apply case_parL; auto.
  - eapply case_lOut; eauto.
  - eapply case_uOut; eauto.
  - eapply case_lIn; eauto.
  - eapply case_uIn; eauto.
  - subst q. eapply case_uRin; eauto.
  - subst g0. eapply case_lcomL; eauto.
  - subst g3 g0. eapply case_lclsL; eauto.
  - subst g' g0. eapply case_ucomL; eauto.
  - subst g' g0. eapply case_uclsL; eauto.
  - eapply case_open; eauto.
  - eapply case_hide; eauto.
  - apply case_parR; auto.
  - subst g0. eapply case_lcomR; eauto.
  - subst g3 g0. eapply case_lclsR; eauto.
  - subst g' g0. eapply case_ucomR; eauto.
  - subst g' g0. eapply case_uclsR; eauto.
Qed.

Lemma unitish_ext : forall G' F' g', spl G' F' g' ->
  (forall n f c, lk F' n = Some (f, c) -> f <> hid /\ cons_ty c) -> ext G' g'.
Proof.
  intros G' F' g' [_ [_ [_ HP]]] H n. specialize (HP n).
  destruct (lk F' n) as [[fF cF]|] eqn:EF.
  - destruct (H n fF cF EF) as [Hh Hc].
    destruct (lk G' n) as [[fG tG]|]; destruct (lk g' n) as [[fg tg]|]; simpl in HP; try contradiction.
    destruct HP as [Hf Ht]; simpl in *.
    rewrite (tc_cons_eq _ _ _ Ht Hc). pols; destruct fG, fF; simpl in Hf; inversion Hf; subst; congruence.
  - destruct (lk G' n), (lk g' n); simpl in HP; try contradiction; auto.
Qed.

Lemma FU_unitish : forall F g' F', FU F g' F' -> (forall n f c, lk F n = Some (f, c) -> f <> hid /\ cons_ty c) ->
  forall n f c, lk F' n = Some (f, c) -> f <> hid /\ cons_ty c.
Proof.
  intros F g' F' [_ [U2 U3]] H n f c E.
  destruct (lk F n) as [[f0 c0]|] eqn:EF.
  - destruct (U3 n f0 c0 EF) as [f' [t' [A [B U]]]]. rewrite E in B; inversion B; subst.
    destruct (H n f0 c0 EF) as [Hh Hc]. split.
    + destruct f0, f'; simpl; congruence.
    + destruct c0 as [[|] p T|]; simpl; auto.
      destruct (U p T eq_refl) as [p' [-> _]]. right; left; eauto.
  - specialize (U2 n EF). destruct (lk g' n) as [[f' t']|].
    + destruct U2 as [U2 _]. rewrite E in U2; inversion U2; subst. split; [congruence| apply unit_cons].
    + congruence.
Qed.

Theorem sr' :
  forall g p a g' p' nd_pf pf pf',
    sl_pos p ->
    typeCheck g pf p ->
    lts g p a g' p' nd_pf ->
    typeCheck g' pf' p'.
Proof.
  intros g p a g' p' nd_pf pf pf' Hsl HT HL.
  assert (Hnd : ND g) by exact nd_pf.
  set (F0 := mk (domain g) (fun n => match lk g n with
      | Some (f, t) => (match f with vis => vis | _ => ill end, unit t)
      | None => dflt end)).
  assert (lkF0 : forall n, lk F0 n = match lk g n with
      | Some (f, t) => Some (match f with vis => vis | _ => ill end, unit t)
      | None => None end).
  { intros n; unfold F0; rewrite mk_lk. destruct (in_dec nm_eq_dec n (domain g)) as [Hi|Hi].
    - apply dom_iff in Hi. destruct (lk g n) as [[f t]|]; [auto|congruence].
    - rewrite dom_iff in Hi. destruct (lk g n); auto. exfalso; apply Hi; congruence. }
  assert (NF0 : ND F0) by (apply mk_ND; auto).
  assert (Hs : spl g F0 g).
  { split; [auto|split; [auto|split; [auto|]]]. intros n. rewrite lkF0.
    destruct (lk g n) as [[f t]|]; simpl; auto. split; simpl; [pols; destruct f; reflexivity| apply tc_unit]. }
  assert (Hok : frame_ok g F0).
  { intros n t c E1 E2. rewrite lkF0, E1 in E2. inversion E2; subst. apply unit_cons. }
  destruct (ML _ _ _ _ _ _ HL Hsl g F0 pf Hs Hok HT) as [G' [F' [HS' [HFU HT']]]].
  assert (Hu : forall n f c, lk F' n = Some (f, c) -> f <> hid /\ cons_ty c).
  { apply (FU_unitish F0 g' F' HFU). intros n f c E. rewrite lkF0 in E.
    destruct (lk g n) as [[f0 t0]|]; [|congruence]. inversion E; subst. split; [destruct f0; congruence| apply unit_cons]. }
  assert (NG' : ND G') by (destruct HS' as [? _]; auto).
  assert (Ng' : ND g') by (destruct HS' as [_ [_ [? _]]]; auto).
  apply (TC_ext G' (ND_isMap _ NG') p' (HT' _) NG' g' pf' Ng').
  apply (unitish_ext G' F' g' HS' Hu).
Qed.

(* ---------- target ---------- *)

Theorem sr :
  forall g p a g' p' nd_pf pf pf',
    sl_pos p ->
    typeCheck g pf p ->
    lts g p a g' p' nd_pf ->
    typeCheck g' pf' p'.
Proof. exact sr'. Qed.
