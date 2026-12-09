Set Implicit Arguments.

From Stdlib Require Import List.

Require Import Main_ott Main_Infra.

Implicit Types x : var.

Implicit Types G : env.

Fixpoint remove_anno (e : trm) {struct e} : trm :=
  match e with
  | trm_dangling i        => trm_dangling i
  | trm_var_f x        => trm_var_f x
  | trm_star          => trm_star
  | trm_top           => trm_top
  | trm_app t1 t2     => trm_app (remove_anno t1) (remove_anno t2)
  | trm_abs p t0 t1 t2  => trm_abs p (remove_anno t0) (remove_anno t1) (remove_anno t2)
  | trm_prod p t0 t1 t2 => trm_prod p (remove_anno t0) (remove_anno t1) (remove_anno t2)
  | trm_castup t1 t2  => trm_castup (remove_anno t1) (remove_anno t2)
  | trm_castdn t1     => trm_castdn (remove_anno t1)
  | trm_anno t1 t2    => remove_anno t1
  end.

Notation "[# e #]" := (remove_anno e) (at level 2).

Definition rem_anno_env (p:binding) :=
  match p with
  | bind_sub e A => bind_sub (remove_anno e) (remove_anno A)
  end.

Notation "{# E #}" := (List.map (fun xb => (fst xb, rem_anno_env (snd xb))) E) (at level 2).

Inductive dsub : env -> trm -> trm -> Prop :=
  | dsub_star : forall G, ok G -> dsub G trm_star trm_star
  | dsub_var_refl : forall G x e A,
      ok G -> binds x (bind_sub e A) G -> dsub G (trm_var_f x) (trm_var_f x)
  | dsub_var_trans : forall e1 A G x e2,
      binds x (bind_sub e1 A) G -> dsub G e1 e2 ->
      dsub G (trm_var_f x) e2
  | dsub_top : forall G e,
      ok G -> lc_trm e -> dsub G e trm_top
  | dsub_lam : forall (p:var) L G e1 e2 e3 A,
      ok G ->
      (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e3#] [#A#])) (instantiate p e1 (trm_var_f x)) (instantiate p e2 (trm_var_f x))) ->
      dsub G (trm_abs p e3 A e1) (trm_abs p e3 A e2)
  | dsub_app : forall G e1 e2 A,
      lc_trm A ->
      dsub G e1 e2 -> dsub G (trm_app e1 A) (trm_app e2 A)
  | dsub_pi : forall (p:var) L G e A B C D,
      dsub G C A ->
      (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e#] [#C#])) (instantiate p B (trm_var_f x)) (instantiate p D (trm_var_f x))) ->
      dsub G (trm_prod p e A B) (trm_prod p e C D)
  | dsub_castup : forall G A e1 e2,
      lc_trm A -> dsub G e1 e2 -> dsub G (trm_castup A e1) (trm_castup A e2)
  | dsub_castdn : forall G e1 e2,
      dsub G e1 e2 -> dsub G (trm_castdn e1) (trm_castdn e2)
  | dsub_alpha : forall G a b a1 b1,
      alpha a a1 -> alpha b b1 -> dsub G a1 b1 -> dsub G a b.

Inductive dir := inf | chk.

Inductive dtyping : dir -> env -> trm -> trm -> Prop :=
  | dtyping_star : forall G,
      dwf G -> dtyping inf G trm_star trm_star
  | dtyping_var : forall e G x A,
      dwf G -> binds x (bind_sub e A) G -> dtyping inf G (trm_var_f x) A
  | dtyping_top : forall G A,
      dtyping chk G A trm_star -> dtyping chk G trm_top A
  | dtyping_lam : forall (p:var) L G e1 e2 A B,
      dtyping chk G e1 [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, ~ In x L ->
                 dtyping inf (extend G x (bind_sub [#e1#] [#A#])) (instantiate p e2 (trm_var_f x)) (instantiate p B (trm_var_f x))) ->
      dtyping inf G (trm_abs p e1 A e2) (trm_prod p [#e1#] [#A#] B)
  | dtyping_app : forall (p:var) e3 G e A B C,
      dtyping chk G A B ->
      dsub G [#A#] e3 ->
      dtyping inf G e (trm_prod p e3 B C) ->
      dtyping inf G (trm_app e A) (instantiate p C [#A#])
  | dtyping_pi : forall (p:var) L G e A B,
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, ~ In x L ->
        dtyping chk (extend G x (bind_sub [#e#] [#A#])) (instantiate p B (trm_var_f x)) trm_star) ->
      dtyping inf G (trm_prod p e A B) trm_star
  | dtyping_castup : forall G e A B,
      dtyping chk G B trm_star ->
      dtyping inf G e A ->
      reduct [#B#] [#A#] ->
      dtyping inf G (trm_castup B e) [#B#]
  | dtyping_castdn : forall G e A B,
      dtyping chk G B trm_star ->
      dtyping inf G e A ->
      reduct [#A#] [#B#] ->
      dtyping chk G (trm_castdn e) B
  | dtyping_anno : forall G e A,
      dtyping chk G e A ->
      dtyping chk G A trm_star ->
      dtyping inf G (trm_anno e A) [#A#]
  | dtyping_sub : forall A G e B,
      dtyping inf G e A ->
      dsub G A [#B#] ->
      dtyping chk G B trm_star ->
      dtyping chk G e B
  | dtyping_chk : forall G e A,
      dtyping inf G e A ->
      dtyping chk G e A

  | dtyping_alpha : forall dir G a b a1 b1,
      alpha a a1 -> alpha b b1 -> dtyping dir G a1 b1 -> dtyping dir G a b
with dwf : env -> Prop :=
  | dwf_nil : dwf empty
  | dwf_cons : forall G x e A e0 A0,
      fresh x G ->
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      alpha [#e#] e0 ->
      alpha [#A#] A0 ->
      dwf (extend G x (bind_sub e0 A0)).

(* Unified judgments contain neither annotations nor dangling indices. *)
Local Fixpoint plain (e : trm) : Prop :=
  match e with
  | trm_star | trm_top | trm_var_f _ => True
  | trm_dangling _ | trm_anno _ _ => False
  | trm_app e1 e2 | trm_castup e1 e2 => plain e1 /\ plain e2
  | trm_abs _ e1 e2 e3 | trm_prod _ e1 e2 e3 =>
      plain e1 /\ plain e2 /\ plain e3
  | trm_castdn e1 => plain e1
  end.

Local Lemma plain_lc e : plain e -> lc_trm e.
Proof. induction e; simpl in *; intuition. Qed.

Local Lemma plain_erase e : plain e -> [#e#] = e.
Proof.
  induction e; simpl in *; intros H; intuition congruence.
Qed.
Arguments plain_erase {e} _.

Local Lemma plain_same e :
  forall l r e', same l r e e' -> plain e' -> plain e.
Proof.
  induction e; intros l r e' Hsame Hplain; destruct e';
    simpl in *; try contradiction; intuition eauto.
Qed.

Local Lemma plain_walk e :
  forall n f, (forall x, plain (f x)) -> (plain (walk n f e) <-> plain e).
Proof.
  induction e; intros n f Hf; simpl; try tauto.
  - specialize (Hf x). tauto.
  - rewrite IHe1, IHe2 by exact Hf. tauto.
  - rewrite IHe1, IHe2, IHe3; try exact Hf; try tauto.
    intro x. destruct (PeanoNat.Nat.eqb x p); simpl; auto.
  - rewrite IHe1, IHe2, IHe3; try exact Hf; try tauto.
    intro x. destruct (PeanoNat.Nat.eqb x p); simpl; auto.
  - rewrite IHe1, IHe2 by exact Hf. tauto.
  - apply IHe. exact Hf.
Qed.

Local Lemma plain_instantiate_var p e x :
  plain (instantiate p e (trm_var_f x)) <-> plain e.
Proof.
  unfold instantiate. apply plain_walk.
  intro y. destruct (PeanoNat.Nat.eqb p y); exact I.
Qed.

Local Lemma plain_instantiate p e u :
  plain e -> plain u -> plain (instantiate p e u).
Proof.
  intros He Hu. unfold instantiate.
  rewrite plain_walk; [exact He |].
  intro y. destruct (PeanoNat.Nat.eqb p y); simpl; auto.
Qed.

Local Lemma outside_exists (L : vars) : exists x, ~ In x L.
Proof.
  assert (H : forall L : vars, exists n, forall x, In x L -> x <= n).
  { clear L. intro L. induction L as [|a L [n Hn]].
    - exists 0. intros x [].
    - exists (Nat.max a n). intros x [<- | Hin].
      + apply PeanoNat.Nat.le_max_l.
      + eapply PeanoNat.Nat.le_trans; [apply Hn; exact Hin |].
        apply PeanoNat.Nat.le_max_r. }
  destruct (H L) as [n Hn]. exists (S n). intro Hin.
  exact (PeanoNat.Nat.nle_succ_diag_l n (Hn _ Hin)).
Qed.

Local Lemma plain_cofinite p e L :
  (forall x, ~ In x L -> plain (instantiate p e (trm_var_f x))) ->
  plain e.
Proof.
  intros H. destruct (outside_exists L) as [x Hx].
  apply (proj1 (plain_instantiate_var p e x)), H, Hx.
Qed.

Local Definition plain_env G :=
  forall x e A, binds x (bind_sub e A) G -> plain e /\ plain A.

Local Lemma plain_env_extend G x e A :
  plain_env G -> plain e -> plain A ->
  plain_env (extend G x (bind_sub e A)).
Proof.
  intros HG He HA y e' A'. unfold binds, extend. simpl.
  destruct (PeanoNat.Nat.eqb y x); intro H.
  - inversion H; subst. auto.
  - eapply HG; exact H.
Qed.

Scheme sub_ind_mut := Induction for sub Sort Prop
  with wf_ind_mut := Induction for wf Sort Prop.

Combined Scheme sub_wf_ind from sub_ind_mut, wf_ind_mut.

Local Lemma sub_wf_plain :
  (forall G e1 e2 A, sub G e1 e2 A ->
      plain e1 /\ plain e2 /\ plain A /\ plain_env G) /\
  (forall G, wf G -> plain_env G).
Proof.
  apply sub_wf_ind; simpl; intros.
  all: try solve [unfold plain_env, binds; discriminate].
  all: try solve [intuition eauto using plain_same].
  - pose proof (H _ _ _ b). tauto.
  - assert (plain e2 /\ plain e2' /\ plain B).
    { repeat split; eapply plain_cofinite with (p := p) (L := L);
        intros x Hx; specialize (H1 x Hx); tauto. }
    tauto.
  - simpl in *. intuition eauto using plain_instantiate.
  - assert (plain B /\ plain B').
    { split; eapply plain_cofinite with (p := p) (L := L);
        intros x Hx; specialize (H3 x Hx); tauto. }
    tauto.
  - apply plain_env_extend; tauto.
Qed.

Local Lemma unified_plain G e1 e2 A :
  sub G e1 e2 A -> plain e1 /\ plain e2 /\ plain A.
Proof. intro H. pose proof ((proj1 sub_wf_plain) _ _ _ _ H). tauto. Qed.

Local Lemma unified_wf G e1 e2 A : sub G e1 e2 A -> wf G.
Proof. induction 1; eauto. Qed.

Local Lemma unified_ok G : wf G -> ok G.
Proof.
  assert (H : (forall G e1 e2 A, sub G e1 e2 A -> ok G) /\
              (forall G, wf G -> ok G)).
  { apply sub_wf_ind; intros; auto.
    - constructor.
    - constructor; auto. }
  apply H.
Qed.

Local Lemma unified_dsub G e1 e2 A : sub G e1 e2 A -> dsub G e1 e2.
Proof.
  induction 1; eauto using dsub, unified_ok, unified_wf.
  - apply dsub_top.
    + eauto using unified_ok, unified_wf.
    + apply plain_lc. apply unified_plain in H. tauto.
  - apply dsub_top; simpl; eauto using unified_ok, unified_wf.
  - eapply dsub_lam with (L := L).
    + eauto using unified_ok, unified_wf.
    + apply unified_plain in H as [He _].
      apply unified_plain in H0 as [HA _].
      now rewrite (plain_erase He), (plain_erase HA).
  - apply dsub_app; auto. apply plain_lc.
    match goal with Harg : sub _ A _ _ |- _ =>
      apply unified_plain in Harg; tauto
    end.
  - eapply dsub_pi with (L := L); auto.
    match goal with Hbound : sub _ e e A' |- _ =>
      apply unified_plain in Hbound as [He [_ HA]]
    end.
    now rewrite (plain_erase He), (plain_erase HA).
  - apply dsub_castup; auto. apply plain_lc.
    match goal with HB : sub _ B B trm_star |- _ =>
      apply unified_plain in HB; tauto
    end.
Qed.

Local Lemma same_refl e : forall l, same l l e e.
Proof.
  induction e; intro l; simpl; intuition auto.
  unfold same_var. destruct (position x l); reflexivity.
Qed.

Local Lemma same_sym e : forall l r d, same l r e d -> same r l d e.
Proof.
  induction e; intros l r d H; destruct d; simpl in *;
    try contradiction; try solve [intuition eauto].
  unfold same_var in *. destruct (position x l), (position x0 r);
    intuition auto.
Qed.

Local Lemma same_trans e :
  forall l r s d f, same l r e d -> same r s d f -> same l s e f.
Proof.
  induction e; intros l r s d f Hed Hdf; destruct d, f; simpl in *;
    try contradiction; try solve [intuition eauto]; try congruence.
  unfold same_var in *.
  destruct (position x l), (position x0 r), (position x1 s);
    intuition congruence.
Qed.

Local Lemma alpha_refl e : alpha e e.
Proof. apply same_refl. Qed.

Local Lemma alpha_sym e d : alpha e d -> alpha d e.
Proof. apply same_sym. Qed.
Arguments alpha_sym {e d} _.

Local Lemma alpha_trans e d f : alpha e d -> alpha d f -> alpha e f.
Proof. apply same_trans. Qed.

Local Lemma same_erase e :
  forall l r d, same l r e d -> same l r [#e#] [#d#].
Proof.
  induction e; intros l r d H; destruct d; simpl in *;
    try contradiction; intuition eauto.
Qed.

Local Lemma alpha_erase e d : alpha e d -> alpha [#e#] [#d#].
Proof. apply same_erase. Qed.

Local Lemma unified_left_refl G e1 e2 A :
  sub G e1 e2 A -> sub G e1 e1 A.
Proof.
  induction 1; try solve [eauto using sub, alpha_refl, unified_wf].
  all: eapply sub_prod with (L := L); eauto using sub_sub.
Qed.

From Stdlib Require Import PeanoNat Lia.

Local Lemma position_app x l r :
  position x (l ++ r) =
  match position x l with
  | Some i => Some i
  | None => option_map (Nat.add (length l)) (position x r)
  end.
Proof.
  induction l as [|p l IH]; simpl.
  - now destruct (position x r).
  - destruct (x =? p); simpl; auto.
    rewrite IH. destruct (position x l), (position x r); reflexivity.
Qed.

Local Lemma position_lt x l i : position x l = Some i -> i < length l.
Proof.
  revert i. induction l as [|p l IH]; simpl; intros i H; try discriminate.
  destruct (x =? p).
  - inversion H. lia.
  - destruct (position x l) as [j|]; simpl in H; try discriminate.
    inversion H; subst. specialize (IH _ eq_refl). lia.
Qed.

Local Lemma same_var_insert_fresh l r l' r' k j x y :
  length l = length r -> x <> k -> y <> j ->
  same_var (l ++ l') (r ++ r') x y ->
  same_var (l ++ k :: l') (r ++ j :: r') x y.
Proof.
  intros Hlen Hx Hy. unfold same_var. repeat rewrite position_app.
  simpl. apply Nat.eqb_neq in Hx, Hy. rewrite Hx, Hy.
  destruct (position x l) eqn:Hl, (position y r) eqn:Hr;
    destruct (position x l'), (position y r'); simpl; auto; try tauto.
  all: try now pose proof (@position_lt x l _ Hl); lia.
  all: try now pose proof (@position_lt y r _ Hr); lia.
  all: lia.
Qed.

Local Lemma same_insert_fresh e :
  forall d l r l' r' k j,
    length l = length r ->
    largest e < k -> largest d < j ->
    same (l ++ l') (r ++ r') e d ->
    same (l ++ k :: l') (r ++ j :: r') e d.
Proof.
  induction e; intros d l r l' r' k j Hlen He Hd Hsame; destruct d;
    simpl in *; try contradiction; auto.
  - eapply same_var_insert_fresh; eauto; lia.
  - destruct Hsame. split; [eapply IHe1 | eapply IHe2]; eauto; lia.
  - destruct Hsame as [? [? ?]]. repeat split.
    + eapply IHe1; eauto; lia.
    + eapply IHe2; eauto; lia.
    + apply (IHe3 d3 (p :: l) (p0 :: r)); simpl; auto; lia.
  - destruct Hsame as [? [? ?]]. repeat split.
    + eapply IHe1; eauto; lia.
    + eapply IHe2; eauto; lia.
    + apply (IHe3 d3 (p :: l) (p0 :: r)); simpl; auto; lia.
  - destruct Hsame. split; [eapply IHe1 | eapply IHe2]; eauto; lia.
  - destruct Hsame. split; [eapply IHe1 | eapply IHe2]; eauto; lia.
Qed.

Local Lemma same_var_cons l r p q x y :
  same_var (p :: l) (q :: r) x y ->
  (x = p /\ y = q) \/ (x <> p /\ y <> q /\ same_var l r x y).
Proof.
  unfold same_var; simpl.
  destruct (x =? p) eqn:Hx, (y =? q) eqn:Hy.
  - apply Nat.eqb_eq in Hx, Hy. auto.
  - destruct (position y r); discriminate || contradiction.
  - destruct (position x l); discriminate || contradiction.
  - apply Nat.eqb_neq in Hx, Hy.
    destruct (position x l), (position y r); simpl; intuition congruence.
Qed.

Local Definition walk_images l r l' r' e d k j f g :=
  forall x y, x <= largest e -> y <= largest d -> same_var l r x y ->
    largest (f x) < k /\ largest (g y) < j /\ same l' r' (f x) (g y).

Local Lemma walk_images_cons l r l' r' e d p q k j f g :
  walk_images l r l' r' e d k j f g ->
  walk_images (p :: l) (q :: r) (k :: l') (j :: r') e d (S k) (S j)
    (fun x => if x =? p then trm_var_f k else f x)
    (fun y => if y =? q then trm_var_f j else g y).
Proof.
  intros H x y Hx Hy Hsame.
  apply same_var_cons in Hsame as [[-> ->]|[Hp [Hq Hsame]]].
  - rewrite !Nat.eqb_refl. simpl. unfold same_var; simpl.
    rewrite !Nat.eqb_refl. auto.
  - apply Nat.eqb_neq in Hp, Hq. rewrite Hp, Hq.
    destruct (H x y Hx Hy Hsame) as [Hk [Hj Hfg]].
    repeat split; try lia.
    exact (@same_insert_fresh (f x) (g y) nil nil l' r' k j eq_refl Hk Hj Hfg).
Qed.

Local Lemma same_walk e :
  forall d l r l' r' k j f g, same l r e d ->
  walk_images l r l' r' e d k j f g ->
  same l' r' (walk k f e) (walk j g d).
Proof.
  induction e; intros d l r l' r' k j f g Hsame Himg; destruct d;
    simpl in *; try contradiction; auto.
  - destruct (Himg _ _ (Nat.le_refl _) (Nat.le_refl _) Hsame) as [_ [_ H]].
    exact H.
  - destruct Hsame. split; [eapply IHe1 | eapply IHe2]; eauto;
      intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
  - destruct Hsame as [? [? ?]]. repeat split.
    + eapply IHe1; eauto. intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
    + eapply IHe2; eauto. intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
    + eapply IHe3; eauto. apply walk_images_cons.
      intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
  - destruct Hsame as [? [? ?]]. repeat split.
    + eapply IHe1; eauto. intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
    + eapply IHe2; eauto. intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
    + eapply IHe3; eauto. apply walk_images_cons.
      intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
  - destruct Hsame. split; [eapply IHe1 | eapply IHe2]; eauto;
      intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
  - eauto.
  - destruct Hsame. split; [eapply IHe1 | eapply IHe2]; eauto;
      intros x y Hx Hy Hxy; apply Himg; auto; simpl; lia.
Qed.

Local Lemma alpha_instantiate p q e d u v :
  same (p :: nil) (q :: nil) e d ->
  alpha u v ->
  alpha (instantiate p e u) (instantiate q d v).
Proof.
  intros Hed Huv. unfold alpha, instantiate.
  eapply same_walk; [exact Hed |].
  intros x y Hx Hy Hxy.
  apply same_var_cons in Hxy as [[-> ->]|[Hp [Hq Hxy]]].
  - rewrite !Nat.eqb_refl. repeat split; try lia. exact Huv.
  - unfold same_var in Hxy; simpl in Hxy; subst y.
    assert (Hp' : (p =? x) = false) by (apply Nat.eqb_neq; congruence).
    assert (Hq' : (q =? x) = false) by (apply Nat.eqb_neq; congruence).
    rewrite Hp', Hq'.
    simpl. repeat split; lia.
Qed.

Local Lemma walk_ext e :
  forall n f g, (forall x, f x = g x) -> walk n f e = walk n g e.
Proof.
  induction e; intros n f g Hfg; simpl; f_equal; auto.
  all: apply IHe3; intro x; destruct (x =? p); auto.
Qed.

Local Lemma erase_walk e :
  forall n f, [#walk n f e#] = walk n (fun x => [#f x#]) [#e#].
Proof.
  induction e; intros n f; simpl;
    try rewrite IHe; try rewrite IHe1; try rewrite IHe2; try rewrite IHe3;
    try reflexivity; f_equal;
    apply walk_ext; intro x; destruct (x =? p); reflexivity.
Qed.

Local Lemma largest_erase e : largest [#e#] <= largest e.
Proof. induction e; simpl; lia. Qed.

Local Lemma erase_instantiate p e u :
  alpha [#instantiate p e u#] (instantiate p [#e#] [#u#]).
Proof.
  unfold alpha, instantiate. rewrite erase_walk.
  eapply same_walk with (l := nil) (r := nil); [apply same_refl |].
  intros x y Hx Hy Hxy. unfold same_var in Hxy; simpl in Hxy; subst y.
  pose proof (largest_erase e).
  pose proof (largest_erase u).
  destruct (p =? x); simpl; repeat split; try lia. apply same_refl.
Qed.

Local Lemma lc_walk e :
  forall n f, (forall x, lc_trm (f x)) -> (lc_trm (walk n f e) <-> lc_trm e).
Proof.
  induction e; intros n f Hf; simpl; try tauto.
  - specialize (Hf x). tauto.
  - rewrite IHe1, IHe2 by exact Hf. tauto.
  - rewrite IHe1, IHe2, IHe3; try exact Hf; try tauto.
    intro x. destruct (x =? p); simpl; auto.
  - rewrite IHe1, IHe2, IHe3; try exact Hf; try tauto.
    intro x. destruct (x =? p); simpl; auto.
  - rewrite IHe1, IHe2 by exact Hf. tauto.
  - apply IHe. exact Hf.
  - rewrite IHe1, IHe2 by exact Hf. tauto.
Qed.

Local Lemma lc_instantiate p e u :
  lc_trm e -> lc_trm u -> lc_trm (instantiate p e u).
Proof.
  intros He Hu. unfold instantiate. rewrite lc_walk; [exact He |].
  intro x. destruct (p =? x); simpl; auto.
Qed.

Local Lemma lc_erase e : lc_trm e -> plain [#e#].
Proof. induction e; simpl in *; intuition. Qed.

Local Lemma lc_same e :
  forall l r e', same l r e e' -> lc_trm e' -> lc_trm e.
Proof.
  induction e; intros l r e' Hsame Hlc; destruct e';
    simpl in *; try contradiction; intuition eauto.
Qed.

Scheme dtyping_ind_mut := Induction for dtyping Sort Prop
  with dwf_ind_mut := Induction for dwf Sort Prop.

Combined Scheme dtyping_dwf_ind from dtyping_ind_mut, dwf_ind_mut.

Local Lemma binds_in_domain x b G : binds x b G -> In x (map fst G).
Proof.
  unfold binds. induction G as [|[y b'] G IH]; simpl; try discriminate.
  destruct (x =? y) eqn:Hxy; auto.
  left. symmetry. now apply Nat.eqb_eq.
Qed.

Local Definition env_includes G H :=
  forall x e A, binds x (bind_sub e A) G ->
    exists e' A', binds x (bind_sub e' A') H /\ alpha e e' /\ alpha A A'.

Local Lemma env_includes_extend G H x e A e' A' :
  env_includes G H -> alpha e e' -> alpha A A' ->
  env_includes (extend G x (bind_sub e A)) (extend H x (bind_sub e' A')).
Proof.
  intros HG He HA y f B. unfold binds; simpl.
  destruct (y =? x) eqn:Heq; intro Hb.
  - inversion Hb; subst. exists e', A'. auto.
  - apply (HG _ _ _ Hb).
Qed.

Local Lemma sub_env_includes G e1 e2 A :
  sub G e1 e2 A ->
  forall H, wf H -> env_includes G H -> sub H e1 e2 A.
Proof.
  induction 1; intros K HK Hinc;
    try solve [eauto using sub].
  - destruct (Hinc _ _ _ H0) as [e' [A' [Hb [_ HA]]]].
    eapply sub_alpha with (c1 := A'); [apply alpha_refl | apply alpha_refl | exact HA |].
    eauto using sub_var_refl.
  - destruct (Hinc _ _ _ H) as [e' [A' [Hb [He HA]]]].
    eapply sub_alpha with (c1 := A'); [apply alpha_refl | apply alpha_refl | exact HA |].
    eapply sub_var_trans; [exact Hb |].
    eapply sub_alpha with (a1 := e1) (c1 := A);
      [now apply alpha_sym | apply alpha_refl | now apply alpha_sym |].
    auto.
  - eapply sub_abs with (L := L ++ map fst K); eauto.
    all: intros x Hx; rewrite in_app_iff in Hx;
      assert (HL : ~ In x L) by tauto; assert (HKx : fresh x K) by (unfold fresh; tauto).
    all: first [apply H2 | apply H4]; auto.
    all: eauto using wf_cons, env_includes_extend, alpha_refl.
  - eapply sub_prod with (L := L ++ map fst K); eauto.
    all: intros x Hx; rewrite in_app_iff in Hx;
      assert (HL : ~ In x L) by tauto; assert (HKx : fresh x K) by (unfold fresh; tauto).
    + apply H3; try exact HL.
      * apply wf_cons; auto. eapply sub_sub; [apply IHsub2 | apply IHsub1]; auto.
      * eauto using env_includes_extend, alpha_refl.
    + apply H5; try exact HL.
      * apply wf_cons; auto. eapply unified_left_refl. apply IHsub1; auto.
      * eauto using env_includes_extend, alpha_refl.
Qed.

Local Lemma erase_idempotent e : [#[#e#]#] = [#e#].
Proof. induction e; simpl; congruence. Qed.

Local Lemma binds_erase G x e A :
  binds x (bind_sub e A) G ->
  binds x (bind_sub [#e#] [#A#]) {#G#}.
Proof.
  unfold binds. induction G as [|[y [f B]] G IH]; simpl; try discriminate.
  destruct (x =? y); auto. intro H. now inversion H.
Qed.

Local Lemma map_erase_domain G : map fst {#G#} = map fst G.
Proof. induction G as [|[x b] G IH]; simpl; congruence. Qed.

Local Lemma ok_erase G : ok G -> ok {#G#}.
Proof. unfold ok; now rewrite map_erase_domain. Qed.

Local Lemma dsub_erase G e1 e2 :
  dsub G e1 e2 -> dsub {#G#} [#e1#] [#e2#].
Proof.
  induction 1; simpl in *;
    try solve [eauto using dsub, binds_erase, ok_erase, alpha_erase, plain_lc, lc_erase].
  - eapply dsub_lam with (L := L); auto using ok_erase.
    intros x Hx. specialize (H1 x Hx). simpl in H1.
    rewrite !erase_idempotent in H1.
    eapply dsub_alpha.
    + exact (alpha_sym (erase_instantiate p e1 (trm_var_f x))).
    + exact (alpha_sym (erase_instantiate p e2 (trm_var_f x))).
    + now rewrite !erase_idempotent.
  - eapply dsub_pi with (L := L); auto.
    intros x Hx. specialize (H1 x Hx). simpl in H1.
    rewrite !erase_idempotent in H1.
    eapply dsub_alpha.
    + exact (alpha_sym (erase_instantiate p B (trm_var_f x))).
    + exact (alpha_sym (erase_instantiate p D (trm_var_f x))).
    + now rewrite !erase_idempotent.
Qed.

Local Lemma env_includes_fresh G x b : fresh x G -> env_includes G (extend G x b).
Proof.
  intros Hfresh y e A Hbind.
  exists e, A. repeat split; try apply alpha_refl.
  unfold binds. simpl. destruct (y =? x) eqn:Heq; auto.
  apply Nat.eqb_eq in Heq. subst y.
  exfalso. apply Hfresh. eauto using binds_in_domain.
Qed.

Local Lemma unified_bound_typing G x e A :
  wf G -> binds x (bind_sub e A) G ->
  sub G e e A /\ sub G A A trm_star.
Proof.
  revert x e A. induction G as [|[y [f B]] G IH]; intros x e A HG HB.
  - discriminate.
  - inversion HG; subst.
    unfold binds in HB; simpl in HB.
    destruct (x =? y) eqn:Heq.
    + inversion HB; subst. split; eapply sub_env_includes;
        eauto using env_includes_fresh.
    + assert (wf G) by eauto using unified_wf.
      destruct (IH _ _ _ H HB).
      split; eapply sub_env_includes; eauto using env_includes_fresh.
Qed.

Local Definition bound_includes G H :=
  forall x e A, binds x (bind_sub e A) G ->
    exists e' A', binds x (bind_sub e' A') H /\ alpha e e'.

Local Lemma bound_includes_extend G H x e A e' A' :
  bound_includes G H -> alpha e e' ->
  bound_includes (extend G x (bind_sub e A)) (extend H x (bind_sub e' A')).
Proof.
  intros HG He y f B. unfold binds; simpl.
  destruct (y =? x); intro Hb.
  - inversion Hb; subst. exists e', A'. auto.
  - apply (HG _ _ _ Hb).
Qed.

Local Lemma dsub_bound_includes G e1 e2 :
  dsub G e1 e2 ->
  forall H, ok H -> bound_includes G H -> dsub H e1 e2.
Proof.
  induction 1; intros K HK Hinc; try solve [eauto using dsub].
  - destruct (Hinc _ _ _ H0) as [e' [A' [Hb _]]].
    eauto using dsub_var_refl.
  - destruct (Hinc _ _ _ H) as [e' [A' [Hb He]]].
    eapply dsub_var_trans; [exact Hb |].
    apply (@dsub_alpha K e' e2 e1 e2); eauto using alpha_sym, alpha_refl.
  - eapply dsub_lam with (L := L ++ map fst K); auto.
    intros x Hx. rewrite in_app_iff in Hx.
    apply H1; try tauto.
    + constructor; tauto.
    + eauto using bound_includes_extend, alpha_refl.
  - eapply dsub_pi with (L := L ++ map fst K); auto.
    intros x Hx. rewrite in_app_iff in Hx.
    apply H1; try tauto.
    + constructor; tauto.
    + eauto using bound_includes_extend, alpha_refl.
Qed.

Local Lemma dsub_env_includes G e1 e2 :
  dsub G e1 e2 ->
  forall H, ok H -> env_includes G H -> dsub H e1 e2.
Proof.
  intros Hd K HK Hinc. eapply dsub_bound_includes; [exact Hd | exact HK |].
  intros x e A Hb. destruct (Hinc _ _ _ Hb) as [f [B [Hb' [He _]]]].
  exists f, B. auto.
Qed.

Local Lemma dwf_ok G : dwf G -> ok G.
Proof.
  assert (H :
    (forall d G e A, dtyping d G e A -> ok G) /\
    (forall G, dwf G -> ok G)).
  { apply dtyping_dwf_ind; intros; auto.
    - constructor.
    - constructor; auto. }
  apply H.
Qed.

Local Lemma dtyping_env_includes d G e A :
  dtyping d G e A ->
  forall H, dwf H -> env_includes G H -> dtyping d H e A.
Proof.
  induction 1; intros K HK Hinc;
    try solve [eauto using dtyping, dsub_env_includes, dwf_ok].
  - destruct (Hinc _ _ _ H0) as [e' [A' [Hb [_ HA]]]].
    eapply dtyping_alpha with (b1 := A'); eauto using dtyping, alpha_refl.
  - eapply dtyping_lam with (L := L ++ map fst K); auto.
    intros x Hx. rewrite in_app_iff in Hx.
    apply H2; try tauto.
    + eapply dwf_cons; eauto using alpha_refl, dwf.
      unfold fresh. tauto.
    + eauto using env_includes_extend, alpha_refl.
  - eapply dtyping_app; [apply IHdtyping1 | | apply IHdtyping2]; auto.
    eapply dsub_env_includes; eauto using dwf_ok.
  - eapply dtyping_pi with (L := L ++ map fst K); auto.
    intros x Hx. rewrite in_app_iff in Hx.
    apply H2; try tauto.
    + eapply dwf_cons; eauto using alpha_refl, dwf.
      unfold fresh. tauto.
    + eauto using env_includes_extend, alpha_refl.
  - eapply dtyping_sub; [apply IHdtyping1 | | apply IHdtyping2]; auto.
    eapply dsub_env_includes; eauto using dwf_ok.
Qed.

Local Lemma same_var_cons_keep l r p q x y :
  x <> p -> y <> q -> same_var l r x y ->
  same_var (p :: l) (q :: r) x y.
Proof.
  intros Hx Hy H. apply Nat.eqb_neq in Hx, Hy.
  unfold same_var in *. simpl. rewrite Hx, Hy.
  destruct (position x l), (position y r); simpl; congruence.
Qed.

Local Lemma walk_rename_same e :
  forall n f l r,
    (forall x, x <= largest e -> f x < n /\ same_var l r (f x) x) ->
    same l r (walk n (fun x => trm_var_f (f x)) e) e.
Proof.
  induction e; intros n f l r H; simpl in *; auto.
  - apply H. lia.
  - split; [apply IHe1 | apply IHe2]; intros x Hx; apply H; lia.
  - repeat split.
    + apply IHe1. intros x Hx; apply H; lia.
    + apply IHe2. intros x Hx; apply H; lia.
    + replace (walk (S n) _ e3) with
          (walk (S n) (fun x => trm_var_f (if x =? p then n else f x)) e3).
      * apply IHe3. intros x Hx. destruct (x =? p) eqn:Hp.
        -- split; try lia. unfold same_var; simpl.
           now rewrite !Nat.eqb_refl, Hp.
        -- destruct (H x) as [Hn Hsame]; try lia.
           split; [lia |]. apply same_var_cons_keep; auto.
           ++ lia.
           ++ now apply Nat.eqb_neq.
      * apply walk_ext. intro x. now destruct (x =? p).
  - repeat split.
    + apply IHe1. intros x Hx; apply H; lia.
    + apply IHe2. intros x Hx; apply H; lia.
    + replace (walk (S n) _ e3) with
          (walk (S n) (fun x => trm_var_f (if x =? p then n else f x)) e3).
      * apply IHe3. intros x Hx. destruct (x =? p) eqn:Hp.
        -- split; try lia. unfold same_var; simpl.
           now rewrite !Nat.eqb_refl, Hp.
        -- destruct (H x) as [Hn Hsame]; try lia.
           split; [lia |]. apply same_var_cons_keep; auto.
           ++ lia.
           ++ now apply Nat.eqb_neq.
      * apply walk_ext. intro x. now destruct (x =? p).
  - split; [apply IHe1 | apply IHe2]; intros x Hx; apply H; lia.
  - split; [apply IHe1 | apply IHe2]; intros x Hx; apply H; lia.
Qed.

Local Lemma same_rebind p e x :
  largest e < x -> same (x :: nil) (p :: nil) (instantiate p e (trm_var_f x)) e.
Proof.
  intro Hx. unfold instantiate.
  replace (walk _ _ e) with
    (walk (S (Nat.max p (Nat.max (largest e) x)))
      (fun y => trm_var_f (if p =? y then x else y)) e).
  - apply walk_rename_same. intros y Hy. destruct (p =? y) eqn:Hp.
    + apply Nat.eqb_eq in Hp; subst y.
      split; try lia. unfold same_var; simpl. now rewrite !Nat.eqb_refl.
    + apply Nat.eqb_neq in Hp.
      assert (H1 : (y =? x) = false) by (apply Nat.eqb_neq; lia).
      assert (H2 : (y =? p) = false) by (apply Nat.eqb_neq; congruence).
      split; try lia. unfold same_var; simpl. now rewrite H1, H2.
  - apply walk_ext. intro y. now destruct (p =? y).
Qed.

Local Lemma dsub_ok G e1 e2 : dsub G e1 e2 -> ok G.
Proof. induction 1; auto. Qed.

(* Invert the structural rules after alpha conversion. Binder names may differ across the two terms. *)
Inductive dsub_frame (G : env) : trm -> trm -> Prop :=
  | frame_star : dsub_frame G trm_star trm_star
  | frame_var : forall x, dsub_frame G (trm_var_f x) (trm_var_f x)
  | frame_bound : forall x e A f,
      binds x (bind_sub e A) G -> dsub G e f ->
      dsub_frame G (trm_var_f x) f
  | frame_top : forall e, lc_trm e -> dsub_frame G e trm_top
  | frame_lam : forall p q e f A B M N L,
      alpha e f -> alpha A B ->
      (forall x, ~ In x L ->
        dsub (extend G x (bind_sub [#e#] [#A#]))
          (instantiate p M (trm_var_f x)) (instantiate q N (trm_var_f x))) ->
      dsub_frame G (trm_abs p e A M) (trm_abs q f B N)
  | frame_app : forall e f X Y,
      alpha X Y -> dsub G e f -> dsub_frame G (trm_app e X) (trm_app f Y)
  | frame_pi : forall p q e f A B C D L,
      alpha e f -> dsub G C A ->
      (forall x, ~ In x L ->
        dsub (extend G x (bind_sub [#e#] [#C#]))
          (instantiate p B (trm_var_f x)) (instantiate q D (trm_var_f x))) ->
      dsub_frame G (trm_prod p e A B) (trm_prod q f C D)
  | frame_up : forall A B e f,
      alpha A B -> dsub G e f ->
      dsub_frame G (trm_castup A e) (trm_castup B f)
  | frame_down : forall e f, dsub G e f ->
      dsub_frame G (trm_castdn e) (trm_castdn f).

Local Lemma bound_includes_refl G : bound_includes G G.
Proof. intros x e A H. eauto using alpha_refl. Qed.

Local Lemma dsub_frame_alpha G a b :
  dsub_frame G a b ->
  forall a' b', alpha a' a -> alpha b' b -> dsub_frame G a' b'.
Proof.
  induction 1; intros a' b' Ha Hb.
  - destruct a', b'; inversion Ha; inversion Hb. constructor.
  - destruct a', b'; inversion Ha; inversion Hb; subst. constructor.
  - destruct a'; inversion Ha; subst. eapply frame_bound; eauto using dsub_alpha, alpha_refl.
  - destruct b'; inversion Hb. apply frame_top. eapply lc_same; eauto.
  - destruct a', b'; simpl in Ha, Hb; try contradiction.
    destruct Ha as [He' [HA' HM]], Hb as [Hf' [HB' HN]].
    eapply frame_lam with (L := L ++ map fst G).
    + eauto using alpha_trans, alpha_sym.
    + eauto using alpha_trans, alpha_sym.
    + intros x Hx. rewrite in_app_iff in Hx.
      assert (HL : ~ In x L) by tauto. specialize (H1 x HL).
      eapply dsub_alpha; try (eapply alpha_instantiate; [eassumption | apply alpha_refl]).
      eapply dsub_bound_includes; [exact H1 | |].
      * constructor; try tauto. pose proof (dsub_ok H1) as Hok. inversion Hok; assumption.
      * apply bound_includes_extend; [apply bound_includes_refl |].
        eauto using alpha_sym, alpha_erase.
  - destruct a', b'; simpl in Ha, Hb; try contradiction.
    destruct Ha as [He' HX'], Hb as [Hf' HY'].
    apply frame_app.
    + eauto using alpha_trans, alpha_sym.
    + eauto using dsub_alpha.
  - destruct a', b'; simpl in Ha, Hb; try contradiction.
    destruct Ha as [He' [HA' HB]], Hb as [Hf' [HC' HD]].
    eapply frame_pi with (L := L ++ map fst G).
    + eauto using alpha_trans, alpha_sym.
    + eauto using dsub_alpha.
    + intros x Hx. rewrite in_app_iff in Hx.
      assert (HL : ~ In x L) by tauto. specialize (H1 x HL).
      eapply dsub_alpha; try (eapply alpha_instantiate; [eassumption | apply alpha_refl]).
      eapply dsub_bound_includes; [exact H1 | |].
      * constructor; try tauto. pose proof (dsub_ok H1) as Hok. inversion Hok; assumption.
      * apply bound_includes_extend; [apply bound_includes_refl |].
        eauto using alpha_sym, alpha_erase.
  - destruct a', b'; simpl in Ha, Hb; try contradiction.
    destruct Ha as [HA' He'], Hb as [HB' Hf'].
    apply frame_up; eauto using alpha_trans, alpha_sym, dsub_alpha.
  - destruct a', b'; simpl in Ha, Hb; try contradiction.
    apply frame_down. eauto using dsub_alpha.
Qed.

Local Lemma dsub_to_frame G a b : dsub G a b -> dsub_frame G a b.
Proof.
  induction 1; eauto using dsub_frame, dsub_frame_alpha, alpha_refl.
Qed.

Local Lemma dsub_lam_alpha G p q L e f A B M N :
  ok G -> alpha e f -> alpha A B ->
  (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e#] [#A#]))
    (instantiate p M (trm_var_f x)) (instantiate q N (trm_var_f x))) ->
  dsub G (trm_abs p e A M) (trm_abs q f B N).
Proof.
  intros HG Hef HAB Hbody.
  pose (r := S (Nat.max (largest M) (largest N))).
  assert (HM : same (r :: nil) (p :: nil) (instantiate p M (trm_var_f r)) M).
  { apply same_rebind. unfold r; lia. }
  assert (HN : same (r :: nil) (q :: nil) (instantiate q N (trm_var_f r)) N).
  { apply same_rebind. unfold r; lia. }
  eapply dsub_alpha with
    (a1 := trm_abs r e A (instantiate p M (trm_var_f r)))
    (b1 := trm_abs r e A (instantiate q N (trm_var_f r))).
  - simpl. repeat split; eauto using same_refl, same_sym.
  - simpl. repeat split; apply same_sym; assumption.
  - eapply dsub_lam with (L := L); auto.
    intros x Hx. eapply dsub_alpha.
    + eapply alpha_instantiate; [exact HM | apply alpha_refl].
    + eapply alpha_instantiate; [exact HN | apply alpha_refl].
    + auto.
Qed.

Local Lemma dsub_pi_alpha G p q L e f A B C D :
  alpha e f -> dsub G C A ->
  (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e#] [#C#]))
    (instantiate p B (trm_var_f x)) (instantiate q D (trm_var_f x))) ->
  dsub G (trm_prod p e A B) (trm_prod q f C D).
Proof.
  intros Hef Hdom Hbody.
  pose (r := S (Nat.max (largest B) (largest D))).
  assert (HB : same (r :: nil) (p :: nil) (instantiate p B (trm_var_f r)) B).
  { apply same_rebind. unfold r; lia. }
  assert (HD : same (r :: nil) (q :: nil) (instantiate q D (trm_var_f r)) D).
  { apply same_rebind. unfold r; lia. }
  eapply dsub_alpha with
    (a1 := trm_prod r e A (instantiate p B (trm_var_f r)))
    (b1 := trm_prod r e C (instantiate q D (trm_var_f r))).
  - simpl. repeat split; eauto using same_refl, same_sym.
  - simpl. repeat split; eauto using same_refl, same_sym.
  - eapply dsub_pi with (L := L); auto.
    intros x Hx. eapply dsub_alpha.
    + eapply alpha_instantiate; [exact HB | apply alpha_refl].
    + eapply alpha_instantiate; [exact HD | apply alpha_refl].
    + auto.
Qed.

Local Fixpoint term_size e :=
  match e with
  | trm_star | trm_top | trm_dangling _ | trm_var_f _ => 1
  | trm_app a b | trm_castup a b | trm_anno a b => S (term_size a + term_size b)
  | trm_abs _ a b c | trm_prod _ a b c => S (term_size a + term_size b + term_size c)
  | trm_castdn a => S (term_size a)
  end.

Local Lemma same_size e : forall d l r, same l r e d -> term_size e = term_size d.
Proof.
  induction e; intros d l r H; destruct d; simpl in *;
    try contradiction; try reflexivity; intuition eauto;
    f_equal; try solve [eauto]; f_equal; try solve [eauto]; f_equal; eauto.
Qed.

Local Lemma walk_size e :
  forall n f, (forall x, term_size (f x) = 1) ->
  term_size (walk n f e) = term_size e.
Proof.
  induction e; intros n f H; simpl; auto.
  all: try solve [rewrite IHe1, IHe2 by exact H; reflexivity].
  all: rewrite IHe1, IHe2, IHe3; auto.
  all: intro x; destruct (x =? p); simpl; auto.
Qed.

Local Lemma instantiate_var_size p e x :
  term_size (instantiate p e (trm_var_f x)) = term_size e.
Proof.
  unfold instantiate. apply walk_size.
  intro y. now destruct (p =? y).
Qed.

From Stdlib Require Import Wf_nat.

Local Lemma dsub_trans_plain G a b c :
  plain_env G -> plain a -> plain b -> plain c ->
  dsub G a b -> dsub G b c -> dsub G a c.
Proof.
  cut (forall n G a b c, term_size b = n ->
    plain_env G -> plain a -> plain b -> plain c ->
    dsub G a b -> dsub G b c -> dsub G a c).
  { intros H. apply H with (n := term_size b); reflexivity. }
  clear G a b c.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros G a b c Hsize HE Ha Hb Hc Hab.
  revert c Hc Hsize HE Ha Hb.
  induction Hab; intros target Htarget Hsize HE Hleft Hmid Hright;
    try solve [exact Hright].
  - eapply dsub_var_trans; [exact H |].
    destruct (HE _ _ _ H) as [He _]. auto.
  - pose proof (dsub_to_frame Hright) as Hframe.
    inversion Hframe; subst. eauto using dsub_top, dsub_ok, plain_lc.
  - pose proof (dsub_to_frame Hright) as Hframe.
    inversion Hframe; subst; try solve [eauto using dsub_top, dsub_ok, plain_lc].
    simpl in Hleft, Hmid, Htarget.
    eapply dsub_lam_alpha with (L := L ++ L0); eauto.
    intros x Hx. rewrite in_app_iff in Hx.
    eapply IH with (m := term_size e2) (b := instantiate p e2 (trm_var_f x)).
    + simpl. lia.
    + apply instantiate_var_size.
    + apply plain_env_extend; intuition eauto using plain_lc, lc_erase.
    + apply plain_instantiate; simpl; tauto.
    + apply plain_instantiate; simpl; tauto.
    + apply plain_instantiate; simpl; tauto.
    + apply H0. tauto.
    + apply H9. tauto.
  - pose proof (dsub_to_frame Hright) as Hframe.
    inversion Hframe; subst; try solve [eauto using dsub_top, dsub_ok, plain_lc].
    lazymatch goal with
    | |- dsub _ _ (trm_app ?f _) =>
      eapply dsub_alpha with (a1 := trm_app e1 A) (b1 := trm_app f A)
    end.
    + apply alpha_refl.
    + simpl. split; auto using same_refl, same_sym.
    + apply dsub_app; auto.
      eapply IH with (m := term_size e2) (b := e2); simpl in *; eauto; try tauto; lia.
  - pose proof (dsub_to_frame Hright) as Hframe.
    inversion Hframe; subst; try solve [eauto using dsub_top, dsub_ok, plain_lc].
    simpl in Hleft, Hmid, Htarget.
    eapply dsub_pi_alpha with (L := L ++ L0 ++ map fst G); eauto.
    + eapply IH with (m := term_size C) (b := C); simpl in *; eauto; try tauto; lia.
    + intros x Hx. repeat rewrite in_app_iff in Hx.
      eapply IH with (m := term_size D) (b := instantiate p D (trm_var_f x)).
      * simpl. lia.
      * apply instantiate_var_size.
      * apply plain_env_extend; intuition eauto using plain_lc, lc_erase.
      * apply plain_instantiate; simpl; tauto.
      * apply plain_instantiate; simpl; tauto.
      * apply plain_instantiate; simpl; tauto.
      * eapply dsub_bound_includes; [apply H; tauto | |].
        { constructor; [tauto | exact (dsub_ok Hab)]. }
        apply bound_includes_extend; auto using bound_includes_refl, alpha_refl.
      * apply H8. tauto.
  - pose proof (dsub_to_frame Hright) as Hframe.
    inversion Hframe; subst; try solve [eauto using dsub_top, dsub_ok, plain_lc].
    lazymatch goal with
    | |- dsub _ _ (trm_castup _ ?f) =>
      eapply dsub_alpha with (a1 := trm_castup A e1) (b1 := trm_castup A f)
    end.
    + apply alpha_refl.
    + simpl. split; auto using same_refl, same_sym.
    + apply dsub_castup; auto.
      eapply IH with (m := term_size e2) (b := e2); simpl in *; eauto; try tauto; lia.
  - pose proof (dsub_to_frame Hright) as Hframe.
    inversion Hframe; subst; try solve [eauto using dsub_top, dsub_ok, plain_lc].
    apply dsub_castdn.
    eapply IH with (m := term_size e2) (b := e2); simpl in *; eauto; try tauto; lia.
  - eapply dsub_alpha with (a1 := a1) (b1 := target); auto using alpha_refl.
    apply IHHab; auto.
    + rewrite <- Hsize. symmetry. eapply same_size; eassumption.
    + eapply plain_same; [exact (alpha_sym H) | exact Hleft].
    + eapply plain_same; [exact (alpha_sym H0) | exact Hmid].
    + exact (@dsub_alpha G b1 target b target (alpha_sym H0) (alpha_refl target) Hright).
Qed.

(* Encode bound names by odd indices and keep the original dangling indices distinct. *)
Local Definition encode_bound i := trm_dangling (2 * i + 1).

Local Fixpoint canonical l e :=
  match e with
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_dangling i => trm_dangling (2 * i)
  | trm_var_f x =>
      match position x l with Some i => encode_bound i | None => trm_var_f x end
  | trm_app a b => trm_app (canonical l a) (canonical l b)
  | trm_abs p a b c => trm_abs 0 (canonical l a) (canonical l b) (canonical (p :: l) c)
  | trm_prod p a b c => trm_prod 0 (canonical l a) (canonical l b) (canonical (p :: l) c)
  | trm_castup a b => trm_castup (canonical l a) (canonical l b)
  | trm_castdn a => trm_castdn (canonical l a)
  | trm_anno a b => trm_anno (canonical l a) (canonical l b)
  end.

Local Lemma canonical_same e :
  forall d l r, canonical l e = canonical r d <-> same l r e d.
Proof.
  induction e; intros d l r; destruct d; simpl;
    try (unfold encode_bound; discriminate).
  all: try solve [intuition congruence].
  all: try solve [unfold same_var, encode_bound; destruct (position x l), (position x0 r);
                   simpl; intuition (try congruence); lia].
  all: try solve [destruct (position x l); unfold encode_bound; split;
                  intro H; try contradiction; try discriminate; inversion H; lia].
  all: try solve [destruct (position x r); unfold encode_bound; split;
                  intro H; try contradiction; try discriminate; inversion H; lia].
  all: try solve [destruct (position x l); split; [discriminate | contradiction]].
  all: try solve [destruct (position x r); split; [discriminate | contradiction]].
  all: try rewrite <- IHe.
  all: try rewrite <- IHe1; try rewrite <- IHe2; try rewrite <- IHe3.
  all: try solve [split; intro H; inversion H; f_equal; lia].
  all: try solve [split; [intro H; inversion H; auto | intuition congruence]].
  unfold same_var, encode_bound. destruct (position x l), (position x0 r);
    split; intro H; try contradiction; inversion H; try reflexivity; try lia.
Qed.

Local Lemma position_none x l : position x l = None <-> ~ In x l.
Proof.
  induction l as [|y l IH]; simpl; [tauto |].
  destruct (x =? y) eqn:Hxy.
  - apply Nat.eqb_eq in Hxy. subst y. intuition discriminate.
  - apply Nat.eqb_neq in Hxy. destruct (position x l); simpl in *; intuition congruence.
Qed.

Local Lemma position_some_in x l i : position x l = Some i -> In x l.
Proof.
  intro H. destruct (in_dec Nat.eq_dec x l); auto.
  apply position_none in n. congruence.
Qed.

Local Fixpoint term_names e :=
  match e with
  | trm_star | trm_top | trm_dangling _ => nil
  | trm_var_f x => x :: nil
  | trm_app a b | trm_castup a b | trm_anno a b => term_names a ++ term_names b
  | trm_abs p a b c | trm_prod p a b c =>
      p :: term_names a ++ term_names b ++ term_names c
  | trm_castdn a => term_names a
  end.

Local Lemma term_name_bound e x : In x (term_names e) -> x <= largest e.
Proof.
  induction e; simpl; repeat rewrite in_app_iff; intuition (subst; auto; lia).
Qed.

Local Lemma canonical_fresh_suffix e :
  forall l r, (forall x, In x (term_names e) -> ~ In x r) ->
  canonical (l ++ r) e = canonical l e.
Proof.
  induction e; intros l r H; simpl in *; try reflexivity.
  - rewrite position_app. specialize (H x (or_introl eq_refl)).
    apply position_none in H. rewrite H. now destruct (position x l).
  - rewrite IHe1, IHe2; try reflexivity;
      intros x Hx; apply H; apply in_app_iff; auto.
  - rewrite app_comm_cons, IHe1, IHe2, (IHe3 (p :: l)); try reflexivity;
      intros x Hx; apply H; right; repeat rewrite in_app_iff; auto.
  - rewrite app_comm_cons, IHe1, IHe2, (IHe3 (p :: l)); try reflexivity;
      intros x Hx; apply H; right; repeat rewrite in_app_iff; auto.
  - rewrite IHe1, IHe2; try reflexivity;
      intros x Hx; apply H; apply in_app_iff; auto.
  - now rewrite IHe.
  - rewrite IHe1, IHe2; try reflexivity;
      intros x Hx; apply H; apply in_app_iff; auto.
Qed.

Local Fixpoint map_free g e :=
  match e with
  | trm_var_f x => g x
  | trm_app a b => trm_app (map_free g a) (map_free g b)
  | trm_abs p a b c => trm_abs p (map_free g a) (map_free g b) (map_free g c)
  | trm_prod p a b c => trm_prod p (map_free g a) (map_free g b) (map_free g c)
  | trm_castup a b => trm_castup (map_free g a) (map_free g b)
  | trm_castdn a => trm_castdn (map_free g a)
  | trm_anno a b => trm_anno (map_free g a) (map_free g b)
  | _ => e
  end.

Local Definition canonical_images l r n f g e :=
  forall x, x <= largest e ->
    match position x l with
    | Some i => exists y, f x = trm_var_f y /\ position y r = Some i /\ y < n
    | None =>
        largest (f x) < n /\
        (forall y, In y (term_names (f x)) -> ~ In y r) /\
        canonical nil (f x) = g x
    end.

Local Lemma canonical_images_extend l r n f g e p :
  canonical_images l r n f g e ->
  canonical_images (p :: l) (n :: r) (S n)
    (fun x => if x =? p then trm_var_f n else f x) g e.
Proof.
  intros H x Hx. simpl.
  destruct (x =? p) eqn:Hp.
  - exists n. rewrite Nat.eqb_refl. intuition lia.
  - specialize (H x Hx).
    destruct (position x l) as [i|] eqn:Hi; simpl.
    + destruct H as [y [Hy [Hpos Hn]]]. exists y.
      assert (Hy' : (y =? n) = false) by (apply Nat.eqb_neq; lia).
      rewrite Hy', Hpos. intuition lia.
    + destruct H as [Hn [Hr' Hg]].
      split; [lia |]. split; auto.
      intros y Hy [-> | Hin].
      * pose proof (term_name_bound (f x) y Hy). lia.
      * exact (Hr' y Hy Hin).
Qed.

Local Lemma canonical_walk e :
  forall l r n f g,
    canonical_images l r n f g e ->
    canonical r (walk n f e) = map_free g (canonical l e).
Proof.
  induction e; intros l r n f g H; simpl; auto.
  - specialize (H x (Nat.le_refl x)). destruct (position x l).
    + destruct H as [y [-> [Hpos _]]]. simpl. now rewrite Hpos.
    + destruct H as [_ [Hfresh Hg]]. simpl. rewrite <- Hg.
      exact (canonical_fresh_suffix (f x) nil r Hfresh).
  - rewrite (IHe1 l r n f g), (IHe2 l r n f g); auto; intros x Hx; apply H; simpl; lia.
  - rewrite (IHe1 l r n f g), (IHe2 l r n f g), (IHe3 (p :: l) (n :: r) (S n) _ g);
      auto; try reflexivity.
    + apply canonical_images_extend; auto. intros x Hx; apply H; simpl; lia.
    + intros x Hx; apply H; simpl; lia.
    + intros x Hx; apply H; simpl; lia.
  - rewrite (IHe1 l r n f g), (IHe2 l r n f g), (IHe3 (p :: l) (n :: r) (S n) _ g);
      auto; try reflexivity.
    + apply canonical_images_extend; auto. intros x Hx; apply H; simpl; lia.
    + intros x Hx; apply H; simpl; lia.
    + intros x Hx; apply H; simpl; lia.
  - rewrite (IHe1 l r n f g), (IHe2 l r n f g); auto; intros x Hx; apply H; simpl; lia.
  - f_equal. apply IHe; auto.
  - rewrite (IHe1 l r n f g), (IHe2 l r n f g); auto; intros x Hx; apply H; simpl; lia.
Qed.

Local Lemma canonical_substitute l x e u :
  (forall y, In y l -> y <> x /\ ~ In y (term_names u)) ->
  canonical l (instantiate x e u) =
    map_free (fun y => if x =? y then canonical nil u else trm_var_f y) (canonical l e).
Proof.
  intros H. unfold instantiate. apply canonical_walk.
  intros y Hy. destruct (position y l) as [i|] eqn:Hpos.
    + assert (Hin : In y l) by eauto using position_some_in.
      destruct (H _ Hin) as [Hneq _].
      assert (Heq : (x =? y) = false) by (apply Nat.eqb_neq; congruence).
      exists y. rewrite Heq. intuition lia.
    + destruct (x =? y) eqn:Heq; cbn.
      * split; try lia. split; auto. intros z Hz Hin.
        exact ((proj2 (H z Hin)) Hz).
      * split; try lia. split; auto. intros z [<- | []].
        now apply position_none in Hpos.
Qed.

Local Fixpoint open_code d u e :=
  match e with
  | trm_dangling i => if i =? (2 * d + 1) then u else e
  | trm_app a b => trm_app (open_code d u a) (open_code d u b)
  | trm_abs p a b c =>
      trm_abs p (open_code d u a) (open_code d u b) (open_code (S d) u c)
  | trm_prod p a b c =>
      trm_prod p (open_code d u a) (open_code d u b) (open_code (S d) u c)
  | trm_castup a b => trm_castup (open_code d u a) (open_code d u b)
  | trm_castdn a => trm_castdn (open_code d u a)
  | trm_anno a b => trm_anno (open_code d u a) (open_code d u b)
  | _ => e
  end.

Local Lemma canonical_open_map e :
  forall l p u,
    open_code (length l) u (canonical (l ++ p :: nil) e) =
    map_free (fun x => if p =? x then u else trm_var_f x) (canonical l e).
Proof.
  induction e; intros l q u; simpl; auto.
  - destruct (_ =? _) eqn:Heq; auto. apply Nat.eqb_eq in Heq. lia.
  - rewrite position_app. destruct (position x l) eqn:Hpos.
    + pose proof (@position_lt x l _ Hpos).
      unfold encode_bound. cbn [open_code map_free].
      destruct (_ =? _) eqn:Heq; auto. apply Nat.eqb_eq in Heq. lia.
    + simpl. rewrite Nat.eqb_sym. destruct (q =? x); simpl.
      * unfold encode_bound. simpl.
        destruct (_ =? _) eqn:Heq; auto. apply Nat.eqb_neq in Heq. lia.
      * now destruct (position x nil).
  - now rewrite IHe1, IHe2.
  - change (S (length l)) with (length (p :: l)).
    now rewrite app_comm_cons, IHe1, IHe2, IHe3.
  - change (S (length l)) with (length (p :: l)).
    now rewrite app_comm_cons, IHe1, IHe2, IHe3.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe.
  - now rewrite IHe1, IHe2.
Qed.

Local Lemma canonical_open p B u :
  canonical nil (instantiate p B u) =
  open_code 0 (canonical nil u) (canonical (p :: nil) B).
Proof.
  rewrite canonical_substitute; simpl; try tauto.
  symmetry. exact (canonical_open_map B nil p (canonical nil u)).
Qed.

Local Lemma canonical_closed e :
  forall l d u, length l <= d -> open_code d u (canonical l e) = canonical l e.
Proof.
  induction e; intros l d u Hl; simpl; auto.
  - destruct (_ =? _) eqn:Heq; auto. apply Nat.eqb_eq in Heq. lia.
  - destruct (position x l) eqn:Hpos; auto.
    pose proof (@position_lt x l _ Hpos).
    unfold encode_bound. cbn [open_code].
    destruct (_ =? _) eqn:Heq; auto. apply Nat.eqb_eq in Heq. lia.
  - now rewrite IHe1, IHe2.
  - rewrite IHe1, IHe2, IHe3; auto; simpl; lia.
  - rewrite IHe1, IHe2, IHe3; auto; simpl; lia.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe.
  - now rewrite IHe1, IHe2.
Qed.

Local Lemma open_code_map_free e :
  forall g d u, (forall x i v, open_code i v (g x) = g x) ->
    open_code d (map_free g u) (map_free g e) = map_free g (open_code d u e).
Proof.
  induction e; intros g d u Hg; simpl; auto.
  - destruct (_ =? _); reflexivity.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2, IHe3.
  - now rewrite IHe1, IHe2, IHe3.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe.
  - now rewrite IHe1, IHe2.
Qed.

Local Lemma canonical_substitute_body x u p M y :
  x <> y -> largest M < y -> largest u < y ->
  canonical (y :: nil) (instantiate x (instantiate p M (trm_var_f y)) u) =
    map_free (fun z => if x =? z then canonical nil u else trm_var_f z) (canonical (p :: nil) M).
Proof.
  intros Hxy HM Hu.
  rewrite canonical_substitute.
  - assert (Hr : canonical (y :: nil) (instantiate p M (trm_var_f y)) = canonical (p :: nil) M).
    { apply canonical_same. now apply same_rebind. }
    now rewrite Hr.
  - intros z [<- | []]. split; [congruence |].
    intro H. pose proof (term_name_bound u y H). lia.
Qed.

Local Lemma instantiate_substitute x u p M y v :
  x <> y -> largest M < y -> largest u < y ->
  alpha (instantiate x (instantiate p M v) u)
    (instantiate y (instantiate x (instantiate p M (trm_var_f y)) u) (instantiate x v u)).
Proof.
  intros Hxy HM Hu. apply canonical_same.
  rewrite (@canonical_substitute nil x (instantiate p M v) u) by (intros z []).
  rewrite (canonical_open p M v),
    (canonical_open y (instantiate x (instantiate p M (trm_var_f y)) u) (instantiate x v u)).
  rewrite canonical_substitute_body by assumption.
  rewrite (@canonical_substitute nil x v u) by (intros z []).
  apply eq_sym, open_code_map_free. intros z i arg.
  destruct (x =? z); auto. apply canonical_closed with (l := nil). simpl; lia.
Qed.

Local Lemma instantiate_abs x u p a b M y :
  x <> y -> largest M < y -> largest u < y ->
  alpha (instantiate x (trm_abs p a b M) u)
    (trm_abs y (instantiate x a u) (instantiate x b u)
      (instantiate x (instantiate p M (trm_var_f y)) u)).
Proof.
  intros Hxy HM Hu. apply canonical_same.
  rewrite canonical_substitute by (intros z []).
  simpl. rewrite canonical_substitute_body by assumption.
  rewrite (@canonical_substitute nil x a u), (@canonical_substitute nil x b u);
    try (intros z []); reflexivity.
Qed.

Local Lemma instantiate_prod x u p a b M y :
  x <> y -> largest M < y -> largest u < y ->
  alpha (instantiate x (trm_prod p a b M) u)
    (trm_prod y (instantiate x a u) (instantiate x b u)
      (instantiate x (instantiate p M (trm_var_f y)) u)).
Proof.
  intros Hxy HM Hu. apply canonical_same.
  rewrite canonical_substitute by (intros z []).
  simpl. rewrite canonical_substitute_body by assumption.
  rewrite (@canonical_substitute nil x a u), (@canonical_substitute nil x b u);
    try (intros z []); reflexivity.
Qed.

Local Lemma instantiate_alpha x a b u v :
  alpha a b -> alpha u v ->
  alpha (instantiate x a u) (instantiate x b v).
Proof.
  intros Hab Huv. apply canonical_same in Hab, Huv.
  apply canonical_same.
  rewrite !(@canonical_substitute nil) by (intros z []).
  now rewrite Hab, Huv.
Qed.

Local Lemma instantiate_var x y u :
  instantiate x (trm_var_f y) u = if x =? y then u else trm_var_f y.
Proof. reflexivity. Qed.

Local Lemma instantiate_app x u a b :
  alpha (instantiate x (trm_app a b) u) (trm_app (instantiate x a u) (instantiate x b u)).
Proof.
  apply canonical_same.
  rewrite (@canonical_substitute nil x (trm_app a b) u) by (intros z []).
  simpl. rewrite !(@canonical_substitute nil) by (intros z []). reflexivity.
Qed.

Local Lemma instantiate_up x u a b :
  alpha (instantiate x (trm_castup a b) u)
    (trm_castup (instantiate x a u) (instantiate x b u)).
Proof.
  apply canonical_same.
  rewrite (@canonical_substitute nil x (trm_castup a b) u) by (intros z []).
  simpl. rewrite !(@canonical_substitute nil) by (intros z []). reflexivity.
Qed.

Local Lemma instantiate_down x u a :
  alpha (instantiate x (trm_castdn a) u) (trm_castdn (instantiate x a u)).
Proof.
  apply canonical_same.
  rewrite (@canonical_substitute nil x (trm_castdn a) u) by (intros z []).
  simpl. rewrite !(@canonical_substitute nil) by (intros z []). reflexivity.
Qed.

Local Lemma instantiate_open_var x u p M y z :
  x <> y -> largest M < y -> largest u < y -> x <> z ->
  alpha (instantiate y (instantiate x (instantiate p M (trm_var_f y)) u) (trm_var_f z))
        (instantiate x (instantiate p M (trm_var_f z)) u).
Proof.
  intros Hxy HM Hu Hxz.
  pose proof (@instantiate_substitute x u p M y (trm_var_f z) Hxy HM Hu) as H.
  rewrite instantiate_var, (proj2 (Nat.eqb_neq x z) Hxz) in H.
  exact (alpha_sym H).
Qed.

Local Lemma dsub_weaken_fresh G a b y C :
  dsub G a b -> fresh y G -> dsub (extend G y C) a b.
Proof.
  intros H Hfresh. eapply dsub_env_includes; [exact H | |].
  - constructor; [exact Hfresh | exact (dsub_ok H)].
  - auto using env_includes_fresh.
Qed.

Local Definition bound_substitution x u G H :=
  forall y e A, binds y (bind_sub e A) G ->
    if x =? y then dsub H u (instantiate x e u)
    else exists e' A', binds y (bind_sub e' A') H /\ alpha (instantiate x e u) e'.

Local Lemma bound_substitution_extend x u G H y e A B :
  x <> y -> fresh y H -> bound_substitution x u G H ->
  bound_substitution x u (extend G y (bind_sub e A))
    (extend H y (bind_sub (instantiate x e u) B)).
Proof.
  intros Hxy Hfresh Hsub z f C. unfold binds; simpl.
  destruct (z =? y) eqn:Hzy; intro Hz.
  - apply Nat.eqb_eq in Hzy. subst z. inversion Hz. subst f C.
    rewrite (proj2 (Nat.eqb_neq x y) Hxy). exists (instantiate x e u), B.
    auto using alpha_refl.
  - specialize (Hsub _ _ _ Hz).
    destruct (x =? z).
    + auto using dsub_weaken_fresh.
    + destruct Hsub as [f' [C' [Hb Ha]]]. exists f', C'. auto.
Qed.

Local Lemma dsub_substitute x u G a b :
  dsub G a b -> plain_env G -> plain a -> plain b -> plain u ->
  forall H, ok H -> plain_env H -> dsub H u u -> bound_substitution x u G H ->
  dsub H (instantiate x a u) (instantiate x b u).
Proof.
  intro HD.
  induction HD; intros HG Ha Hb Hu K HK HP Huu Hctx.
  - simpl. auto using dsub_star.
  - rewrite instantiate_var. specialize (Hctx _ _ _ H0).
    destruct (x =? x0); auto.
    destruct Hctx as [f [B [Hbind _]]]. eauto using dsub_var_refl.
  - rewrite instantiate_var.
    pose proof (HG _ _ _ H) as [He _].
    specialize (IHHD HG He Hb Hu _ HK HP Huu Hctx).
    specialize (Hctx _ _ _ H). destruct (x =? x0).
    + eapply dsub_trans_plain with (b := instantiate x e1 u);
        eauto using plain_instantiate.
    + destruct Hctx as [f [B [Hbind Halpha]]].
      eapply dsub_var_trans; [exact Hbind |].
      eapply dsub_alpha; [exact (alpha_sym Halpha) | apply alpha_refl | exact IHHD].
  - simpl. apply dsub_top; auto. apply plain_lc, plain_instantiate; auto.
  - simpl in Ha, Hb.
    destruct Ha as [He [HA HE1]], Hb as [_ [_ HE2]].
    pose (r := S (Nat.max x (Nat.max (largest u) (Nat.max (largest e1) (largest e2))))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (Hr1 : largest e1 < r) by (unfold r; lia).
    assert (Hr2 : largest e2 < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply dsub_alpha; [exact (@instantiate_abs x u p e3 A e1 r Hxr Hr1 Hru) |
        exact (@instantiate_abs x u p e3 A e2 r Hxr Hr2 Hru) |].
    eapply dsub_lam with (L := x :: L ++ map fst K); auto.
    rewrite !plain_erase by auto using plain_instantiate.
    intros z Hz. simpl in Hz. rewrite in_app_iff in Hz.
    assert (Hxz : x <> z) by tauto.
    assert (HL : ~ In z L) by tauto.
    assert (Hfresh : fresh z K) by (unfold fresh; tauto).
    eapply dsub_alpha; [exact (@instantiate_open_var x u p e1 r z Hxr Hr1 Hru Hxz) |
      exact (@instantiate_open_var x u p e2 r z Hxr Hr2 Hru Hxz) |].
    specialize (H1 z HL).
    rewrite (plain_erase He), (plain_erase HA) in H1.
    apply H1; auto using plain_env_extend, plain_instantiate, dsub_weaken_fresh,
      bound_substitution_extend.
    + apply plain_instantiate; simpl; auto.
    + apply plain_instantiate; simpl; auto.
    + constructor; auto.
  - eapply dsub_alpha; [apply instantiate_app | apply instantiate_app |].
    apply dsub_app; simpl in *; intuition eauto using plain_lc, plain_instantiate.
  - simpl in Ha, Hb.
    destruct Ha as [He [HA HB]], Hb as [_ [HC HD']].
    pose (r := S (Nat.max x (Nat.max (largest u) (Nat.max (largest B) (largest D))))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (Hr1 : largest B < r) by (unfold r; lia).
    assert (Hr2 : largest D < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply dsub_alpha; [exact (@instantiate_prod x u p e A B r Hxr Hr1 Hru) |
        exact (@instantiate_prod x u p e C D r Hxr Hr2 Hru) |].
    eapply dsub_pi with (L := x :: L ++ map fst K); auto.
    rewrite !plain_erase by auto using plain_instantiate.
    intros z Hz. simpl in Hz. rewrite in_app_iff in Hz.
    assert (Hxz : x <> z) by tauto.
    assert (HL : ~ In z L) by tauto.
    assert (Hfresh : fresh z K) by (unfold fresh; tauto).
    eapply dsub_alpha; [exact (@instantiate_open_var x u p B r z Hxr Hr1 Hru Hxz) |
      exact (@instantiate_open_var x u p D r z Hxr Hr2 Hru Hxz) |].
    specialize (H0 z HL).
    rewrite (plain_erase He), (plain_erase HC) in H0.
    apply H0; auto using plain_env_extend, plain_instantiate, dsub_weaken_fresh,
      bound_substitution_extend.
    + apply plain_instantiate; simpl; auto.
    + apply plain_instantiate; simpl; auto.
    + constructor; auto.
  - eapply dsub_alpha; [apply instantiate_up | apply instantiate_up |].
    apply dsub_castup; simpl in *; intuition eauto using plain_lc, plain_instantiate.
  - eapply dsub_alpha; [apply instantiate_down | apply instantiate_down |].
    apply dsub_castdn. auto.
  - eapply dsub_alpha; try (eapply instantiate_alpha; [eassumption | apply alpha_refl]).
    apply IHHD; auto.
    + eapply plain_same; [exact (alpha_sym H) | exact Ha].
    + eapply plain_same; [exact (alpha_sym H0) | exact Hb].
Qed.

(* Permute names in typing judgments to reuse a decorated body at every fresh opening. *)
Local Fixpoint rename_names f e :=
  match e with
  | trm_var_f x => trm_var_f (f x)
  | trm_app a b => trm_app (rename_names f a) (rename_names f b)
  | trm_abs p a b c => trm_abs (f p) (rename_names f a) (rename_names f b) (rename_names f c)
  | trm_prod p a b c => trm_prod (f p) (rename_names f a) (rename_names f b) (rename_names f c)
  | trm_castup a b => trm_castup (rename_names f a) (rename_names f b)
  | trm_castdn a => trm_castdn (rename_names f a)
  | trm_anno a b => trm_anno (rename_names f a) (rename_names f b)
  | _ => e
  end.

Local Definition injective_names (f : var -> var) := forall x y, f x = f y -> x = y.

Local Lemma rename_eqb f x y :
  injective_names f -> (f x =? f y) = (x =? y).
Proof.
  intros H. destruct (x =? y) eqn:Hxy.
  - apply Nat.eqb_eq in Hxy; subst y. apply Nat.eqb_refl.
  - apply Nat.eqb_neq in Hxy. apply Nat.eqb_neq. auto.
Qed.

Local Lemma rename_position f x l :
  injective_names f -> position (f x) (map f l) = position x l.
Proof.
  intro H. induction l as [|y l IH]; simpl; auto. now rewrite rename_eqb, IH.
Qed.

Local Lemma canonical_rename f e :
  injective_names f -> forall l, canonical (map f l) (rename_names f e) =
    map_free (fun x => trm_var_f (f x)) (canonical l e).
Proof.
  intro H. induction e; intro l; simpl; auto; try congruence.
  - rewrite rename_position by exact H. now destruct (position x l).
  - change (f p :: map f l) with (map f (p :: l)). now rewrite IHe1, IHe2, IHe3.
  - change (f p :: map f l) with (map f (p :: l)). now rewrite IHe1, IHe2, IHe3.
Qed.

Local Lemma rename_alpha f a b :
  injective_names f -> alpha a b -> alpha (rename_names f a) (rename_names f b).
Proof.
  intros H Hab. apply canonical_same in Hab. apply canonical_same.
  change nil with (map f nil).
  now rewrite !canonical_rename, Hab.
Qed.

Local Lemma rename_instantiate f p M u :
  injective_names f ->
  alpha (rename_names f (instantiate p M u))
        (instantiate (f p) (rename_names f M) (rename_names f u)).
Proof.
  intro H. apply canonical_same.
  rewrite canonical_open.
  change (f p :: nil) with (map f (p :: nil)).
  change nil with (map f nil).
  rewrite !canonical_rename by assumption.
  rewrite canonical_open.
  symmetry. apply open_code_map_free. reflexivity.
Qed.

Local Lemma rename_erase f e : [#rename_names f e#] = rename_names f [#e#].
Proof. induction e; simpl; congruence. Qed.

Local Lemma rename_lc f e : lc_trm e -> lc_trm (rename_names f e).
Proof. induction e; simpl in *; intuition. Qed.

Local Lemma rename_reduct f a b :
  injective_names f -> reduct a b -> reduct (rename_names f a) (rename_names f b).
Proof.
  intro Hf. induction 1; simpl in *; eauto using reduct, rename_alpha, rename_lc.
  eapply reduct_alpha with (g := instantiate (f p) (rename_names f e1) (rename_names f e2)).
  - apply alpha_refl.
  - apply reduct_beta; simpl; intuition eauto using rename_lc.
  - apply alpha_sym. now apply rename_instantiate.
Qed.

Local Definition rename_env f (G : env) :=
  map (fun '(x, bind_sub e A) => (f x, bind_sub (rename_names f e) (rename_names f A))) G.

Local Definition involutive_names (f : var -> var) := forall x, f (f x) = x.

Local Lemma involutive_injective f : involutive_names f -> injective_names f.
Proof.
  intros H x y Hxy. rewrite <- (H x), <- (H y). now rewrite Hxy.
Qed.

Local Lemma rename_env_domain f G : map fst (rename_env f G) = map f (map fst G).
Proof. induction G as [|[x [e A]] G IH]; simpl; congruence. Qed.

Local Lemma rename_outside f x l :
  injective_names f -> ~ In x l -> ~ In (f x) (map f l).
Proof.
  intros H Hout Hin. apply in_map_iff in Hin as [y [Heq Hy]].
  apply H in Heq; subst y. contradiction.
Qed.

Local Lemma rename_fresh f x G :
  injective_names f -> fresh x G -> fresh (f x) (rename_env f G).
Proof. unfold fresh. rewrite rename_env_domain. apply rename_outside. Qed.

Local Lemma rename_ok f G : injective_names f -> ok G -> ok (rename_env f G).
Proof.
  intros Hf. unfold ok. rewrite rename_env_domain.
  induction 1; simpl; constructor; auto using rename_outside.
Qed.

Local Lemma rename_binds f G x e A :
  injective_names f -> binds x (bind_sub e A) G ->
  binds (f x) (bind_sub (rename_names f e) (rename_names f A)) (rename_env f G).
Proof.
  intro Hf. unfold binds.
  induction G as [|[y [a B]] G IH]; simpl; try discriminate.
  rewrite rename_eqb by exact Hf.
  destruct (x =? y); auto. intro H. now inversion H.
Qed.

Local Lemma rename_dsub f G a b :
  involutive_names f -> dsub G a b ->
  dsub (rename_env f G) (rename_names f a) (rename_names f b).
Proof.
  intros Hf H. pose proof (involutive_injective Hf) as Hi.
  induction H; simpl in *;
    try solve [eauto using dsub, rename_ok, rename_binds, rename_alpha, rename_lc].
  - eapply dsub_lam with (L := map f L); eauto using rename_ok.
    intros y Hy. set (x := f y).
    assert (Hxy : f x = y) by (unfold x; apply Hf).
    assert (Hx : ~ In x L) by (intro Hx; apply Hy; rewrite <- Hxy; now apply in_map).
    specialize (H1 x Hx). simpl in H1. rewrite <- !rename_erase, Hxy in H1.
    pose proof (alpha_sym (@rename_instantiate f p e1 (trm_var_f x) Hi)) as Ha.
    pose proof (alpha_sym (@rename_instantiate f p e2 (trm_var_f x) Hi)) as Hb.
    simpl in Ha, Hb. rewrite Hxy in Ha, Hb.
    exact (@dsub_alpha _ _ _ _ _ Ha Hb H1).
  - eapply dsub_pi with (L := map f L); auto.
    intros y Hy. set (x := f y).
    assert (Hxy : f x = y) by (unfold x; apply Hf).
    assert (Hx : ~ In x L) by (intro Hx; apply Hy; rewrite <- Hxy; now apply in_map).
    specialize (H1 x Hx). simpl in H1. rewrite <- !rename_erase, Hxy in H1.
    pose proof (alpha_sym (@rename_instantiate f p B (trm_var_f x) Hi)) as Ha.
    pose proof (alpha_sym (@rename_instantiate f p D (trm_var_f x) Hi)) as Hb.
    simpl in Ha, Hb. rewrite Hxy in Ha, Hb.
    exact (@dsub_alpha _ _ _ _ _ Ha Hb H1).
Qed.

Local Lemma rename_typing_wf f :
  involutive_names f ->
  (forall d G e A, dtyping d G e A ->
    dtyping d (rename_env f G) (rename_names f e) (rename_names f A)) /\
  (forall G, dwf G -> dwf (rename_env f G)).
Proof.
  intros Hf. pose proof (involutive_injective Hf) as Hi.
  apply dtyping_dwf_ind; simpl; intros.
  all: try solve [eauto using dtyping, dwf, rename_binds, rename_alpha, rename_fresh].
  - rewrite <- !rename_erase in *.
    eapply dtyping_lam with (L := map f L); auto.
    intros y Hy. set (x := f y).
    assert (Hxy : f x = y) by (unfold x; apply Hf).
    assert (Hx : ~ In x L) by (intro Hx; apply Hy; rewrite <- Hxy; now apply in_map).
    specialize (H1 x Hx). simpl in H1. rewrite Hxy in H1.
    pose proof (alpha_sym (@rename_instantiate f p e2 (trm_var_f x) Hi)) as He.
    pose proof (alpha_sym (@rename_instantiate f p B (trm_var_f x) Hi)) as HB.
    simpl in He, HB. rewrite Hxy in He, HB.
    exact (@dtyping_alpha _ _ _ _ _ _ He HB H1).
  - eapply dtyping_alpha with
      (a1 := trm_app (rename_names f e) (rename_names f A))
      (b1 := instantiate (f p) (rename_names f C) [#rename_names f A#]).
    + apply alpha_refl.
    + rewrite rename_erase. now apply rename_instantiate.
    + eapply dtyping_app; [exact H | | exact H0].
      rewrite rename_erase. now apply rename_dsub.
  - rewrite <- !rename_erase in *.
    eapply dtyping_pi with (L := map f L); auto.
    intros y Hy. set (x := f y).
    assert (Hxy : f x = y) by (unfold x; apply Hf).
    assert (Hx : ~ In x L) by (intro Hx; apply Hy; rewrite <- Hxy; now apply in_map).
    specialize (H1 x Hx). simpl in H1. rewrite Hxy in H1.
    pose proof (alpha_sym (@rename_instantiate f p B (trm_var_f x) Hi)) as HB.
    simpl in HB. rewrite Hxy in HB.
    exact (@dtyping_alpha _ _ _ _ _ _ HB (alpha_refl _) H1).
  - rewrite <- rename_erase. eapply dtyping_castup; [exact H | exact H0 |].
    rewrite !rename_erase. now apply rename_reduct.
  - eapply dtyping_castdn; [exact H | exact H0 |].
    rewrite !rename_erase. now apply rename_reduct.
  - rewrite <- !rename_erase in *. eauto using dtyping_anno.
  - eapply dtyping_sub; [exact H | | exact H0].
    rewrite rename_erase. now apply rename_dsub.
  - eapply dwf_cons with (e := rename_names f e) (A := rename_names f A).
    + now apply rename_fresh.
    + now rewrite rename_erase.
    + exact H0.
    + rewrite rename_erase. now apply rename_alpha.
    + rewrite rename_erase. now apply rename_alpha.
Qed.

Local Definition swap_names x y z :=
  if z =? x then y else if z =? y then x else z.

Local Lemma swap_involutive x y : involutive_names (swap_names x y).
Proof.
  intros z. unfold swap_names.
  destruct (z =? x) eqn:Hx.
  - apply Nat.eqb_eq in Hx. subst z.
    destruct (y =? x) eqn:Hy.
    + now apply Nat.eqb_eq in Hy.
    + now rewrite Nat.eqb_refl.
  - destruct (z =? y) eqn:Hy.
    + apply Nat.eqb_eq in Hy; subst z. now rewrite Nat.eqb_refl.
    + now rewrite Hx, Hy.
Qed.

Local Lemma swap_at x y : swap_names x y x = y.
Proof. unfold swap_names. now rewrite Nat.eqb_refl. Qed.

Local Lemma swap_other x y z : z <> x -> z <> y -> swap_names x y z = z.
Proof. intros Hx Hy. unfold swap_names. now rewrite (proj2 (Nat.eqb_neq _ _) Hx), (proj2 (Nat.eqb_neq _ _) Hy). Qed.

Local Lemma rename_fixed f e :
  (forall x, In x (term_names e) -> f x = x) -> rename_names f e = e.
Proof.
  induction e; simpl; intro H; auto; f_equal;
    try apply IHe; try apply IHe1; try apply IHe2; try apply IHe3;
    try apply H; auto;
    intros z Hz; apply H; repeat rewrite in_app_iff; auto.
Qed.

Local Lemma canonical_map_agree e :
  forall l f g, (forall x, In x (term_names e) -> f x = g x) ->
    map_free f (canonical l e) = map_free g (canonical l e).
Proof.
  induction e; intros l f g H; simpl; auto.
  - destruct (position x l); simpl; auto. apply H. simpl; auto.
  - f_equal; [apply IHe1 | apply IHe2]; intros z Hz; apply H; apply in_app_iff; auto.
  - f_equal; [apply IHe1 | apply IHe2 | apply IHe3];
      intros z Hz; apply H; right; repeat rewrite in_app_iff; auto.
  - f_equal; [apply IHe1 | apply IHe2 | apply IHe3];
      intros z Hz; apply H; right; repeat rewrite in_app_iff; auto.
  - f_equal; [apply IHe1 | apply IHe2]; intros z Hz; apply H; apply in_app_iff; auto.
  - f_equal. now apply IHe.
  - f_equal; [apply IHe1 | apply IHe2]; intros z Hz; apply H; apply in_app_iff; auto.
Qed.

Local Lemma swap_instantiate x y e :
  ~ In y (term_names e) ->
  alpha (instantiate x e (trm_var_f y)) (rename_names (swap_names x y) e).
Proof.
  intro Hy. apply canonical_same.
  rewrite (@canonical_substitute nil) by (intros z []).
  change nil with (map (swap_names x y) nil).
  rewrite canonical_rename by auto using involutive_injective, swap_involutive.
  apply canonical_map_agree. intros z Hz.
  destruct (x =? z) eqn:Heq.
  - apply Nat.eqb_eq in Heq; subst z. now rewrite swap_at.
  - apply Nat.eqb_neq in Heq. rewrite swap_other; auto. congruence.
Qed.

Local Fixpoint environment_names G :=
  match G with
  | nil => nil
  | (x, bind_sub e A) :: H => x :: term_names e ++ term_names A ++ environment_names H
  end.

Local Lemma rename_env_fixed f G :
  (forall x, In x (environment_names G) -> f x = x) -> rename_env f G = G.
Proof.
  induction G as [|[x [e A]] G IH]; simpl; intro H; auto.
  rewrite (H x (or_introl eq_refl)).
  rewrite rename_fixed, rename_fixed, IH; try reflexivity;
    intros z Hz; apply H; right; repeat rewrite in_app_iff; auto.
Qed.

Local Lemma same_suffix e :
  forall d l r s, length l = length r -> same l r e d -> same (l ++ s) (r ++ s) e d.
Proof.
  induction e; intros d l r s Hl H; destruct d; simpl in *;
    try contradiction; auto.
  - unfold same_var in *. rewrite !position_app.
    destruct (position x l), (position x0 r); auto; try contradiction.
    subst x0. rewrite Hl. now destruct (position x s).
  - intuition eauto.
  - destruct H as [Ha [Hb Hc]]. repeat split; eauto.
    apply (IHe3 d3 (p :: l) (p0 :: r)); simpl; auto.
  - destruct H as [Ha [Hb Hc]]. repeat split; eauto.
    apply (IHe3 d3 (p :: l) (p0 :: r)); simpl; auto.
  - intuition eauto.
  - intuition eauto.
Qed.

Local Definition synthesizes G e A :=
  exists t, dtyping inf G t A /\ alpha [#t#] e.

Local Lemma outside_above L n : exists x, n < x /\ ~ In x L.
Proof.
  destruct (outside_exists (seq 0 (S n) ++ L)) as [x Hx].
  exists x. rewrite in_app_iff, in_seq in Hx.
  assert (~ (0 <= x < 0 + S n)) by tauto.
  split; [lia | tauto].
Qed.

Local Lemma reclose_synthesis G L p e A M B :
  (forall x, ~ In x L ->
     synthesizes (extend G x (bind_sub e A)) (instantiate p M (trm_var_f x))
       (instantiate p B (trm_var_f x))) ->
  exists q T C L',
    same (q :: nil) (p :: nil) [#T#] M /\
    same (q :: nil) (p :: nil) C B /\
    (forall y, ~ In y L' ->
      dtyping inf (extend G y (bind_sub e A))
        (instantiate q T (trm_var_f y)) (instantiate q C (trm_var_f y))).
Proof.
  intros H. set (names := environment_names G ++ term_names e ++ term_names A).
  destruct (outside_above (L ++ names) (Nat.max (largest M) (largest B)))
    as [x [Hx Hout]].
  rewrite in_app_iff in Hout.
  destruct (H x) as [T [HT Halpha]]; try tauto.
  pose (C := instantiate p B (trm_var_f x)).
  exists x, T, C, (names ++ term_names T ++ term_names C).
  repeat split.
  - eapply same_trans with (d := instantiate p M (trm_var_f x)) (r := x :: nil).
    + exact (@same_suffix _ _ nil nil (x :: nil) eq_refl Halpha).
    + apply same_rebind; lia.
  - apply same_rebind; lia.
  - intros y Hy. unfold names in Hy, Hout.
    repeat rewrite in_app_iff in Hy. repeat rewrite in_app_iff in Hout.
    pose (f := swap_names x y).
    assert (HG : rename_env f G = G).
    { apply rename_env_fixed. intros z Hz. apply swap_other; intro; subst; tauto. }
    assert (He : rename_names f e = e).
    { apply rename_fixed. intros z Hz. apply swap_other; intro; subst; tauto. }
    assert (HA : rename_names f A = A).
    { apply rename_fixed. intros z Hz. apply swap_other; intro; subst; tauto. }
    pose proof (proj1 (rename_typing_wf (swap_involutive x y)) _ _ _ _ HT) as HR.
    fold f in HR. change (instantiate p B (trm_var_f x)) with C in HR.
    simpl in HR. rewrite HG, He, HA in HR. unfold f in HR. rewrite swap_at in HR.
    eapply dtyping_alpha; [apply swap_instantiate; tauto | apply swap_instantiate; tauto | exact HR].
Qed.

(* Declarative typing of erased terms, with structural subtyping as a separate premise. *)
Inductive utyping : env -> trm -> trm -> Prop :=
  | u_star G : uenv G -> utyping G trm_star trm_star
  | u_var G x e A : uenv G -> binds x (bind_sub e A) G -> utyping G (trm_var_f x) A
  | u_top G A : utyping G A trm_star -> utyping G trm_top A
  | u_abs G p L e A M B :
      utyping G e A -> utyping G A trm_star ->
      (forall x, ~ In x L ->
        utyping (extend G x (bind_sub e A)) (instantiate p M (trm_var_f x))
          (instantiate p B (trm_var_f x))) ->
      utyping G (trm_abs p e A M) (trm_prod p e A B)
  | u_app G p f a e A B :
      utyping G f (trm_prod p e A B) -> utyping G a A -> dsub G a e ->
      utyping G (trm_app f a) (instantiate p B a)
  | u_prod G p L e A B :
      utyping G e A -> utyping G A trm_star ->
      (forall x, ~ In x L ->
        utyping (extend G x (bind_sub e A)) (instantiate p B (trm_var_f x)) trm_star) ->
      utyping G (trm_prod p e A B) trm_star
  | u_up G A e B :
      utyping G A trm_star -> utyping G e B -> reduct A B ->
      utyping G (trm_castup A e) A
  | u_down G A e B :
      utyping G A trm_star -> utyping G e B -> reduct B A ->
      utyping G (trm_castdn e) A
  | u_sub G e A B :
      utyping G e A -> dsub G A B -> utyping G B trm_star -> utyping G e B
  | u_alpha G e A e' A' :
      alpha e e' -> alpha A A' -> utyping G e' A' -> utyping G e A
with uenv : env -> Prop :=
  | u_nil : uenv empty
  | u_cons G x e A :
      fresh x G -> utyping G e A -> utyping G A trm_star -> uenv (extend G x (bind_sub e A)).

Scheme utyping_ind_mut := Induction for utyping Sort Prop
  with uenv_ind_mut := Induction for uenv Sort Prop.
Combined Scheme utyping_uenv_ind from utyping_ind_mut, uenv_ind_mut.

Local Lemma utyping_uenv G e A : utyping G e A -> uenv G.
Proof. induction 1; auto. Qed.

Local Lemma u_env_ok :
  (forall G e A, utyping G e A -> ok G) /\ (forall G, uenv G -> ok G).
Proof.
  apply utyping_uenv_ind; intros; auto.
  - constructor.
  - constructor; auto.
Qed.

Local Lemma utyping_ok G e A : utyping G e A -> ok G.
Proof. apply u_env_ok. Qed.

Local Lemma uenv_ok G : uenv G -> ok G.
Proof. apply u_env_ok. Qed.

Local Lemma u_env_plain :
  (forall G e A, utyping G e A -> plain e /\ plain A /\ plain_env G) /\
  (forall G, uenv G -> plain_env G).
Proof.
  apply utyping_uenv_ind; simpl; intros.
  all: try solve [unfold plain_env, binds; discriminate].
  all: try solve [intuition eauto using plain_same].
  - pose proof (H _ _ _ b). tauto.
  - assert (plain M /\ plain B).
    { split; eapply plain_cofinite with (p := p) (L := L);
        intros x Hx; specialize (H1 x Hx); tauto. }
    tauto.
  - simpl in *. intuition eauto using plain_instantiate.
  - assert (plain B).
    { eapply plain_cofinite with (p := p) (L := L).
      intros x Hx; specialize (H1 x Hx); tauto. }
    tauto.
  - apply plain_env_extend; tauto.
Qed.

Local Lemma utyping_plain G e A : utyping G e A -> plain e /\ plain A.
Proof. intro H. pose proof ((proj1 u_env_plain) _ _ _ H). tauto. Qed.

Local Lemma utyping_dsub_refl G e A : utyping G e A -> dsub G e e.
Proof.
  induction 1; try solve [eauto 6 using dsub, uenv_ok, utyping_ok, alpha_refl].
  - apply dsub_top; [exact (utyping_ok H) | exact I].
  - destruct (utyping_plain H) as [He HA].
    eapply dsub_lam with (L := L); [exact (utyping_ok H) |].
    now rewrite (plain_erase He), (plain_erase HA).
  - apply dsub_app; auto. apply plain_lc. apply utyping_plain in H0. tauto.
  - destruct (utyping_plain H) as [He HA].
    eapply dsub_pi with (L := L); auto. now rewrite (plain_erase He), (plain_erase HA).
  - apply dsub_castup; auto. apply plain_lc. apply utyping_plain in H. tauto.
Qed.

Local Lemma u_env_includes G e A :
  utyping G e A -> forall H, uenv H -> env_includes G H -> utyping H e A.
Proof.
  induction 1; intros K HK Hinc;
    try solve [eauto 6 using utyping, dsub_env_includes, u_env_ok].
  - destruct (Hinc _ _ _ H0) as [e' [A' [Hb [_ HA]]]].
    eapply u_alpha with (A' := A'); eauto using utyping, alpha_refl.
  - eapply u_abs with (L := L ++ map fst K); auto.
    intros x Hx. rewrite in_app_iff in Hx.
    apply H2; try tauto.
    + apply u_cons; auto. unfold fresh; tauto.
    + eauto using env_includes_extend, alpha_refl.
  - eapply u_app; [apply IHutyping1 | apply IHutyping2 |]; auto.
    eapply dsub_env_includes; eauto; exact (proj2 u_env_ok _ HK).
  - eapply u_prod with (L := L ++ map fst K); auto.
    intros x Hx. rewrite in_app_iff in Hx.
    apply H2; try tauto.
    + apply u_cons; auto. unfold fresh; tauto.
    + eauto using env_includes_extend, alpha_refl.
  - eapply u_sub; [apply IHutyping1 | | apply IHutyping2]; auto.
    eapply dsub_env_includes; eauto; exact (proj2 u_env_ok _ HK).
Qed.

Local Lemma u_bound_typing G x e A :
  uenv G -> binds x (bind_sub e A) G -> utyping G e A /\ utyping G A trm_star.
Proof.
  revert x e A. induction G as [|[y [f B]] G IH]; intros x e A HG HB.
  - discriminate.
  - inversion HG; subst. unfold binds in HB; simpl in HB.
    destruct (x =? y) eqn:Heq.
    + inversion HB; subst. split; eapply u_env_includes; eauto using env_includes_fresh.
    + assert (uenv G) by eauto using utyping_uenv.
      destruct (IH _ _ _ H HB).
      split; eapply u_env_includes; eauto using env_includes_fresh.
Qed.

Local Lemma u_prod_inv G P T :
  utyping G P T ->
  forall p e A B, alpha (trm_prod p e A B) P ->
  utyping G e A /\ utyping G A trm_star /\
  exists L, forall x, ~ In x L ->
    utyping (extend G x (bind_sub e A)) (instantiate p B (trm_var_f x)) trm_star.
Proof.
  induction 1; intros q bound C D HP; simpl in HP; try contradiction; eauto using alpha_trans.
  destruct HP as [He [HA HB]].
  assert (Hf : utyping G bound C) by (eapply u_alpha; eassumption).
  assert (HC : utyping G C trm_star).
  { eapply u_alpha; [exact HA | apply alpha_refl | eassumption]. }
  repeat split; auto.
  exists (L ++ map fst G). intros x Hx. rewrite in_app_iff in Hx.
  assert (HL : ~ In x L) by tauto.
  assert (Hfresh : fresh x G) by (unfold fresh; tauto).
  eapply u_alpha.
  - eapply alpha_instantiate; [exact HB | apply alpha_refl].
  - apply alpha_refl.
  - eapply u_env_includes; [apply H1; exact HL | |].
    + apply u_cons; auto.
    + apply env_includes_extend; eauto using alpha_sym.
      intros y e' A' Hb'. exists e', A'. auto using alpha_refl.
Qed.

Local Lemma map_free_id e : map_free trm_var_f e = e.
Proof. induction e; simpl; congruence. Qed.

Local Lemma instantiate_fresh x e u :
  ~ In x (term_names e) -> alpha (instantiate x e u) e.
Proof.
  intro Hx. apply canonical_same.
  rewrite (@canonical_substitute nil) by (intros z []).
  transitivity (map_free trm_var_f (canonical nil e)); [|apply map_free_id].
  apply canonical_map_agree. intros y Hy.
  destruct (x =? y) eqn:Heq; auto. apply Nat.eqb_eq in Heq; subst; contradiction.
Qed.

Local Lemma reduct_substitute x u A B :
  lc_trm u -> reduct A B ->
  reduct (instantiate x A u) (instantiate x B u).
Proof.
  intro Hu. induction 1.
  - pose (y := S (Nat.max x (Nat.max (largest u) (largest e1)))).
    assert (Hxy : x <> y) by (unfold y; lia).
    assert (Hy : largest e1 < y) by (unfold y; lia).
    assert (Huy : largest u < y) by (unfold y; lia).
    eapply reduct_alpha with (f := trm_app
      (trm_abs y (instantiate x e3 u) (instantiate x A u)
        (instantiate x (instantiate p e1 (trm_var_f y)) u)) (instantiate x e2 u)).
    + eapply alpha_trans; [apply instantiate_app |].
      simpl. split; [exact (@instantiate_abs x u p e3 A e1 y Hxy Hy Huy) | apply alpha_refl].
    + apply reduct_beta; simpl in *; intuition eauto using lc_instantiate.
      apply lc_instantiate; auto. apply lc_instantiate; simpl; auto.
    + exact (alpha_sym (@instantiate_substitute x u p e1 y e2 Hxy Hy Huy)).
  - eapply reduct_alpha; [apply instantiate_app | | apply alpha_sym, instantiate_app].
    constructor; auto using lc_instantiate.
  - eapply reduct_alpha; [apply instantiate_down | | apply alpha_sym, instantiate_down].
    now apply reduct_castdn.
  - eapply reduct_alpha with (f := trm_castdn (trm_castup (instantiate x A u) (instantiate x e u))).
    + eapply alpha_trans; [apply instantiate_down |].
      exact (instantiate_up x u A e).
    + apply reduct_castelim; auto using lc_instantiate.
    + apply alpha_refl.
  - eapply reduct_alpha; [|exact IHreduct |]; apply instantiate_alpha; auto using alpha_refl.
Qed.

Local Lemma u_weaken_fresh G a A y e B :
  utyping G a A -> fresh y G -> utyping G e B -> utyping G B trm_star ->
  utyping (extend G y (bind_sub e B)) a A.
Proof.
  intros. eapply u_env_includes; eauto using u_cons, env_includes_fresh.
Qed.

Local Definition typing_substitution x u G K :=
  bound_substitution x u G K /\
  forall y e A, binds y (bind_sub e A) G ->
    utyping K (instantiate x (trm_var_f y) u) (instantiate x A u).

Local Lemma typing_substitution_extend x u G K y e A :
  x <> y -> fresh y K ->
  utyping K (instantiate x e u) (instantiate x A u) ->
  utyping K (instantiate x A u) trm_star ->
  typing_substitution x u G K ->
  typing_substitution x u (extend G y (bind_sub e A))
    (extend K y (bind_sub (instantiate x e u) (instantiate x A u))).
Proof.
  intros Hxy Hfresh He HA [Hb Ht]. split.
  - now apply bound_substitution_extend.
  - intros z f C. unfold binds; simpl.
    destruct (z =? y) eqn:Hz; intro H.
    + apply Nat.eqb_eq in Hz; subst z. inversion H; subst f C.
      rewrite instantiate_var, (proj2 (Nat.eqb_neq _ _) Hxy).
      eapply u_var; [eapply u_cons; eauto | unfold binds; simpl; now rewrite Nat.eqb_refl].
    + apply u_weaken_fresh; eauto.
Qed.

Local Lemma utyping_substitute x u G e A :
  utyping G e A ->
  forall K U, utyping K u U -> typing_substitution x u G K ->
    utyping K (instantiate x e u) (instantiate x A u).
Proof.
  intro H. induction H; intros K U Hu HC.
  - simpl. apply u_star. exact (utyping_uenv Hu).
  - exact (proj2 HC _ _ _ H0).
  - simpl. eauto using u_top.
  - pose (r := S (Nat.max x (Nat.max (largest u) (Nat.max (largest M) (largest B))))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (HM : largest M < r) by (unfold r; lia).
    assert (HB : largest B < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply u_alpha;
      [exact (@instantiate_abs x u p e A M r Hxr HM Hru) |
       exact (@instantiate_prod x u p e A B r Hxr HB Hru) |].
    eapply u_abs with (L := x :: L ++ map fst K); eauto.
    intros y Hy. simpl in Hy. rewrite in_app_iff in Hy.
    assert (Hxy : x <> y) by tauto.
    assert (HL : ~ In y L) by tauto.
    assert (HF : fresh y K) by (unfold fresh; tauto).
    eapply u_alpha;
      [exact (@instantiate_open_var x u p M r y Hxr HM Hru Hxy) |
       exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |].
    apply H2 with (U := U); auto.
    + eapply u_weaken_fresh; eauto.
    + apply typing_substitution_extend; eauto.
  - pose (r := S (Nat.max x (Nat.max (largest u) (largest B)))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (HB : largest B < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply u_alpha; [apply instantiate_app |
      exact (@instantiate_substitute x u p B r a Hxr HB Hru) |].
    eapply u_app.
    + eapply u_alpha; [apply alpha_refl |
        exact (alpha_sym (@instantiate_prod x u p e A B r Hxr HB Hru)) | eauto].
    + eauto.
    + destruct (utyping_plain H) as [_ HP]. simpl in HP.
      destruct (utyping_plain H0) as [Ha _].
      destruct (utyping_plain Hu) as [Hpu _].
      eapply dsub_substitute; eauto using utyping_ok, utyping_dsub_refl.
      * exact (proj2 (proj2 (proj1 u_env_plain _ _ _ H))).
      * tauto.
      * exact (proj2 (proj2 (proj1 u_env_plain _ _ _ Hu))).
      * exact (proj1 HC).
  - pose (r := S (Nat.max x (Nat.max (largest u) (largest B)))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (HB : largest B < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply u_alpha; [exact (@instantiate_prod x u p e A B r Hxr HB Hru) | apply alpha_refl |].
    eapply u_prod with (L := x :: L ++ map fst K); eauto.
    intros y Hy. simpl in Hy. rewrite in_app_iff in Hy.
    assert (Hxy : x <> y) by tauto.
    assert (HL : ~ In y L) by tauto.
    assert (HF : fresh y K) by (unfold fresh; tauto).
    eapply u_alpha; [exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |
      apply alpha_refl |].
    apply H2 with (U := U); auto.
    + eapply u_weaken_fresh; eauto.
    + apply typing_substitution_extend; eauto.
  - eapply u_alpha; [apply instantiate_up | apply alpha_refl |].
    eapply u_up; eauto. apply reduct_substitute; auto.
    apply plain_lc. apply utyping_plain in Hu. tauto.
  - eapply u_alpha; [apply instantiate_down | apply alpha_refl |].
    eapply u_down; eauto. apply reduct_substitute; auto.
    apply plain_lc. apply utyping_plain in Hu. tauto.
  - eapply u_sub; [eapply IHutyping1 | | eapply IHutyping2]; eauto.
    destruct (utyping_plain H) as [_ HA].
    destruct (utyping_plain H1) as [HB _].
    destruct (utyping_plain Hu) as [Hpu _].
    eapply dsub_substitute; eauto using utyping_ok, utyping_dsub_refl.
    + exact (proj2 (proj2 (proj1 u_env_plain _ _ _ H))).
    + exact (proj2 (proj2 (proj1 u_env_plain _ _ _ Hu))).
    + exact (proj1 HC).
  - eapply u_alpha; try (eapply instantiate_alpha; [eassumption | apply alpha_refl]).
    eauto.
Qed.

Local Lemma binding_names G x e A :
  binds x (bind_sub e A) G ->
  incl (term_names e) (environment_names G) /\ incl (term_names A) (environment_names G).
Proof.
  unfold binds. induction G as [|[y [f B]] G IH]; simpl; try discriminate.
  destruct (x =? y); intro H.
  - inversion H; subst. split; intros z Hz; right; repeat rewrite in_app_iff; auto.
  - destruct (IH H). split; intros z Hz; right; repeat rewrite in_app_iff; auto.
Qed.

Local Lemma typing_substitution_head G x e A a :
  ~ In x (environment_names G) -> ~ In x (term_names e) -> ~ In x (term_names A) ->
  utyping G a A -> dsub G a e ->
  typing_substitution x a (extend G x (bind_sub e A)) G.
Proof.
  intros HG He HA Hty Hd. split.
  - intros y f B Hbind. unfold binds in Hbind; simpl in Hbind.
    destruct (y =? x) eqn:Hy.
    + apply Nat.eqb_eq in Hy; subst y. inversion Hbind; subst f B.
      rewrite Nat.eqb_refl. eapply dsub_alpha; [apply alpha_refl | apply instantiate_fresh; exact He | exact Hd].
    + rewrite Nat.eqb_sym, Hy. exists f, B. split; auto.
      apply instantiate_fresh. intro Hin. destruct (binding_names Hbind). auto.
  - intros y f B Hbind. unfold binds in Hbind; simpl in Hbind.
    rewrite instantiate_var, Nat.eqb_sym.
    destruct (y =? x) eqn:Hy.
    + inversion Hbind; subst f B.
      eapply u_alpha; [apply alpha_refl | apply instantiate_fresh; exact HA | exact Hty].
    + eapply u_alpha; [apply alpha_refl | |].
      * apply instantiate_fresh. intro Hin. destruct (binding_names Hbind). auto.
      * eapply u_var; [exact (utyping_uenv Hty) | exact Hbind].
Qed.

Local Lemma utyping_regular G e A : utyping G e A -> utyping G A trm_star.
Proof.
  induction 1; try solve [eauto using utyping].
  - exact (proj2 (u_bound_typing H H0)).
  - destruct (@u_prod_inv _ _ _ IHutyping1 p e A B (alpha_refl _))
      as [He [HA [L Hbody]]].
    set (names := environment_names G ++ term_names e ++ term_names A).
    destruct (outside_above (L ++ names) (largest B)) as [x [Hx Hnames]].
    unfold names in Hnames. repeat rewrite in_app_iff in Hnames.
    assert (HL : ~ In x L) by tauto.
    pose proof (@utyping_substitute x a _ _ _ (Hbody x HL) G A H0
      (@typing_substitution_head G x e A a
        ltac:(tauto) ltac:(tauto) ltac:(tauto) H0 H1)) as Hout.
    eapply u_alpha; [apply alpha_sym; eapply alpha_instantiate;
        [apply same_rebind; exact Hx | apply alpha_refl] |
      apply alpha_refl | exact Hout].
  - eapply u_alpha; [eassumption | apply alpha_refl | exact IHutyping].
Qed.

Local Lemma unified_to_u :
  (forall G e1 e2 A, sub G e1 e2 A -> utyping G e1 A /\ utyping G e2 A) /\
  (forall G, wf G -> uenv G).
Proof.
  apply sub_wf_ind; intros.
  all: repeat match goal with H : utyping _ _ _ /\ utyping _ _ _ |- _ => destruct H end.
  - split; constructor; auto.
  - split; eauto using u_var.
  - split; eauto using u_var, utyping_uenv.
  - split; eauto using u_top, utyping_regular.
  - split; eauto using u_top.
  - split; eapply u_abs with (L := L); auto;
      intros x Hx; specialize (H1 x Hx); tauto.
  - split; eapply u_app; eauto using unified_dsub.
  - split; eapply u_prod with (L := L); auto.
    + eapply u_sub; [eassumption | eapply unified_dsub; eassumption | eassumption].
    + intros x Hx. specialize (H2 x Hx). tauto.
    + intros x Hx. specialize (H3 x Hx). tauto.
  - split; eauto using u_up.
  - split; eauto using u_down.
  - split; eapply u_sub; eauto using unified_dsub.
  - split; eapply u_alpha; eassumption.
  - constructor.
  - constructor; auto.
Qed.

Local Lemma typing_check_alpha G t A B :
  alpha A B -> dtyping inf G t B -> dtyping chk G t A.
Proof.
  intros H Ht. apply dtyping_chk. eapply dtyping_alpha; eauto using alpha_refl.
Qed.

Local Lemma identity_env_includes G : env_includes G G.
Proof. intros x e A H. eauto using alpha_refl. Qed.

Local Lemma synth_binder_context G x e A t T :
  fresh x G -> dtyping inf G t A -> alpha [#t#] e ->
  dtyping inf G T trm_star -> alpha [#T#] A ->
  dwf (extend G x (bind_sub [#t#] [#T#])) /\
  env_includes (extend G x (bind_sub e A)) (extend G x (bind_sub [#t#] [#T#])).
Proof.
  intros Hx Ht He HT HA. split.
  - eapply dwf_cons with (e := t) (A := T); eauto using typing_check_alpha, dtyping_chk, alpha_refl.
  - apply env_includes_extend; eauto using identity_env_includes, alpha_sym.
Qed.

Local Lemma u_to_synthesis :
  (forall G e A, utyping G e A -> synthesizes G e A) /\
  (forall G, uenv G -> dwf G).
Proof.
  apply utyping_uenv_ind; unfold synthesizes; intros.
  - exists trm_star. eauto using dtyping_star, alpha_refl.
  - exists (trm_var_f x). eauto using dtyping_var, alpha_refl.
  - destruct H as [t [Ht Ha]].
    exists (trm_anno trm_top t). split.
    + eapply dtyping_alpha; [apply alpha_refl | exact (alpha_sym Ha) |].
      eauto using dtyping_anno, dtyping_top, dtyping_chk.
    + apply alpha_refl.
  - destruct H as [t [Ht He]], H0 as [T [HT HA]].
    destruct (@reclose_synthesis G L p e A M B H1) as [q [M' [B' [L' [HM [HB Hbody]]]]]].
    exists (trm_abs q t T M'). split.
    + eapply dtyping_alpha with (b1 := trm_prod q [#t#] [#T#] B'); [apply alpha_refl | |].
      * simpl. repeat split; eauto using same_sym.
      * eapply dtyping_lam with (L := L' ++ map fst G); eauto using typing_check_alpha, dtyping_chk.
        intros x Hx. rewrite in_app_iff in Hx.
        assert (Hfresh : fresh x G) by (unfold fresh; tauto).
        destruct (@synth_binder_context G x e A t T Hfresh Ht He HT HA) as [HG HI].
        eapply dtyping_env_includes; [apply Hbody; tauto | exact HG | exact HI].
    + exact (conj He (conj HA HM)).
  - destruct H as [f' [Hf Hfa]], H0 as [a' [Ha Haa]].
    exists (trm_app f' a'). split.
    + eapply dtyping_alpha with (b1 := instantiate p B [#a'#]); [apply alpha_refl | |].
      * eapply alpha_instantiate; [apply same_refl | exact (alpha_sym Haa)].
      * eapply dtyping_app; [eauto using dtyping_chk | | exact Hf].
        eapply dsub_alpha; [exact Haa | apply alpha_refl | eassumption].
    + exact (conj Hfa Haa).
  - destruct H as [t [Ht He]], H0 as [T [HT HA]].
    destruct (@reclose_synthesis G L p e A B trm_star H1) as [q [B' [C [L' [HB [HC Hbody]]]]]].
    destruct C; try contradiction.
    exists (trm_prod q t T B'). split.
    + eapply dtyping_pi with (L := L' ++ map fst G); eauto using typing_check_alpha, dtyping_chk.
      intros x Hx. rewrite in_app_iff in Hx.
      assert (Hfresh : fresh x G) by (unfold fresh; tauto).
      destruct (@synth_binder_context G x e A t T Hfresh Ht He HT HA) as [HG HI].
      apply dtyping_chk.
      eapply dtyping_env_includes; [apply Hbody; tauto | exact HG | exact HI].
    + exact (conj He (conj HA HB)).
  - destruct H as [T [HT HA]], H0 as [t [Ht He]].
    exists (trm_castup T t). split.
    + eapply dtyping_alpha with (b1 := [#T#]); [apply alpha_refl | exact (alpha_sym HA) |].
      eapply dtyping_castup; [apply dtyping_chk; exact HT | exact Ht |].
      rewrite (plain_erase (proj2 (utyping_plain u0))).
      eapply reduct_alpha; [exact HA | exact r | apply alpha_refl].
    + exact (conj HA He).
  - destruct H as [T [HT HA]], H0 as [t [Ht He]].
    exists (trm_anno (trm_castdn t) T). split.
    + eapply dtyping_alpha with (b1 := [#T#]); [apply alpha_refl | exact (alpha_sym HA) |].
      apply dtyping_anno; [| apply dtyping_chk; exact HT].
      eapply dtyping_castdn; [apply dtyping_chk; exact HT | exact Ht |].
      rewrite (plain_erase (proj2 (utyping_plain u0))).
      eapply reduct_alpha; [apply alpha_refl | exact r | exact (alpha_sym HA)].
    + exact He.
  - destruct H as [t [Ht He]], H0 as [T [HT HB]].
    exists (trm_anno t T). split; [| exact He].
    eapply dtyping_alpha with (b1 := [#T#]); [apply alpha_refl | exact (alpha_sym HB) |].
    apply dtyping_anno; [| apply dtyping_chk; exact HT].
    eapply dtyping_sub; [exact Ht | | apply dtyping_chk; exact HT].
    eapply dsub_alpha; [apply alpha_refl | exact HB | exact d].
  - destruct H as [t [Ht Ha]]. exists t. split.
    + eapply dtyping_alpha; [apply alpha_refl | eassumption | exact Ht].
    + eapply alpha_trans; [exact Ha | now apply alpha_sym].
  - constructor.
  - destruct H as [t [Ht He]], H0 as [T [HT HA]].
    eapply dwf_cons with (e := t) (A := T); eauto using typing_check_alpha, dtyping_chk.
Qed.

Theorem sub_to_bidir : forall G e1 e2 A,
  sub G e1 e2 A ->
  dsub G e1 e2 /\
  exists e1' e2',
    dtyping inf G e1' A /\ dtyping inf G e2' A /\
    alpha [#e1'#] e1 /\ alpha [#e2'#] e2.
Proof.
  intros G e1 e2 A H. split; [now apply (unified_dsub H) |].
  destruct (proj1 unified_to_u _ _ _ _ H) as [H1 H2].
  destruct (proj1 u_to_synthesis _ _ _ H1) as [t1 [Ht1 Ha1]].
  destruct (proj1 u_to_synthesis _ _ _ H2) as [t2 [Ht2 Ha2]].
  exists t1, t2. auto.
Qed.

Local Lemma sub_change G a b A a' b' A' :
  sub G a b A -> alpha a' a -> alpha b' b -> alpha A' A -> sub G a' b' A'.
Proof. intros; eauto using sub_alpha. Qed.

(* Keep the structural premises of a unified derivation through alpha conversion and subsumption. *)
Inductive sub_frame (G : env) : trm -> trm -> Prop :=
  | sframe_star : sub_frame G trm_star trm_star
  | sframe_var x : sub_frame G (trm_var_f x) (trm_var_f x)
  | sframe_bound x e A f :
      binds x (bind_sub e A) G -> sub G e f A ->
      sub_frame G (trm_var_f x) f
  | sframe_top e : sub_frame G e trm_top
  | sframe_abs p q r e f A C M N B L :
      alpha e f -> alpha A C -> sub G e e A -> sub G A A trm_star ->
      (forall x, ~ In x L ->
        sub (extend G x (bind_sub e A))
          (instantiate p M (trm_var_f x)) (instantiate q N (trm_var_f x))
          (instantiate r B (trm_var_f x))) ->
      (forall x, ~ In x L ->
        sub (extend G x (bind_sub e A)) (instantiate r B (trm_var_f x))
          (instantiate r B (trm_var_f x)) trm_star) ->
      sub_frame G (trm_abs p e A M) (trm_abs q f C N)
  | sframe_app f g a b p e A B :
      alpha a b -> sub G f g (trm_prod p e A B) -> sub G a e A ->
      sub_frame G (trm_app f a) (trm_app g b)
  | sframe_prod p q e f A B C D L :
      alpha e f -> sub G C A trm_star -> sub G e e C -> sub G A A trm_star ->
      (forall x, ~ In x L ->
        sub (extend G x (bind_sub e A)) (instantiate p B (trm_var_f x))
          (instantiate p B (trm_var_f x)) trm_star) ->
      (forall x, ~ In x L ->
        sub (extend G x (bind_sub e C)) (instantiate p B (trm_var_f x))
          (instantiate q D (trm_var_f x)) trm_star) ->
      sub_frame G (trm_prod p e A B) (trm_prod q f C D)
  | sframe_up A B e f T :
      alpha A B -> sub G A A trm_star -> sub G e f T -> reduct A T ->
      sub_frame G (trm_castup A e) (trm_castup B f)
  | sframe_down e f A T :
      sub G A A trm_star -> sub G e f T -> reduct T A ->
      sub_frame G (trm_castdn e) (trm_castdn f).

Local Lemma sub_frame_alpha G a b :
  sub_frame G a b ->
  forall a' b', alpha a' a -> alpha b' b -> sub_frame G a' b'.
Proof.
  induction 1; intros left right Ha Hb.
  - destruct left, right; inversion Ha; inversion Hb. constructor.
  - destruct left, right; inversion Ha; inversion Hb; subst. constructor.
  - destruct left; inversion Ha; subst.
    eapply sframe_bound; eauto using sub_change, alpha_refl.
  - destruct right; inversion Hb. constructor.
  - destruct left, right; simpl in Ha, Hb; try contradiction.
    destruct Ha as [He [HA HM]], Hb as [Hf [HC HN]].
    assert (Hleft : sub G left1 left1 left2) by eauto using sub_change.
    assert (Hdom : sub G left2 left2 trm_star) by eauto using sub_change, alpha_refl.
    assert (Henv : forall x, fresh x G ->
      wf (extend G x (bind_sub left1 left2)) /\
      env_includes (extend G x (bind_sub e A)) (extend G x (bind_sub left1 left2))).
    { intros x Hx. split; eauto using wf_cons, env_includes_extend, identity_env_includes, alpha_sym. }
    eapply sframe_abs with (r := r) (B := B) (L := L ++ map fst G);
      eauto using alpha_trans, alpha_sym.
    + intros x Hx. rewrite in_app_iff in Hx.
      assert (HL : ~ In x L) by tauto.
      destruct (Henv x) as [HG HI]; [unfold fresh; tauto |].
      eapply sub_change; [eapply sub_env_includes; [apply H3; exact HL | exact HG | exact HI] | | |].
      * eapply alpha_instantiate; [exact HM | apply alpha_refl].
      * eapply alpha_instantiate; [exact HN | apply alpha_refl].
      * apply alpha_refl.
    + intros x Hx. rewrite in_app_iff in Hx.
      assert (HL : ~ In x L) by tauto.
      destruct (Henv x) as [HG HI]; [unfold fresh; tauto |].
      eapply sub_env_includes; [apply H4; exact HL | exact HG | exact HI].
  - destruct left, right; simpl in Ha, Hb; try contradiction.
    destruct Ha as [Hf Ha], Hb as [Hg Hb].
    eapply sframe_app; eauto using alpha_trans, alpha_sym, sub_change, alpha_refl.
  - destruct left, right; simpl in Ha, Hb; try contradiction.
    destruct Ha as [He [HA HB]], Hb as [Hf [HC HD]].
    assert (Hdom : sub G right2 left2 trm_star) by eauto using sub_change, alpha_refl.
    assert (Hbound : sub G left1 left1 right2) by eauto using sub_change.
    assert (Hleft : sub G left2 left2 trm_star) by eauto using sub_change, alpha_refl.
    eapply sframe_prod with (L := L ++ map fst G); eauto using alpha_trans, alpha_sym.
    + intros x Hx. rewrite in_app_iff in Hx.
      assert (HL : ~ In x L) by tauto.
      eapply sub_change; [eapply sub_env_includes; [apply H3; exact HL | |] | | |].
      * apply wf_cons; eauto using sub_sub. unfold fresh; tauto.
      * eauto using env_includes_extend, identity_env_includes, alpha_sym.
      * eapply alpha_instantiate; [exact HB | apply alpha_refl].
      * eapply alpha_instantiate; [exact HB | apply alpha_refl].
      * apply alpha_refl.
    + intros x Hx. rewrite in_app_iff in Hx.
      assert (HL : ~ In x L) by tauto.
      eapply sub_change; [eapply sub_env_includes; [apply H4; exact HL | |] | | |].
      * apply wf_cons; eauto using unified_left_refl. unfold fresh; tauto.
      * eauto using env_includes_extend, identity_env_includes, alpha_sym.
      * eapply alpha_instantiate; [exact HB | apply alpha_refl].
      * eapply alpha_instantiate; [exact HD | apply alpha_refl].
      * apply alpha_refl.
  - destruct left, right; simpl in Ha, Hb; try contradiction.
    destruct Ha as [HA He], Hb as [HB Hf].
    eapply sframe_up; eauto using alpha_trans, alpha_sym, sub_change, reduct_alpha, alpha_refl.
  - destruct left, right; simpl in Ha, Hb; try contradiction.
    eapply sframe_down; eauto using sub_change, alpha_refl.
Qed.

Local Lemma sub_to_frame G a b A : sub G a b A -> sub_frame G a b.
Proof.
  induction 1; eauto using sub_frame, sub_frame_alpha, alpha_refl.
Qed.

Local Lemma sub_abs_alpha G p q r e f A C M N B L :
  alpha e f -> alpha A C -> sub G e e A -> sub G A A trm_star ->
  (forall x, ~ In x L ->
    sub (extend G x (bind_sub e A)) (instantiate p M (trm_var_f x))
      (instantiate q N (trm_var_f x)) (instantiate r B (trm_var_f x))) ->
  (forall x, ~ In x L ->
    sub (extend G x (bind_sub e A)) (instantiate r B (trm_var_f x))
      (instantiate r B (trm_var_f x)) trm_star) ->
  sub G (trm_abs p e A M) (trm_abs q f C N) (trm_prod r e A B).
Proof.
  intros Hf HC He HA Hbody Htype.
  pose (z := S (Nat.max (largest M) (Nat.max (largest N) (largest B)))).
  assert (HM : same (z :: nil) (p :: nil) (instantiate p M (trm_var_f z)) M)
    by (apply same_rebind; unfold z; lia).
  assert (HN : same (z :: nil) (q :: nil) (instantiate q N (trm_var_f z)) N)
    by (apply same_rebind; unfold z; lia).
  assert (HB : same (z :: nil) (r :: nil) (instantiate r B (trm_var_f z)) B)
    by (apply same_rebind; unfold z; lia).
  eapply sub_alpha with
    (a1 := trm_abs z e A (instantiate p M (trm_var_f z)))
    (b1 := trm_abs z e A (instantiate q N (trm_var_f z)))
    (c1 := trm_prod z e A (instantiate r B (trm_var_f z))).
  - simpl. repeat split; eauto using same_refl, same_sym.
  - simpl. repeat split; apply same_sym; assumption.
  - simpl. repeat split; eauto using same_refl, same_sym.
  - eapply sub_abs with (L := L); auto.
    + intros x Hx. eapply sub_change; [apply Hbody; exact Hx | | |];
        eapply alpha_instantiate; eauto using alpha_refl.
    + intros x Hx. eapply sub_change; [apply Htype; exact Hx | | |];
        eauto using alpha_instantiate, alpha_refl.
Qed.

Local Lemma sub_prod_alpha G p q e f A B C D L :
  alpha e f -> sub G C A trm_star -> sub G e e C -> sub G A A trm_star ->
  (forall x, ~ In x L ->
    sub (extend G x (bind_sub e A)) (instantiate p B (trm_var_f x))
      (instantiate p B (trm_var_f x)) trm_star) ->
  (forall x, ~ In x L ->
    sub (extend G x (bind_sub e C)) (instantiate p B (trm_var_f x))
      (instantiate q D (trm_var_f x)) trm_star) ->
  sub G (trm_prod p e A B) (trm_prod q f C D) trm_star.
Proof.
  intros Hf Hdom He HA Hbody Hpair.
  pose (z := S (Nat.max (largest B) (largest D))).
  assert (HB : same (z :: nil) (p :: nil) (instantiate p B (trm_var_f z)) B)
    by (apply same_rebind; unfold z; lia).
  assert (HD : same (z :: nil) (q :: nil) (instantiate q D (trm_var_f z)) D)
    by (apply same_rebind; unfold z; lia).
  eapply sub_alpha with
    (a1 := trm_prod z e A (instantiate p B (trm_var_f z)))
    (b1 := trm_prod z e C (instantiate q D (trm_var_f z))).
  - simpl. repeat split; eauto using same_refl, same_sym.
  - simpl. repeat split; eauto using same_refl, same_sym.
  - apply alpha_refl.
  - eapply sub_prod with (L := L); auto.
    + intros x Hx. eapply sub_change; [apply Hbody; exact Hx | | |];
        eauto using alpha_instantiate, alpha_refl.
    + intros x Hx. eapply sub_change; [apply Hpair; exact Hx | | |];
        eauto using alpha_instantiate, alpha_refl.
Qed.

Local Lemma sub_retype_non_top G a a' A :
  sub G a a' A -> forall b B, b <> trm_top -> sub G a b B -> sub G a b A.
Proof.
  induction 1; intros target T Hnt HR.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    now apply sub_ax.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    + eauto using sub_var_refl.
    + assert (bind_sub e A = bind_sub e0 A0) by (unfold binds in *; congruence).
      inversion H1; subst. eauto using sub_var_trans.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    + eauto using sub_var_refl, unified_wf.
    + assert (bind_sub e1 A = bind_sub e A0) by (unfold binds in *; congruence).
      inversion H1; subst. eauto using sub_var_trans.
  - eauto.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; contradiction.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_abs_alpha with (r := p) (B := B) (L := L ++ L0); eauto.
    + intros x Hx. rewrite in_app_iff in Hx.
      destruct (instantiate q N (trm_var_f x)) eqn:HN;
        try solve [eapply H2; [tauto | discriminate | rewrite <- HN; apply H14; tauto]].
      apply sub_top. eapply unified_left_refl. apply H1. tauto.
    + intros x Hx. rewrite in_app_iff in Hx. apply H3. tauto.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_change with (a := trm_app e1 A) (b := trm_app g A) (A := instantiate p C A).
    + eapply sub_app; [|exact H0].
      destruct g; try (eapply IHsub1; [discriminate | eassumption]).
      apply sub_top. eauto using unified_left_refl.
    + apply alpha_refl.
    + simpl. split; eauto using same_refl, same_sym.
    + apply alpha_refl.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eauto using sub_prod_alpha.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_change with (a := trm_castup B e1) (b := trm_castup B f) (A := B).
    + apply sub_castup with (A := A); auto.
      destruct f; try (eapply IHsub2; [discriminate | eassumption]).
      apply sub_top. eauto using unified_left_refl.
    + apply alpha_refl.
    + simpl. split; eauto using same_refl, same_sym.
    + apply alpha_refl.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    apply sub_castdn with (A := A); auto.
    destruct f; try (eapply IHsub2; [discriminate | eassumption]).
    apply sub_top. eauto using unified_left_refl.
  - eapply sub_sub with (A := A); eauto.
  - eapply sub_change with (a := a1) (b := target) (A := c1); auto using alpha_refl.
    eapply IHsub; [exact Hnt |].
    eapply sub_change; eauto using alpha_sym, alpha_refl.
Qed.

Local Lemma sub_retype G a a' A b B :
  sub G a a' A -> sub G a b B -> sub G a b A.
Proof.
  intros HL HR. destruct b; try (eapply sub_retype_non_top; [exact HL | discriminate | exact HR]).
  apply sub_top. eapply unified_left_refl. exact HL.
Qed.

(* Narrow a declaration by retaining its bound and reducing its declared type. *)
Local Definition narrower_env G K :=
  forall x e A, binds x (bind_sub e A) G ->
    exists f B, binds x (bind_sub f B) K /\ alpha e f /\ sub K B A trm_star.

Local Lemma narrower_extend G K x e f A B :
  fresh x K -> wf (extend K x (bind_sub f B)) ->
  alpha e f -> sub K B A trm_star -> narrower_env G K ->
  narrower_env (extend G x (bind_sub e A)) (extend K x (bind_sub f B)).
Proof.
  intros HF HW He HA HG y g C. unfold binds; simpl.
  destruct (y =? x); intro Hy.
  - inversion Hy; subst g C. exists f, B. repeat split; auto.
    eapply sub_env_includes; eauto using env_includes_fresh.
  - destruct (HG _ _ _ Hy) as [g' [C' [Hb [Hg HC]]]].
    exists g', C'. repeat split; auto.
    eapply sub_env_includes; eauto using env_includes_fresh.
Qed.

Local Lemma sub_narrower_env G a b A :
  sub G a b A -> forall K, wf K -> narrower_env G K -> sub K a b A.
Proof.
  induction 1; intros K HK Hn;
    try solve [eauto using sub].
  - destruct (Hn _ _ _ H0) as [f [B [Hb [_ HT]]]].
    eapply sub_sub; [eapply sub_var_refl; eassumption | exact HT].
  - destruct (Hn _ _ _ H) as [f [B [Hb [He HT]]]].
    eapply sub_sub; [eapply sub_var_trans; [exact Hb |] | exact HT].
    eapply sub_retype; [exact (proj1 (unified_bound_typing HK Hb)) |].
    eapply sub_change; [apply IHsub; eassumption | exact (alpha_sym He) | apply alpha_refl | apply alpha_refl].
  - eapply sub_abs with (L := L ++ map fst K); eauto.
    all: intros x Hx; rewrite in_app_iff in Hx.
    all: assert (HL : ~ In x L) by tauto; assert (HF : fresh x K) by (unfold fresh; tauto).
    all: assert (HW : wf (extend K x (bind_sub e1 A))) by eauto using wf_cons.
    all: first [apply H2 | apply H4]; eauto using narrower_extend, alpha_refl.
  - eapply sub_prod with (L := L ++ map fst K); eauto.
    all: intros x Hx; rewrite in_app_iff in Hx.
    all: assert (HL : ~ In x L) by tauto; assert (HF : fresh x K) by (unfold fresh; tauto).
    + assert (HW : wf (extend K x (bind_sub e A))).
      { apply wf_cons; auto. eapply sub_sub; [apply IHsub2 | apply IHsub1]; auto. }
      apply H3; eauto using narrower_extend, alpha_refl.
    + assert (HA' : sub K A' A' trm_star) by eauto using unified_left_refl.
      assert (HW : wf (extend K x (bind_sub e A'))) by eauto using wf_cons.
      apply H5; eauto using narrower_extend, alpha_refl.
Qed.

Local Lemma narrower_env_refl G : wf G -> narrower_env G G.
Proof.
  intros HG x e A Hb. exists e, A. repeat split; auto using alpha_refl.
  exact (proj2 (unified_bound_typing HG Hb)).
Qed.

Local Lemma sub_narrow_head G x e A C a b T :
  fresh x G -> sub G e e C -> sub G C A trm_star ->
  sub (extend G x (bind_sub e A)) a b T ->
  sub (extend G x (bind_sub e C)) a b T.
Proof.
  intros HF He HC H.
  assert (HW : wf (extend G x (bind_sub e C))) by eauto using wf_cons, unified_left_refl.
  eapply sub_narrower_env; [exact H | exact HW |].
  eauto using narrower_extend, narrower_env_refl, alpha_refl, unified_wf.
Qed.

Local Lemma sub_trans G a b c A B :
  sub G a b A -> sub G b c B -> sub G a c A.
Proof.
  cut (forall n G a b c A B, term_size b = n ->
    sub G a b A -> sub G b c B -> sub G a c A).
  { intros H. apply H with (n := term_size b) (B := B); auto. }
  clear G a b c A B.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros G a b c A B Hsize HL HR.
  assert (Htop : c = trm_top \/ c <> trm_top) by (destruct c; auto; right; discriminate).
  destruct Htop as [-> | Hnt].
  { apply sub_top. exact (unified_left_refl HL). }
  revert c B Hsize HR Hnt.
  induction HL; intros target T Hsize HR Hnt.
  - eapply sub_retype; [apply sub_ax; exact H | exact HR].
  - eapply sub_retype; [eapply sub_var_refl; eassumption | exact HR].
  - eapply sub_var_trans; [exact H | eauto].
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; contradiction.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; contradiction.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_abs_alpha with (r := p) (B := B) (L := L ++ L0); eauto.
    + intros x Hx. rewrite in_app_iff in Hx.
      eapply IH with (m := term_size e2') (b := instantiate p e2' (trm_var_f x)).
      * simpl; lia.
      * apply instantiate_var_size.
      * apply H. tauto.
      * match goal with
        | Hbody : forall z, ~ In z L0 ->
          sub _ (instantiate p e2' (trm_var_f z)) _ _ |- _ => apply Hbody; tauto
        end.
    + intros x Hx. rewrite in_app_iff in Hx. apply H1. tauto.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_change with (a := trm_app e1 A) (b := trm_app g A) (A := instantiate p C A).
    + eapply sub_app; [|exact HL2].
      eapply IH with (m := term_size e2) (b := e2); simpl; eauto; lia.
    + apply alpha_refl.
    + simpl. split; eauto using same_refl, same_sym.
    + apply alpha_refl.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_prod_alpha with (L := L ++ L0 ++ map fst G); eauto.
    + eapply IH with (m := term_size A') (b := A'); simpl; eauto; lia.
    + intros x Hx. repeat rewrite in_app_iff in Hx. apply H. tauto.
    + intros x Hx. repeat rewrite in_app_iff in Hx.
      eapply IH with (m := term_size B') (b := instantiate p B' (trm_var_f x)).
      * simpl; lia.
      * apply instantiate_var_size.
      * eapply sub_narrow_head.
        -- unfold fresh. tauto.
        -- eassumption.
        -- eassumption.
        -- apply H1. tauto.
      * match goal with
        | Hbody : forall z, ~ In z L0 ->
          sub _ (instantiate p B' (trm_var_f z)) _ _ |- _ => apply Hbody; tauto
        end.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_change with (a := trm_castup B e1) (b := trm_castup B f) (A := B).
    + eapply sub_castup; [exact HL1 | | exact H].
      eapply IH with (m := term_size e2) (b := e2); simpl; eauto; lia.
    + apply alpha_refl.
    + simpl. split; eauto using same_refl, same_sym.
    + apply alpha_refl.
  - pose proof (sub_to_frame HR) as HF. inversion HF; subst; try contradiction.
    eapply sub_castdn; [exact HL1 | | exact H].
    eapply IH with (m := term_size e2) (b := e2); simpl; eauto; lia.
  - eapply sub_sub with (A := A); eauto.
  - eapply sub_change with (a := a1) (b := target) (A := c1); auto using alpha_refl.
    eapply IHHL with (B := T); auto.
    + rewrite <- Hsize. symmetry. eapply same_size; eassumption.
    + eapply sub_change; [exact HR | now apply alpha_sym | apply alpha_refl | apply alpha_refl].
Qed.

Local Definition unified_substitution x u G K :=
  forall y e A, binds y (bind_sub e A) G ->
    if x =? y then sub K u (instantiate x e u) (instantiate x A u)
    else exists f B, binds y (bind_sub f B) K /\
      alpha (instantiate x e u) f /\ alpha (instantiate x A u) B.

Local Lemma unified_substitution_extend x u G K y e A :
  x <> y -> fresh y K ->
  wf (extend K y (bind_sub (instantiate x e u) (instantiate x A u))) ->
  unified_substitution x u G K ->
  unified_substitution x u (extend G y (bind_sub e A))
    (extend K y (bind_sub (instantiate x e u) (instantiate x A u))).
Proof.
  intros Hxy HF HW HC z f B. unfold binds; simpl.
  destruct (z =? y) eqn:Hz; intro Hb.
  - apply Nat.eqb_eq in Hz; subst z. inversion Hb; subst f B.
    rewrite (proj2 (Nat.eqb_neq _ _) Hxy).
    eauto using alpha_refl.
  - specialize (HC _ _ _ Hb). destruct (x =? z).
    + eapply sub_env_includes; eauto using env_includes_fresh.
    + destruct HC as [f' [B' [Hf [He HA]]]]. exists f', B'. auto.
Qed.

Local Lemma sub_substitute x u G a b A :
  sub G a b A -> lc_trm u ->
  forall K, wf K -> unified_substitution x u G K ->
    sub K (instantiate x a u) (instantiate x b u) (instantiate x A u).
Proof.
  intros H Hu. induction H; intros K HK HC.
  - simpl. auto using sub_ax.
  - rewrite instantiate_var. specialize (HC _ _ _ H0).
    destruct (x =? x5).
    + eauto using unified_left_refl.
    + destruct HC as [f [B [Hb [_ HA]]]].
      eapply sub_change; [eapply sub_var_refl; eassumption | apply alpha_refl | apply alpha_refl | exact HA].
  - rewrite instantiate_var. specialize (IHsub _ HK HC).
    specialize (HC _ _ _ H). destruct (x =? x5).
    + eauto using sub_trans.
    + destruct HC as [f [B [Hb [He HA]]]].
      eapply sub_change with (A := B); try (apply alpha_refl); auto.
      eapply sub_var_trans; [exact Hb |].
      eapply sub_change; [exact IHsub | exact (alpha_sym He) | apply alpha_refl | exact (alpha_sym HA)].
  - simpl. auto using sub_top.
  - simpl. auto using sub_top_refl.
  - pose (r := S (Nat.max x (Nat.max (largest u)
      (Nat.max (largest e2) (Nat.max (largest e2') (largest B)))))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (HM : largest e2 < r) by (unfold r; lia).
    assert (HN : largest e2' < r) by (unfold r; lia).
    assert (HB : largest B < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply sub_alpha;
      [exact (@instantiate_abs x u p e1 A e2 r Hxr HM Hru) |
       exact (@instantiate_abs x u p e1 A e2' r Hxr HN Hru) |
       exact (@instantiate_prod x u p e1 A B r Hxr HB Hru) |].
    eapply sub_abs with (L := x :: L ++ map fst K); eauto.
    all: intros y Hy; simpl in Hy; rewrite in_app_iff in Hy.
    all: assert (Hxy : x <> y) by tauto; assert (HL : ~ In y L) by tauto.
    all: assert (HF : fresh y K) by (unfold fresh; tauto).
    all: assert (HW : wf (extend K y (bind_sub (instantiate x e1 u) (instantiate x A u))))
      by eauto using wf_cons.
    all: assert (Hctx : unified_substitution x u (extend G y (bind_sub e1 A))
      (extend K y (bind_sub (instantiate x e1 u) (instantiate x A u))))
      by eauto using unified_substitution_extend.
    + eapply sub_alpha;
        [exact (@instantiate_open_var x u p e2 r y Hxr HM Hru Hxy) |
         exact (@instantiate_open_var x u p e2' r y Hxr HN Hru Hxy) |
         exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |].
      auto.
    + eapply sub_alpha;
        [exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |
         exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |
         apply alpha_refl |].
      auto.
  - pose (r := S (Nat.max x (Nat.max (largest u) (largest C)))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (HC' : largest C < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply sub_alpha; [apply instantiate_app | apply instantiate_app |
      exact (@instantiate_substitute x u p C r A Hxr HC' Hru) |].
    eapply sub_app; [|eauto].
    eapply sub_alpha; [apply alpha_refl | apply alpha_refl |
      exact (alpha_sym (@instantiate_prod x u p e3 B C r Hxr HC' Hru)) | eauto].
  - pose (r := S (Nat.max x (Nat.max (largest u) (Nat.max (largest B) (largest B'))))).
    assert (Hxr : x <> r) by (unfold r; lia).
    assert (HB : largest B < r) by (unfold r; lia).
    assert (HB' : largest B' < r) by (unfold r; lia).
    assert (Hru : largest u < r) by (unfold r; lia).
    eapply sub_alpha;
      [exact (@instantiate_prod x u p e A B r Hxr HB Hru) |
       exact (@instantiate_prod x u p e A' B' r Hxr HB' Hru) | apply alpha_refl |].
    eapply sub_prod with (L := x :: L ++ map fst K); eauto.
    all: intros y Hy; simpl in Hy; rewrite in_app_iff in Hy.
    all: assert (Hxy : x <> y) by tauto; assert (HL : ~ In y L) by tauto.
    all: assert (HF : fresh y K) by (unfold fresh; tauto).
    + assert (HW : wf (extend K y (bind_sub (instantiate x e u) (instantiate x A u)))).
      { apply wf_cons; auto. eapply sub_sub; [apply IHsub2 | apply IHsub1]; auto. }
      eapply sub_alpha;
        [exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |
         exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) | apply alpha_refl |].
      eauto using unified_substitution_extend.
    + assert (HW : wf (extend K y (bind_sub (instantiate x e u) (instantiate x A' u))))
        by eauto using wf_cons, unified_left_refl.
      eapply sub_alpha;
        [exact (@instantiate_open_var x u p B r y Hxr HB Hru Hxy) |
         exact (@instantiate_open_var x u p B' r y Hxr HB' Hru Hxy) | apply alpha_refl |].
      eauto using unified_substitution_extend.
  - eapply sub_alpha; [apply instantiate_up | apply instantiate_up | apply alpha_refl |].
    eauto using sub_castup, reduct_substitute.
  - eapply sub_alpha; [apply instantiate_down | apply instantiate_down | apply alpha_refl |].
    eauto using sub_castdn, reduct_substitute.
  - eauto using sub_sub.
  - eapply sub_alpha; try (eapply instantiate_alpha; [eassumption | apply alpha_refl]).
    eauto.
Qed.

Local Lemma unified_substitution_head G x e A a :
  ~ In x (environment_names G) -> ~ In x (term_names e) -> ~ In x (term_names A) ->
  sub G a e A -> unified_substitution x a (extend G x (bind_sub e A)) G.
Proof.
  intros HG He HA Hsub y f B Hbind.
  unfold binds in Hbind; simpl in Hbind.
  rewrite Nat.eqb_sym. destruct (y =? x) eqn:Hy.
  - inversion Hbind; subst f B. eapply sub_change; [exact Hsub | apply alpha_refl | |];
      apply instantiate_fresh; auto.
  - exists f, B. repeat split; auto; apply instantiate_fresh; intro Hin;
      destruct (binding_names Hbind); auto.
Qed.

Local Lemma unified_product_parts G p e A B T :
  sub G (trm_prod p e A B) (trm_prod p e A B) T ->
  sub G e e A /\ sub G A A trm_star /\
  exists L, forall x, ~ In x L ->
    sub (extend G x (bind_sub e A)) (instantiate p B (trm_var_f x))
      (instantiate p B (trm_var_f x)) trm_star.
Proof. intro H. pose proof (sub_to_frame H) as HF. inversion HF; subst. eauto 8. Qed.

Local Lemma sub_regular_and_right G a b A :
  sub G a b A -> sub G A A trm_star /\ sub G b b A.
Proof.
  induction 1.
  all: repeat match goal with H : sub _ _ _ _ /\ sub _ _ _ _ |- _ => destruct H end.
  - split; now apply sub_ax.
  - split; eauto using sub_var_refl. exact (proj2 (unified_bound_typing H H0)).
  - auto.
  - split; eauto using sub_top_refl.
  - split; eauto using sub_top_refl.
  - split.
    + eapply sub_prod with (L := L); eauto.
    + eapply sub_abs with (L := L); eauto.
      intros x Hx. specialize (H2 x Hx). tauto.
  - split; [| eapply sub_app; eassumption].
    assert (HP : sub G (trm_prod p e3 B C) (trm_prod p e3 B C) trm_star) by assumption.
    destruct (unified_product_parts HP) as [He [HA [L Hbody]]].
    set (names := environment_names G ++ term_names e3 ++ term_names B).
    destruct (outside_above (L ++ names) (largest C)) as [x [Hx Hnames]].
    unfold names in Hnames. repeat rewrite in_app_iff in Hnames.
    assert (HL : ~ In x L) by tauto.
    assert (Hlc : lc_trm A) by (apply plain_lc; apply unified_plain in H0; tauto).
    pose proof (@sub_substitute x A _ _ _ _ (Hbody x HL) Hlc G (unified_wf H0)
      (@unified_substitution_head G x e3 B A ltac:(tauto) ltac:(tauto) ltac:(tauto) H0)) as HS.
    assert (Halpha : alpha (instantiate p C A) (instantiate x (instantiate p C (trm_var_f x)) A)).
    { apply alpha_sym. eapply alpha_instantiate; [apply same_rebind; exact Hx | apply alpha_refl]. }
    eapply sub_change; [exact HS | exact Halpha | exact Halpha | apply alpha_refl].
  - split.
    + apply sub_ax. eauto using unified_wf.
    + assert (HA' : sub G A' A' trm_star) by eauto using unified_left_refl.
      eapply sub_prod with (L := L); eauto.
      all: intros x Hx; specialize (H5 x Hx); tauto.
  - split; eauto using sub_castup.
  - split; eauto using sub_castdn.
  - split; eauto using sub_sub.
  - split; eauto using sub_change, alpha_refl.
Qed.

Local Lemma sub_regular G a b A : sub G a b A -> sub G A A trm_star.
Proof. intro H. exact (proj1 (sub_regular_and_right H)). Qed.

Local Lemma unified_abs_parts G p e A M T :
  sub G (trm_abs p e A M) (trm_abs p e A M) T ->
  sub G e e A /\ sub G A A trm_star /\
  exists r B L, forall x, ~ In x L ->
    sub (extend G x (bind_sub e A)) (instantiate p M (trm_var_f x))
      (instantiate p M (trm_var_f x)) (instantiate r B (trm_var_f x)) /\
    sub (extend G x (bind_sub e A)) (instantiate r B (trm_var_f x))
      (instantiate r B (trm_var_f x)) trm_star.
Proof.
  intro H. pose proof (sub_to_frame H) as HF. inversion HF; subst.
  repeat split; auto. exists r, B, L. auto.
Qed.

Local Lemma unified_app_parts G f a T :
  sub G (trm_app f a) (trm_app f a) T ->
  exists p e A B, sub G f f (trm_prod p e A B) /\ sub G a e A.
Proof. intro H. pose proof (sub_to_frame H) as HF. inversion HF; subst. eauto 8. Qed.

Local Lemma unified_up_parts G A e T :
  sub G (trm_castup A e) (trm_castup A e) T ->
  sub G A A trm_star /\ exists B, sub G e e B /\ reduct A B.
Proof. intro H. pose proof (sub_to_frame H) as HF. inversion HF; subst. eauto 6. Qed.

Local Lemma unified_down_parts G e T :
  sub G (trm_castdn e) (trm_castdn e) T ->
  exists A B, sub G A A trm_star /\ sub G e e B /\ reduct B A.
Proof. intro H. pose proof (sub_to_frame H) as HF. inversion HF; subst. eauto 7. Qed.

Local Lemma sub_merge G a b :
  dsub G a b -> forall A B, sub G a a A -> sub G b b B -> sub G a b A.
Proof.
  induction 1; intros T U HL HR; try solve [eauto using sub_top].
  - destruct (unified_bound_typing (unified_wf HL) H) as [He HA].
    eapply sub_retype; [exact HL |].
    eapply sub_var_trans; [exact H | eauto].
  - destruct (unified_abs_parts HL) as [He [HA [r [B [L1 H1body]]]]].
    destruct (unified_abs_parts HR) as [_ [_ [s [C [L2 H2body]]]]].
    destruct (unified_plain He) as [Hpe [_ Hpa]].
    eapply sub_retype; [exact HL |].
    eapply sub_abs_alpha with (r := r) (B := B) (L := L ++ L1 ++ L2);
      auto using alpha_refl.
    + intros x Hx. repeat rewrite in_app_iff in Hx.
      assert (HXL : ~ In x L) by tauto.
      assert (HX1 : ~ In x L1) by tauto.
      assert (HX2 : ~ In x L2) by tauto.
      specialize (H1 x HXL). rewrite (plain_erase Hpe), (plain_erase Hpa) in H1.
      eapply H1; [exact (proj1 (H1body x HX1)) | exact (proj1 (H2body x HX2))].
    + intros x Hx. repeat rewrite in_app_iff in Hx.
      assert (HX1 : ~ In x L1) by tauto. exact (proj2 (H1body x HX1)).
  - destruct (unified_app_parts HL) as [p [e [B [C [Hf Ha]]]]].
    destruct (unified_app_parts HR) as [q [bound [D [E [Hg _]]]]].
    eapply sub_retype; [exact HL |].
    eapply sub_app; [eapply IHdsub; [exact Hf | exact Hg] | exact Ha].
  - destruct (unified_product_parts HL) as [He [HA [L1 H1body]]].
    destruct (unified_product_parts HR) as [Hec [HC [L2 H2body]]].
    destruct (unified_plain Hec) as [Hpe [_ Hpc]].
    assert (Hdom : sub G C A trm_star) by eauto.
    eapply sub_retype; [exact HL |].
    eapply sub_prod with (L := L ++ L1 ++ L2 ++ map fst G); auto.
    + intros x Hx. repeat rewrite in_app_iff in Hx. apply H1body. tauto.
    + intros x Hx. repeat rewrite in_app_iff in Hx.
      assert (HXL : ~ In x L) by tauto.
      assert (HX1 : ~ In x L1) by tauto.
      assert (HX2 : ~ In x L2) by tauto.
      assert (Hfresh : fresh x G) by (unfold fresh; tauto).
      specialize (H1 x HXL). rewrite (plain_erase Hpe), (plain_erase Hpc) in H1.
      eapply H1; [| exact (H2body x HX2)].
      exact (@sub_narrow_head _ _ _ _ _ _ _ _ Hfresh Hec Hdom (H1body x HX1)).
  - destruct (unified_up_parts HL) as [HA [B [H1 Hr]]].
    destruct (unified_up_parts HR) as [_ [C [H2 _]]].
    eapply sub_retype; [exact HL |].
    eapply sub_castup; [exact HA | eapply IHdsub; [exact H1 | exact H2] | exact Hr].
  - destruct (unified_down_parts HL) as [A [B [HA [H1 Hr]]]].
    destruct (unified_down_parts HR) as [C [D [_ [H2 _]]]].
    eapply sub_retype; [exact HL |].
    eapply sub_castdn; [exact HA | eapply IHdsub; [exact H1 | exact H2] | exact Hr].
  - eapply sub_change with (a := a1) (b := b1) (A := T); auto using alpha_refl.
    eapply IHdsub;
      eauto using sub_change, alpha_sym, alpha_refl.
Qed.

Local Lemma u_to_unified :
  (forall G e A, utyping G e A -> sub G e e A) /\
  (forall G, uenv G -> wf G).
Proof.
  apply utyping_uenv_ind; intros.
  - now apply sub_ax.
  - eauto using sub_var_refl.
  - now apply sub_top_refl.
  - eapply sub_abs with (L := L); auto.
    intros x Hx. exact (sub_regular (H1 x Hx)).
  - destruct (unified_product_parts (sub_regular H)) as [He _].
    eapply sub_app; [exact H |].
    eapply sub_merge; [exact d | exact H0 | exact He].
  - eapply sub_prod with (L := L); auto.
  - eauto using sub_castup.
  - eauto using sub_castdn.
  - eapply sub_sub; [exact H |].
    eapply sub_merge; [exact d | exact (sub_regular H) | exact H0].
  - eapply sub_change; eassumption.
  - constructor.
  - constructor; auto.
Qed.

Local Lemma bidir_to_u :
  (forall d G e A, dtyping d G e A -> utyping {#G#} [#e#] [#A#]) /\
  (forall G, dwf G -> uenv {#G#}).
Proof.
  apply dtyping_dwf_ind; simpl; intros.
  - now apply u_star.
  - eapply u_var with (e := [#e#]); [exact H | now apply binds_erase].
  - now apply u_top.
  - rewrite !erase_idempotent in *.
    eapply u_abs with (L := L); auto.
    intros x Hx. specialize (H1 x Hx). simpl in H1.
    try rewrite !erase_idempotent in H1.
    eapply u_alpha; [exact (alpha_sym (erase_instantiate p e2 (trm_var_f x))) |
      exact (alpha_sym (erase_instantiate p B (trm_var_f x))) | exact H1].
  - eapply u_alpha with (A' := instantiate p [#C#] [#A#]); [apply alpha_refl | |].
    + pose proof (erase_instantiate p C [#A#]) as Ha. now rewrite erase_idempotent in Ha.
    + eapply u_app; [exact H0 | exact H |].
      pose proof (dsub_erase d0) as Hd. now rewrite erase_idempotent in Hd.
  - rewrite erase_idempotent in H.
    eapply u_prod with (L := L); auto.
    intros x Hx. specialize (H1 x Hx). simpl in H1.
    rewrite !erase_idempotent in H1.
    eapply u_alpha; [exact (alpha_sym (erase_instantiate p B (trm_var_f x))) |
      apply alpha_refl | exact H1].
  - rewrite erase_idempotent. eauto using u_up.
  - eauto using u_down.
  - now rewrite erase_idempotent.
  - eapply u_sub; [exact H | | exact H0].
    pose proof (dsub_erase d0) as Hd. now rewrite erase_idempotent in Hd.
  - exact H.
  - eauto using u_alpha, alpha_erase.
  - constructor.
  - rewrite erase_idempotent in H.
    pose proof (@alpha_erase _ _ a) as He. rewrite erase_idempotent in He.
    pose proof (@alpha_erase _ _ a0) as HA. rewrite erase_idempotent in HA.
    apply u_cons.
    + unfold fresh in *. now rewrite map_erase_domain.
    + eapply u_alpha; [exact (alpha_sym He) | exact (alpha_sym HA) | exact H].
    + eapply u_alpha; [exact (alpha_sym HA) | apply alpha_refl | exact H0].
Qed.

Theorem bidir_to_sub : forall G d e1 e2 A,
  dtyping d G e1 A ->
  dtyping d G e2 A ->
  dsub G e1 e2 ->
  sub {#G#} [#e1#] [#e2#] [#A#].
Proof.
  intros G d e1 e2 A H1 H2 Hsub.
  apply sub_merge with (B := [#A#]).
  - now apply dsub_erase.
  - apply (proj1 u_to_unified). exact (proj1 bidir_to_u _ _ _ _ H1).
  - apply (proj1 u_to_unified). exact (proj1 bidir_to_u _ _ _ _ H2).
Qed.
