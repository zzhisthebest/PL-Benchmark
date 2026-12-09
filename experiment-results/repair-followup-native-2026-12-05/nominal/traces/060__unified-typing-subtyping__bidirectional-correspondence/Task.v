Set Implicit Arguments.

From Stdlib Require Import List Lia PeanoNat.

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

(* Unified judgments contain neither annotations nor dangling slots. *)
Local Fixpoint plain (e : trm) : Prop :=
  match e with
  | trm_dangling _ | trm_anno _ _ => False
  | trm_star | trm_top | trm_var_f _ => True
  | trm_app a b | trm_castup a b => plain a /\ plain b
  | trm_abs _ a b body | trm_prod _ a b body =>
      plain a /\ plain b /\ plain body
  | trm_castdn a => plain a
  end.

Local Lemma plain_erase : forall e, plain e -> [#e#] = e.
Proof.
  induction e; simpl; intuition congruence.
Qed.

Local Lemma plain_lc : forall e, plain e -> lc_trm e.
Proof.
  induction e; simpl; tauto.
Qed.

Local Lemma plain_alpha : forall l r e f,
  same l r e f -> plain f -> plain e.
Proof.
  intros l r e. revert l r.
  induction e; intros l r f; destruct f; simpl; intuition eauto.
Qed.

Local Lemma plain_nom_sub : forall e pi next p u,
  plain u -> plain e -> plain (nom_sub pi next p u e).
Proof.
  induction e; simpl; intros; intuition eauto.
  destruct (PeanoNat.Nat.eqb p (pi x)); auto.
Qed.

Local Lemma plain_open : forall e pi next p x,
  plain (nom_sub pi next p (trm_var_f x) e) -> plain e.
Proof.
  induction e; intros; simpl in *; intuition eauto.
Qed.

Local Lemma exists_fresh_list : forall L : vars, exists x, ~ In x L.
Proof.
  intros L. exists (S (fold_right Nat.max 0 L)).
  assert (forall y, In y L -> y <= fold_right Nat.max 0 L) as H.
  { induction L as [|b L IH]; simpl; intros y Hy.
    - contradiction.
    - destruct Hy as [<- | Hy].
      + apply PeanoNat.Nat.le_max_l.
      + eapply PeanoNat.Nat.le_trans; [apply IH, Hy | apply PeanoNat.Nat.le_max_r]. }
  intros Hin.
  exact (PeanoNat.Nat.nle_succ_diag_l _ (H _ Hin)).
Qed.

Local Definition plain_env (G : env) : Prop :=
  forall x e A, binds x (bind_sub e A) G -> plain e /\ plain A.

Local Lemma plain_env_cons : forall G x e A,
  plain_env G -> plain e -> plain A ->
  plain_env (extend G x (bind_sub e A)).
Proof.
  intros G x e A HG He HA y f B Hb.
  unfold binds, extend in Hb. simpl in Hb.
  destruct (PeanoNat.Nat.eqb y x).
  - injection Hb as <- <-. auto.
  - now apply (HG y f B).
Qed.

Scheme sub_ind_mut := Induction for sub Sort Prop
with wf_ind_mut := Induction for wf Sort Prop.
Combined Scheme sub_wf_ind_mut from sub_ind_mut, wf_ind_mut.

Local Ltac split_conjs :=
  cbn [plain]; repeat lazymatch goal with |- _ /\ _ => split end.

Local Theorem sub_core :
  (forall G a b A (H : sub G a b A),
    ok G /\ plain_env G /\ plain a /\ plain b /\ plain A /\ dsub G a b) /\
  (forall G (H : wf G), ok G /\ plain_env G).
Proof.
  apply sub_wf_ind_mut.
  - intros G H [Hok HG]. split_conjs; auto using dsub_star.
  - intros G x A e H [Hok HG] Hb.
    destruct (HG _ _ _ Hb). split_conjs; eauto using dsub_var_refl.
  - intros G x b A e Hb H [Hok [HG [He [Hright [HA Hd]]]]].
    split_conjs; eauto using dsub_var_trans.
  - intros G a A H [Hok [HG [Ha [_ [HA Hd]]]]].
    split_conjs; eauto using dsub_top, plain_lc.
  - intros G A H [Hok [HG [HA [_ [_ Hd]]]]].
    split_conjs; auto. apply dsub_top; [exact Hok | exact I].
  - intros p L G e A a b B He [Hok [HG [He' _]]]
      HA [_ [_ [HA' _]]] Hbody IHbody HB IHB.
    destruct (exists_fresh_list L) as [x Hx].
    destruct (IHbody x Hx) as [_ [_ [Ha [Hb [HB' _]]]]].
    apply plain_open in Ha, Hb, HB'.
    split_conjs; trivial.
    eapply dsub_lam with (L := L); [exact Hok|].
    rewrite (plain_erase e He'), (plain_erase A HA').
    intros y Hy.
    destruct (IHbody y Hy) as [_ [_ [_ [_ [_ Hd]]]]].
    exact Hd.
  - intros p G a u b C e A H [Hok [HG [Ha [Hb [HT Hd]]]]]
      Harg [_ [_ [Hu [_ [_ Hdu]]]]].
    simpl in HT. destruct HT as [_ [_ HC]].
    split_conjs; trivial.
    + unfold instantiate. apply plain_nom_sub; assumption.
    + apply dsub_app; auto using plain_lc.
  - intros p L G e A B C D Hca [Hok [HG [HC [HA [_ Hdca]]]]]
      He [_ [_ [He' _]]] HAstar IHAstar HB IHB HBD IHBD.
    destruct (exists_fresh_list L) as [x Hx].
    destruct (IHBD x Hx) as [_ [_ [HB' [HD _]]]].
    apply plain_open in HB', HD.
    split_conjs; trivial.
    eapply dsub_pi with (L := L); [exact Hdca|].
    rewrite (plain_erase e He'), (plain_erase C HC).
    intros y Hy.
    destruct (IHBD y Hy) as [_ [_ [_ [_ [_ Hd]]]]].
    exact Hd.
  - intros G B a b A HB [Hok [HG [HB' _]]]
      H [_ [_ [Ha [Hb [_ Hd]]]]] HR.
    split_conjs; eauto using dsub_castup, plain_lc.
  - intros G a b B A HB [Hok [HG [HB' _]]]
      H [_ [_ [Ha [Hb [_ Hd]]]]] HR.
    split_conjs; eauto using dsub_castdn.
  - intros G a b B A H [Hok [HG [Ha [Hb [_ Hd]]]]]
      Htypes [_ [_ [_ [HB _]]]].
    split_conjs; assumption.
  - intros G a b A a' b' A' Ha Hb HA H
      [Hok [HG [Ha' [Hb' [HA' Hd]]]]].
    split_conjs; eauto using plain_alpha, dsub_alpha.
  - split; [constructor|]. intros x e A H. discriminate H.
  - intros G x e A He [Hok [HG [He' _]]] HA [_ [_ [HA' _]]] Hfresh.
    split.
    + constructor; assumption.
    + now apply plain_env_cons.
Qed.

Local Lemma lc_open : forall e pi next p x,
  lc_trm (nom_sub pi next p (trm_var_f x) e) -> lc_trm e.
Proof.
  induction e; intros; simpl in *; intuition eauto.
Qed.

Local Lemma lc_alpha : forall l r e f,
  same l r e f -> lc_trm f -> lc_trm e.
Proof.
  intros l r e. revert l r.
  induction e; intros l r f; destruct f; simpl; intuition eauto.
Qed.

Local Lemma lc_plain_erase : forall e, lc_trm e -> plain [#e#].
Proof.
  induction e; simpl; tauto.
Qed.

Local Lemma same_sym : forall l r e f, same l r e f -> same r l f e.
Proof.
  intros l r e. revert l r.
  induction e; intros l r f; destruct f; simpl; intuition eauto.
  unfold same_var in *. destruct (position x l), (position x0 r);
    simpl in *; intuition congruence.
Qed.

Local Lemma alpha_sym : forall e f, alpha e f -> alpha f e.
Proof.
  exact (same_sym nil nil).
Qed.

Scheme dtyping_ind_mut := Induction for dtyping Sort Prop
with dwf_ind_mut := Induction for dwf Sort Prop.
Combined Scheme dtyping_dwf_ind_mut from dtyping_ind_mut, dwf_ind_mut.

Local Theorem dtyping_core :
  (forall d G e A (H : dtyping d G e A),
    ok G /\ plain_env G /\ lc_trm e /\ lc_trm A /\ (d = inf -> plain A)) /\
  (forall G (H : dwf G), ok G /\ plain_env G).
Proof.
  apply dtyping_dwf_ind_mut.
  - intros G H [Hok HG]. simpl. auto.
  - intros e G x A H [Hok HG] Hb.
    destruct (HG _ _ _ Hb) as [_ HA].
    repeat lazymatch goal with |- _ /\ _ => split end;
      simpl; auto using plain_lc.
  - intros G A H [Hok [HG [HA _]]].
    repeat lazymatch goal with |- _ /\ _ => split end;
      simpl; auto; discriminate.
  - intros p L G e b A B He [Hok [HG [He' _]]]
      HA [_ [_ [HA' _]]] Hbody IHbody.
    destruct (exists_fresh_list L) as [x Hx].
    destruct (IHbody x Hx) as [_ [_ [Hb [_ HB]]]].
    specialize (HB eq_refl).
    apply lc_open in Hb. apply plain_open in HB.
    pose proof (lc_plain_erase e He') as He0.
    pose proof (lc_plain_erase A HA') as HA0.
    cbn [lc_trm plain].
    repeat lazymatch goal with |- _ /\ _ => split end;
      auto using plain_lc.
  - intros p e3 G e u B C Hu [Hok [HG [Hu' _]]] Hsub
      He [_ [_ [He' [_ HP]]]].
    specialize (HP eq_refl). cbn [plain] in HP.
    destruct HP as [_ [_ HC]].
    assert (plain (instantiate p C [#u#])) as Hresult.
    { unfold instantiate. apply plain_nom_sub; auto using lc_plain_erase. }
    cbn [lc_trm].
    repeat lazymatch goal with |- _ /\ _ => split end;
      auto using plain_lc.
  - intros p L G e A B He [Hok [HG [He' _]]]
      HA [_ [_ [HA' _]]] HB IHB.
    destruct (exists_fresh_list L) as [x Hx].
    destruct (IHB x Hx) as [_ [_ [HB' _]]].
    apply lc_open in HB'.
    cbn [lc_trm plain]. tauto.
  - intros G e A B HB [Hok [HG [HB' _]]]
      He [_ [_ [He' _]]] HR.
    cbn [lc_trm].
    repeat lazymatch goal with |- _ /\ _ => split end;
      auto using lc_plain_erase, plain_lc.
  - intros G e A B HB [Hok [HG [HB' _]]]
      He [_ [_ [He' _]]] HR.
    cbn [lc_trm]. repeat lazymatch goal with |- _ /\ _ => split end;
      auto; discriminate.
  - intros G e A He [Hok [HG [He' [HA' _]]]] HA IHA.
    cbn [lc_trm]. repeat lazymatch goal with |- _ /\ _ => split end;
      auto using lc_plain_erase, plain_lc.
  - intros A G e B He [Hok [HG [He' _]]] Hsub HB [_ [_ [HB' _]]].
    repeat lazymatch goal with |- _ /\ _ => split end; auto; discriminate.
  - intros G e A H [Hok [HG [He [HA _]]]].
    repeat lazymatch goal with |- _ /\ _ => split end; auto; discriminate.
  - intros d G a b a' b' Ha Hb H [Hok [HG [Ha' [Hb' HP]]]].
    repeat lazymatch goal with |- _ /\ _ => split end;
      eauto using lc_alpha, plain_alpha.
  - split; [constructor|]. intros x e A H. discriminate H.
  - intros G x e A e0 A0 Hfresh He [Hok [HG [He' _]]]
      HA [_ [_ [HA' _]]] Hal_e Hal_A.
    split.
    + constructor; assumption.
    + apply plain_env_cons; [exact HG| |].
      * eapply (plain_alpha nil nil e0 [#e#]).
        -- now apply alpha_sym.
        -- now apply lc_plain_erase.
      * eapply (plain_alpha nil nil A0 [#A#]).
        -- now apply alpha_sym.
        -- now apply lc_plain_erase.
Qed.

Local Lemma plain_env_erase : forall G,
  ok G -> plain_env G -> {#G#} = G.
Proof.
  induction G as [|[x [e A]] G IH]; intros Hok HG.
  - reflexivity.
  - inversion Hok as [|? ? Hfresh Htail].
    assert (binds x (bind_sub e A) (extend G x (bind_sub e A))) as Hhead.
    { unfold binds, extend. simpl. now rewrite PeanoNat.Nat.eqb_refl. }
    destruct (HG _ _ _ Hhead) as [He HA].
    assert (plain_env G) as Hplain.
    { intros y f B Hb.
      apply (HG y f B). unfold binds in *. simpl.
      destruct (PeanoNat.Nat.eqb y x) eqn:Hxy; [|exact Hb].
      apply PeanoNat.Nat.eqb_eq in Hxy. subst y.
      exfalso. apply Hfresh.
      clear - Hb. induction G as [|[z b] G IH]; [discriminate Hb|].
      simpl in *. destruct (PeanoNat.Nat.eqb x z) eqn:Hz.
      - left. symmetry. now apply PeanoNat.Nat.eqb_eq.
      - right. now apply IH. }
    cbn [map fst snd rem_anno_env].
    now rewrite (plain_erase e He), (plain_erase A HA), (IH Htail Hplain).
Qed.

Local Lemma dwf_erase : forall G, dwf G -> {#G#} = G.
Proof.
  intros G H. destruct (proj2 dtyping_core _ H).
  now apply plain_env_erase.
Qed.

(* Alpha-equivalence and capture-avoiding instantiation. *)
Local Lemma same_var_cons_miss : forall l r p q x y,
  x <> p -> y <> q ->
  (same_var (p :: l) (q :: r) x y <-> same_var l r x y).
Proof.
  intros l r p q x y Hx Hy. unfold same_var. simpl.
  apply Nat.eqb_neq in Hx, Hy. rewrite Hx, Hy.
  destruct (position x l), (position y r); simpl; intuition congruence.
Qed.

Local Lemma same_var_cons : forall l r p q x y,
  same_var (p :: l) (q :: r) x y ->
  (x = p /\ y = q) \/ (x <> p /\ y <> q /\ same_var l r x y).
Proof.
  intros l r p q x y. destruct (Nat.eq_dec x p), (Nat.eq_dec y q).
  - auto.
  - subst x. unfold same_var. simpl. rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq _ _) n).
    destruct (position y r); simpl; intuition congruence.
  - subst y. unfold same_var. simpl. rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq _ _) n).
    destruct (position x l); simpl; intuition congruence.
  - rewrite same_var_cons_miss by assumption. auto.
Qed.

Local Lemma same_refl : forall l e, same l l e e.
Proof.
  intros l e. revert l. induction e; simpl; intuition.
  unfold same_var. destruct (position x l); reflexivity.
Qed.

Local Lemma same_trans : forall e l r s f g,
  same l r e f -> same r s f g -> same l s e g.
Proof.
  induction e; intros l r s f g; destruct f, g; simpl;
    intuition eauto using eq_trans.
  unfold same_var in *. destruct (position x l), (position x0 r), (position x1 s);
    intuition congruence.
Qed.

Local Lemma same_erasure : forall l r e f,
  same l r e f -> same l r [#e#] [#f#].
Proof.
  intros l r e. revert l r.
  induction e; intros l r f; destruct f; simpl; intuition eauto.
Qed.

Local Lemma largest_erasure : forall e, largest [#e#] <= largest e.
Proof.
  induction e; simpl in *; lia.
Qed.

Local Lemma position_app : forall x l r,
  position x r = None -> position x (l ++ r) = position x l.
Proof.
  intros x l. induction l as [|p l IH]; simpl; intros r H.
  - exact H.
  - rewrite IH by exact H. reflexivity.
Qed.

Local Lemma position_fresh : forall x l,
  Forall (fun y => x < y) l -> position x l = None.
Proof.
  intros x l H. induction H as [|p l Hxp Hl IH]; simpl.
  - reflexivity.
  - assert (x <> p) as H by lia.
    rewrite (proj2 (Nat.eqb_neq _ _) H), IH. reflexivity.
Qed.

Local Lemma same_add_scopes : forall e f l r L R,
  same l r e f ->
  Forall (fun y => largest e < y) L ->
  Forall (fun y => largest f < y) R ->
  same (l ++ L) (r ++ R) e f.
Proof.
  induction e; intros f l r L R; destruct f; simpl; try tauto;
    intros H HL HR.
  all: try solve [unfold same_var in *; rewrite !position_app;
      [exact H | apply position_fresh; exact HR | apply position_fresh; exact HL]].
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat split.
  all: first [apply (IHe1 _ l r) | apply (IHe2 _ l r) |
           apply (IHe3 _ (p :: l) (p0 :: r)) | apply (IHe _ l r)];
    [assumption | eapply Forall_impl; [|exact HL]
                | eapply Forall_impl; [|exact HR]];
    intros; cbn in *; lia.
Qed.

Local Lemma swap_at : forall a b, swap a b a = b.
Proof. intros. unfold swap. now rewrite Nat.eqb_refl. Qed.

Local Lemma swap_miss : forall a b z,
  a <> z -> b <> z -> swap a b z = z.
Proof.
  intros a b z Ha Hb. unfold swap.
  now rewrite (proj2 (Nat.eqb_neq _ _) Ha), (proj2 (Nat.eqb_neq _ _) Hb).
Qed.

Local Lemma swap_inv : forall a b z, swap a b (swap a b z) = z.
Proof.
  intros a b z. destruct (Nat.eq_dec a b) as [<-|Hab].
  - destruct (Nat.eq_dec z a) as [->|H].
    + now rewrite !swap_at.
    + assert (swap a a z = z) as E by (apply swap_miss; congruence).
      now rewrite !E.
  - destruct (Nat.eq_dec z a) as [->|Ha].
    + rewrite swap_at. unfold swap.
      now rewrite (proj2 (Nat.eqb_neq _ _) Hab), Nat.eqb_refl.
    + destruct (Nat.eq_dec z b) as [->|Hb].
      * assert (swap a b b = a) as H.
        { unfold swap. now rewrite (proj2 (Nat.eqb_neq _ _) Hab), Nat.eqb_refl. }
        now rewrite H, swap_at.
      * assert (swap a b z = z) as E by (apply swap_miss; congruence).
        now rewrite !E.
Qed.

Local Lemma swap_inj : forall a b x y, swap a b x = swap a b y -> x = y.
Proof.
  intros a b x y H. apply (f_equal (swap a b)) in H. now rewrite !swap_inv in H.
Qed.

Record aligned_maps
    (a b : nat) (l r L R : list var) (pi rho : var -> var)
    (m n p q : var) : Prop := {
  aligned_left : forall x, x <= a -> pi x < m;
  aligned_right : forall y, y <= b -> rho y < n;
  aligned_vars : forall x y, x <= a -> y <= b -> same_var l r x y ->
    (p =? pi x) = (q =? rho y) /\
    ((q =? rho y) = false -> same_var L R (pi x) (rho y))
}.

Local Lemma aligned_smaller : forall a b c d l r L R pi rho m n p q,
  a <= c -> b <= d ->
  aligned_maps c d l r L R pi rho m n p q ->
  aligned_maps a b l r L R pi rho m n p q.
Proof.
  intros a b c d l r L R pi rho m n p q Ha Hb [Hl Hr Hv].
  constructor.
  - intros x Hx. apply Hl. lia.
  - intros y Hy. apply Hr. lia.
  - intros x y Hx Hy Hvar. apply Hv; [lia | lia | exact Hvar].
Qed.

Local Lemma aligned_bind : forall a b l r L R pi rho m n p q z w,
  z <= a -> w <= b -> p < m -> q < n ->
  (forall x y, pi x = pi y -> x = y) ->
  (forall x y, rho x = rho y -> x = y) ->
  aligned_maps a b l r L R pi rho m n p q ->
  aligned_maps a b (z :: l) (w :: r) (m :: L) (n :: R)
    (fun y => swap (pi z) m (pi y))
    (fun y => swap (rho w) n (rho y)) (S m) (S n) p q.
Proof.
  intros a b l r L R pi rho m n p q z w Hz Hw Hp Hq Hpi Hrho [Hl Hr Hv].
  assert (forall x, x <= a -> x <> z -> swap (pi z) m (pi x) = pi x) as HmissL.
  { intros x Hx Hxz. apply swap_miss; [intro E; apply Hxz; symmetry; now apply Hpi|specialize (Hl x Hx); lia]. }
  assert (forall y, y <= b -> y <> w -> swap (rho w) n (rho y) = rho y) as HmissR.
  { intros y Hy Hyw. apply swap_miss; [intro E; apply Hyw; symmetry; now apply Hrho|specialize (Hr y Hy); lia]. }
  constructor.
  - intros x Hx. specialize (Hl x Hx).
    destruct (Nat.eq_dec x z) as [->|H]; [rewrite swap_at|rewrite HmissL]; lia.
  - intros y Hy. specialize (Hr y Hy).
    destruct (Nat.eq_dec y w) as [->|H]; [rewrite swap_at|rewrite HmissR]; lia.
  - intros x y Hx Hy H.
    destruct (same_var_cons _ _ _ _ _ _ H) as [[-> ->]|[Hxz [Hyw Hmatch]]].
    + rewrite !swap_at. split.
      * assert (p <> m) as Hpm by lia. assert (q <> n) as Hqn by lia.
        now rewrite (proj2 (Nat.eqb_neq _ _) Hpm), (proj2 (Nat.eqb_neq _ _) Hqn).
      * intros _. unfold same_var. simpl. now rewrite !Nat.eqb_refl.
    + rewrite HmissL, HmissR by assumption.
      specialize (Hl x Hx). specialize (Hr y Hy).
      destruct (Hv x y Hx Hy Hmatch) as [Htest Hvar].
      split; [exact Htest|].
      intros Hfalse. apply same_var_cons_miss; [lia|lia|now apply Hvar].
Qed.

Local Lemma nom_sub_same : forall e f l r L R pi rho m n p q u v,
  same l r e f ->
  alpha u v ->
  Forall (fun y => largest u < y) L ->
  Forall (fun y => largest v < y) R ->
  p < m -> q < n -> largest u < m -> largest v < n ->
  (forall x y, pi x = pi y -> x = y) ->
  (forall x y, rho x = rho y -> x = y) ->
  aligned_maps (largest e) (largest f) l r L R pi rho m n p q ->
  same L R (nom_sub pi m p u e) (nom_sub rho n q v f).
Proof.
  induction e; intros f l r L R pi rho m n p0 q u v;
    destruct f; cbn [same nom_sub largest]; try tauto.
  all: intros H Huv HL HR Hp Hq Hu Hv Hpi Hrho Hmap.
  all: try solve [
    rewrite !Nat.max_0_l in Hmap;
    destruct Hmap as [_ _ Hvar];
    destruct (Hvar _ _ (Nat.le_refl _) (Nat.le_refl _) H) as [Htest Hmatch];
    rewrite Htest; destruct (q =? rho x0) eqn:Hq';
    [apply (same_add_scopes u v nil nil); assumption | exact (Hmatch eq_refl)]
  ].
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat lazymatch goal with |- _ /\ _ => split end.
  all: try solve [
    first [eapply IHe1 | eapply IHe2 | eapply IHe];
    try eassumption;
    eapply aligned_smaller; [| |exact Hmap]; lia
  ].
  all: try solve [eapply (IHe _ l r); eassumption].
  all: eapply IHe3.
  all: try eassumption; try lia.
  all: try solve [constructor; assumption].
  all: try solve [intros x y E; apply swap_inj in E; auto].
  all: eapply aligned_smaller; [| |eapply aligned_bind; try eassumption]; lia.
Qed.

Local Lemma instantiate_alpha : forall p q e f u v,
  same (p :: nil) (q :: nil) e f ->
  alpha u v ->
  alpha (instantiate p e u) (instantiate q f v).
Proof.
  intros p q e f u v H Huv. unfold instantiate, alpha.
  eapply (@nom_sub_same e f (p :: nil) (q :: nil) nil nil);
    [exact H | exact Huv | constructor | constructor | lia | lia | lia | lia |
     congruence | congruence |].
  constructor.
  - intros x Hx. simpl. lia.
  - intros y Hy. simpl. lia.
  - intros x y _ _ Hxy.
    destruct (same_var_cons _ _ _ _ _ _ Hxy) as [[-> ->]|[Hxp [Hyq Hfree]]].
    + simpl. rewrite !Nat.eqb_refl. split; [reflexivity|discriminate].
    + change (x = y) in Hfree. subst y.
      simpl. assert (p <> x /\ q <> x) as [Hpx Hqx] by (split; congruence).
      rewrite (proj2 (Nat.eqb_neq _ _) Hpx), (proj2 (Nat.eqb_neq _ _) Hqx).
      split; intros; reflexivity.
Qed.

Local Lemma erase_nom_sub : forall e pi n p u,
  [#nom_sub pi n p u e#] = nom_sub pi n p [#u#] [#e#].
Proof.
  induction e; intros; cbn [remove_anno nom_sub]; try reflexivity;
    try (destruct (p =? pi x); reflexivity);
    now rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3.
Qed.

Local Lemma erase_instantiate : forall p e u,
  alpha [#instantiate p e u#] (instantiate p [#e#] [#u#]).
Proof.
  intros p e u. unfold instantiate. rewrite erase_nom_sub.
  pose proof (largest_erasure e) as He. pose proof (largest_erasure u) as Hu.
  unfold alpha. eapply (@nom_sub_same [#e#] [#e#] (p :: nil) (p :: nil) nil nil);
    [apply same_refl | apply same_refl | constructor | constructor |
     lia | lia | lia | lia | congruence | congruence |].
  constructor.
  - intros x Hx. pose proof (largest_erasure e). simpl. lia.
  - intros y Hy. simpl. lia.
  - intros x y Hx Hy Hxy.
    destruct (same_var_cons _ _ _ _ _ _ Hxy) as [[-> ->]|[Hxp [Hyp Hfree]]].
    + simpl. rewrite !Nat.eqb_refl. split; [reflexivity|discriminate].
    + change (x = y) in Hfree. subst y. split; intros; reflexivity.
Qed.

Local Lemma erase_lc : forall e, lc_trm e -> lc_trm [#e#].
Proof. eauto using plain_lc, lc_plain_erase. Qed.

Local Lemma erase_lookup : forall x G,
  lookup x {#G#} = option_map rem_anno_env (lookup x G).
Proof.
  intros x G. induction G as [|[y b] G IH]; simpl; [reflexivity|].
  now destruct (x =? y); simpl.
Qed.

Local Lemma erase_ok : forall G, ok G -> ok {#G#}.
Proof.
  intros G H. unfold ok in *. now rewrite map_map.
Qed.

Local Lemma erase_dsub : forall G a b, dsub G a b -> dsub {#G#} [#a#] [#b#].
Proof.
  intros G a b H. induction H; cbn [remove_anno] in *.
  - apply dsub_star. now apply erase_ok.
  - eapply dsub_var_refl; [now apply erase_ok|].
    unfold binds in *. now rewrite erase_lookup, H0.
  - eapply dsub_var_trans; [|exact IHdsub].
    unfold binds in *. now rewrite erase_lookup, H.
  - apply dsub_top; eauto using erase_ok, erase_lc.
  - eapply dsub_lam with (L := L); [now apply erase_ok|].
    intros x Hx. eapply dsub_alpha;
      [exact (@alpha_sym _ _ (erase_instantiate p e1 (trm_var_f x))) |
       exact (@alpha_sym _ _ (erase_instantiate p e2 (trm_var_f x))) |
       exact (H1 x Hx)].
  - apply dsub_app; eauto using erase_lc.
  - eapply dsub_pi with (L := L); [exact IHdsub|].
    intros x Hx. eapply dsub_alpha;
      [exact (@alpha_sym _ _ (erase_instantiate p B (trm_var_f x))) |
       exact (@alpha_sym _ _ (erase_instantiate p D (trm_var_f x))) |
       exact (H1 x Hx)].
  - apply dsub_castup; eauto using erase_lc.
  - now apply dsub_castdn.
  - eapply dsub_alpha; [apply same_erasure; exact H | apply same_erasure; exact H0 |
                       exact IHdsub].
Qed.

Local Definition replace_name (p z y : var) : var :=
  if p =? y then z else y.

Record closing_map (a : nat) (L l : list var) (pi : var -> var) (m p z : var) : Prop := {
  closing_bounded : forall x, x <= a -> pi x < m;
  closing_aligned : forall x, x <= a -> same_var L l (replace_name p z (pi x)) x
}.

Local Lemma closing_smaller : forall a b L l pi m p z,
  a <= b -> closing_map b L l pi m p z -> closing_map a L l pi m p z.
Proof.
  intros a b L l pi m p z Hle [Hbound Halign].
  constructor; intros x Hx; [apply Hbound | apply Halign]; lia.
Qed.

Local Lemma closing_bind : forall a L l pi m p z w,
  w <= a -> p < m -> z < m ->
  (forall x y, pi x = pi y -> x = y) ->
  closing_map a L l pi m p z ->
  closing_map a (m :: L) (w :: l)
    (fun y => swap (pi w) m (pi y)) (S m) p z.
Proof.
  intros a L l pi m p z w Hw Hp Hz Hpi [Hbound Halign].
  assert (forall x, x <= a -> x <> w -> swap (pi w) m (pi x) = pi x) as Hmiss.
  { intros x Hx Hxw. apply swap_miss.
    - intros Heq. apply Hxw. symmetry. now apply Hpi.
    - specialize (Hbound x Hx). lia. }
  constructor.
  - intros x Hx. specialize (Hbound x Hx).
    destruct (Nat.eq_dec x w) as [->|H]; [rewrite swap_at|rewrite Hmiss]; lia.
  - intros x Hx. destruct (Nat.eq_dec x w) as [->|H].
    + rewrite swap_at. unfold replace_name.
      assert (p <> m) as Hneq by lia.
      rewrite (proj2 (Nat.eqb_neq _ _) Hneq).
      unfold same_var. simpl. now rewrite !Nat.eqb_refl.
    + rewrite Hmiss by assumption. apply same_var_cons_miss.
      * unfold replace_name. specialize (Hbound x Hx). destruct (p =? pi x); lia.
      * exact H.
      * now apply Halign.
Qed.

Local Lemma nom_sub_close : forall e L l pi m p z,
  p < m -> z < m ->
  (forall x y, pi x = pi y -> x = y) ->
  closing_map (largest e) L l pi m p z ->
  same L l (nom_sub pi m p (trm_var_f z) e) e.
Proof.
  induction e; intros L l pi m p0 z Hp Hz Hpi Hmap;
    cbn [same nom_sub largest]; try tauto.
  all: cbn [largest] in Hmap.
  all: try solve [
    rewrite Nat.max_0_l in Hmap;
    destruct Hmap as [_ Halign];
    specialize (Halign x (Nat.le_refl x));
    unfold replace_name in Halign; destruct (p0 =? pi x); exact Halign
  ].
  all: repeat lazymatch goal with |- _ /\ _ => split end.
  all: try solve [
    first [eapply IHe1 | eapply IHe2 | eapply IHe];
    try eassumption;
    eapply closing_smaller; [|exact Hmap]; lia
  ].
  all: try solve [eapply IHe; eassumption].
  all: eapply IHe3; try lia.
  all: try solve [intros x y E; apply swap_inj in E; auto].
  all: eapply closing_smaller; [|eapply closing_bind; try eassumption]; lia.
Qed.

Local Lemma instantiate_itself : forall p e,
  alpha (instantiate p e (trm_var_f p)) e.
Proof.
  intros p e. unfold alpha, instantiate.
  apply nom_sub_close; try lia; try congruence.
  constructor.
  - simpl. intros. lia.
  - intros x _. unfold replace_name, same_var. simpl.
    destruct (p =? x) eqn:H; [now apply Nat.eqb_eq in H | reflexivity].
Qed.

Local Lemma close_instantiated : forall p e x, largest e < x ->
  same (x :: nil) (p :: nil) (instantiate p e (trm_var_f x)) e.
Proof.
  intros p e x Hx. unfold instantiate.
  apply nom_sub_close; try (cbn [largest]; lia); try congruence.
  constructor.
  - simpl. intros. lia.
  - intros y Hy. unfold replace_name, same_var. simpl.
    destruct (p =? y) eqn:H.
    + apply Nat.eqb_eq in H. subst y. now rewrite !Nat.eqb_refl.
    + assert (y <> x) as Hneq by lia.
      rewrite (proj2 (Nat.eqb_neq _ _) Hneq), Nat.eqb_sym, H. reflexivity.
Qed.

(* Permutations transport judgments and let a proof at one fresh name supply
   cofinite premises. *)
Local Lemma eqb_rename : forall (s : var -> var),
  (forall x y, s x = s y -> x = y) -> forall x y, (s x =? s y) = (x =? y).
Proof.
  intros s Hs x y.
  destruct (Nat.eq_dec x y) as [->|Hxy]; [now rewrite !Nat.eqb_refl|].
  assert (s x <> s y) as H by (intro E; apply Hxy, Hs, E).
  now rewrite (proj2 (Nat.eqb_neq _ _) H), (proj2 (Nat.eqb_neq _ _) Hxy).
Qed.

Local Lemma position_act : forall (s : var -> var),
  (forall x y, s x = s y -> x = y) ->
  forall x l, position (s x) (map s l) = position x l.
Proof.
  intros s Hs x l. induction l; simpl; [reflexivity|].
  now rewrite eqb_rename, IHl by exact Hs.
Qed.

Local Lemma same_act : forall (s : var -> var),
  (forall x y, s x = s y -> x = y) ->
  forall e f l r, same l r e f -> same (map s l) (map s r) (act s e) (act s f).
Proof.
  intros s Hs. induction e; intros f l r; destruct f; simpl; intuition eauto.
  all: try solve [unfold same_var in *; rewrite !position_act by assumption;
                  destruct (position x l), (position x0 r); intuition congruence].
  all: apply (IHe3 _ (p :: l) (p0 :: r)); assumption.
Qed.

Local Lemma same_act_fresh : forall (s : var -> var),
  (forall x y, s x = s y -> x = y) ->
  forall e l,
  (forall x, x <= largest e -> position x l = None -> s x = x) ->
  same l (map s l) e (act s e).
Proof.
  intros s Hs. induction e; intros l H; cbn [act same].
  all: try tauto.
  all: try solve [
    unfold same_var; rewrite position_act by assumption;
    destruct (position x l) eqn:Hpos; [reflexivity|];
    symmetry; apply H; [cbn [largest]; lia | exact Hpos]
  ].
  all: repeat lazymatch goal with |- _ /\ _ => split end.
  all: first [apply IHe1 | apply IHe2 | apply (IHe3 (p :: l)) | apply IHe].
  all: intros a Ha Hpos; apply H; [cbn [largest]; lia | try exact Hpos].
  all: simpl in Hpos; destruct (a =? p); [discriminate Hpos|].
  all: destruct (position a l); [inversion Hpos|reflexivity].
Qed.

Local Lemma same_fresh_swap : forall e x y, largest e < y ->
  same (x :: nil) (y :: nil) e (act (swap x y) e).
Proof.
  intros e x y Hy.
  replace (y :: nil) with (map (swap x y) (x :: nil)) by (simpl; now rewrite swap_at).
  apply same_act_fresh; [intros; now apply swap_inj in H|].
  intros a Ha Hpos. simpl in Hpos.
  destruct (a =? x) eqn:Hax; [discriminate Hpos|].
  apply Nat.eqb_neq in Hax. apply swap_miss; lia.
Qed.

Local Lemma erase_act : forall s e, [#act s e#] = act s [#e#].
Proof.
  intros s e. induction e; cbn [act remove_anno];
    now rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3.
Qed.

Local Lemma act_swap : forall (s : var -> var),
  (forall x y, s x = s y -> x = y) ->
  forall x y z, s (swap x y z) = swap (s x) (s y) (s z).
Proof.
  intros s Hs x y z. unfold swap. rewrite !eqb_rename by assumption.
  now destruct (x =? z), (y =? z).
Qed.

Local Lemma act_nom_sub : forall e (s pi rho : var -> var) n p u,
  (forall x y, s x = s y -> x = y) ->
  (forall x, rho (s x) = s (pi x)) ->
  (forall x, n <= x -> s x = x) ->
  act s (nom_sub pi n p u e) =
  nom_sub rho n (s p) (act s u) (act s e).
Proof.
  induction e; intros s pi rho n k u Hs Hmap Hfix;
    cbn [act nom_sub]; try reflexivity.
  all: try solve [rewrite Hmap, eqb_rename by assumption; now destruct (k =? pi x)].
  all: try solve [f_equal; eauto].
  all: rewrite (Hfix n) by lia; f_equal; try solve [eauto].
  all: apply IHe3; [exact Hs| |intros; apply Hfix; lia].
  all: intros x; rewrite !Hmap, act_swap, (Hfix n) by (assumption || lia).
  all: reflexivity.
Qed.

Local Lemma instantiate_seed : forall e u p n,
  largest e < n -> largest u < n -> p < n ->
  alpha (nom_sub (fun y => y) n p u e) (instantiate p e u).
Proof.
  intros e u p n He Hu Hp. unfold instantiate, alpha.
  eapply (@nom_sub_same e e (p :: nil) (p :: nil) nil nil);
    [apply same_refl | apply same_refl | constructor | constructor |
     lia | lia | lia | lia | congruence | congruence |].
  constructor.
  - intros x Hx. simpl. lia.
  - intros y Hy. simpl. lia.
  - intros x y Hx Hy Hxy.
    destruct (same_var_cons _ _ _ _ _ _ Hxy) as [[-> ->]|[Hxp [Hyp Hfree]]].
    + simpl. rewrite !Nat.eqb_refl. split; [reflexivity|discriminate].
    + change (x = y) in Hfree. subst y. split; intros; reflexivity.
Qed.

Local Lemma act_instantiate : forall x y p e u,
  alpha (act (swap x y) (instantiate p e u))
    (instantiate (swap x y p) (act (swap x y) e) (act (swap x y) u)).
Proof.
  intros x y p e u. set (s := swap x y).
  assert (forall a b, s a = s b -> a = b) as Hs by (unfold s; intros; now apply swap_inj in H).
  set (n := S (fold_right Nat.max 0
    (x :: y :: p :: s p :: largest e :: largest u :: largest (act s e) ::
      largest (act s u) :: nil))).
  assert (forall k, n <= k -> s k = k) as Hfix.
  { unfold n, s. cbn [fold_right]. intros k Hk. apply swap_miss; lia. }
  pose proof (@instantiate_seed e u p n ltac:(unfold n; cbn [fold_right]; lia)
    ltac:(unfold n; cbn [fold_right]; lia) ltac:(unfold n; cbn [fold_right]; lia)) as Hleft.
  pose proof (@instantiate_seed (act s e) (act s u) (s p) n
    ltac:(unfold n; cbn [fold_right]; lia)
    ltac:(unfold n; cbn [fold_right]; lia)
    ltac:(unfold n; cbn [fold_right]; lia)) as Hright.
  apply (@same_act s Hs _ _ nil nil) in Hleft.
  rewrite (@act_nom_sub e s (fun z => z) (fun z => z) n p u Hs
    ltac:(reflexivity) Hfix) in Hleft.
  eapply same_trans; [apply alpha_sym; exact Hleft | exact Hright].
Qed.

Local Lemma instantiate_fresh_swap : forall e x y, largest e < y ->
  alpha (instantiate x e (trm_var_f y)) (act (swap x y) e).
Proof.
  intros e x y Hy.
  eapply (@same_trans _ nil nil nil (instantiate y (act (swap x y) e) (trm_var_f y))).
  - eapply instantiate_alpha; [now apply same_fresh_swap | apply same_refl].
  - apply instantiate_itself.
Qed.

Local Definition act_binding (s : var -> var) (b : binding) :=
  match b with bind_sub e A => bind_sub (act s e) (act s A) end.

Local Definition act_env (s : var -> var) (G : env) : env :=
  map (fun xb => (s (fst xb), act_binding s (snd xb))) G.

Local Lemma act_lookup : forall s,
  (forall x y, s x = s y -> x = y) ->
  forall x G, lookup (s x) (act_env s G) = option_map (act_binding s) (lookup x G).
Proof.
  intros s Hs x G. induction G as [|[y b] G IH]; simpl; [reflexivity|].
  rewrite eqb_rename by assumption. now destruct (x =? y).
Qed.

Local Lemma act_binds : forall s,
  (forall x y, s x = s y -> x = y) ->
  forall x b G, binds x b G -> binds (s x) (act_binding s b) (act_env s G).
Proof.
  intros s Hs x b G H. unfold binds in *. now rewrite act_lookup, H by assumption.
Qed.

Local Lemma act_env_keys : forall s G, map fst (act_env s G) = map s (map fst G).
Proof. intros s G. unfold act_env. now rewrite !map_map. Qed.

Local Lemma act_ok : forall s,
  (forall x y, s x = s y -> x = y) ->
  forall G, ok G -> ok (act_env s G).
Proof.
  intros s Hs G H. unfold ok in *. rewrite act_env_keys.
  induction H; simpl; constructor; auto.
  intros Hin. apply in_map_iff in Hin as [y [Hy Hin]].
  apply H. apply Hs in Hy. now subst y.
Qed.

Local Lemma act_fresh : forall s,
  (forall x y, s x = s y -> x = y) ->
  forall x G, fresh x G -> fresh (s x) (act_env s G).
Proof.
  intros s Hs x G H. unfold fresh in *. rewrite act_env_keys.
  intros Hin. apply in_map_iff in Hin as [y [Hy Hin]].
  apply H. apply Hs in Hy. now subst y.
Qed.

Local Lemma act_lc : forall s e, lc_trm e -> lc_trm (act s e).
Proof. intros s e. induction e; simpl; tauto. Qed.

Local Lemma swap_alpha : forall x y a b, alpha a b ->
  alpha (act (swap x y) a) (act (swap x y) b).
Proof.
  intros x y a b H. exact (@same_act (swap x y) (swap_inj x y) a b nil nil H).
Qed.

Local Lemma swap_reduct : forall x y a b, reduct a b ->
  reduct (act (swap x y) a) (act (swap x y) b).
Proof.
  intros x y a b H. induction H; cbn [act] in *.
  - eapply reduct_alpha.
    + apply same_refl.
    + apply reduct_beta; eauto using act_lc.
      change (lc_trm (act (swap x y) (trm_abs p e3 A e1))). now apply act_lc.
    + apply alpha_sym. exact (act_instantiate x y p e1 e2).
  - apply reduct_app; eauto using act_lc.
  - now apply reduct_castdn.
  - apply reduct_castelim; eauto using act_lc.
  - eapply reduct_alpha; [apply swap_alpha; exact H | exact IHreduct |
                         apply swap_alpha; exact H1].
Qed.

Local Lemma swap_notin : forall x y L z,
  ~ In z (map (swap x y) L) -> ~ In (swap x y z) L.
Proof.
  intros x y L z H Hin. apply H. rewrite <- (swap_inv x y z) at 1.
  now apply in_map.
Qed.

Local Lemma swap_open : forall x y p body z,
  alpha (instantiate (swap x y p) (act (swap x y) body) (trm_var_f z))
        (act (swap x y) (instantiate p body (trm_var_f (swap x y z)))).
Proof.
  intros x y p body z. apply alpha_sym.
  pose proof (act_instantiate x y p body (trm_var_f (swap x y z))) as H.
  cbn [act] in H. now rewrite swap_inv in H.
Qed.

Local Lemma swap_dsub : forall x y G a b, dsub G a b ->
  dsub (act_env (swap x y) G) (act (swap x y) a) (act (swap x y) b).
Proof.
  intros x y G a b H. induction H; cbn [act] in *.
  - apply dsub_star. eauto using act_ok, swap_inj.
  - eapply dsub_var_refl.
    + apply act_ok; [apply swap_inj | exact H].
    + exact (@act_binds _ (swap_inj x y) _ _ _ H0).
  - eapply dsub_var_trans; [exact (@act_binds _ (swap_inj x y) _ _ _ H)|exact IHdsub].
  - apply dsub_top; eauto using act_ok, swap_inj, act_lc.
  - eapply dsub_lam with (L := map (swap x y) L).
    + eauto using act_ok, swap_inj.
    + intros z Hz.
      eapply dsub_alpha; [apply swap_open | apply swap_open |].
      specialize (H1 _ (swap_notin _ _ _ _ Hz)).
      cbn [act_env extend map fst snd act_binding] in H1.
      rewrite swap_inv, <- !erase_act in H1. exact H1.
  - apply dsub_app; eauto using act_lc.
  - eapply dsub_pi with (L := map (swap x y) L); [exact IHdsub|].
    intros z Hz. eapply dsub_alpha; [apply swap_open | apply swap_open |].
    specialize (H1 _ (swap_notin _ _ _ _ Hz)).
    cbn [act_env extend map fst snd act_binding] in H1.
    rewrite swap_inv, <- !erase_act in H1. exact H1.
  - apply dsub_castup; eauto using act_lc.
  - now apply dsub_castdn.
  - eapply dsub_alpha; [apply swap_alpha; exact H | apply swap_alpha; exact H0 |
                        exact IHdsub].
Qed.

Local Theorem swap_dtyping_dwf : forall x y,
  (forall d G e A, dtyping d G e A ->
    dtyping d (act_env (swap x y) G) (act (swap x y) e) (act (swap x y) A)) /\
  (forall G, dwf G -> dwf (act_env (swap x y) G)).
Proof.
  intros x y. apply dtyping_dwf_ind_mut.
  - intros G H IH. now apply dtyping_star.
  - intros e G z A H IH Hb.
    eapply dtyping_var; [exact IH | exact (@act_binds _ (swap_inj x y) _ _ _ Hb)].
  - intros G A H IH. now apply dtyping_top.
  - intros p L G e b A B He IHe HA IHA Hbody IHbody.
    cbn [act] in *. rewrite <- !erase_act in *.
    eapply dtyping_lam with (L := map (swap x y) L); [exact IHe|exact IHA|].
    intros z Hz. eapply dtyping_alpha; [apply swap_open|apply swap_open|].
    specialize (IHbody _ (swap_notin _ _ _ _ Hz)).
    cbn [act_env extend map fst snd act_binding] in IHbody.
    rewrite swap_inv, <- !erase_act in IHbody. exact IHbody.
  - intros p e3 G e u B C Hu IHu Hd He IHe.
    cbn [act] in *. eapply dtyping_alpha.
    + apply same_refl.
    + exact (act_instantiate x y p C [#u#]).
    + rewrite <- erase_act.
      eapply dtyping_app; [exact IHu | | exact IHe].
      now rewrite erase_act; apply swap_dsub.
  - intros p L G e A B He IHe HA IHA HB IHB.
    cbn [act] in *. rewrite <- !erase_act in *.
    eapply dtyping_pi with (L := map (swap x y) L); [exact IHe|exact IHA|].
    intros z Hz. eapply dtyping_alpha; [apply swap_open|apply same_refl|].
    specialize (IHB _ (swap_notin _ _ _ _ Hz)).
    cbn [act_env extend map fst snd act_binding] in IHB.
    rewrite swap_inv, <- !erase_act in IHB. exact IHB.
  - intros G e A B HB IHB He IHe HR.
    cbn [act] in *. rewrite <- erase_act.
    eapply dtyping_castup; [exact IHB | exact IHe |].
    now rewrite !erase_act; apply swap_reduct.
  - intros G e A B HB IHB He IHe HR.
    eapply dtyping_castdn; [exact IHB | exact IHe |].
    now rewrite !erase_act; apply swap_reduct.
  - intros G e A He IHe HA IHA.
    cbn [act]. rewrite <- erase_act. now apply dtyping_anno.
  - intros A G e B He IHe Hd HB IHB.
    eapply dtyping_sub; [exact IHe | | exact IHB].
    now rewrite erase_act; apply swap_dsub.
  - intros G e A H IH. now apply dtyping_chk.
  - intros d G a b a' b' Ha Hb H IH.
    eapply dtyping_alpha; [apply swap_alpha; exact Ha | apply swap_alpha; exact Hb |
                          exact IH].
  - apply dwf_nil.
  - intros G z e A e0 A0 Hfresh He IHe HA IHA Hal_e Hal_A.
    cbn [act_env extend map fst snd act_binding].
    eapply dwf_cons with (e := act (swap x y) e) (A := act (swap x y) A).
    + apply act_fresh; [apply swap_inj|exact Hfresh].
    + now rewrite erase_act.
    + exact IHA.
    + now rewrite erase_act; apply swap_alpha.
    + now rewrite erase_act; apply swap_alpha.
Qed.

Local Lemma alpha_refl : forall e, alpha e e.
Proof. exact (same_refl nil). Qed.

Inductive env_alpha : env -> env -> Prop :=
  | env_alpha_nil : env_alpha empty empty
  | env_alpha_cons : forall G F x e A f B,
      env_alpha G F -> alpha e f -> alpha A B ->
      env_alpha (extend G x (bind_sub e A)) (extend F x (bind_sub f B)).

Local Lemma env_alpha_refl : forall G, env_alpha G G.
Proof.
  induction G as [|[x [e A]] G IH].
  - constructor.
  - constructor; auto using alpha_refl.
Qed.

Local Lemma env_alpha_keys : forall G F,
  env_alpha G F -> map fst G = map fst F.
Proof.
  intros G F H. induction H; cbn [extend map fst]; congruence.
Qed.

Local Lemma env_alpha_binds : forall G F,
  env_alpha G F -> forall x e A, binds x (bind_sub e A) G ->
  exists f B, binds x (bind_sub f B) F /\ alpha e f /\ alpha A B.
Proof.
  intros G F H. induction H; unfold binds, empty, extend in *; simpl in *;
    intros z t T Hb; [discriminate|].
  destruct (z =? x); [| now apply IHenv_alpha].
  injection Hb as <- <-. eauto.
Qed.

Local Lemma dsub_env_alpha : forall G a b, dsub G a b ->
  forall F, env_alpha G F -> dsub F a b.
Proof.
  intros G a b Hd. induction Hd; intros F HF.
  - apply dsub_star. unfold ok in *. now rewrite <- (env_alpha_keys HF).
  - destruct (env_alpha_binds HF H0) as [f [B [Hb _]]].
    eapply dsub_var_refl; [|exact Hb].
    unfold ok in *. now rewrite <- (env_alpha_keys HF).
  - destruct (env_alpha_binds HF H) as [f [B [Hb [Hf HB]]]].
    eapply dsub_var_trans; [exact Hb|].
    eapply dsub_alpha; [exact (@alpha_sym _ _ Hf) | apply same_refl | now apply IHHd].
  - apply dsub_top; [|exact H0].
    unfold ok in *. now rewrite <- (env_alpha_keys HF).
  - eapply dsub_lam with (L := L).
    + unfold ok in *. now rewrite <- (env_alpha_keys HF).
    + intros x Hx. apply H1; [exact Hx|]. constructor; auto using alpha_refl.
  - apply dsub_app; auto.
  - eapply dsub_pi with (L := L); [now apply IHHd|].
    intros x Hx. apply H0; [exact Hx|]. constructor; auto using alpha_refl.
  - apply dsub_castup; auto.
  - apply dsub_castdn; auto.
  - eapply dsub_alpha; [exact H|exact H0|now apply IHHd].
Qed.

Local Theorem dtyping_env_alpha :
  (forall d G e A, dtyping d G e A -> forall F,
    env_alpha G F -> dtyping d F e A) /\
  (forall G, dwf G -> forall F, env_alpha G F -> dwf F).
Proof.
  apply dtyping_dwf_ind_mut.
  - intros G H IH F HF. apply dtyping_star. auto.
  - intros e G x A H IH Hb F HF.
    destruct (env_alpha_binds HF Hb) as [f [B [Hb' [_ HB]]]].
    eapply dtyping_alpha; [apply same_refl | exact HB |].
    eapply dtyping_var; [now apply IH|exact Hb'].
  - intros G A H IH F HF. apply dtyping_top. auto.
  - intros p L G e b A B He IHe HA IHA HB IHB F HF.
    eapply dtyping_lam with (L := L); [now apply IHe | now apply IHA |].
    intros x Hx. apply IHB; [exact Hx|]. constructor; auto using alpha_refl.
  - intros p e3 G e u B C Hu IHu Hd He IHe F HF.
    eapply dtyping_app; [now apply IHu | eapply dsub_env_alpha; eassumption | now apply IHe].
  - intros p L G e A B He IHe HA IHA HB IHB F HF.
    eapply dtyping_pi with (L := L); [now apply IHe | now apply IHA |].
    intros x Hx. apply IHB; [exact Hx|]. constructor; auto using alpha_refl.
  - intros G e A B HB IHB He IHe HR F HF.
    eapply dtyping_castup; [now apply IHB | now apply IHe | exact HR].
  - intros G e A B HB IHB He IHe HR F HF.
    eapply dtyping_castdn; [now apply IHB | now apply IHe | exact HR].
  - intros G e A He IHe HA IHA F HF. apply dtyping_anno; auto.
  - intros A G e B He IHe Hd HB IHB F HF.
    eapply dtyping_sub; [now apply IHe | eapply dsub_env_alpha; eassumption | now apply IHB].
  - intros G e A H IH F HF. apply dtyping_chk. auto.
  - intros d G a b a' b' Ha Hb H IH F HF.
    eapply dtyping_alpha; [exact Ha | exact Hb | now apply IH].
  - intros F H. inversion H. constructor.
  - intros G x e A e0 A0 Hfr He IHe HA IHA He0 HA0 F HF.
    inversion HF as [|G' F' x' e' A' f' B' Htail Hf HB]; subst.
    eapply dwf_cons with (e := e) (A := A).
    + unfold fresh in *. now rewrite <- (env_alpha_keys Htail).
    + now apply IHe.
    + now apply IHA.
    + eapply same_trans; eassumption.
    + eapply same_trans; eassumption.
Qed.

Local Fixpoint largest_env (G : env) : nat :=
  match G with
  | nil => 0
  | (x, bind_sub e A) :: F => Nat.max x (Nat.max (largest e) (Nat.max (largest A) (largest_env F)))
  end.

Local Lemma act_term_fixed : forall e s,
  (forall x, x <= largest e -> s x = x) -> act s e = e.
Proof.
  induction e; intros s H; cbn [act]; try reflexivity.
  all: f_equal; first [apply H | apply IHe1 | apply IHe2 | apply IHe3 | apply IHe];
    intros; cbn [largest] in *; try lia; apply H; lia.
Qed.

Local Lemma act_env_fixed : forall G s,
  (forall x, x <= largest_env G -> s x = x) -> act_env s G = G.
Proof.
  induction G as [|[x [e A]] G IH]; intros s H; [reflexivity|].
  change ((s x, bind_sub (act s e) (act s A)) :: act_env s G = (x, bind_sub e A) :: G).
  rewrite (H x), (act_term_fixed e s), (act_term_fixed A s), (IH s);
    try reflexivity; intros; cbn [largest_env] in *; try lia; apply H; lia.
Qed.

Local Lemma act_fixed_swap : forall e x y,
  largest e < x -> largest e < y -> act (swap x y) e = e.
Proof.
  intros e x y Hx Hy. apply act_term_fixed.
  intros z Hz. apply swap_miss; lia.
Qed.

Local Lemma act_env_fixed_swap : forall G x y,
  largest_env G < x -> largest_env G < y -> act_env (swap x y) G = G.
Proof.
  intros G x y Hx Hy. apply act_env_fixed.
  intros z Hz. apply swap_miss; lia.
Qed.

Local Lemma member_below_max : forall L x, In x L -> x <= fold_right Nat.max 0 L.
Proof.
  induction L as [|y L IH]; simpl; intros x H.
  - contradiction.
  - destruct H as [<-|H]; [lia|specialize (IH x H); lia].
Qed.

Local Lemma dtyping_shift_open : forall d G e A x y b B,
  largest_env G < x -> largest_env G < y ->
  largest e < x -> largest e < y -> largest A < x -> largest A < y ->
  largest b < y -> largest B < y ->
  dtyping d (extend G x (bind_sub e A)) b B ->
  dtyping d (extend G y (bind_sub e A))
    (instantiate x b (trm_var_f y)) (instantiate x B (trm_var_f y)).
Proof.
  intros d G e A x y b B HGx HGy Hex Hey HAx HAy Hb HB H.
  pose proof (proj1 (swap_dtyping_dwf x y) _ _ _ _ H) as Hrename.
  change (dtyping d (extend (act_env (swap x y) G) (swap x y x)
    (bind_sub (act (swap x y) e) (act (swap x y) A)))
    (act (swap x y) b) (act (swap x y) B)) in Hrename.
  rewrite swap_at, (@act_env_fixed_swap G x y HGx HGy),
    (@act_fixed_swap e x y Hex Hey), (@act_fixed_swap A x y HAx HAy) in Hrename.
  eapply dtyping_alpha; [now apply instantiate_fresh_swap | now apply instantiate_fresh_swap |
                         exact Hrename].
Qed.

Local Lemma position_extend : forall x l L,
  position x (l ++ L) =
    match position x l with
    | Some i => Some i
    | None => option_map (Nat.add (length l)) (position x L)
    end.
Proof.
  intros x l. induction l as [|z l IH]; intro L; simpl.
  - now destruct (position x L).
  - destruct (x =? z); [reflexivity|].
    rewrite IH. now destruct (position x l), (position x L).
Qed.

Local Lemma same_scope_extension : forall e f l r L,
  length l = length r -> same l r e f ->
  same (l ++ L) (r ++ L) e f.
Proof.
  induction e; intros f l r L Hlen; destruct f; simpl; intuition eauto.
  all: try solve [
    unfold same_var in *; rewrite !position_extend, Hlen;
    destruct (position x l), (position x0 r); try contradiction;
    try congruence; subst; destruct (position x0 L); reflexivity
  ].
  all: apply (IHe3 _ (p :: l) (p0 :: r)); [now simpl; f_equal | assumption].
Qed.

Local Lemma elaborate_binder : forall d p G e A b B L,
  (forall x, ~ In x L -> exists b',
    dtyping d (extend G x (bind_sub e A)) b' (instantiate p B (trm_var_f x)) /\
    alpha [#b'#] (instantiate p b (trm_var_f x))) ->
  exists q b' B' L',
    same (q :: nil) (p :: nil) [#b'#] b /\
    same (q :: nil) (p :: nil) B' B /\
    (forall x, ~ In x L' ->
      dtyping d (extend G x (bind_sub e A)) (instantiate q b' (trm_var_f x))
        (instantiate q B' (trm_var_f x))).
Proof.
  intros d p G e A b B L H.
  set (q := S (fold_right Nat.max 0
    (largest_env G :: largest e :: largest A :: largest b :: largest B :: L))).
  assert (~ In q L) as Hq.
  { intros Hin. apply member_below_max in Hin. unfold q in Hin. cbn [fold_right] in Hin. lia. }
  destruct (H q Hq) as [b' [Hb Hal]].
  set (B' := instantiate p B (trm_var_f q)) in *.
  set (k := fold_right Nat.max 0 (largest_env G :: largest e :: largest A ::
      largest b' :: largest B' :: nil)).
  exists q, b', B', (seq 0 (S k)). split.
  - eapply (@same_trans _ (q :: nil) (q :: nil) (p :: nil)
      (instantiate p b (trm_var_f q))).
    + exact (@same_scope_extension _ _ nil nil (q :: nil) eq_refl Hal).
    + apply close_instantiated. unfold q. cbn [fold_right]. lia.
  - split.
    + apply close_instantiated. unfold q. cbn [fold_right]. lia.
    + intros y Hy. assert (k < y) as Hky.
      { apply Nat.nle_gt. intros Hle. apply Hy, in_seq. lia. }
      apply dtyping_shift_open; [ | | | | | | | | exact Hb];
        unfold q in *; unfold k in *; cbn [fold_right] in *; lia.
Qed.

(* Annotation witnesses for the unified typing rules. *)
Local Definition elaborates (d : dir) (G : env) (a A : trm) : Prop :=
  exists witness, dtyping d G witness A /\ alpha [#witness#] a.

Local Lemma alpha_trans : forall a b c, alpha a b -> alpha b c -> alpha a c.
Proof. intros a b c; exact (@same_trans a nil nil nil b c). Qed.

Local Lemma elaborates_chk : forall G e A, elaborates inf G e A -> elaborates chk G e A.
Proof.
  intros G e A [b [Hb Hal]]. exists b. auto using dtyping_chk.
Qed.

Local Lemma elaborates_alpha : forall d G e A f B,
  alpha e f -> alpha A B -> elaborates d G f B -> elaborates d G e A.
Proof.
  intros d G e A f B He HA [w [Hw Hal]].
  exists w. split.
  - eapply dtyping_alpha; [apply alpha_refl | exact HA | exact Hw].
  - eapply alpha_trans; [exact Hal | exact (@alpha_sym _ _ He)].
Qed.

Local Lemma infer_check_erasure : forall G e A B,
  dtyping inf G e A -> alpha [#B#] A -> dtyping chk G e [#B#].
Proof.
  intros G e A B H Halpha. apply dtyping_chk.
  eapply dtyping_alpha; [apply alpha_refl|exact Halpha|exact H].
Qed.

Local Lemma elaborates_top : forall G A,
  elaborates chk G A trm_star -> elaborates inf G trm_top A.
Proof.
  intros G A [B [HB Halpha]]. exists (trm_anno trm_top B).
  split; [|apply alpha_refl].
  eapply dtyping_alpha; [apply alpha_refl | exact (@alpha_sym _ _ Halpha) |].
  apply dtyping_anno; auto using dtyping_top.
Qed.

Local Lemma elaborates_conversion : forall G e A B,
  elaborates inf G e A -> dsub G A B -> elaborates chk G B trm_star ->
  elaborates inf G e B.
Proof.
  intros G e A B [a [Ha Hal]] Hd [C [HC HC' ]].
  exists (trm_anno a C). split; [|exact Hal].
  eapply dtyping_alpha; [apply alpha_refl | exact (@alpha_sym _ _ HC') |].
  apply dtyping_anno; [|exact HC].
  eapply dtyping_sub; [exact Ha | |exact HC].
  eapply dsub_alpha; [apply alpha_refl | exact HC' | exact Hd].
Qed.

Local Lemma elaborates_lambda : forall G p L e A a B,
  elaborates inf G e A -> elaborates chk G A trm_star ->
  (forall x, ~ In x L -> elaborates inf (extend G x (bind_sub e A))
    (instantiate p a (trm_var_f x)) (instantiate p B (trm_var_f x))) ->
  elaborates inf G (trm_abs p e A a) (trm_prod p e A B).
Proof.
  intros G p L e A a B [e' [He Hal_e]] [A' [HA Hal_A]] Hbody.
  destruct (@elaborate_binder inf p G e A a B L Hbody)
    as [q [a' [B' [L' [Hal_a [Hal_B Hopen]]]]]].
  exists (trm_abs q e' A' a'). split.
  - eapply dtyping_alpha with (b1 := trm_prod q [#e'#] [#A'#] B').
    + apply alpha_refl.
    + change (same nil nil (trm_prod p e A B) (trm_prod q [#e'#] [#A'#] B')).
      cbn [same]. repeat split; now apply same_sym.
    + eapply dtyping_lam with (L := L').
      * eapply infer_check_erasure; eassumption.
      * exact HA.
      * intros x Hx.
        eapply (proj1 dtyping_env_alpha); [exact (Hopen _ Hx)|].
        constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
  - change (same nil nil (trm_abs q [#e'#] [#A'#] [#a'#]) (trm_abs p e A a)).
    cbn [same]. tauto.
Qed.

Local Lemma elaborates_product : forall G p L e A B,
  elaborates inf G e A -> elaborates chk G A trm_star ->
  (forall x, ~ In x L -> elaborates chk (extend G x (bind_sub e A))
    (instantiate p B (trm_var_f x)) trm_star) ->
  elaborates inf G (trm_prod p e A B) trm_star.
Proof.
  intros G p L e A B [e' [He Hal_e]] [A' [HA Hal_A]] Hbody.
  destruct (@elaborate_binder chk p G e A B trm_star L Hbody)
    as [q [B' [S' [L' [Hal_B [Hal_S Hopen]]]]]].
  exists (trm_prod q e' A' B'). split.
  - eapply dtyping_pi with (L := L').
    + eapply infer_check_erasure; eassumption.
    + exact HA.
    + intros x Hx.
      eapply dtyping_alpha.
      * apply alpha_refl.
      * exact (instantiate_alpha p q trm_star S' _ _ (same_sym _ _ _ _ Hal_S)
                 (alpha_refl (trm_var_f x))).
      * eapply (proj1 dtyping_env_alpha); [exact (Hopen _ Hx)|].
        constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
  - change (same nil nil (trm_prod q [#e'#] [#A'#] [#B'#]) (trm_prod p e A B)).
    cbn [same]. tauto.
Qed.

Local Lemma elaborates_app : forall G p f u e B C,
  elaborates inf G f (trm_prod p e B C) ->
  elaborates inf G u B -> dsub G u e ->
  elaborates inf G (trm_app f u) (instantiate p C u).
Proof.
  intros G p f u e B C [f' [Hf Hal_f]] [u' [Hu Hal_u]] Hd.
  exists (trm_app f' u'). split.
  - eapply dtyping_alpha with (b1 := instantiate p C [#u'#]); [apply alpha_refl| |].
    + eapply instantiate_alpha; [apply same_refl|exact (@alpha_sym _ _ Hal_u)].
    + eapply dtyping_app; [exact (dtyping_chk Hu)| |exact Hf].
      eapply dsub_alpha; [exact Hal_u | apply alpha_refl | exact Hd].
  - change (same nil nil (trm_app [#f'#] [#u'#]) (trm_app f u)).
    cbn [same]. tauto.
Qed.

Local Lemma elaborates_castup : forall G e A B,
  elaborates inf G e A -> elaborates chk G B trm_star -> reduct B A ->
  elaborates inf G (trm_castup B e) B.
Proof.
  intros G e A B [e' [He Hal_e]] [B' [HB Hal_B]] Hr.
  exists (trm_castup B' e'). split.
  - destruct (proj1 dtyping_core _ _ _ _ He) as [_ [_ [_ [_ Hplain]]]].
    eapply dtyping_alpha; [apply alpha_refl|exact (@alpha_sym _ _ Hal_B)|].
    eapply dtyping_castup; [exact HB|exact He|].
    rewrite (plain_erase A (Hplain eq_refl)).
    eapply reduct_alpha; [exact Hal_B | exact Hr | apply alpha_refl].
  - change (same nil nil (trm_castup [#B'#] [#e'#]) (trm_castup B e)).
    cbn [same]. tauto.
Qed.

Local Lemma elaborates_castdn : forall G e A B,
  elaborates inf G e A -> elaborates chk G B trm_star -> reduct A B ->
  elaborates inf G (trm_castdn e) B.
Proof.
  intros G e A B [e' [He Hal_e]] [B' [HB Hal_B]] Hr.
  exists (trm_anno (trm_castdn e') B'). split.
  - destruct (proj1 dtyping_core _ _ _ _ He) as [_ [_ [_ [_ Hplain]]]].
    eapply dtyping_alpha; [apply alpha_refl|exact (@alpha_sym _ _ Hal_B)|].
    apply dtyping_anno; [|exact HB].
    eapply dtyping_castdn; [exact HB|exact He|].
    rewrite (plain_erase A (Hplain eq_refl)).
    eapply reduct_alpha; [apply alpha_refl | exact Hr | exact (@alpha_sym _ _ Hal_B)].
  - exact Hal_e.
Qed.

Local Lemma sub_implies_dsub : forall G a b A, sub G a b A -> dsub G a b.
Proof.
  intros G a b A H.
  destruct (proj1 sub_core G a b A H) as [_ [_ [_ [_ [_ Hd]]]]].
  exact Hd.
Qed.

Local Lemma unified_elaboration :
  (forall G e A, dtyping inf G e A -> elaborates chk G A trm_star) ->
  (forall G a b A, sub G a b A ->
    dwf G /\ elaborates inf G a A /\ elaborates inf G b A) /\
  (forall G, wf G -> dwf G).
Proof.
  intros Hregular. apply sub_wf_ind_mut.
  - intros G H HG. split; [exact HG|].
    assert (elaborates inf G trm_star trm_star) as Hstar.
    { exists trm_star. split; [now apply dtyping_star | apply alpha_refl]. }
    auto.
  - intros G x A e H HG Hbind. split; [exact HG|].
    assert (elaborates inf G (trm_var_f x) A) as Hvar.
    { exists (trm_var_f x). split; [eapply dtyping_var; eassumption | apply alpha_refl]. }
    auto.
  - intros G x b A e Hbind Hsub [HG [He Hb]].
    split; [exact HG|]. split; [|exact Hb].
    exists (trm_var_f x). split; [eapply dtyping_var; eassumption | apply alpha_refl].
  - intros G e A H [HG [He _]]. split; [exact HG|]. split; [exact He|].
    destruct He as [e' [He' Hal]]. apply elaborates_top. eauto.
  - intros G A H [HG [HA _]]. split; [exact HG|].
    assert (elaborates inf G trm_top A) by eauto using elaborates_top, elaborates_chk.
    auto.
  - intros p L G e A a b B He [HG [He' _]] HA [_ [HA' _]]
      Hbody IHbody HB IHB.
    split; [exact HG|]. split.
    + eapply elaborates_lambda with (L := L); [exact He' | now apply elaborates_chk |].
      intros x Hx. exact (proj1 (proj2 (IHbody x Hx))).
    + eapply elaborates_lambda with (L := L); [exact He' | now apply elaborates_chk |].
      intros x Hx. exact (proj2 (proj2 (IHbody x Hx))).
  - intros p G a u b C e A Hf [HG [Ha Hb]] Hu [_ [Hu' _]].
    split; [exact HG|]. split; eapply elaborates_app; eauto using sub_implies_dsub.
  - intros p L G e A B C D Hca [HG [HC _]] He [_ [He' _]] HA [_ [HA' _]]
      HB IHB Hcod IHcod.
    split; [exact HG|]. split.
    + eapply elaborates_product with (L := L).
      * eapply elaborates_conversion;
          [exact He' | eapply sub_implies_dsub; exact Hca | now apply elaborates_chk].
      * now apply elaborates_chk.
      * intros x Hx. apply elaborates_chk. exact (proj1 (proj2 (IHB x Hx))).
    + eapply elaborates_product with (L := L); [exact He' | now apply elaborates_chk|].
      intros x Hx. apply elaborates_chk. exact (proj2 (proj2 (IHcod x Hx))).
  - intros G B a b A HB [HG [HB' _]] H [_ [Ha Hb]] Hr.
    split; [exact HG|]. split; eauto using elaborates_castup, elaborates_chk.
  - intros G a b B A HB [HG [HB' _]] H [_ [Ha Hb]] Hr.
    split; [exact HG|]. split; eauto using elaborates_castdn, elaborates_chk.
  - intros G a b B A H [HG [Ha Hb]] Htypes [_ [_ HB]].
    split; [exact HG|]. split;
      eapply elaborates_conversion; eauto using sub_implies_dsub, elaborates_chk.
  - intros G a b A a' b' A' Hal_a Hal_b Hal_A H [HG [Ha Hb]].
    split; [exact HG|]. split; eauto using elaborates_alpha.
  - apply dwf_nil.
  - intros G x e A H [HG [[e' [He Hal_e]] _]] HT [_ [[A' [HA Hal_A]] _]] Hfresh.
    eapply dwf_cons with (e := e') (A := A');
      eauto using infer_check_erasure, dtyping_chk.
Qed.

Local Definition env_includes (G F : env) :=
  forall x b, binds x b G -> binds x b F.

Local Lemma includes_extend : forall G F x b,
  env_includes G F -> env_includes (extend G x b) (extend F x b).
Proof.
  unfold env_includes, binds, extend. simpl. intros G F x b H y c Hb.
  destruct (y =? x); auto.
Qed.

Local Lemma includes_fresh : forall G x b,
  fresh x G -> env_includes G (extend G x b).
Proof.
  intros G x b Hf y c Hb. unfold binds, extend. simpl.
  destruct (Nat.eq_dec y x) as [->|H].
  - exfalso. apply Hf. clear - Hb.
    unfold binds in Hb.
    induction G as [|[z d] G IH]; [discriminate Hb|].
    simpl in *. destruct (x =? z) eqn:H.
    + left. symmetry. now apply Nat.eqb_eq.
    + right. auto.
  - now rewrite (proj2 (Nat.eqb_neq _ _) H).
Qed.

Local Lemma not_in_app : forall (L K : vars) x,
  ~ In x (L ++ K) -> ~ In x L /\ ~ In x K.
Proof. intros L K x H. rewrite in_app_iff in H. tauto. Qed.

Local Lemma dsub_weaken : forall G a b, dsub G a b ->
  forall F, ok F -> env_includes G F -> dsub F a b.
Proof.
  intros G a b H. induction H; intros F Hok Hinc.
  - now apply dsub_star.
  - eapply dsub_var_refl; [exact Hok|eauto].
  - eapply dsub_var_trans; eauto.
  - now apply dsub_top.
  - eapply dsub_lam with (L := L ++ map fst F); [exact Hok|].
    intros x Hx. apply not_in_app in Hx as [Hx Hfresh].
    apply H1; auto using includes_extend.
    constructor; assumption.
  - apply dsub_app; auto.
  - eapply dsub_pi with (L := L ++ map fst F); [now apply IHdsub|].
    intros x Hx. apply not_in_app in Hx as [Hx Hfresh].
    apply H1; auto using includes_extend.
    constructor; assumption.
  - apply dsub_castup; auto.
  - apply dsub_castdn; auto.
  - eapply dsub_alpha; eauto.
Qed.

Local Lemma dtyping_has_dwf : forall d G e A, dtyping d G e A -> dwf G.
Proof. intros d G e A H; induction H; assumption. Qed.

Local Lemma dwf_ok : forall G, dwf G -> ok G.
Proof. intros G H; exact (proj1 (proj2 dtyping_core _ H)). Qed.

Local Lemma dtyping_weaken : forall d G e A, dtyping d G e A ->
  forall F, dwf F -> env_includes G F -> dtyping d F e A.
Proof.
  intros d G e A H. induction H; intros F HF Hinc.
  - now apply dtyping_star.
  - eapply dtyping_var; [exact HF|exact (Hinc _ _ H0)].
  - apply dtyping_top. auto.
  - specialize (IHdtyping1 _ HF Hinc). specialize (IHdtyping2 _ HF Hinc).
    eapply dtyping_lam with (L := L ++ map fst F); [exact IHdtyping1 | exact IHdtyping2 |].
    intros x Hx. apply not_in_app in Hx as [Hx Hfresh].
    apply H2; [exact Hx | |now apply includes_extend].
    eapply dwf_cons; [exact Hfresh|exact IHdtyping1|exact IHdtyping2|
                     apply alpha_refl|apply alpha_refl].
  - eapply dtyping_app; [eauto| |eauto]. eauto using dsub_weaken, dwf_ok.
  - specialize (IHdtyping1 _ HF Hinc). specialize (IHdtyping2 _ HF Hinc).
    eapply dtyping_pi with (L := L ++ map fst F); [exact IHdtyping1 | exact IHdtyping2 |].
    intros x Hx. apply not_in_app in Hx as [Hx Hfresh].
    apply H2; [exact Hx | |now apply includes_extend].
    eapply dwf_cons; [exact Hfresh|exact IHdtyping1|exact IHdtyping2|
                     apply alpha_refl|apply alpha_refl].
  - eapply dtyping_castup; eauto.
  - eapply dtyping_castdn; eauto.
  - apply dtyping_anno; eauto.
  - eapply dtyping_sub; eauto using dsub_weaken, dwf_ok.
  - apply dtyping_chk. auto.
  - eapply dtyping_alpha; eauto.
Qed.

Local Lemma erase_twice : forall e, [#[#e#]#] = [#e#].
Proof.
  induction e; simpl; now rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3.
Qed.

Local Lemma checking_as_inference : forall G e A,
  dtyping chk G e A -> elaborates inf G [#e#] [#A#].
Proof.
  intros G e A H. remember chk as d eqn:Hd. induction H; try discriminate Hd.
  - exists (trm_anno trm_top A). split; [|apply alpha_refl].
    apply dtyping_anno; [now apply dtyping_top|exact H].
  - exists (trm_anno (trm_castdn e) B). split; [|apply alpha_refl].
    apply dtyping_anno; [eapply dtyping_castdn; eassumption|exact H].
  - exists (trm_anno e B). split; [|apply alpha_refl].
    apply dtyping_anno; [eapply dtyping_sub; eassumption|exact H1].
  - destruct (proj1 dtyping_core _ _ _ _ H) as [_ [_ [_ [_ HA]]]].
    exists e. split; [now rewrite (plain_erase A (HA eq_refl))|apply alpha_refl].
  - eapply elaborates_alpha; [apply same_erasure; exact H | apply same_erasure; exact H0 |
                             now apply IHdtyping].
Qed.

Local Lemma lookup_type_formation : forall G x e A,
  dwf G -> binds x (bind_sub e A) G -> elaborates chk G A trm_star.
Proof.
  induction G as [|[y [f B]] G IH]; intros x e A HG Hb.
  - discriminate Hb.
  - inversion HG as [|G' y' f' B' f0 B0 Hfresh Hf HB Hal_f Hal_B]; subst.
    unfold binds in Hb. cbn [lookup] in Hb.
    destruct (x =? y) eqn:Hxy.
    + injection Hb as <- <-.
      exists B'. split; [|exact Hal_B].
      eapply dtyping_weaken; [exact HB|exact HG|now apply includes_fresh].
    + destruct (IH x e A (dtyping_has_dwf Hf) Hb) as [T [HT Hal_T]].
      exists T. split; [|exact Hal_T].
      eapply dtyping_weaken; [exact HT|exact HG|now apply includes_fresh].
Qed.

(* Inference regularity reduces to formation of instantiated application result types. *)
Local Definition application_type_formation :=
  forall G p e B C u,
    elaborates chk G (trm_prod p e B C) trm_star ->
    dtyping chk G u B -> dsub G [#u#] e ->
    elaborates chk G (instantiate p C [#u#]) trm_star.

Local Lemma inference_type_formation :
  application_type_formation ->
  forall d G e A, dtyping d G e A -> d = inf -> elaborates chk G A trm_star.
Proof.
  intros Happ d G e A H. induction H; intros Heq; try discriminate Heq.
  - exists trm_star. split; [auto using dtyping_star, dtyping_chk | apply alpha_refl].
  - eapply lookup_type_formation; eassumption.
  - apply elaborates_chk. eapply elaborates_product with (L := L).
    + pose proof (checking_as_inference H) as He.
      now rewrite erase_twice in He.
    + exists A. auto using alpha_refl.
    + intros x Hx. exact (H2 x Hx eq_refl).
  - eapply Happ; [exact (IHdtyping2 eq_refl) | exact H | exact H0].
  - exists trm_star. split; [|apply alpha_refl].
    apply dtyping_chk, dtyping_star. eapply dtyping_has_dwf; exact H.
  - exists B. auto using alpha_refl.
  - exists A. auto using alpha_refl.
  - eapply elaborates_alpha; [exact H0 | apply alpha_refl | now apply IHdtyping].
Qed.

Local Lemma sub_to_bidir_given_application_type_formation :
  application_type_formation ->
  forall G e1 e2 A,
  sub G e1 e2 A ->
  dsub G e1 e2 /\
  exists e1' e2',
    dtyping inf G e1' A /\ dtyping inf G e2' A /\
    alpha [#e1'#] e1 /\ alpha [#e2'#] e2.
Proof.
  intros Hformation G e1 e2 A H.
  split; [eapply sub_implies_dsub; exact H|].
  assert (forall F b B, dtyping inf F b B -> elaborates chk F B trm_star) as Hregular.
  { intros F b B Hb. exact (inference_type_formation Hformation Hb eq_refl). }
  destruct (proj1 (unified_elaboration Hregular) G e1 e2 A H)
    as [_ [[w1 [Hw1 Hal1]] [w2 [Hw2 Hal2]]]].
  exists w1, w2. tauto.
Qed.

Local Lemma lc_instantiate : forall p e u,
  lc_trm e -> lc_trm u -> lc_trm (instantiate p e u).
Proof.
  assert (forall e pi n p u,
    lc_trm e -> lc_trm u -> lc_trm (nom_sub pi n p u e)) as H.
  { induction e; intros; simpl in *; intuition eauto.
    now destruct (p =? pi x). }
  unfold instantiate. eauto.
Qed.

Local Lemma dsub_shift_open : forall G e A x y b B,
  largest_env G < x -> largest_env G < y ->
  largest e < x -> largest e < y -> largest A < x -> largest A < y ->
  largest b < y -> largest B < y ->
  dsub (extend G x (bind_sub e A)) b B ->
  dsub (extend G y (bind_sub e A))
    (instantiate x b (trm_var_f y)) (instantiate x B (trm_var_f y)).
Proof.
  intros G e A x y b B HGx HGy Hex Hey HAx HAy Hb HB H.
  pose proof (swap_dsub x y H) as Hr.
  change (dsub (extend (act_env (swap x y) G) (swap x y x)
    (bind_sub (act (swap x y) e) (act (swap x y) A)))
    (act (swap x y) b) (act (swap x y) B)) in Hr.
  rewrite swap_at, (@act_env_fixed_swap G x y HGx HGy),
    (@act_fixed_swap e x y Hex Hey), (@act_fixed_swap A x y HAx HAy) in Hr.
  eapply dsub_alpha; [now apply instantiate_fresh_swap | now apply instantiate_fresh_swap |
                      exact Hr].
Qed.

Local Lemma dsub_cofinite : forall G e A x b B,
  largest_env G < x -> largest e < x -> largest A < x ->
  dsub (extend G x (bind_sub e A)) b B ->
  exists L, forall y, ~ In y L ->
    dsub (extend G y (bind_sub e A))
      (instantiate x b (trm_var_f y)) (instantiate x B (trm_var_f y)).
Proof.
  intros G e A x b B HG He HA H.
  set (m := fold_right Nat.max 0 (largest_env G :: largest e :: largest A ::
                                  largest b :: largest B :: nil)).
  exists (seq 0 (S m)). intros y Hy.
  assert (m < y) as Hmy.
  { apply Nat.nle_gt. intros Hle. apply Hy, in_seq. lia. }
  eapply dsub_shift_open; [ | | | | | | | | exact H];
    unfold m in *; cbn [fold_right] in *; lia.
Qed.

Local Lemma dsub_lambda_open : forall G p q x e f A C a b,
  ok G -> alpha e f -> alpha A C ->
  largest_env G < x -> largest e < x -> largest A < x ->
  largest a < x -> largest b < x ->
  dsub (extend G x (bind_sub [#e#] [#A#]))
    (instantiate p a (trm_var_f x)) (instantiate q b (trm_var_f x)) ->
  dsub G (trm_abs p e A a) (trm_abs q f C b).
Proof.
  intros G p q x e f A C a b Hok Hef HAC HG He HA Ha Hb H.
  destruct (@dsub_cofinite G [#e#] [#A#] x _ _ HG
    ltac:(pose proof (largest_erasure e); lia)
    ltac:(pose proof (largest_erasure A); lia) H) as [L HL].
  eapply dsub_alpha with
    (a1 := trm_abs x e A (instantiate p a (trm_var_f x)))
    (b1 := trm_abs x e A (instantiate q b (trm_var_f x))).
  - change (same nil nil (trm_abs p e A a)
      (trm_abs x e A (instantiate p a (trm_var_f x)))).
    cbn [same]. repeat split; try apply alpha_refl.
    apply same_sym, close_instantiated; assumption.
  - change (same nil nil (trm_abs q f C b)
      (trm_abs x e A (instantiate q b (trm_var_f x)))).
    cbn [same]. repeat split; try (apply alpha_sym; assumption).
    apply same_sym, close_instantiated; assumption.
  - eapply dsub_lam with (L := L); eassumption.
Qed.

Local Lemma dsub_product_open : forall G p q x e f A C a b,
  alpha e f -> dsub G C A ->
  largest_env G < x -> largest e < x -> largest C < x ->
  largest a < x -> largest b < x ->
  dsub (extend G x (bind_sub [#e#] [#C#]))
    (instantiate p a (trm_var_f x)) (instantiate q b (trm_var_f x)) ->
  dsub G (trm_prod p e A a) (trm_prod q f C b).
Proof.
  intros G p q x e f A C a b Hef Hca HG He HC Ha Hb H.
  destruct (@dsub_cofinite G [#e#] [#C#] x _ _ HG
    ltac:(pose proof (largest_erasure e); lia)
    ltac:(pose proof (largest_erasure C); lia) H) as [L HL].
  eapply dsub_alpha with
    (a1 := trm_prod x e A (instantiate p a (trm_var_f x)))
    (b1 := trm_prod x e C (instantiate q b (trm_var_f x))).
  - change (same nil nil (trm_prod p e A a)
      (trm_prod x e A (instantiate p a (trm_var_f x)))).
    cbn [same]. repeat split; try apply alpha_refl.
    apply same_sym, close_instantiated; assumption.
  - change (same nil nil (trm_prod q f C b)
      (trm_prod x e C (instantiate q b (trm_var_f x)))).
    cbn [same]. repeat split; try (apply alpha_sym; assumption); try apply alpha_refl.
    apply same_sym, close_instantiated; assumption.
  - eapply dsub_pi with (L := L); eassumption.
Qed.

Local Definition env_bounds (G F : env) :=
  forall x e A, binds x (bind_sub e A) G ->
    exists f B, binds x (bind_sub f B) F /\ alpha e f.

Local Lemma env_bounds_extend : forall G F x e A f B,
  env_bounds G F -> alpha e f ->
  env_bounds (extend G x (bind_sub e A)) (extend F x (bind_sub f B)).
Proof.
  unfold env_bounds, binds, extend. simpl.
  intros G F x e A f B HG Hal y u C Hb.
  destruct (y =? x).
  - injection Hb as <- <-. exists f, B. auto.
  - exact (HG _ _ _ Hb).
Qed.

Local Lemma dsub_env_bounds : forall G a b, dsub G a b ->
  forall F, ok F -> env_bounds G F -> dsub F a b.
Proof.
  intros G a b H. induction H; intros F Hok Hinc.
  - now apply dsub_star.
  - destruct (Hinc _ _ _ H0) as [f [B [Hb _]]].
    eapply dsub_var_refl; eassumption.
  - destruct (Hinc _ _ _ H) as [f [B [Hb Hal]]].
    eapply dsub_var_trans; [exact Hb|].
    eapply dsub_alpha; [exact (@alpha_sym _ _ Hal) | apply alpha_refl | now apply IHdsub].
  - now apply dsub_top.
  - eapply dsub_lam with (L := L ++ map fst F); [exact Hok|].
    intros x Hx. apply not_in_app in Hx as [Hx Hfresh].
    apply H1; [exact Hx | constructor; assumption |].
    apply env_bounds_extend; auto using alpha_refl.
  - apply dsub_app; auto.
  - eapply dsub_pi with (L := L ++ map fst F); [now apply IHdsub|].
    intros x Hx. apply not_in_app in Hx as [Hx Hfresh].
    apply H1; [exact Hx | constructor; assumption |].
    apply env_bounds_extend; auto using alpha_refl.
  - apply dsub_castup; auto.
  - apply dsub_castdn; auto.
  - eapply dsub_alpha; eauto.
Qed.

Local Lemma dsub_rebind : forall G x e f A B a b,
  ok G -> fresh x G -> alpha e f ->
  dsub (extend G x (bind_sub e A)) a b ->
  dsub (extend G x (bind_sub f B)) a b.
Proof.
  intros G x e f A B a b Hok Hfresh Hal H.
  eapply dsub_env_bounds; [exact H | constructor; assumption |].
  apply env_bounds_extend; [|exact Hal].
  intros y t T Hb. eauto using alpha_refl.
Qed.

Inductive dsub_head : env -> trm -> trm -> Prop :=
  | dsub_head_star : forall G, dsub_head G trm_star trm_star
  | dsub_head_var : forall G x, dsub_head G (trm_var_f x) (trm_var_f x)
  | dsub_head_bound : forall G x b, dsub_head G (trm_var_f x) b
  | dsub_head_top : forall G a, dsub_head G a trm_top
  | dsub_head_lam : forall G p L a b e A,
      (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e#] [#A#]))
        (instantiate p a (trm_var_f x)) (instantiate p b (trm_var_f x))) ->
      dsub_head G (trm_abs p e A a) (trm_abs p e A b)
  | dsub_head_app : forall G a b u, dsub G a b ->
      dsub_head G (trm_app a u) (trm_app b u)
  | dsub_head_pi : forall G p L e A B C D,
      dsub G C A ->
      (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e#] [#C#]))
        (instantiate p B (trm_var_f x)) (instantiate p D (trm_var_f x))) ->
      dsub_head G (trm_prod p e A B) (trm_prod p e C D)
  | dsub_head_up : forall G A a b, dsub G a b ->
      dsub_head G (trm_castup A a) (trm_castup A b)
  | dsub_head_dn : forall G a b, dsub G a b ->
      dsub_head G (trm_castdn a) (trm_castdn b).

Local Lemma dsub_head_rep : forall G a b, dsub G a b ->
  exists a0 b0, alpha a a0 /\ alpha b b0 /\ dsub_head G a0 b0.
Proof.
  intros G a b H. induction H; eauto using alpha_refl, dsub_head.
  all: try solve [eexists; eexists; split; [apply alpha_refl|];
    split; [apply alpha_refl|econstructor; eassumption]].
  destruct IHdsub as [a0 [b0 [Ha [Hb Hhead]]]].
  exists a0, b0. eauto using alpha_trans.
Qed.

Local Lemma dsub_ok : forall G a b, dsub G a b -> ok G.
Proof. intros G a b H; induction H; assumption. Qed.

Local Lemma choose_open_name : forall (L : vars) n,
  exists x, ~ In x L /\ n < x.
Proof.
  intros L n. exists (S (Nat.max n (fold_right Nat.max 0 L))).
  split; [intro H; apply member_below_max in H|]; lia.
Qed.

Local Fixpoint trm_size (a : trm) : nat :=
  match a with
  | trm_star | trm_top | trm_var_f _ | trm_dangling _ => 1
  | trm_castdn b => S (trm_size b)
  | trm_app b c | trm_castup b c | trm_anno b c => S (trm_size b + trm_size c)
  | trm_abs _ b c k | trm_prod _ b c k => S (trm_size b + trm_size c + trm_size k)
  end.

Local Lemma same_size : forall a b l r, same l r a b -> trm_size a = trm_size b.
Proof.
  induction a; intros b l r; destruct b; simpl; intuition eauto.
  all: try solve [f_equal; f_equal; eauto].
  all: f_equal; f_equal; [f_equal|]; eauto.
Qed.

Local Lemma instantiated_var_size : forall p e x,
  trm_size (instantiate p e (trm_var_f x)) = trm_size e.
Proof.
  assert (forall e pi n p x, trm_size (nom_sub pi n p (trm_var_f x) e) = trm_size e) as H.
  { induction e; intros; simpl; try reflexivity; try (now destruct (p =? pi x));
      now rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3. }
  unfold instantiate. auto.
Qed.

Local Definition bounds_lc G :=
  forall x e A, binds x (bind_sub e A) G -> lc_trm e.

Local Lemma bounds_lc_extend : forall G x e A,
  bounds_lc G -> lc_trm e -> bounds_lc (extend G x (bind_sub e A)).
Proof.
  unfold bounds_lc, binds, extend. simpl.
  intros G x e A Henv He y f B Hb.
  destruct (y =? x); [injection Hb as <- <-; exact He|eauto].
Qed.

Local Lemma alpha_lc : forall a b, alpha a b -> lc_trm b -> lc_trm a.
Proof. exact (lc_alpha nil nil). Qed.

Local Lemma alpha_size : forall a b, alpha a b -> trm_size a = trm_size b.
Proof. intros a b. exact (@same_size a b nil nil). Qed.

Local Ltac dsub_trans_head Hbc Hlc :=
  let H := fresh "Hhead" in
  destruct (dsub_head_rep Hbc) as [left [right [Hmid [Hright H]]]];
  assert (lc_trm right) as Htarget by (eapply alpha_lc; [exact (@alpha_sym _ _ Hright) | exact Hlc]);
  eapply dsub_alpha with (b1 := right); [apply alpha_refl|exact Hright|];
  destruct H as [| | | |? q K a' b' f E HK|? a' b' u Hab'|
                 ? q K f E B' F D' Hdom HK|? E a' b' Hab'|? a' b' Hab'];
  unfold alpha in Hmid; cbn [same] in Hmid; try contradiction.

(* The middle term decreases at structural comparisons. Induction on the first
   derivation handles variable bounds at the same middle term. *)
Local Lemma dsub_transitive : forall G a b c,
  bounds_lc G -> lc_trm a -> lc_trm c ->
  dsub G a b -> dsub G b c -> dsub G a c.
Proof.
  assert (forall n G a b, dsub G a b -> trm_size b = n -> forall c,
    bounds_lc G -> lc_trm a -> lc_trm c -> dsub G b c -> dsub G a c) as H.
  { intro n. induction n as [n IHn] using (well_founded_induction Nat.lt_wf_0).
    intros G a b Hab. induction Hab; intros Hsize c Henv Hlc Hlc_c Hbc.
    - exact Hbc.
    - exact Hbc.
    - eapply dsub_var_trans; [exact H|].
      eapply IHHab; [exact Hsize | exact Henv | exact (Henv _ _ _ H) | exact Hlc_c | exact Hbc].
    - dsub_trans_head Hbc Hlc_c. now apply dsub_top.
    - dsub_trans_head Hbc Hlc_c; [now apply dsub_top|].
      destruct Hmid as [Hef [HAE Hbody]].
      destruct (choose_open_name (L ++ K ++ map fst G)
        (fold_right Nat.max 0 (largest_env G :: largest e3 :: largest A ::
          largest e1 :: largest b' :: nil))) as [z [Hz Hmax]].
      apply not_in_app in Hz as [HzL Hz]. apply not_in_app in Hz as [HzK HzG].
      cbn [fold_right] in Hmax.
      eapply dsub_lambda_open with (x := z);
        [exact H | exact Hef | exact HAE | lia | lia | lia | lia | lia |].
      assert (dsub (extend G z (bind_sub [#e3#] [#A#]))
           (instantiate p e2 (trm_var_f z)) (instantiate q b' (trm_var_f z))) as Hstep.
      { eapply dsub_alpha with (a1 := instantiate q a' (trm_var_f z)).
        - apply instantiate_alpha; [exact Hbody|apply alpha_refl].
        - apply alpha_refl.
        - eapply dsub_rebind; [exact H|exact HzG| |exact (HK _ HzK)].
          apply same_sym, same_erasure; exact Hef. }
      eapply (IHn (trm_size (instantiate p e2 (trm_var_f z))));
        [rewrite instantiated_var_size; cbn [trm_size] in Hsize; lia |
         exact (H0 _ HzL) | reflexivity | | | | exact Hstep].
      + apply bounds_lc_extend; [exact Henv|apply erase_lc; exact (proj1 Hlc)].
      + apply lc_instantiate; [exact (proj2 (proj2 Hlc)) | exact I].
      + apply lc_instantiate; [exact (proj2 (proj2 Htarget)) | exact I].
    - dsub_trans_head Hbc Hlc_c; [apply dsub_top; eauto using dsub_ok|].
      destruct Hmid as [Hleft Harg].
      eapply dsub_alpha with (b1 := trm_app b' A).
      + apply alpha_refl.
      + cbn [alpha same]. split; [apply alpha_refl | now apply alpha_sym].
      + apply dsub_app; [exact H|].
        eapply (IHn (trm_size e2));
          [cbn [trm_size] in Hsize; lia | exact Hab | reflexivity |
           exact Henv | exact (proj1 Hlc) | exact (proj1 Htarget) |].
        eapply dsub_alpha; [exact Hleft | apply alpha_refl | exact Hab'].
    - dsub_trans_head Hbc Hlc_c; [apply dsub_top; eauto using dsub_ok|].
      destruct Hmid as [Hef [HCE Hbody]].
      assert (dsub G F A) as Hfa.
      { eapply (IHn (trm_size C)); [cbn [trm_size] in Hsize; lia | | reflexivity |
          exact Henv | exact (proj1 (proj2 Htarget)) | exact (proj1 (proj2 Hlc)) | exact Hab].
        eapply dsub_alpha; [apply alpha_refl | exact HCE | exact Hdom]. }
      destruct (choose_open_name (L ++ K ++ map fst G)
        (fold_right Nat.max 0 (largest_env G :: largest e :: largest F ::
          largest B :: largest D' :: nil))) as [z [Hz Hmax]].
      apply not_in_app in Hz as [HzL Hz]. apply not_in_app in Hz as [HzK HzG].
      cbn [fold_right] in Hmax.
      eapply dsub_product_open with (x := z);
        [exact Hef | exact Hfa | lia | lia | lia | lia | lia |].
      assert (ok G) as Hok by eauto using dsub_ok.
      assert (dsub (extend G z (bind_sub [#e#] [#F#]))
           (instantiate p D (trm_var_f z)) (instantiate q D' (trm_var_f z))) as Hstep.
      { eapply dsub_alpha with (a1 := instantiate q B' (trm_var_f z)).
        - apply instantiate_alpha; [exact Hbody|apply alpha_refl].
        - apply alpha_refl.
        - eapply dsub_rebind; [exact Hok|exact HzG| |exact (HK _ HzK)].
          apply same_sym, same_erasure; exact Hef. }
      eapply (IHn (trm_size (instantiate p D (trm_var_f z))));
        [rewrite instantiated_var_size; cbn [trm_size] in Hsize; lia | | reflexivity |
         | | | exact Hstep].
      + eapply dsub_rebind; [exact Hok| exact HzG | apply alpha_refl | exact (H _ HzL)].
      + apply bounds_lc_extend; [exact Henv|apply erase_lc; exact (proj1 Hlc)].
      + apply lc_instantiate; [exact (proj2 (proj2 Hlc)) | exact I].
      + apply lc_instantiate; [exact (proj2 (proj2 Htarget)) | exact I].
    - dsub_trans_head Hbc Hlc_c; [apply dsub_top; eauto using dsub_ok|].
      destruct Hmid as [Hanno Hleft].
      eapply dsub_alpha with (b1 := trm_castup A b').
      + apply alpha_refl.
      + cbn [alpha same]. split; [now apply alpha_sym | apply alpha_refl].
      + apply dsub_castup; [exact H|].
        eapply (IHn (trm_size e2));
          [cbn [trm_size] in Hsize; lia | exact Hab | reflexivity | exact Henv |
           exact (proj2 Hlc) | exact (proj2 Htarget) |].
        eapply dsub_alpha; [exact Hleft | apply alpha_refl | exact Hab'].
    - dsub_trans_head Hbc Hlc_c; [apply dsub_top; eauto using dsub_ok|].
      apply dsub_castdn.
      eapply (IHn (trm_size e2));
        [cbn [trm_size] in Hsize; lia | exact Hab | reflexivity |
         exact Henv | exact Hlc | exact Htarget |].
      eapply dsub_alpha; [exact Hmid | apply alpha_refl | exact Hab'].
    - eapply dsub_alpha; [exact H | apply alpha_refl |].
      eapply IHHab; [|exact Henv| |exact Hlc_c|].
      + rewrite <- Hsize. symmetry. now apply alpha_size.
      + eapply alpha_lc; [exact (@alpha_sym _ _ H)|exact Hlc].
      + eapply dsub_alpha; [exact (@alpha_sym _ _ H0) | apply alpha_refl | exact Hbc]. }
  intros G a b c Henv Ha Hc Hab Hbc.
  eapply H; [exact Hab | reflexivity | exact Henv | exact Ha | exact Hc | exact Hbc].
Qed.

(* Free names remain named in this encoding. Bound positions and the
   original dangling slots occupy disjoint subsets of the index constructor. *)
Local Fixpoint encode (l : list var) (a : trm) : trm :=
  match a with
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_dangling k => trm_dangling (2 * k)
  | trm_var_f x =>
      match position x l with
      | Some k => trm_dangling (S (2 * k))
      | None => trm_var_f x
      end
  | trm_app b c => trm_app (encode l b) (encode l c)
  | trm_abs p e A b => trm_abs 0 (encode l e) (encode l A) (encode (p :: l) b)
  | trm_prod p e A b => trm_prod 0 (encode l e) (encode l A) (encode (p :: l) b)
  | trm_castup A b => trm_castup (encode l A) (encode l b)
  | trm_castdn b => trm_castdn (encode l b)
  | trm_anno b A => trm_anno (encode l b) (encode l A)
  end.

Local Lemma same_encode : forall a b l r, same l r a b <-> encode l a = encode r b.
Proof.
  induction a; intros b l r; destruct b; cbn [encode same]; try tauto;
    try (split; [contradiction|discriminate]).
  all: try solve [
    unfold same_var; repeat match goal with |- context [position ?x ?l] => destruct (position x l) end;
    cbn; split; intros H; try contradiction; try discriminate;
    try congruence; injection H; lia
  ].
  all: try rewrite (IHa _ l r), (IHa1 _ l r), (IHa2 _ l r), (IHa3 _ (p :: l) (p0 :: r)).
  all: try rewrite (IHa _ l r).
  all: try rewrite (IHa1 _ l r), (IHa2 _ l r).
  all: try rewrite (IHa3 _ (p :: l) (p0 :: r)).
  all: split; intros H; intuition congruence.
Qed.

Local Fixpoint replace_free (p : var) (u a : trm) : trm :=
  match a with
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_dangling k => trm_dangling k
  | trm_var_f x => if p =? x then u else trm_var_f x
  | trm_app b c => trm_app (replace_free p u b) (replace_free p u c)
  | trm_abs q e A b => trm_abs q (replace_free p u e) (replace_free p u A) (replace_free p u b)
  | trm_prod q e A b => trm_prod q (replace_free p u e) (replace_free p u A) (replace_free p u b)
  | trm_castup A b => trm_castup (replace_free p u A) (replace_free p u b)
  | trm_castdn b => trm_castdn (replace_free p u b)
  | trm_anno b A => trm_anno (replace_free p u b) (replace_free p u A)
  end.

Local Lemma encode_largest : forall a l, largest (encode l a) <= largest a.
Proof.
  induction a; intros l; cbn [encode largest];
    try solve [specialize (IHa l); lia];
    try solve [specialize (IHa1 l); specialize (IHa2 l); lia];
    try solve [specialize (IHa1 l); specialize (IHa2 l); specialize (IHa3 (p :: l)); lia];
    try lia.
  destruct (position x l); cbn [largest]; lia.
Qed.

Local Lemma replace_free_fresh : forall a p u, largest a < p -> replace_free p u a = a.
Proof.
  induction a; intros p0 u H; cbn [replace_free largest] in *; try reflexivity;
    try solve [f_equal; eauto; try (apply IHa; lia);
               try (apply IHa1; lia); try (apply IHa2; lia); try (apply IHa3; lia)].
  assert (p0 <> x) as Hne by lia.
  now rewrite (proj2 (Nat.eqb_neq _ _) Hne).
Qed.

Local Lemma replace_free_interchange : forall a x u p v,
  x <> p -> largest u < p ->
  replace_free x u (replace_free p v a) =
  replace_free p (replace_free x u v) (replace_free x u a).
Proof.
  induction a; intros x0 u q v Hxp Hu; cbn [replace_free];
    try reflexivity;
    try solve [try rewrite IHa by assumption; try rewrite IHa1 by assumption; try rewrite IHa2 by assumption; try rewrite IHa3 by assumption; reflexivity].
  destruct (q =? x) eqn:Hq, (x0 =? x) eqn:Hx.
  - apply Nat.eqb_eq in Hq, Hx. congruence.
  - cbn [replace_free]. now rewrite Hq.
  - cbn [replace_free]. rewrite Hx. symmetry. now apply replace_free_fresh.
  - cbn [replace_free]. now rewrite Hx, Hq.
Qed.

Local Lemma position_some_in : forall x l k, position x l = Some k -> In x l.
Proof.
  intros x l. induction l as [|p l IH]; simpl; intros k H; [discriminate|].
  destruct (x =? p) eqn:Heq.
  - left. symmetry. now apply Nat.eqb_eq.
  - right. destruct (position x l) eqn:E; [eauto|discriminate].
Qed.

Record encoding_map (k : nat) (l L : list var) (pi : var -> var) (next : var) : Prop := {
  encoding_bound : forall x, x <= k -> pi x < next;
  encoding_position : forall x, x <= k -> position (pi x) L = position x l;
  encoding_free : forall x, x <= k -> position x l = None -> pi x = x
}.

Local Lemma encoding_smaller : forall j k l L pi next,
  j <= k -> encoding_map k l L pi next -> encoding_map j l L pi next.
Proof.
  intros j k l L pi next Hjk [Hbound Hpos Hfree].
  constructor; intros; eauto with arith.
Qed.

Local Lemma encoding_bind : forall k l L pi next p,
  p <= k -> (forall x y, pi x = pi y -> x = y) ->
  encoding_map k l L pi next ->
  encoding_map k (p :: l) (next :: L)
    (fun x => swap (pi p) next (pi x)) (S next).
Proof.
  intros k l L pi next p Hp Hpi [Hbound Hpos Hfree].
  assert (forall x, x <= k -> x <> p -> swap (pi p) next (pi x) = pi x) as Hmiss.
  { intros x Hx Hxp. apply swap_miss.
    - intro E. apply Hxp. symmetry. now apply Hpi.
    - specialize (Hbound x Hx). lia. }
  constructor.
  - intros x Hx. specialize (Hbound x Hx).
    destruct (Nat.eq_dec x p) as [->|H]; [rewrite swap_at|rewrite Hmiss]; lia.
  - intros x Hx. simpl. destruct (Nat.eq_dec x p) as [->|H].
    + now rewrite swap_at, !Nat.eqb_refl.
    + rewrite Hmiss by assumption.
      assert (pi x <> next) as Hpi' by (specialize (Hbound x Hx); lia).
      now rewrite (proj2 (Nat.eqb_neq _ _) Hpi'), (proj2 (Nat.eqb_neq _ _) H), Hpos.
  - intros x Hx Hnone. cbn [position] in Hnone.
    destruct (x =? p) eqn:H; [discriminate|].
    apply Nat.eqb_neq in H. rewrite Hmiss by assumption.
    apply Hfree; [exact Hx|]. now destruct (position x l).
Qed.

Local Lemma encode_nom_sub : forall a l L pi next p u,
  p < next -> largest u < next -> ~ In p L ->
  Forall (fun z => largest u < z) L ->
  (forall x y, pi x = pi y -> x = y) ->
  encoding_map (largest a) l L pi next ->
  encode L (nom_sub pi next p u a) =
    replace_free p (encode nil u) (encode l a).
Proof.
  induction a; intros l L pi next q u Hq Hu Hnot Hfresh Hpi Hmap;
    cbn [encode nom_sub replace_free]; try reflexivity.
  all: cbn [largest] in Hmap.
  all: try solve [
    rewrite Nat.max_0_l in Hmap;
    destruct Hmap as [_ Hpos Hfree];
    specialize (Hpos x (Nat.le_refl x)); specialize (Hfree x (Nat.le_refl x));
    destruct (position x l) eqn:E;
    [assert (q <> pi x) as Hne by
        (intros ->; apply Hnot; eapply position_some_in; exact Hpos);
     rewrite (proj2 (Nat.eqb_neq _ _) Hne); cbn [encode]; now rewrite Hpos
    | rewrite (Hfree eq_refl) in *;
      destruct (q =? x) eqn:Htest; cbn [replace_free]; rewrite Htest;
      [symmetry; apply (proj1 (same_encode u u nil L));
       exact (@same_add_scopes u u nil nil nil L
          (same_refl _ _) (Forall_nil _) Hfresh)
      | cbn [encode]; now rewrite Hpos]]
  ].
  all: f_equal.
  all: try solve [
    first [apply IHa1 | apply IHa2 | apply IHa];
    try eassumption;
    eapply encoding_smaller; [|exact Hmap]; lia
  ].
  all: try solve [apply IHa; try eassumption; now rewrite Nat.max_0_l in Hmap].
  all: apply IHa3; try lia.
  all: try solve [constructor; assumption].
  all: try solve [intros [Heq|Hin]; [lia|contradiction]].
  all: try solve [intros x y E; apply Hpi; now apply swap_inj in E].
  all: eapply encoding_smaller; [|eapply encoding_bind; try eassumption]; lia.
Qed.

Local Lemma encode_instantiate : forall a l p u,
  ~ In p l -> Forall (fun z => largest u < z) l ->
  encode l (instantiate p a u) =
    replace_free p (encode nil u) (encode l a).
Proof.
  intros a l p u Hnot Hfresh. unfold instantiate.
  eapply encode_nom_sub; [lia | lia | exact Hnot | exact Hfresh | congruence |].
  constructor; simpl; [intros; lia | reflexivity | reflexivity].
Qed.

Local Lemma instantiate_commute : forall a x u p v,
  x <> p -> largest u < p ->
  alpha (instantiate x (instantiate p a v) u)
        (instantiate p (instantiate x a u) (instantiate x v u)).
Proof.
  intros a x u p v Hneq Hfresh.
  apply same_encode. rewrite !encode_instantiate by (constructor || tauto).
  apply replace_free_interchange; [exact Hneq|].
  pose proof (encode_largest u nil); lia.
Qed.

Local Lemma instantiate_free_alpha : forall x a b u v,
  alpha a b -> alpha u v -> alpha (instantiate x a u) (instantiate x b v).
Proof.
  intros x a b u v Hab Huv. apply instantiate_alpha; [|exact Huv].
  exact (@same_scope_extension a b nil nil (x :: nil) eq_refl Hab).
Qed.

Local Lemma instantiate_fresh_identity : forall x a u, largest a < x ->
  alpha (instantiate x a u) a.
Proof.
  intros x a u H. apply same_encode.
  rewrite encode_instantiate by (constructor || tauto).
  apply replace_free_fresh. pose proof (encode_largest a nil). lia.
Qed.

Local Lemma instantiate_app_shape : forall x u a b,
  alpha (instantiate x (trm_app a b) u)
        (trm_app (instantiate x a u) (instantiate x b u)).
Proof.
  intros. apply same_encode. rewrite encode_instantiate by (constructor || tauto).
  cbn [encode replace_free]. now rewrite !encode_instantiate by (constructor || tauto).
Qed.

Local Lemma instantiate_up_shape : forall x u a b,
  alpha (instantiate x (trm_castup a b) u)
        (trm_castup (instantiate x a u) (instantiate x b u)).
Proof.
  intros. apply same_encode. rewrite encode_instantiate by (constructor || tauto).
  cbn [encode replace_free]. now rewrite !encode_instantiate by (constructor || tauto).
Qed.

Local Lemma instantiate_dn_shape : forall x u a,
  alpha (instantiate x (trm_castdn a) u) (trm_castdn (instantiate x a u)).
Proof.
  intros. apply same_encode. rewrite encode_instantiate by (constructor || tauto).
  cbn [encode replace_free]. now rewrite !encode_instantiate by (constructor || tauto).
Qed.

Local Lemma instantiate_lambda_shape : forall x u p e A a,
  x <> p -> largest u < p ->
  alpha (instantiate x (trm_abs p e A a) u)
        (trm_abs p (instantiate x e u) (instantiate x A u) (instantiate x a u)).
Proof.
  intros x u p e A a Hneq Hp. apply same_encode.
  rewrite encode_instantiate by (constructor || tauto).
  cbn [encode replace_free]. rewrite !encode_instantiate; try reflexivity; try tauto.
  all: try solve [simpl; intuition congruence].
  all: constructor; assumption || constructor.
Qed.

Local Lemma instantiate_product_shape : forall x u p e A a,
  x <> p -> largest u < p ->
  alpha (instantiate x (trm_prod p e A a) u)
        (trm_prod p (instantiate x e u) (instantiate x A u) (instantiate x a u)).
Proof.
  intros x u p e A a Hneq Hp. apply same_encode.
  rewrite encode_instantiate by (constructor || tauto).
  cbn [encode replace_free]. rewrite !encode_instantiate; try reflexivity; try tauto.
  all: try solve [simpl; intuition congruence].
  all: constructor; assumption || constructor.
Qed.

Local Lemma lambda_change_name : forall p e A b q, largest b < q ->
  alpha (trm_abs p e A b) (trm_abs q e A (instantiate p b (trm_var_f q))).
Proof.
  intros. cbn [alpha same]. repeat split; try apply alpha_refl.
  now apply same_sym, close_instantiated.
Qed.

Local Lemma product_change_name : forall p e A b q, largest b < q ->
  alpha (trm_prod p e A b) (trm_prod q e A (instantiate p b (trm_var_f q))).
Proof.
  intros. cbn [alpha same]. repeat split; try apply alpha_refl.
  now apply same_sym, close_instantiated.
Qed.

Local Lemma reopen_at : forall p b q u, largest b < q ->
  alpha (instantiate q (instantiate p b (trm_var_f q)) u) (instantiate p b u).
Proof.
  intros. apply instantiate_alpha; [now apply close_instantiated|apply alpha_refl].
Qed.

Local Lemma dtyping_dsub_reflexive : forall d G a A,
  dtyping d G a A -> dsub G [#a#] [#a#].
Proof.
  intros d G a A H. induction H; cbn [remove_anno] in *.
  - now apply dsub_star, dwf_ok.
  - eapply dsub_var_refl; [now apply dwf_ok|exact H0].
  - apply dsub_top; [|exact I]. eauto using dtyping_has_dwf, dwf_ok.
  - eapply dsub_lam with (L := L).
    + eauto using dtyping_has_dwf, dwf_ok.
    + intros x Hx. rewrite !erase_twice.
      eapply dsub_alpha;
        [exact (@alpha_sym _ _ (erase_instantiate p e2 (trm_var_f x))) |
         exact (@alpha_sym _ _ (erase_instantiate p e2 (trm_var_f x))) | exact (H2 _ Hx)].
  - apply dsub_app; [|exact IHdtyping2].
    apply erase_lc. exact (proj1 (proj2 (proj2 (proj1 dtyping_core _ _ _ _ H)))).
  - eapply dsub_pi with (L := L); [exact IHdtyping2|].
    intros x Hx. rewrite !erase_twice.
    eapply dsub_alpha;
      [exact (@alpha_sym _ _ (erase_instantiate p B (trm_var_f x))) |
       exact (@alpha_sym _ _ (erase_instantiate p B (trm_var_f x))) | exact (H2 _ Hx)].
  - apply dsub_castup; [|exact IHdtyping2].
    apply erase_lc. exact (proj1 (proj2 (proj2 (proj1 dtyping_core _ _ _ _ H)))).
  - now apply dsub_castdn.
  - exact IHdtyping1.
  - exact IHdtyping1.
  - exact IHdtyping.
  - eapply dsub_alpha; [apply same_erasure; exact H|apply same_erasure; exact H|exact IHdtyping].
Qed.

Local Lemma reduct_instantiate : forall a b, reduct a b ->
  forall x u, lc_trm u -> reduct (instantiate x a u) (instantiate x b u).
Proof.
  intros a b H. induction H; intros x u Hu.
  - set (q := S (Nat.max x (Nat.max (largest e1) (largest u)))).
    assert (largest e1 < q) as Hq by (unfold q; lia).
    assert (x <> q) as Hxq by (unfold q; lia).
    assert (largest u < q) as Huq by (unfold q; lia).
    set (body := instantiate p e1 (trm_var_f q)).
    eapply reduct_alpha with
      (f := trm_app (trm_abs q (instantiate x e3 u) (instantiate x A u)
                              (instantiate x body u)) (instantiate x e2 u)).
    + eapply alpha_trans; [apply instantiate_app_shape|].
      cbn [alpha same]. split; [|apply alpha_refl].
      eapply alpha_trans; [apply instantiate_free_alpha;
        [apply lambda_change_name; exact Hq|apply alpha_refl]|].
      now apply instantiate_lambda_shape.
    + pose proof (proj2 (proj2 H1)) as He1.
      apply reduct_beta; eauto using lc_instantiate.
      cbn [lc_trm]. unfold body. repeat split; try (apply lc_instantiate; assumption).
      apply lc_instantiate; [apply lc_instantiate; [exact He1 | exact I] | exact Hu].
    + apply alpha_sym. eapply alpha_trans with (b := instantiate x (instantiate q body e2) u).
      * apply instantiate_free_alpha; [|apply alpha_refl].
        exact (@alpha_sym _ _ (@reopen_at p e1 q e2 Hq)).
      * now apply instantiate_commute.
  - eapply reduct_alpha;
      [apply instantiate_app_shape| |apply alpha_sym; apply instantiate_app_shape].
    apply reduct_app; eauto using lc_instantiate.
  - eapply reduct_alpha;
      [apply instantiate_dn_shape| |apply alpha_sym; apply instantiate_dn_shape].
    now apply reduct_castdn, IHreduct.
  - eapply reduct_alpha with (f := trm_castdn (trm_castup (instantiate x A u) (instantiate x e u))); [| |apply alpha_refl].
    + eapply alpha_trans; [apply instantiate_dn_shape|].
      cbn [alpha same]. apply instantiate_up_shape.
    + apply reduct_castelim; eauto using lc_instantiate.
  - eapply reduct_alpha; [apply instantiate_free_alpha; [exact H|apply alpha_refl] |
      now apply IHreduct | apply instantiate_free_alpha; [exact H1|apply alpha_refl]].
Qed.

Local Lemma substitute_open : forall x u p a q y,
  x <> q -> x <> y -> largest u < q -> largest a < q ->
  alpha (instantiate q (instantiate x (instantiate p a (trm_var_f q)) u) (trm_var_f y))
        (instantiate x (instantiate p a (trm_var_f y)) u).
Proof.
  intros x u p a q y Hxq Hxy Huq Haq.
  assert (instantiate x (trm_var_f y) u = trm_var_f y) as Hvar.
  { unfold instantiate. simpl. now rewrite (proj2 (Nat.eqb_neq _ _) Hxy). }
  rewrite <- Hvar at 1.
  eapply alpha_trans with (b := instantiate x
    (instantiate q (instantiate p a (trm_var_f q)) (trm_var_f y)) u).
  - apply alpha_sym. now apply instantiate_commute.
  - apply instantiate_free_alpha; [now apply reopen_at|apply alpha_refl].
Qed.

(* A substitution preserves variable comparisons when its actual term satisfies
   the bound. *)
Local Definition substituted_bounds (x : var) (u : trm) (G F : env) :=
  forall y e A, binds y (bind_sub e A) G ->
    if x =? y then dsub F u (instantiate x e u)
    else exists f B, binds y (bind_sub f B) F /\ alpha f (instantiate x e u).

Local Lemma substituted_bounds_extend : forall x u G F y e A f B,
  substituted_bounds x u G F -> x <> y -> fresh y F -> ok F ->
  alpha f (instantiate x e u) ->
  substituted_bounds x u (extend G y (bind_sub e A)) (extend F y (bind_sub f B)).
Proof.
  intros x u G F y e A f B H Hxy Hy Hok Hal z t T Hb.
  unfold binds, extend in Hb. simpl in Hb.
  destruct (Nat.eq_dec z y) as [->|Hzy].
  - rewrite Nat.eqb_refl in Hb. injection Hb as <- <-.
    rewrite (proj2 (Nat.eqb_neq _ _) Hxy).
    exists f, B. split; [|exact Hal].
    unfold binds, extend. simpl. now rewrite Nat.eqb_refl.
  - rewrite (proj2 (Nat.eqb_neq _ _) Hzy) in Hb. specialize (H _ _ _ Hb).
    destruct (x =? z).
    + eapply dsub_weaken; [exact H|constructor; assumption|now apply includes_fresh].
    + destruct H as [h [C [Hc Halpha]]].
      exists h, C. split; [|exact Halpha].
      unfold binds, extend. simpl. now rewrite (proj2 (Nat.eqb_neq _ _) Hzy).
Qed.

Local Lemma erase_substituted : forall x u e, plain u ->
  alpha [#instantiate x e u#] (instantiate x [#e#] u).
Proof.
  intros x u e H. pose proof (erase_instantiate x e u) as Hal.
  now rewrite (plain_erase u H) in Hal.
Qed.

Local Lemma dsub_substitution : forall G a b, dsub G a b ->
  bounds_lc G ->
  forall F x u, plain u -> ok F -> bounds_lc F ->
  lc_trm a -> lc_trm b -> dsub F u u -> substituted_bounds x u G F ->
  dsub F (instantiate x a u) (instantiate x b u).
Proof.
  intros G a b H. induction H; intros Hsrc F z u Hu Hok Henv Ha Hb Hrefl Hbounds.
  - now apply dsub_star.
  - specialize (Hbounds _ _ _ H0).
    cbn [instantiate nom_sub]. destruct (z =? x).
    + exact Hrefl.
    + destruct Hbounds as [f [B [Hf _]]]. eapply dsub_var_refl; eassumption.
  - pose proof (Hbounds _ _ _ H) as HB.
    change (dsub F (if z =? x then u else trm_var_f x) (instantiate z e2 u)).
    specialize (IHdsub Hsrc F z u Hu Hok Henv (Hsrc _ _ _ H) Hb Hrefl Hbounds).
    destruct (z =? x) eqn:E.
    + eapply dsub_transitive; [exact Henv | now apply plain_lc |
        apply lc_instantiate; auto using plain_lc | exact HB | exact IHdsub].
    + destruct HB as [f [B [Hf Halpha]]].
      eapply dsub_var_trans; [exact Hf|].
      eapply dsub_alpha; [exact Halpha | apply alpha_refl | exact IHdsub].
  - apply dsub_top; [exact Hok|apply lc_instantiate; auto using plain_lc].
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest e1 :: largest e2 :: nil))).
    set (a := instantiate z (instantiate p e1 (trm_var_f q)) u).
    set (b := instantiate z (instantiate p e2 (trm_var_f q)) u).
    eapply dsub_alpha with
      (a1 := trm_abs q (instantiate z e3 u) (instantiate z A u) a)
      (b1 := trm_abs q (instantiate z e3 u) (instantiate z A u) b).
    + unfold a. eapply alpha_trans;
        [apply instantiate_free_alpha; [apply lambda_change_name | apply alpha_refl] |
         apply instantiate_lambda_shape]; unfold q; cbn [fold_right]; lia.
    + unfold b. eapply alpha_trans;
        [apply instantiate_free_alpha; [apply lambda_change_name | apply alpha_refl] |
         apply instantiate_lambda_shape]; unfold q; cbn [fold_right]; lia.
    + eapply dsub_lam with (L := z :: L ++ map fst F); [exact Hok|].
      intros y Hy. simpl in Hy. assert (z <> y) as Hzy by tauto.
      assert (~ In y (L ++ map fst F)) as Hy' by tauto.
      apply not_in_app in Hy' as [HyL HyF].
      eapply dsub_alpha with
        (a1 := instantiate z (instantiate p e1 (trm_var_f y)) u)
        (b1 := instantiate z (instantiate p e2 (trm_var_f y)) u).
      * unfold a. apply substitute_open; unfold q; cbn [fold_right]; lia.
      * unfold b. apply substitute_open; unfold q; cbn [fold_right]; lia.
      * apply H1; [exact HyL | |exact Hu | constructor; assumption | | | | |].
        -- apply bounds_lc_extend; [exact Hsrc|apply erase_lc; exact (proj1 Ha)].
        -- apply bounds_lc_extend; [exact Henv|].
           apply erase_lc, lc_instantiate; auto using plain_lc; exact (proj1 Ha).
        -- apply lc_instantiate; [exact (proj2 (proj2 Ha))|exact I].
        -- apply lc_instantiate; [exact (proj2 (proj2 Hb))|exact I].
        -- eapply dsub_weaken; [exact Hrefl|constructor; assumption|now apply includes_fresh].
        -- apply substituted_bounds_extend; auto using erase_substituted.
  - eapply dsub_alpha; [apply instantiate_app_shape | apply instantiate_app_shape |].
    apply dsub_app; [auto using lc_instantiate, plain_lc|].
    apply IHdsub; try assumption; [exact (proj1 Ha) | exact (proj1 Hb)].
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest B :: largest D :: nil))).
    set (a := instantiate z (instantiate p B (trm_var_f q)) u).
    set (b := instantiate z (instantiate p D (trm_var_f q)) u).
    eapply dsub_alpha with
      (a1 := trm_prod q (instantiate z e u) (instantiate z A u) a)
      (b1 := trm_prod q (instantiate z e u) (instantiate z C u) b).
    + unfold a. eapply alpha_trans;
        [apply instantiate_free_alpha; [apply product_change_name | apply alpha_refl] |
         apply instantiate_product_shape]; unfold q; cbn [fold_right]; lia.
    + unfold b. eapply alpha_trans;
        [apply instantiate_free_alpha; [apply product_change_name | apply alpha_refl] |
         apply instantiate_product_shape]; unfold q; cbn [fold_right]; lia.
    + eapply dsub_pi with (L := z :: L ++ map fst F).
      * apply IHdsub; try assumption; [exact (proj1 (proj2 Hb))|exact (proj1 (proj2 Ha))].
      * intros y Hy. simpl in Hy. assert (z <> y) as Hzy by tauto.
        assert (~ In y (L ++ map fst F)) as Hy' by tauto.
        apply not_in_app in Hy' as [HyL HyF].
        eapply dsub_alpha with
          (a1 := instantiate z (instantiate p B (trm_var_f y)) u)
          (b1 := instantiate z (instantiate p D (trm_var_f y)) u).
        -- unfold a. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- unfold b. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- apply H1; [exact HyL | |exact Hu | constructor; assumption | | | | |].
           ++ apply bounds_lc_extend; [exact Hsrc|apply erase_lc; exact (proj1 Ha)].
           ++ apply bounds_lc_extend; [exact Henv|].
              apply erase_lc, lc_instantiate; auto using plain_lc; exact (proj1 Ha).
           ++ apply lc_instantiate; [exact (proj2 (proj2 Ha))|exact I].
           ++ apply lc_instantiate; [exact (proj2 (proj2 Hb))|exact I].
           ++ eapply dsub_weaken; [exact Hrefl|constructor; assumption|now apply includes_fresh].
           ++ apply substituted_bounds_extend; auto using erase_substituted.
  - eapply dsub_alpha; [apply instantiate_up_shape | apply instantiate_up_shape |].
    apply dsub_castup; [auto using lc_instantiate, plain_lc|].
    apply IHdsub; try assumption; [exact (proj2 Ha) | exact (proj2 Hb)].
  - eapply dsub_alpha; [apply instantiate_dn_shape | apply instantiate_dn_shape |].
    apply dsub_castdn. apply IHdsub; assumption.
  - eapply dsub_alpha; [apply instantiate_free_alpha; [exact H|apply alpha_refl] |
      apply instantiate_free_alpha; [exact H0|apply alpha_refl] |].
    apply IHdsub; try assumption;
      eapply alpha_lc; [exact (@alpha_sym _ _ H) | exact Ha |
                        exact (@alpha_sym _ _ H0) | exact Hb].
Qed.

Local Lemma elaborates_weaken : forall d G a A F,
  elaborates d G a A -> dwf F -> env_includes G F ->
  elaborates d F a A.
Proof.
  intros d G a A F [w [Hw Hal]] HF Hi. exists w.
  split; [eapply dtyping_weaken; eassumption|exact Hal].
Qed.

Local Lemma dwf_bounds_lc : forall G, dwf G -> bounds_lc G.
Proof.
  intros G Hw x e A Hb. apply plain_lc.
  exact (proj1 (proj2 (proj2 dtyping_core G Hw) x e A Hb)).
Qed.

Local Lemma dtyping_lc : forall d G a A, dtyping d G a A ->
  lc_trm a /\ lc_trm A.
Proof.
  intros d G a A H.
  destruct (proj1 dtyping_core _ _ _ _ H) as [_ [_ [Ha [HA _]]]].
  auto.
Qed.

Local Definition substituted_types (x : var) (u : trm) (G F : env) :=
  forall y e A, binds y (bind_sub e A) G ->
    elaborates inf F (instantiate x (trm_var_f y) u) (instantiate x A u).

Local Lemma substituted_types_extend : forall x u G F y e A f B,
  dwf (extend F y (bind_sub f B)) -> fresh y F -> x <> y ->
  substituted_types x u G F -> alpha B (instantiate x A u) ->
  substituted_types x u (extend G y (bind_sub e A)) (extend F y (bind_sub f B)).
Proof.
  intros x u G F y e A f B HF Hy Hxy Htypes Hal z a C Hb.
  unfold binds, extend in Hb. simpl in Hb.
  destruct (Nat.eq_dec z y) as [->|Hzy].
  - rewrite Nat.eqb_refl in Hb. injection Hb as <- <-.
    exists (trm_var_f y). split.
    + eapply dtyping_alpha; [apply alpha_refl|exact (@alpha_sym _ _ Hal)|].
      eapply dtyping_var; [exact HF|].
      unfold binds, extend. simpl. now rewrite Nat.eqb_refl.
    + cbn [remove_anno instantiate nom_sub].
      rewrite (proj2 (Nat.eqb_neq _ _) Hxy). apply alpha_refl.
  - rewrite (proj2 (Nat.eqb_neq _ _) Hzy) in Hb.
    eapply elaborates_weaken; [exact (Htypes _ _ _ Hb)|exact HF|now apply includes_fresh].
Qed.


Local Lemma elaborated_context : forall F y e A,
  fresh y F -> elaborates inf F e A -> elaborates chk F A trm_star ->
  dwf (extend F y (bind_sub e A)).
Proof.
  intros F y e A Hy [w [Hw Halw]] [T [HT HalT]].
  eapply dwf_cons with (e := w) (A := T); eauto using infer_check_erasure.
Qed.

Local Lemma substitute_instantiate : forall x u p a q v,
  x <> q -> largest u < q -> largest a < q ->
  alpha (instantiate q (instantiate x (instantiate p a (trm_var_f q)) u) (instantiate x v u))
        (instantiate x (instantiate p a v) u).
Proof.
  intros x u p a q v Hxq Huq Haq.
  eapply alpha_trans with (b := instantiate x
    (instantiate q (instantiate p a (trm_var_f q)) v) u).
  - apply alpha_sym. now apply instantiate_commute.
  - apply instantiate_free_alpha; [now apply reopen_at|apply alpha_refl].
Qed.

Local Lemma substitute_erased_open : forall x u p a q y,
  x <> q -> x <> y -> largest u < q -> largest [#a#] < q ->
  alpha (instantiate q (instantiate x (instantiate p [#a#] (trm_var_f q)) u) (trm_var_f y))
        (instantiate x [#instantiate p a (trm_var_f y)#] u).
Proof.
  intros x u p a q y Hxq Hxy Huq Haq.
  eapply alpha_trans.
  - apply substitute_open; eassumption.
  - apply instantiate_free_alpha; [|apply alpha_refl].
    exact (@alpha_sym _ _ (erase_instantiate p a (trm_var_f y))).
Qed.

Local Lemma substitute_elaborated_binder : forall x u p b B q y G F e A,
  plain u -> x <> q -> x <> y ->
  largest u < q -> largest [#b#] < q -> largest [#B#] < q ->
  dwf F -> fresh y F -> dsub F u u ->
  substituted_bounds x u G F -> substituted_types x u G F ->
  elaborates inf F (instantiate x e u) (instantiate x A u) ->
  elaborates chk F (instantiate x A u) trm_star ->
  (forall F', dwf F' -> dsub F' u u ->
    substituted_bounds x u (extend G y (bind_sub e A)) F' ->
    substituted_types x u (extend G y (bind_sub e A)) F' ->
    elaborates inf F' (instantiate x [#instantiate p b (trm_var_f y)#] u)
      (instantiate x [#instantiate p B (trm_var_f y)#] u)) ->
  elaborates inf (extend F y (bind_sub (instantiate x e u) (instantiate x A u)))
    (instantiate q (instantiate x (instantiate p [#b#] (trm_var_f q)) u) (trm_var_f y))
    (instantiate q (instantiate x (instantiate p [#B#] (trm_var_f q)) u) (trm_var_f y)).
Proof.
  intros x u p b B q y G F e A Hu Hxq Hxy Huq Hb HB HF Hy Hrefl Hbounds Htypes He HA IH.
  pose proof (elaborated_context Hy He HA) as HF'.
  eapply elaborates_alpha;
    [apply substitute_erased_open; eassumption | apply substitute_erased_open; eassumption |].
  apply IH; [exact HF'| | |].
  - eapply dsub_weaken; [exact Hrefl | now apply dwf_ok | now apply includes_fresh].
  - apply substituted_bounds_extend; eauto using dwf_ok, alpha_refl.
  - apply substituted_types_extend; eauto using alpha_refl.
Qed.

Local Lemma dsub_substitution_erased : forall G a b F x u,
  dwf G -> dwf F -> plain u -> lc_trm a -> lc_trm b ->
  dsub F u u -> substituted_bounds x u G F -> dsub G a b ->
  dsub F (instantiate x [#a#] u) (instantiate x [#b#] u).
Proof.
  intros G a b F x u HG HF Hu Ha Hb Hrefl Hbounds H.
  eapply (@dsub_substitution G [#a#] [#b#]);
    eauto using dwf_bounds_lc, dwf_ok, erase_lc.
  pose proof (erase_dsub H) as He.
  now rewrite (dwf_erase HG) in He.
Qed.

Local Ltac binder_subst_alpha shape change_name q :=
  eapply alpha_trans;
    [apply instantiate_free_alpha; [apply change_name|apply alpha_refl] | apply shape];
    unfold q; cbn [fold_right]; lia.

Local Lemma dtyping_substitution : forall d G a A, dtyping d G a A ->
  forall F x u, dwf F -> plain u -> dsub F u u ->
  substituted_bounds x u G F -> substituted_types x u G F ->
  elaborates inf F (instantiate x [#a#] u) (instantiate x [#A#] u).
Proof.
  intros d G a A H. induction H; intros F z u HF Hu Hrefl Hbounds Htypes;
    cbn [remove_anno] in *.
  - exists trm_star. split; [now apply dtyping_star|apply alpha_refl].
  - destruct (proj2 dtyping_core _ H) as [_ Henv].
    destruct (Henv _ _ _ H0) as [_ HA].
    rewrite (plain_erase A HA). exact (Htypes _ _ _ H0).
  - apply elaborates_top, elaborates_chk. apply IHdtyping; assumption.
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest [#e2#] :: largest [#B#] :: nil))).
    set (a := instantiate z (instantiate p [#e2#] (trm_var_f q)) u).
    set (b := instantiate z (instantiate p [#B#] (trm_var_f q)) u).
    specialize (IHdtyping1 F z u HF Hu Hrefl Hbounds Htypes).
    specialize (IHdtyping2 F z u HF Hu Hrefl Hbounds Htypes).
    rewrite erase_twice in IHdtyping1.
    eapply elaborates_alpha with
      (f := trm_abs q (instantiate z [#e1#] u) (instantiate z [#A#] u) a)
      (B := trm_prod q (instantiate z [#e1#] u) (instantiate z [#A#] u) b).
    + unfold a. binder_subst_alpha instantiate_lambda_shape lambda_change_name q.
    + unfold b. rewrite !erase_twice. binder_subst_alpha instantiate_product_shape product_change_name q.
    + eapply elaborates_lambda with (L := z :: L ++ map fst F);
        [exact IHdtyping1|now apply elaborates_chk|].
      intros y Hy. simpl in Hy. assert (z <> y) as Hzy by tauto.
      assert (~ In y (L ++ map fst F)) as Hy' by tauto.
      apply not_in_app in Hy' as [HyL HyF].
      unfold a, b. eapply substitute_elaborated_binder;
        try eassumption; [ | | | | |].
      * unfold q; cbn [fold_right]; lia.
      * unfold q; cbn [fold_right]; lia.
      * unfold q; cbn [fold_right]; lia.
      * unfold q; cbn [fold_right]; lia.
      * now apply elaborates_chk.
      * intros F' HF' Hr Hb Ht. exact (H2 _ HyL F' z u HF' Hu Hr Hb Ht).
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest [#C#] :: nil))).
    set (c := instantiate z (instantiate p [#C#] (trm_var_f q)) u).
    eapply elaborates_alpha with
      (f := trm_app (instantiate z [#e#] u) (instantiate z [#A#] u))
      (B := instantiate q c (instantiate z [#A#] u)).
    + apply instantiate_app_shape.
    + pose proof (erase_instantiate p C [#A#]) as Hinst.
      rewrite erase_twice in Hinst. unfold c.
      eapply alpha_trans; [apply instantiate_free_alpha; [exact Hinst|apply alpha_refl]|].
      apply alpha_sym. apply substitute_instantiate; unfold q; cbn [fold_right]; lia.
    + eapply elaborates_app with (e := instantiate z [#e3#] u)
        (B := instantiate z [#B#] u).
      * eapply elaborates_alpha; [apply alpha_refl| |now apply IHdtyping2].
        unfold c. apply alpha_sym.
        binder_subst_alpha instantiate_product_shape product_change_name q.
      * now apply IHdtyping1.
      * pose proof (dsub_substitution_erased (dtyping_has_dwf H) HF Hu
          (@erase_lc _ (proj1 (dtyping_lc H))) (proj1 (proj2 (dtyping_lc H1)))
          Hrefl Hbounds H0) as Hd.
        now rewrite erase_twice in Hd.
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest [#B#] :: nil))).
    set (b := instantiate z (instantiate p [#B#] (trm_var_f q)) u).
    specialize (IHdtyping1 F z u HF Hu Hrefl Hbounds Htypes).
    specialize (IHdtyping2 F z u HF Hu Hrefl Hbounds Htypes).
    rewrite erase_twice in IHdtyping1.
    eapply elaborates_alpha with
      (f := trm_prod q (instantiate z [#e#] u) (instantiate z [#A#] u) b)
      (B := trm_star).
    + unfold b. binder_subst_alpha instantiate_product_shape product_change_name q.
    + apply alpha_refl.
    + eapply elaborates_product with (L := z :: L ++ map fst F);
        [exact IHdtyping1|now apply elaborates_chk|].
      intros y Hy. simpl in Hy. assert (z <> y) as Hzy by tauto.
      assert (~ In y (L ++ map fst F)) as Hy' by tauto.
      apply not_in_app in Hy' as [HyL HyF].
      apply elaborates_chk. unfold b.
      eapply (@substitute_elaborated_binder z u p B trm_star q y G F [#e#] [#A#]);
        try eassumption.
      * unfold q; cbn [fold_right]; lia.
      * unfold q; cbn [fold_right]; lia.
      * unfold q; cbn [fold_right]; lia.
      * unfold q; cbn [fold_right remove_anno largest]; lia.
      * now apply elaborates_chk.
      * intros F' HF' Hr Hb Ht. exact (H2 _ HyL F' z u HF' Hu Hr Hb Ht).
  - rewrite erase_twice.
    eapply elaborates_alpha; [apply instantiate_up_shape|apply alpha_refl|].
    eapply elaborates_castup; [now apply IHdtyping2 |apply elaborates_chk; now apply IHdtyping1|].
    apply reduct_instantiate; auto using plain_lc.
  - eapply elaborates_alpha; [apply instantiate_dn_shape|apply alpha_refl|].
    eapply elaborates_castdn; [now apply IHdtyping2 |apply elaborates_chk; now apply IHdtyping1|].
    apply reduct_instantiate; auto using plain_lc.
  - rewrite erase_twice. now apply IHdtyping1.
  - eapply elaborates_conversion; [now apply IHdtyping1 | |apply elaborates_chk; now apply IHdtyping2].
    pose proof (dsub_substitution_erased (dtyping_has_dwf H) HF Hu
      (proj2 (dtyping_lc H)) (@erase_lc _ (proj1 (dtyping_lc H1)))
      Hrefl Hbounds H0) as Hd.
    now rewrite erase_twice in Hd.
  - now apply IHdtyping.
  - eapply elaborates_alpha;
      [apply instantiate_free_alpha; [apply same_erasure; exact H|apply alpha_refl] |
       apply instantiate_free_alpha; [apply same_erasure; exact H0|apply alpha_refl] |
       now apply IHdtyping].
Qed.

Local Lemma dtyping_product_body : forall d G a T, dtyping d G a T ->
  forall p e A b, alpha [#a#] (trm_prod p e A b) ->
  exists L, forall x, ~ In x L ->
    elaborates chk (extend G x (bind_sub e A)) (instantiate p b (trm_var_f x)) trm_star.
Proof.
  intros d G a T H. induction H; intros q f target_domain target_body Hal; cbn [remove_anno] in Hal;
    try contradiction.
  - destruct Hal as [He [HA Hb]]. exists L. intros x Hx.
    exists (instantiate p B (trm_var_f x)). split.
    + eapply (proj1 dtyping_env_alpha); [exact (H1 _ Hx)|].
      constructor; [apply env_alpha_refl|exact He|exact HA].
    + eapply alpha_trans; [exact (erase_instantiate p B (trm_var_f x))|].
      apply instantiate_alpha; [exact Hb | apply alpha_refl].
  - now apply IHdtyping1.
  - now apply IHdtyping1.
  - now apply IHdtyping.
  - apply IHdtyping. eapply alpha_trans; [|exact Hal].
    apply same_erasure, alpha_sym. exact H.
Qed.

Local Lemma lookup_sizes : forall G y e A, binds y (bind_sub e A) G ->
  largest e <= largest_env G /\ largest A <= largest_env G.
Proof.
  induction G as [|[x [f B]] G IH]; intros y e A Hb; [discriminate Hb|].
  unfold binds in Hb. cbn [lookup] in Hb. cbn [largest_env].
  destruct (y =? x).
  - injection Hb as <- <-. lia.
  - specialize (IH _ _ _ Hb). lia.
Qed.

Local Lemma substitute_last_bounds : forall G x e A u,
  dwf G -> largest_env G < x -> largest e < x ->
  dsub G u e -> substituted_bounds x u (extend G x (bind_sub e A)) G.
Proof.
  intros G x e A u HG HGx Hex Hd y t T Hb.
  unfold binds in Hb. cbn [extend lookup] in Hb.
  destruct (Nat.eq_dec y x) as [->|Hyx].
  - rewrite Nat.eqb_refl in Hb. injection Hb as <- <-. rewrite Nat.eqb_refl.
    eapply dsub_alpha; [apply alpha_refl | now apply instantiate_fresh_identity | exact Hd].
  - rewrite (proj2 (Nat.eqb_neq _ _) Hyx) in Hb.
    assert (x <> y) as Hxy by congruence.
    rewrite (proj2 (Nat.eqb_neq _ _) Hxy).
    exists t, T. split; [exact Hb|].
    pose proof (@lookup_sizes _ _ _ _ Hb).
    apply alpha_sym, instantiate_fresh_identity. lia.
Qed.

Local Lemma substitute_last_types : forall G x e A u,
  dwf G -> largest_env G < x -> largest A < x ->
  elaborates inf G u A -> substituted_types x u (extend G x (bind_sub e A)) G.
Proof.
  intros G x e A u HG HGx HAx Hdu y t T Hb.
  unfold binds in Hb. cbn [extend lookup] in Hb.
  destruct (Nat.eq_dec y x) as [->|Hyx].
  - rewrite Nat.eqb_refl in Hb. injection Hb as <- <-.
    replace (instantiate x (trm_var_f x) u) with u by (cbn [instantiate nom_sub]; now rewrite Nat.eqb_refl).
    eapply elaborates_alpha; [apply alpha_refl | now apply instantiate_fresh_identity | exact Hdu].
  - rewrite (proj2 (Nat.eqb_neq _ _) Hyx) in Hb.
    assert (x <> y) as Hxy by congruence.
    replace (instantiate x (trm_var_f y) u) with (trm_var_f y)
      by (cbn [instantiate nom_sub]; now rewrite (proj2 (Nat.eqb_neq _ _) Hxy)).
    exists (trm_var_f y). split; [|apply alpha_refl].
    pose proof (@lookup_sizes _ _ _ _ Hb).
    eapply dtyping_alpha; [apply alpha_refl|apply instantiate_fresh_identity; lia|].
    eapply dtyping_var; eassumption.
Qed.

Local Lemma application_formation : application_type_formation.
Proof.
  intros G p e B C u [P [HP Hal]] Hu Hd.
  pose proof (dtyping_has_dwf Hu) as HG.
  assert (plain (trm_prod p e B C)) as Hplain.
  { eapply plain_alpha; [exact (@alpha_sym _ _ Hal)|].
    apply lc_plain_erase. exact (proj1 (dtyping_lc HP)). }
  destruct (dtyping_product_body HP p e B C Hal) as [L HL].
  destruct (choose_open_name L (fold_right Nat.max 0
    (largest_env G :: largest e :: largest B :: largest C :: nil))) as [x [Hx Hmax]].
  cbn [fold_right] in Hmax.
  destruct (HL x Hx) as [W [HW HWalpha]].
  eapply elaborates_chk, elaborates_alpha with
    (f := instantiate x [#W#] [#u#]) (B := trm_star).
  - eapply alpha_trans.
    + apply alpha_sym. exact (@reopen_at p C x [#u#] ltac:(lia)).
    + apply instantiate_free_alpha; [exact (@alpha_sym _ _ HWalpha)|apply alpha_refl].
  - apply alpha_refl.
  - change (elaborates inf G (instantiate x [#W#] [#u#]) (instantiate x [#trm_star#] [#u#])).
    eapply dtyping_substitution; [exact HW|exact HG| | | |].
    + apply lc_plain_erase. exact (proj1 (dtyping_lc Hu)).
    + exact (dtyping_dsub_reflexive Hu).
    + apply substitute_last_bounds; try assumption; lia.
    + apply substitute_last_types; try assumption; try lia.
      pose proof (checking_as_inference Hu) as Hcheck.
      cbn [plain] in Hplain.
      now rewrite (plain_erase B (proj1 (proj2 Hplain))) in Hcheck.
Qed.

Theorem sub_to_bidir : forall G e1 e2 A,
  sub G e1 e2 A ->
  dsub G e1 e2 /\
  exists e1' e2',
    dtyping inf G e1' A /\ dtyping inf G e2' A /\
    alpha [#e1'#] e1 /\ alpha [#e2'#] e2.

Proof.
  exact (sub_to_bidir_given_application_type_formation application_formation).
Qed.

(* Structural properties of unified derivations. *)
Local Lemma sub_has_wf : forall G a b A, sub G a b A -> wf G.
Proof. intros G a b A H. induction H; assumption. Qed.

Local Lemma sub_left_refl : forall G a b A, sub G a b A -> sub G a a A.
Proof.
  intros G a b A H. induction H.
  - now apply sub_ax.
  - eapply sub_var_refl; eassumption.
  - eapply sub_var_refl; [exact (sub_has_wf H0) | exact H].
  - exact H.
  - now apply sub_top_refl.
  - eapply sub_abs with (L := L); eassumption.
  - eapply sub_app; eassumption.
  - eapply sub_prod with (L := L); try eassumption.
    eapply sub_sub; eassumption.
  - eapply sub_castup; eassumption.
  - eapply sub_castdn; eassumption.
  - eapply sub_sub; eassumption.
  - eapply sub_alpha; eassumption.
Qed.

Local Lemma sub_weaken : forall G a b A, sub G a b A ->
  forall F, wf F -> env_includes G F -> sub F a b A.
Proof.
  intros G a b A H. induction H; intros F HF Hinc.
  - now apply sub_ax.
  - eapply sub_var_refl; [exact HF|exact (Hinc _ _ H0)].
  - eapply sub_var_trans; [exact (Hinc _ _ H)|now apply IHsub].
  - apply sub_top. auto.
  - apply sub_top_refl. auto.
  - specialize (IHsub1 _ HF Hinc). specialize (IHsub2 _ HF Hinc).
    eapply sub_abs with (L := L ++ map fst F); [exact IHsub1|exact IHsub2| |].
    all: intros x Hx; apply not_in_app in Hx as [Hx Hfr];
      first [apply H2 | apply H4]; [exact Hx|eapply wf_cons; eassumption|now apply includes_extend].
  - eapply sub_app; eauto.
  - specialize (IHsub1 _ HF Hinc). specialize (IHsub2 _ HF Hinc). specialize (IHsub3 _ HF Hinc).
    eapply sub_prod with (L := L ++ map fst F); [exact IHsub1|exact IHsub2|exact IHsub3| |].
    + intros x Hx. apply not_in_app in Hx as [Hx Hfr].
      apply H3; [exact Hx| |now apply includes_extend].
      eapply wf_cons; [eapply sub_sub; eassumption | exact IHsub3 | exact Hfr].
    + intros x Hx. apply not_in_app in Hx as [Hx Hfr].
      apply H5; [exact Hx| |now apply includes_extend].
      eapply wf_cons; [exact IHsub2 | eapply sub_left_refl; exact IHsub1 | exact Hfr].
  - eapply sub_castup; eauto.
  - eapply sub_castdn; eauto.
  - eapply sub_sub; eauto.
  - eapply sub_alpha; eauto.
Qed.

Local Theorem sub_env_alpha :
  (forall G a b A, sub G a b A -> forall F, env_alpha G F -> sub F a b A) /\
  (forall G, wf G -> forall F, env_alpha G F -> wf F).
Proof.
  apply sub_wf_ind_mut.
  - intros G H IH F HF. apply sub_ax. auto.
  - intros G x A e H IH Hb F HF.
    destruct (env_alpha_binds HF Hb) as [f [B [Hf [_ Hal]]]].
    eapply sub_alpha; [apply alpha_refl|apply alpha_refl|exact Hal|].
    eapply sub_var_refl; [now apply IH|exact Hf].
  - intros G x b A e Hb H IH F HF.
    destruct (env_alpha_binds HF Hb) as [f [B [Hf [Hbf HBA]]]].
    eapply sub_alpha; [apply alpha_refl|apply alpha_refl|exact HBA|].
    eapply sub_var_trans; [exact Hf|].
    eapply sub_alpha;
      [exact (@alpha_sym _ _ Hbf) | apply alpha_refl | exact (@alpha_sym _ _ HBA) | now apply IH].
  - intros G a A H IH F HF. apply sub_top. auto.
  - intros G A H IH F HF. apply sub_top_refl. auto.
  - intros p L G e A a b B He IHe HA IHA HH IH HHB IHB F HF.
    eapply sub_abs with (L := L); [now apply IHe|now apply IHA| |].
    + intros x Hx. apply IH; [exact Hx|]. constructor; auto using alpha_refl.
    + intros x Hx. apply IHB; [exact Hx|]. constructor; auto using alpha_refl.
  - intros p G a u b C e A H IH Hu IHu F HF. eapply sub_app; eauto.
  - intros p L G e A B C D H IH He IHe HA IHA HB IHB HBD IHBD F HF.
    eapply sub_prod with (L := L); [now apply IH|now apply IHe|now apply IHA| |].
    + intros x Hx. apply IHB; [exact Hx|]. constructor; auto using alpha_refl.
    + intros x Hx. apply IHBD; [exact Hx|]. constructor; auto using alpha_refl.
  - intros G B a b A HB IHB H IH Hr F HF. eapply sub_castup; eauto.
  - intros G a b B A HB IHB H IH Hr F HF. eapply sub_castdn; eauto.
  - intros G a b B A H IH HT IHT F HF. eapply sub_sub; eauto.
  - intros G a b A a' b' A' Ha Hb HA H IH F HF. eapply sub_alpha; eauto.
  - intros F HF. inversion HF. constructor.
  - intros G x e A He IHe HA IHA Hfr F HF.
    inversion HF as [|? ? ? ? ? f B Htail Hf HB]; subst.
    apply wf_cons.
    + eapply sub_alpha;
        [exact (@alpha_sym _ _ Hf) | exact (@alpha_sym _ _ Hf) |
         exact (@alpha_sym _ _ HB) | now apply IHe].
    + eapply sub_alpha;
        [exact (@alpha_sym _ _ HB) | exact (@alpha_sym _ _ HB) |
         apply alpha_refl | now apply IHA].
    + unfold fresh in *. now rewrite <- (env_alpha_keys Htail).
Qed.

Local Lemma sub_lambda_aligned : forall G p q r e A a b B L,
  sub G e e A -> sub G A A trm_star ->
  (forall x, ~ In x L -> sub (extend G x (bind_sub e A))
    (instantiate p a (trm_var_f x)) (instantiate q b (trm_var_f x))
    (instantiate r B (trm_var_f x))) ->
  (forall x, ~ In x L -> sub (extend G x (bind_sub e A))
    (instantiate r B (trm_var_f x)) (instantiate r B (trm_var_f x)) trm_star) ->
  sub G (trm_abs p e A a) (trm_abs q e A b) (trm_prod r e A B).
Proof.
  intros G p q r e A a b B L He HA Hbody HB.
  set (z := S (Nat.max (largest a) (Nat.max (largest b) (largest B)))).
  assert (largest a < z) as Ha by (unfold z; lia).
  assert (largest b < z) as Hb by (unfold z; lia).
  assert (largest B < z) as HBB by (unfold z; lia).
  eapply sub_alpha with
    (a1 := trm_abs z e A (instantiate p a (trm_var_f z)))
    (b1 := trm_abs z e A (instantiate q b (trm_var_f z)))
    (c1 := trm_prod z e A (instantiate r B (trm_var_f z))).
  - now apply lambda_change_name.
  - now apply lambda_change_name.
  - now apply product_change_name.
  - eapply sub_abs with (L := L); [exact He|exact HA| |].
    + intros x Hx. eapply sub_alpha;
        [exact (@reopen_at p a z (trm_var_f x) Ha) |
         exact (@reopen_at q b z (trm_var_f x) Hb) |
         exact (@reopen_at r B z (trm_var_f x) HBB) | exact (Hbody x Hx)].
    + intros x Hx. eapply sub_alpha;
        [exact (@reopen_at r B z (trm_var_f x) HBB) |
         exact (@reopen_at r B z (trm_var_f x) HBB) |
         apply alpha_refl | exact (HB x Hx)].
Qed.

Inductive structural_sub : env -> trm -> trm -> trm -> Prop :=
  | structural_star : forall G, wf G -> structural_sub G trm_star trm_star trm_star
  | structural_var : forall G x e A b, binds x (bind_sub e A) G ->
      sub G (trm_var_f x) b A -> structural_sub G (trm_var_f x) b A
  | structural_top : forall G e A, sub G e e A -> structural_sub G e trm_top A
  | structural_top_self : forall G A, sub G A A trm_star ->
      structural_sub G trm_top trm_top A
  | structural_lambda : forall G p L e A a b B,
      sub G e e A -> sub G A A trm_star ->
      (forall x, ~ In x L -> sub (extend G x (bind_sub e A))
        (instantiate p a (trm_var_f x)) (instantiate p b (trm_var_f x))
        (instantiate p B (trm_var_f x))) ->
      (forall x, ~ In x L -> sub (extend G x (bind_sub e A))
        (instantiate p B (trm_var_f x)) (instantiate p B (trm_var_f x)) trm_star) ->
      structural_sub G (trm_abs p e A a) (trm_abs p e A b) (trm_prod p e A B)
  | structural_app : forall G p e B C a b u,
      sub G a b (trm_prod p e B C) -> sub G u e B ->
      structural_sub G (trm_app a u) (trm_app b u) (instantiate p C u)
  | structural_product : forall G p L e A B C D,
      sub G C A trm_star -> sub G e e C -> sub G A A trm_star ->
      (forall x, ~ In x L -> sub (extend G x (bind_sub e A))
        (instantiate p B (trm_var_f x)) (instantiate p B (trm_var_f x)) trm_star) ->
      (forall x, ~ In x L -> sub (extend G x (bind_sub e C))
        (instantiate p B (trm_var_f x)) (instantiate p D (trm_var_f x)) trm_star) ->
      structural_sub G (trm_prod p e A B) (trm_prod p e C D) trm_star
  | structural_up : forall G a b A B,
      sub G B B trm_star -> sub G a b A -> reduct B A ->
      structural_sub G (trm_castup B a) (trm_castup B b) B
  | structural_dn : forall G a b A B,
      sub G B B trm_star -> sub G a b A -> reduct A B ->
      structural_sub G (trm_castdn a) (trm_castdn b) B.

Local Lemma structural_sub_is_sub : forall G a b A, structural_sub G a b A -> sub G a b A.
Proof.
  intros G a b A H; destruct H;
    eauto using sub_ax, sub_top, sub_top_refl, sub_abs, sub_app, sub_prod, sub_castup, sub_castdn.
Qed.

Local Lemma sub_structural : forall G a b A, sub G a b A ->
  exists a0 b0 T, alpha a a0 /\ alpha b b0 /\ structural_sub G a0 b0 T /\
    (forall e f, sub G e f T -> sub G e f A).
Proof.
  intros G a b A H. induction H.
  all: try solve [
    eexists; eexists; eexists; split; [apply alpha_refl|];
    split; [apply alpha_refl|]; split; [econstructor; eassumption|auto]
  ].
  - eexists; eexists; eexists. split; [apply alpha_refl|].
    split; [apply alpha_refl|]. split.
    + eapply structural_var; [exact H0|]. eapply sub_var_refl; eassumption.
    + auto.
  - eexists; eexists; eexists. split; [apply alpha_refl|].
    split; [apply alpha_refl|]. split.
    + eapply structural_var; [exact H|]. eapply sub_var_trans; eassumption.
    + auto.
  - destruct IHsub1 as [a0 [b0 [T [Ha [Hb [Hs Hcast]]]]]].
    exists a0, b0, T. repeat split; try assumption.
    intros e f Hef. eapply sub_sub; [now apply Hcast|exact H0].
  - destruct IHsub as [a0 [b0 [T [Ha [Hb [Hs Hcast]]]]]].
    exists a0, b0, T. repeat split; try assumption.
    + eapply alpha_trans; eassumption.
    + eapply alpha_trans; eassumption.
    + intros e f Hef. eapply sub_alpha;
        [apply alpha_refl|apply alpha_refl|exact H1|now apply Hcast].
Qed.

Local Lemma binds_type_unique : forall G x e f A B,
  binds x (bind_sub e A) G -> binds x (bind_sub f B) G -> A = B.
Proof. unfold binds. intros. congruence. Qed.

Local Ltac destruct_new_structure Hnew Hsame Hright :=
  destruct Hnew as
    [ | ? z f T c Hbind Hvar | ? c T Htop | ? T Htop |
      ? q K f U c d W Hf HU Hcd HW |
      ? q f U W c d v Hcd Hv |
      ? q K f U W V Z Hdom Hf HU HW HZ |
      ? c d U V HV Hcd Hr | ? c d U V HV Hcd Hr];
  cbn [alpha same] in Hsame, Hright; try contradiction.

(* The left endpoint determines which type conversions can be replayed on a comparison. *)
Local Lemma sub_retype_left : forall G a b A T,
  sub G a b A -> sub G a a T -> sub G a b T.
Proof.
  assert (forall n G a b A T, trm_size a = n ->
    sub G a b A -> sub G a a T -> sub G a b T) as H.
  { intro n. induction n as [n IHn] using (well_founded_induction Nat.lt_wf_0).
    intros G a b A T Hsize Hold Hnew.
    destruct (sub_structural Hold) as [a0 [b0 [A0 [Ha [Hb [Hold0 _]]]]]].
    destruct (sub_structural Hnew) as [a1 [b1 [T0 [Ha1 [Hb1 [Hnew0 Hlift]]]]]].
    assert (alpha a0 a1) as Hsame by (eapply alpha_trans; [exact (@alpha_sym _ _ Ha)|exact Ha1]).
    assert (alpha a0 b1) as Hright by (eapply alpha_trans; [exact (@alpha_sym _ _ Ha)|exact Hb1]).
    assert (trm_size a0 = n) as Hsize0 by (rewrite <- Hsize; symmetry; now apply alpha_size).
    assert (sub G a0 a0 T0) as Hself.
    { eapply sub_alpha; [exact Hsame|exact Hsame|apply alpha_refl|].
      exact (sub_left_refl (structural_sub_is_sub Hnew0)). }
    apply Hlift. eapply sub_alpha; [exact Ha|exact Hb|apply alpha_refl|].
    pose proof (structural_sub_is_sub Hold0) as Hold_base.
    clear a b A T Hsize Hold Hnew Ha Hb Ha1 Hb1 Hlift.
    destruct Hold0 as
      [ | ? x e A b Hbind0 Hb0 | ? e A He | ? A HA |
        ? p L e A a b B He HA Hab HB |
        ? p e A B a b u Hab Hu |
        ? p L e A B C D HCA He HA HBB HBD |
        ? a b A B HB Hab Hr0 | ? a b A B HB Hab Hr0].
    - exact Hself.
    - destruct_new_structure Hnew0 Hsame Hright.
      change (x = z) in Hsame. subst z.
      rewrite <- (binds_type_unique Hbind0 Hbind). exact Hb0.
    - now apply sub_top.
    - exact Hself.
    - destruct_new_structure Hnew0 Hsame Hright.
      destruct Hsame as [Hef [HAU Hac]].
      eapply sub_alpha with
        (a1 := trm_abs p f U a) (b1 := trm_abs p f U b)
        (c1 := trm_prod q f U W).
      + cbn [alpha same]. repeat split; auto using same_refl.
      + cbn [alpha same]. repeat split; auto using same_refl.
      + apply alpha_refl.
      + eapply sub_lambda_aligned with (L := L ++ K); [exact Hf|exact HU| |].
        * intros y Hy. apply not_in_app in Hy as [HyL HyK].
          eapply (IHn (trm_size a)).
          -- cbn [trm_size] in Hsize0. lia.
          -- apply instantiated_var_size.
          -- eapply (proj1 sub_env_alpha); [exact (Hab y HyL)|].
             constructor; [apply env_alpha_refl|exact Hef|exact HAU].
          -- eapply sub_alpha;
               [apply instantiate_alpha; [exact Hac|apply alpha_refl] |
                apply instantiate_alpha; [exact Hac|apply alpha_refl] |
                apply alpha_refl |].
             exact (sub_left_refl (Hcd y HyK)).
        * intros y Hy. apply not_in_app in Hy as [_ HyK]. now apply HW.
    - destruct_new_structure Hnew0 Hsame Hright.
      destruct Hsame as [Hac Huv].
      eapply sub_alpha with (a1 := trm_app a v) (b1 := trm_app b v).
      + cbn [alpha same]. split; [apply alpha_refl|exact Huv].
      + cbn [alpha same]. split; [apply alpha_refl|exact Huv].
      + apply alpha_refl.
      + eapply sub_app; [|exact Hv].
        eapply (IHn (trm_size a)).
        * cbn [trm_size] in Hsize0. lia.
        * reflexivity.
        * exact Hab.
        * eapply sub_alpha; [exact Hac|exact Hac|apply alpha_refl|].
          now apply sub_left_refl in Hcd.
    - destruct_new_structure Hnew0 Hsame Hright. exact Hold_base.
    - destruct_new_structure Hnew0 Hsame Hright.
      eapply sub_alpha; [apply alpha_refl|apply alpha_refl|exact (@alpha_sym _ _ (proj1 Hsame))|
                        exact Hold_base].
    - destruct_new_structure Hnew0 Hsame Hright.
      eapply sub_castdn; [exact HV| |exact Hr].
      eapply (IHn (trm_size a)).
      + cbn [trm_size] in Hsize0. lia.
      + reflexivity.
      + exact Hab.
      + eapply sub_alpha; [exact Hsame|exact Hsame|apply alpha_refl|].
        now apply sub_left_refl in Hcd. }
  intros G a b A T H1 H2. eapply H; [reflexivity|exact H1|exact H2].
Qed.

Local Lemma wf_lookup : forall G x e A, wf G -> binds x (bind_sub e A) G ->
  sub G e e A /\ sub G A A trm_star.
Proof.
  induction G as [|[y [f B]] G IH]; intros x e A HG Hbind; [discriminate Hbind|].
  inversion HG as [|? ? ? ? Hf HB Hfresh]; subst.
  unfold binds in Hbind. cbn [lookup] in Hbind.
  destruct (x =? y).
  - injection Hbind as <- <-. split;
      eapply sub_weaken; [exact Hf|exact HG|now apply includes_fresh|
                          exact HB|exact HG|now apply includes_fresh].
  - destruct (IH x e A (sub_has_wf Hf) Hbind) as [He HA]. split;
      eapply sub_weaken; [exact He|exact HG|now apply includes_fresh|
                          exact HA|exact HG|now apply includes_fresh].
Qed.

Local Definition narrowed_env (G F : env) :=
  forall x e A, binds x (bind_sub e A) G ->
    exists C, binds x (bind_sub e C) F /\ (C = A \/ sub F C A trm_star).

Local Lemma narrowed_env_extend : forall G F x e A,
  narrowed_env G F -> fresh x F -> wf (extend F x (bind_sub e A)) ->
  narrowed_env (extend G x (bind_sub e A)) (extend F x (bind_sub e A)).
Proof.
  intros G F x e A HF Hfresh Hwf y f B Hb.
  unfold binds, extend in Hb. simpl in Hb.
  destruct (y =? x) eqn:E.
  - injection Hb as <- <-. exists A. split; [|now left].
    unfold binds, extend. simpl. now rewrite E.
  - destruct (HF _ _ _ Hb) as [C [Hbind HC]].
    exists C. split.
    + unfold binds, extend. simpl. now rewrite E.
    + destruct HC as [<-|HC]; [now left|right].
      eapply sub_weaken; [exact HC|exact Hwf|now apply includes_fresh].
Qed.

Local Lemma sub_narrow_env : forall G a b A, sub G a b A ->
  forall F, wf F -> narrowed_env G F -> sub F a b A.
Proof.
  intros G a b A H. induction H; intros F HF Hinc.
  - now apply sub_ax.
  - destruct (Hinc _ _ _ H0) as [C [Hb [->|HC]]].
    + eapply sub_var_refl; eassumption.
    + eapply sub_sub; [eapply sub_var_refl; eassumption|exact HC].
  - destruct (Hinc _ _ _ H) as [C [Hb [->|HC]]].
    + eapply sub_var_trans; [exact Hb|now apply IHsub].
    + eapply sub_sub; [|exact HC].
      eapply sub_var_trans; [exact Hb|].
      eapply sub_retype_left; [now apply IHsub | exact (proj1 (wf_lookup HF Hb))].
  - apply sub_top. auto.
  - apply sub_top_refl. auto.
  - specialize (IHsub1 _ HF Hinc). specialize (IHsub2 _ HF Hinc).
    eapply sub_abs with (L := L ++ map fst F); [exact IHsub1|exact IHsub2| |].
    all: intros z Hz; apply not_in_app in Hz as [Hz Hfr];
      assert (wf (extend F z (bind_sub e1 A))) as Hext by (apply wf_cons; assumption);
      first [apply H2 | apply H4]; [exact Hz|exact Hext|now apply narrowed_env_extend].
  - eapply sub_app; eauto.
  - specialize (IHsub1 _ HF Hinc). specialize (IHsub2 _ HF Hinc). specialize (IHsub3 _ HF Hinc).
    eapply sub_prod with (L := L ++ map fst F); [exact IHsub1|exact IHsub2|exact IHsub3| |].
    + intros x Hx. apply not_in_app in Hx as [Hx Hfr].
      assert (wf (extend F x (bind_sub e A))) as Hext.
      { eapply wf_cons; [eapply sub_sub; eassumption | exact IHsub3 | exact Hfr]. }
      apply H3; [exact Hx|exact Hext|now apply narrowed_env_extend].
    + intros x Hx. apply not_in_app in Hx as [Hx Hfr].
      assert (wf (extend F x (bind_sub e A'))) as Hext.
      { eapply wf_cons; [exact IHsub2 | eapply sub_left_refl; exact IHsub1 | exact Hfr]. }
      apply H5; [exact Hx|exact Hext|now apply narrowed_env_extend].
  - eapply sub_castup; eauto.
  - eapply sub_castdn; eauto.
  - eapply sub_sub; eauto.
  - eapply sub_alpha; eauto.
Qed.

Local Lemma sub_narrow : forall G x e A C a b T,
  fresh x G -> sub G e e C -> sub G C A trm_star ->
  sub (extend G x (bind_sub e A)) a b T ->
  sub (extend G x (bind_sub e C)) a b T.
Proof.
  intros G x e A C a b T Hfresh He HCA H.
  assert (wf (extend G x (bind_sub e C))) as HF.
  { apply wf_cons; [exact He|exact (sub_left_refl HCA)|exact Hfresh]. }
  eapply sub_narrow_env; [exact H|exact HF|].
  intros y f B Hb.
  unfold binds, extend in Hb. simpl in Hb.
  destruct (y =? x) eqn:E.
  - injection Hb as <- <-. exists C. split.
    + unfold binds, extend. simpl. now rewrite E.
    + right. eapply sub_weaken; [exact HCA|exact HF|now apply includes_fresh].
  - exists B. split; [|now left].
    unfold binds, extend. simpl. now rewrite E.
Qed.

Local Lemma sub_plain_left : forall G a b A, sub G a b A -> plain a.
Proof. intros G a b A H. exact (proj1 (proj2 (proj2 (proj1 sub_core _ _ _ _ H)))). Qed.

Local Lemma sub_plain_right : forall G a b A, sub G a b A -> plain b.
Proof. intros G a b A H. exact (proj1 (proj2 (proj2 (proj2 (proj1 sub_core _ _ _ _ H))))). Qed.

Local Definition right_typed (G : env) (t : trm) :=
  exists a A, sub G a t A.

Inductive right_structure : env -> trm -> Prop :=
  | right_star : forall G, right_structure G trm_star
  | right_top : forall G, right_structure G trm_top
  | right_variable : forall G x, right_structure G (trm_var_f x)
  | right_lambda : forall G p L e A b,
      (forall x, ~ In x L -> right_typed (extend G x (bind_sub e A))
        (instantiate p b (trm_var_f x))) ->
      right_structure G (trm_abs p e A b)
  | right_app : forall G b u, right_typed G b -> right_structure G (trm_app b u)
  | right_product : forall G p L e A B,
      sub G e e A -> sub G A A trm_star ->
      (forall x, ~ In x L -> right_typed (extend G x (bind_sub e A))
        (instantiate p B (trm_var_f x))) ->
      right_structure G (trm_prod p e A B)
  | right_up : forall G B b, right_typed G b -> right_structure G (trm_castup B b)
  | right_dn : forall G b, right_typed G b -> right_structure G (trm_castdn b).

Local Lemma right_structure_typed : forall G a b A, sub G a b A ->
  exists b0, alpha b b0 /\ right_structure G b0.
Proof.
  intros G a b A H. induction H;
    try solve [exists trm_star; split; [apply alpha_refl|constructor]];
    try solve [exists trm_top; split; [apply alpha_refl|constructor]].
  - eexists. split; [apply alpha_refl|constructor].
  - exact IHsub.
  - eexists. split; [apply alpha_refl|].
    eapply right_lambda with (L := L). intros x Hx.
    eexists; eexists. exact (H1 x Hx).
  - eexists. split; [apply alpha_refl|].
    apply right_app. eexists; eexists; exact H.
  - eexists. split; [apply alpha_refl|].
    eapply right_product with (L := L); [exact H0 | exact (sub_left_refl H) |].
    intros x Hx. eexists; eexists. exact (H4 x Hx).
  - eexists. split; [apply alpha_refl|].
    apply right_up. eexists; eexists; exact H0.
  - eexists. split; [apply alpha_refl|].
    apply right_dn. eexists; eexists; exact H0.
  - exact IHsub1.
  - destruct IHsub as [b0 [Hab Hs]].
    exists b0. split; [eapply alpha_trans; eassumption|exact Hs].
Qed.

Local Lemma right_typed_alpha : forall G a b,
  alpha a b -> right_typed G b -> right_typed G a.
Proof.
  intros G a b Hal [e [A H]].
  exists e, A. eapply sub_alpha; [apply alpha_refl|exact Hal|apply alpha_refl|exact H].
Qed.

Local Lemma right_typed_env_alpha : forall G F a, env_alpha G F ->
  right_typed G a -> right_typed F a.
Proof.
  intros G F a HF [b [B H]]. exists b, B.
  eapply (proj1 sub_env_alpha); eassumption.
Qed.

Local Lemma right_typed_plain : forall G a, right_typed G a -> plain a.
Proof. intros G a [b [B H]]. eapply sub_plain_right; exact H. Qed.

Local Ltac invert_left_sub Hleft :=
  let a1 := fresh "a1" in let b1 := fresh "b1" in let Hsame := fresh "Hsame" in
  let Hright := fresh "Hright" in let Hs := fresh "Hs" in
  destruct (sub_structural Hleft) as [a1 [b1 [? [Hsame [Hright [Hs Hlift]]]]]];
  apply Hlift; clear Hlift;
  destruct_new_structure Hs Hsame Hright.

Local Ltac invert_right_sub Hright :=
  let c := fresh "right_repr" in
  destruct Hright as [? [? Hrsub]];
  destruct (right_structure_typed Hrsub) as [c [Hrepr Hshape]];
  destruct Hshape as [| | |? r M g Vright t Ht|? t w Ht|
                       ? r M g Vright t Hg HVright Ht|? Vright t Ht|? t Ht];
  cbn [alpha same] in Hrepr; try contradiction.

(* Recover typed comparisons from structural subtyping and separately typed endpoints. *)
Local Lemma dsub_typed_merge : forall G a b, dsub G a b ->
  forall A, sub G a a A -> right_typed G b -> sub G a b A.
Proof.
  intros G a b H. induction H; intros target_type Hleft Hright.
  - exact Hleft.
  - exact Hleft.
  - pose proof (sub_has_wf Hleft) as HG.
    destruct (wf_lookup HG H) as [Hbound Htype].
    eapply sub_retype_left with (A := A); [|exact Hleft].
    eapply sub_var_trans; [exact H|now apply IHdsub].
  - now apply sub_top.
  - pose proof (sub_plain_left Hleft) as Halc. cbn [plain] in Halc.
    destruct Halc as [He3 [HAp _]].
    invert_left_sub Hleft. invert_right_sub Hright.
    destruct Hsame as [Hef [HAU Hac]]. destruct Hrepr as [Heg [HAV Hbt]].
    eapply sub_alpha with (c1 := trm_prod q e3 A W);
      [apply alpha_refl|apply alpha_refl| |].
    + cbn [alpha same]. repeat split; try apply same_refl; now apply alpha_sym.
    + eapply sub_lambda_aligned with (L := L ++ K ++ M).
      * eapply sub_alpha; [exact Hef|exact Hef|exact HAU|exact Hf].
      * eapply sub_alpha; [exact HAU|exact HAU|apply alpha_refl|exact HU].
      * intros z Hz. apply not_in_app in Hz as [HzL Hz].
        apply not_in_app in Hz as [HzK HzM].
        rewrite <- (plain_erase e3 He3), <- (plain_erase A HAp).
        apply H1; [exact HzL| |].
        -- rewrite (plain_erase e3 He3), (plain_erase A HAp).
           eapply sub_alpha;
             [apply instantiate_alpha; [exact Hac|apply alpha_refl] |
              apply instantiate_alpha; [exact Hac|apply alpha_refl] | apply alpha_refl |].
           eapply (proj1 sub_env_alpha); [exact (sub_left_refl (Hcd _ HzK))|].
           constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
        -- rewrite (plain_erase e3 He3), (plain_erase A HAp).
           apply right_typed_alpha with (b := instantiate r t (trm_var_f z)).
           ++ apply instantiate_alpha; [exact Hbt|apply alpha_refl].
           ++ eapply right_typed_env_alpha; [|exact (Ht _ HzM)].
              constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
      * intros z Hz. apply not_in_app in Hz as [_ Hz]. apply not_in_app in Hz as [HzK _].
        eapply (proj1 sub_env_alpha); [exact (HW _ HzK)|].
        constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
  - invert_left_sub Hleft. invert_right_sub Hright.
    destruct Hsame as [Hac HAv]. destruct Hrepr as [Hbt _].
    eapply sub_alpha with (a1 := trm_app e1 v) (b1 := trm_app e2 v).
    + cbn [alpha same]. split; [apply alpha_refl | exact HAv].
    + cbn [alpha same]. split; [apply alpha_refl | exact HAv].
    + apply alpha_refl.
    + eapply sub_app; [apply IHdsub | exact Hv].
      * eapply sub_alpha; [exact Hac|exact Hac|apply alpha_refl|exact (sub_left_refl Hcd)].
      * eapply right_typed_alpha; [exact Hbt|exact Ht].
  - pose proof (sub_plain_left Hleft) as Halc. cbn [plain] in Halc.
    pose proof (right_typed_plain Hright) as Hblc. cbn [plain] in Hblc.
    destruct Halc as [Hep _]. destruct Hblc as [_ [HCp _]].
    invert_left_sub Hleft. invert_right_sub Hright.
    destruct Hsame as [Hef [HAU HBW]]. destruct Hrepr as [Heg [HCV HDt]].
    assert (sub G C A trm_star) as HC_A.
    { apply IHdsub.
      - eapply sub_alpha; [exact HCV | exact HCV | apply alpha_refl | exact HVright].
      - exists A, trm_star.
        eapply sub_alpha; [exact HAU | exact HAU | apply alpha_refl | exact HU]. }
    assert (sub G e e C) as He_C by
      (eapply sub_alpha; [exact Heg | exact Heg | exact HCV | exact Hg]).
    assert (sub G A A trm_star) as HA_A by
      (eapply sub_alpha; [exact HAU | exact HAU | apply alpha_refl | exact HU]).
    eapply sub_prod with (L := L ++ K ++ M ++ map fst G);
      [exact HC_A | exact He_C | exact HA_A | |].
    + intros z Hz. apply not_in_app in Hz as [_ Hz]. apply not_in_app in Hz as [HzK _].
      eapply sub_alpha;
        [apply instantiate_alpha; [exact HBW|apply alpha_refl] |
         apply instantiate_alpha; [exact HBW|apply alpha_refl] | apply alpha_refl |].
      eapply (proj1 sub_env_alpha); [exact (HW _ HzK)|].
      constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
    + intros z Hz. apply not_in_app in Hz as [HzL Hz]. apply not_in_app in Hz as [HzK Hz].
      apply not_in_app in Hz as [HzM HzG].
      rewrite <- (plain_erase e Hep), <- (plain_erase C HCp).
      apply H1; [exact HzL | |].
      * rewrite (plain_erase e Hep), (plain_erase C HCp).
        eapply sub_narrow; [exact HzG | exact He_C | exact HC_A |].
        eapply sub_alpha;
          [apply instantiate_alpha; [exact HBW|apply alpha_refl] |
           apply instantiate_alpha; [exact HBW|apply alpha_refl] | apply alpha_refl |].
        eapply (proj1 sub_env_alpha); [exact (HW _ HzK)|].
        constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
      * rewrite (plain_erase e Hep), (plain_erase C HCp).
        eapply right_typed_alpha.
        -- apply instantiate_alpha; [exact HDt|apply alpha_refl].
        -- eapply right_typed_env_alpha; [|exact (Ht _ HzM)].
           constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
  - invert_left_sub Hleft. invert_right_sub Hright.
    destruct Hsame as [HAV Hac]. destruct Hrepr as [_ Hbt].
    eapply sub_alpha with (a1 := trm_castup V e1) (b1 := trm_castup V e2).
    + cbn [alpha same]. split; [exact HAV|apply alpha_refl].
    + cbn [alpha same]. split; [exact HAV|apply alpha_refl].
    + apply alpha_refl.
    + eapply sub_castup; [exact HV | apply IHdsub | exact Hr].
      * eapply sub_alpha; [exact Hac|exact Hac|apply alpha_refl|exact (sub_left_refl Hcd)].
      * eapply right_typed_alpha; [exact Hbt|exact Ht].
  - invert_left_sub Hleft. invert_right_sub Hright.
    eapply sub_castdn; [exact HV | apply IHdsub | exact Hr].
    + eapply sub_alpha; [exact Hsame|exact Hsame|apply alpha_refl|exact (sub_left_refl Hcd)].
    + eapply right_typed_alpha; [exact Hrepr|exact Ht].
  - eapply sub_alpha; [exact H | exact H0 | apply alpha_refl |].
    apply IHdsub.
    + eapply sub_alpha; [exact (@alpha_sym _ _ H) | exact (@alpha_sym _ _ H) |
                        apply alpha_refl | exact Hleft].
    + eapply right_typed_alpha; [exact (@alpha_sym _ _ H0)|exact Hright].
Qed.

Local Lemma wf_bounds_lc : forall G, wf G -> bounds_lc G.
Proof.
  intros G HG x e A Hb. apply plain_lc.
  exact (proj1 (proj2 (proj2 sub_core _ HG) x e A Hb)).
Qed.

Local Lemma sub_transitive : forall G a b c A B,
  sub G a b A -> sub G b c B -> sub G a c A.
Proof.
  intros G a b c A B Hab Hbc. eapply dsub_typed_merge;
    [|exact (sub_left_refl Hab) | exists b, B; exact Hbc].
  eapply dsub_transitive;
    eauto using wf_bounds_lc, sub_has_wf, sub_implies_dsub, plain_lc, sub_plain_left, sub_plain_right.
Qed.

Local Definition sub_substituted_env (x : var) (u : trm) (G F : env) :=
  forall y e A, binds y (bind_sub e A) G ->
    if x =? y then sub F u (instantiate x e u) (instantiate x A u)
    else exists f B, binds y (bind_sub f B) F /\
      alpha f (instantiate x e u) /\ alpha B (instantiate x A u).

Local Lemma sub_substituted_env_extend : forall x u G F y e A,
  sub_substituted_env x u G F -> x <> y -> fresh y F ->
  wf (extend F y (bind_sub (instantiate x e u) (instantiate x A u))) ->
  sub_substituted_env x u (extend G y (bind_sub e A))
    (extend F y (bind_sub (instantiate x e u) (instantiate x A u))).
Proof.
  intros x u G F y e A Henv Hxy Hy Hwf z f B Hb.
  unfold binds, extend in Hb. simpl in Hb.
  destruct (Nat.eq_dec z y) as [->|Hzy].
  - rewrite Nat.eqb_refl in Hb. injection Hb as <- <-.
    rewrite (proj2 (Nat.eqb_neq _ _) Hxy).
    exists (instantiate x e u), (instantiate x A u). split; [|split; apply alpha_refl].
    unfold binds, extend. simpl. now rewrite Nat.eqb_refl.
  - rewrite (proj2 (Nat.eqb_neq _ _) Hzy) in Hb.
    specialize (Henv _ _ _ Hb). destruct (x =? z).
    + eapply sub_weaken; [exact Henv|exact Hwf|now apply includes_fresh].
    + destruct Henv as [t [T [Hbind Hal]]].
      exists t, T. split; [|exact Hal].
      unfold binds, extend. simpl. now rewrite (proj2 (Nat.eqb_neq _ _) Hzy).
Qed.

Local Ltac sub_fresh_open z L F :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy; simpl in Hy;
  let Hzy := fresh "Hzy" in assert (z <> y) as Hzy by tauto;
  let Hy' := fresh "Hy'" in assert (~ In y (L ++ map fst F)) as Hy' by tauto;
  apply not_in_app in Hy' as [HyL HyF].

Local Lemma sub_substitution : forall G a b A, sub G a b A ->
  forall F x u, lc_trm u -> wf F -> sub_substituted_env x u G F ->
  sub F (instantiate x a u) (instantiate x b u) (instantiate x A u).
Proof.
  intros G a b A H. induction H; intros F z u Hu HF Henv.
  - now apply sub_ax.
  - specialize (Henv _ _ _ H0).
    change (sub F (if z =? x5 then u else trm_var_f x5)
      (if z =? x5 then u else trm_var_f x5) (instantiate z A u)).
    destruct (z =? x5).
    + exact (sub_left_refl Henv).
    + destruct Henv as [f [B [Hf [_ HB]]]].
      eapply sub_alpha; [apply alpha_refl | apply alpha_refl | exact (@alpha_sym _ _ HB) |].
      eapply sub_var_refl; eassumption.
  - pose proof (Henv _ _ _ H) as Hx.
    change (sub F (if z =? x5 then u else trm_var_f x5) (instantiate z e2 u) (instantiate z A u)).
    specialize (IHsub F z u Hu HF Henv).
    destruct (z =? x5).
    + eapply sub_transitive; [exact Hx | exact IHsub].
    + destruct Hx as [f [B [Hf [He HB]]]].
      eapply sub_alpha; [apply alpha_refl | apply alpha_refl | exact (@alpha_sym _ _ HB) |].
      eapply sub_var_trans; [exact Hf|].
      eapply sub_alpha; [exact He | apply alpha_refl | exact HB | exact IHsub].
  - apply sub_top. now apply IHsub.
  - apply sub_top_refl. now apply IHsub.
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest e2 :: largest e2' :: largest B :: nil))).
    set (a := instantiate z (instantiate p e2 (trm_var_f q)) u).
    set (b := instantiate z (instantiate p e2' (trm_var_f q)) u).
    set (C := instantiate z (instantiate p B (trm_var_f q)) u).
    specialize (IHsub1 F z u Hu HF Henv). specialize (IHsub2 F z u Hu HF Henv).
    eapply sub_alpha with
      (a1 := trm_abs q (instantiate z e1 u) (instantiate z A u) a)
      (b1 := trm_abs q (instantiate z e1 u) (instantiate z A u) b)
      (c1 := trm_prod q (instantiate z e1 u) (instantiate z A u) C).
    + unfold a. binder_subst_alpha instantiate_lambda_shape lambda_change_name q.
    + unfold b. binder_subst_alpha instantiate_lambda_shape lambda_change_name q.
    + unfold C. binder_subst_alpha instantiate_product_shape product_change_name q.
    + eapply sub_abs with (L := z :: L ++ map fst F); [exact IHsub1|exact IHsub2| |].
      * sub_fresh_open z L F.
        eapply sub_alpha with
          (a1 := instantiate z (instantiate p e2 (trm_var_f y)) u)
          (b1 := instantiate z (instantiate p e2' (trm_var_f y)) u)
          (c1 := instantiate z (instantiate p B (trm_var_f y)) u).
        -- unfold a. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- unfold b. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- unfold C. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- assert (wf (extend F y (bind_sub (instantiate z e1 u) (instantiate z A u)))) by
             (apply wf_cons; assumption).
           apply H2; [exact HyL|exact Hu|assumption|].
           apply sub_substituted_env_extend; assumption.
      * sub_fresh_open z L F.
        eapply sub_alpha with
          (a1 := instantiate z (instantiate p B (trm_var_f y)) u)
          (b1 := instantiate z (instantiate p B (trm_var_f y)) u) (c1 := trm_star).
        -- unfold C. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- unfold C. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- apply alpha_refl.
        -- assert (wf (extend F y (bind_sub (instantiate z e1 u) (instantiate z A u)))) by
             (apply wf_cons; assumption).
           apply H4; [exact HyL|exact Hu|assumption|].
           apply sub_substituted_env_extend; assumption.
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest C :: nil))).
    set (D := instantiate z (instantiate p C (trm_var_f q)) u).
    eapply sub_alpha with
      (a1 := trm_app (instantiate z e1 u) (instantiate z A u))
      (b1 := trm_app (instantiate z e2 u) (instantiate z A u))
      (c1 := instantiate q D (instantiate z A u)).
    + apply instantiate_app_shape.
    + apply instantiate_app_shape.
    + unfold D. apply alpha_sym. apply substitute_instantiate; unfold q; cbn [fold_right]; lia.
    + eapply sub_app with (e3 := instantiate z e3 u) (B := instantiate z B u).
      * eapply sub_alpha; [apply alpha_refl|apply alpha_refl| |now apply IHsub1].
        unfold D. apply alpha_sym.
        binder_subst_alpha instantiate_product_shape product_change_name q.
      * now apply IHsub2.
  - set (q := S (fold_right Nat.max 0 (z :: largest u :: largest B :: largest B' :: nil))).
    set (a := instantiate z (instantiate p B (trm_var_f q)) u).
    set (b := instantiate z (instantiate p B' (trm_var_f q)) u).
    specialize (IHsub1 F z u Hu HF Henv). specialize (IHsub2 F z u Hu HF Henv).
    specialize (IHsub3 F z u Hu HF Henv).
    eapply sub_alpha with
      (a1 := trm_prod q (instantiate z e u) (instantiate z A u) a)
      (b1 := trm_prod q (instantiate z e u) (instantiate z A' u) b) (c1 := trm_star).
    + unfold a. binder_subst_alpha instantiate_product_shape product_change_name q.
    + unfold b. binder_subst_alpha instantiate_product_shape product_change_name q.
    + apply alpha_refl.
    + eapply sub_prod with (L := z :: L ++ map fst F); [exact IHsub1|exact IHsub2|exact IHsub3| |].
      * sub_fresh_open z L F.
        eapply sub_alpha with
          (a1 := instantiate z (instantiate p B (trm_var_f y)) u)
          (b1 := instantiate z (instantiate p B (trm_var_f y)) u) (c1 := trm_star).
        -- unfold a. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- unfold a. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- apply alpha_refl.
        -- assert (wf (extend F y (bind_sub (instantiate z e u) (instantiate z A u)))).
           { apply wf_cons; [eapply sub_sub; eassumption | exact IHsub3 | exact HyF]. }
           apply H3; [exact HyL|exact Hu|assumption|]. apply sub_substituted_env_extend; assumption.
      * sub_fresh_open z L F.
        eapply sub_alpha with
          (a1 := instantiate z (instantiate p B (trm_var_f y)) u)
          (b1 := instantiate z (instantiate p B' (trm_var_f y)) u) (c1 := trm_star).
        -- unfold a. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- unfold b. apply substitute_open; unfold q; cbn [fold_right]; lia.
        -- apply alpha_refl.
        -- assert (wf (extend F y (bind_sub (instantiate z e u) (instantiate z A' u)))).
           { apply wf_cons; [exact IHsub2|exact (sub_left_refl IHsub1)|exact HyF]. }
           apply H5; [exact HyL|exact Hu|assumption|]. apply sub_substituted_env_extend; assumption.
  - eapply sub_alpha; [apply instantiate_up_shape | apply instantiate_up_shape | apply alpha_refl |].
    eapply sub_castup; [now apply IHsub1 | now apply IHsub2 | now apply reduct_instantiate].
  - eapply sub_alpha; [apply instantiate_dn_shape | apply instantiate_dn_shape | apply alpha_refl |].
    eapply sub_castdn; [now apply IHsub1 | now apply IHsub2 | now apply reduct_instantiate].
  - eapply sub_sub; [now apply IHsub1|now apply IHsub2].
  - eapply sub_alpha;
      [apply instantiate_free_alpha; [exact H|apply alpha_refl] |
       apply instantiate_free_alpha; [exact H0|apply alpha_refl] |
       apply instantiate_free_alpha; [exact H1|apply alpha_refl] |
       now apply IHsub].
Qed.

Local Lemma sub_substitute_last : forall G x e A u a b T,
  largest_env G < x -> largest e < x -> largest A < x ->
  sub G u e A -> sub (extend G x (bind_sub e A)) a b T ->
  sub G (instantiate x a u) (instantiate x b u) (instantiate x T u).
Proof.
  intros G x e A u a b T HGx Hex HAx Hub Hbody.
  eapply sub_substitution; [exact Hbody | eauto using sub_plain_left, plain_lc |
                           exact (sub_has_wf Hub) |].
  intros y f B Hb. unfold binds in Hb. cbn [extend lookup] in Hb.
  destruct (Nat.eq_dec y x) as [->|Hyx].
  - rewrite Nat.eqb_refl in Hb. injection Hb as <- <-. rewrite Nat.eqb_refl.
    eapply sub_alpha;
      [apply alpha_refl | now apply instantiate_fresh_identity |
       now apply instantiate_fresh_identity | exact Hub].
  - rewrite (proj2 (Nat.eqb_neq _ _) Hyx) in Hb.
    assert (x <> y) as Hxy by congruence. rewrite (proj2 (Nat.eqb_neq _ _) Hxy).
    exists f, B. split; [exact Hb|].
    pose proof (lookup_sizes Hb). split; apply alpha_sym, instantiate_fresh_identity; lia.
Qed.

Local Lemma sub_product_formation : forall G p e A b T,
  sub G (trm_prod p e A b) (trm_prod p e A b) T ->
  sub G e e A /\ sub G A A trm_star /\
  exists L, forall x, ~ In x L ->
    sub (extend G x (bind_sub e A)) (instantiate p b (trm_var_f x))
      (instantiate p b (trm_var_f x)) trm_star.
Proof.
  intros G p e A b result_type H.
  destruct (sub_structural H) as [a1 [b1 [? [Hsame [Hright [Hs _]]]]]].
  destruct_new_structure Hs Hsame Hright.
  destruct Hsame as [Hef [HAU HbW]].
  split.
  - eapply sub_alpha; [exact Hef|exact Hef|exact HAU|].
    eapply sub_sub; [exact Hf|exact Hdom].
  - split.
    + eapply sub_alpha; [exact HAU | exact HAU | apply alpha_refl | exact HU].
    + exists K. intros x Hx.
      eapply sub_alpha;
        [apply instantiate_alpha; [exact HbW|apply alpha_refl] |
         apply instantiate_alpha; [exact HbW|apply alpha_refl] | apply alpha_refl|].
      eapply (proj1 sub_env_alpha); [exact (HW _ Hx)|].
      constructor; [apply env_alpha_refl|now apply alpha_sym|now apply alpha_sym].
Qed.

Local Lemma unified_application_formation : forall G p e A B u,
  sub G (trm_prod p e A B) (trm_prod p e A B) trm_star ->
  sub G u e A ->
  sub G (instantiate p B u) (instantiate p B u) trm_star.
Proof.
  intros G p e A B u HP Hu.
  destruct (sub_product_formation HP) as [_ [_ [L HL]]].
  destruct (choose_open_name L (fold_right Nat.max 0
    (largest_env G :: largest e :: largest A :: largest B :: nil))) as [x [Hx Hmax]].
  cbn [fold_right] in Hmax.
  assert (largest B < x) as HBx by lia.
  pose proof (@sub_substitute_last G x e A u _ _ trm_star
    ltac:(lia) ltac:(lia) ltac:(lia) Hu (HL x Hx)) as H.
  eapply sub_alpha; [exact (@alpha_sym _ _ (@reopen_at p B x u HBx)) |
                     exact (@alpha_sym _ _ (@reopen_at p B x u HBx)) |
                     apply alpha_refl | exact H].
Qed.

Local Lemma sub_regular : forall G a b A, sub G a b A ->
  sub G b b A /\ sub G A A trm_star.
Proof.
  intros G a b A H. induction H.
  - split; now apply sub_ax.
  - split.
    + eapply sub_var_refl; eassumption.
    + exact (proj2 (wf_lookup H H0)).
  - exact IHsub.
  - destruct IHsub as [_ HA]. split; [now apply sub_top_refl|exact HA].
  - split; [now apply sub_top_refl|exact H].
  - split.
    + eapply sub_abs with (L := L); [exact H|exact H0| |exact H3].
      intros x Hx. exact (proj1 (H2 x Hx)).
    + eapply sub_prod with (L := L); eassumption.
  - destruct IHsub1 as [Hfun Hprod]. split.
    + eapply sub_app; eassumption.
    + eapply unified_application_formation; eassumption.
  - split; [|apply sub_ax; exact (sub_has_wf H)].
    eapply sub_prod with (L := L);
      [exact (sub_left_refl H)|exact H0|exact (sub_left_refl H)| |];
      intros x Hx; exact (proj1 (H5 x Hx)).
  - destruct IHsub2 as [He _]. split; [eapply sub_castup; eassumption|exact H].
  - destruct IHsub2 as [He _]. split; [eapply sub_castdn; eassumption|exact H].
  - destruct IHsub1 as [Hr _]. destruct IHsub2 as [HB _].
    split; [eapply sub_sub; eassumption|exact HB].
  - destruct IHsub as [Hr HA]. split;
      eapply sub_alpha; [exact H0|exact H0|exact H1|exact Hr|
                         exact H1|exact H1|apply alpha_refl|exact HA].
Qed.

Local Lemma dsub_erased_in_dwf : forall G a b, dwf G -> dsub G a b ->
  dsub G [#a#] [#b#].
Proof.
  intros G a b HG H. pose proof (erase_dsub H) as He.
  now rewrite (dwf_erase HG) in He.
Qed.

Local Lemma sub_erase_open : forall G p x a A,
  sub G [#instantiate p a (trm_var_f x)#] [#instantiate p a (trm_var_f x)#]
    [#instantiate p A (trm_var_f x)#] ->
  sub G (instantiate p [#a#] (trm_var_f x)) (instantiate p [#a#] (trm_var_f x))
    (instantiate p [#A#] (trm_var_f x)).
Proof.
  intros G p x a A H.
  eapply sub_alpha;
    [exact (@alpha_sym _ _ (erase_instantiate p a (trm_var_f x))) |
     exact (@alpha_sym _ _ (erase_instantiate p a (trm_var_f x))) |
     exact (@alpha_sym _ _ (erase_instantiate p A (trm_var_f x))) |
     exact H].
Qed.

(* Each erased bidirectional typing derivation yields a reflexive unified judgment. *)
Local Theorem dtyping_to_unified :
  (forall d G a A, dtyping d G a A -> sub G [#a#] [#a#] [#A#]) /\
  (forall G, dwf G -> wf G).
Proof.
  apply dtyping_dwf_ind_mut; cbn [remove_anno].
  - intros G H HG. now apply sub_ax.
  - intros e G x A H HG Hb.
    destruct (proj2 dtyping_core _ H) as [_ Hplain].
    rewrite (plain_erase A (proj2 (Hplain _ _ _ Hb))).
    eapply sub_var_refl; eassumption.
  - intros G A H HA. now apply sub_top_refl.
  - intros p L G e b A B He IHe HA IHA Hbody IHbody.
    rewrite erase_twice in IHe.
    assert (forall x, ~ In x L ->
      sub (extend G x (bind_sub [#e#] [#A#]))
      (instantiate p [#b#] (trm_var_f x)) (instantiate p [#b#] (trm_var_f x))
      (instantiate p [#B#] (trm_var_f x))) as Hopen by
      (intros x Hx; apply sub_erase_open; exact (IHbody _ Hx)).
    rewrite !erase_twice.
    eapply sub_abs with (L := L); [exact IHe|exact IHA|exact Hopen|].
    intros x Hx. exact (proj2 (sub_regular (Hopen x Hx))).
  - intros p e3 G e u B C Hu IHu Hd He IHe.
    cbn [remove_anno] in IHe.
    destruct (sub_product_formation (proj2 (sub_regular IHe))) as [Hbind _].
    assert (dsub G [#u#] [#e3#]) as Hbound.
    { pose proof (dsub_erased_in_dwf (dtyping_has_dwf Hu) Hd) as H.
      now rewrite erase_twice in H. }
    eapply sub_alpha with (c1 := instantiate p [#C#] [#u#]); [apply alpha_refl|apply alpha_refl| |].
    + pose proof (erase_instantiate p C [#u#]) as H. now rewrite erase_twice in H.
    + eapply sub_app; [exact IHe|].
      eapply dsub_typed_merge; [exact Hbound | exact IHu |].
      exists [#e3#], [#B#]. exact Hbind.
  - intros p L G e A B He IHe HA IHA HB IHB.
    rewrite erase_twice in IHe.
    assert (forall x, ~ In x L ->
      sub (extend G x (bind_sub [#e#] [#A#]))
        (instantiate p [#B#] (trm_var_f x)) (instantiate p [#B#] (trm_var_f x)) trm_star)
      as Hopen by (intros x Hx; exact (@sub_erase_open _ p x B trm_star (IHB _ Hx))).
    eapply sub_prod with (L := L); eassumption.
  - intros G e A B HB IHB He IHe Hr.
    rewrite erase_twice. eapply sub_castup; eassumption.
  - intros G e A B HB IHB He IHe Hr. eapply sub_castdn; eassumption.
  - intros G e A He IHe HA IHA. now rewrite erase_twice.
  - intros A G e B He IHe Hd HB IHB.
    eapply sub_sub; [exact IHe|].
    eapply dsub_typed_merge.
    + pose proof (dsub_erased_in_dwf (dtyping_has_dwf He) Hd) as H.
      now rewrite erase_twice in H.
    + exact (proj2 (sub_regular IHe)).
    + exists [#B#], trm_star. exact IHB.
  - intros G e A H IH. exact IH.
  - intros d G a b a' b' Ha Hb H IH.
    eapply sub_alpha;
      [apply same_erasure; exact Ha | apply same_erasure; exact Ha |
       apply same_erasure; exact Hb | exact IH].
  - apply wf_nil.
  - intros G x e A e0 A0 Hfresh He IHe HA IHA Hale HalA.
    rewrite erase_twice in IHe. apply wf_cons.
    + eapply sub_alpha;
        [exact (@alpha_sym _ _ Hale) | exact (@alpha_sym _ _ Hale) |
         exact (@alpha_sym _ _ HalA) | exact IHe].
    + eapply sub_alpha;
        [exact (@alpha_sym _ _ HalA) | exact (@alpha_sym _ _ HalA) |
         apply alpha_refl | exact IHA].
    + exact Hfresh.
Qed.

Theorem bidir_to_sub : forall G d e1 e2 A,
  dtyping d G e1 A ->
  dtyping d G e2 A ->
  dsub G e1 e2 ->
  sub {#G#} [#e1#] [#e2#] [#A#].

Proof.
  intros G d e1 e2 A H1 H2 Hd.
  pose proof (dtyping_has_dwf H1) as HG.
  rewrite (dwf_erase HG).
  eapply dsub_typed_merge.
  - exact (dsub_erased_in_dwf HG Hd).
  - exact (proj1 dtyping_to_unified _ _ _ _ H1).
  - exists [#e2#], [#A#].
    exact (proj1 dtyping_to_unified _ _ _ _ H2).
Qed.
