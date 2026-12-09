Require Import SysF SemiU Reduction.
From Stdlib Require Import List Arith.PeanoNat Lia.
Import ListNotations.

Fixpoint simple_type (s : term) : poly_type :=
  match s with
  | atom x => poly_var x
  | arr u v => poly_arr (simple_type u) (simple_type v)
  end.

Definition bind_value (f : valuation) (x : nat) (u : term) : valuation :=
  fun y => if Nat.eqb x y then u else f y.

Fixpoint read_simple (f : valuation) (p : poly_type) : option term :=
  match p with
  | poly_var x => Some (f x)
  | poly_arr u v =>
      match read_simple f u, read_simple f v with
      | Some a, Some b => Some (arr a b)
      | _, _ => None
      end
  | poly_abs _ _ => None
  end.

Lemma read_simple_embed f s :
  read_simple f (simple_type s) = Some (substitute f s).
Proof.
  induction s; simpl; [reflexivity|now rewrite IHs1, IHs2].
Qed.

Lemma substitute_atom s : substitute atom s = s.
Proof.
  induction s; simpl; [reflexivity|now rewrite IHs1, IHs2].
Qed.

Lemma read_simple_agree f g p :
  (forall x, x < fresh_bound p -> f x = g x) ->
  read_simple f p = read_simple g p.
Proof.
  induction p; simpl; intros H.
  - rewrite H by lia. reflexivity.
  - rewrite IHp1, IHp2; try reflexivity; intros; apply H; lia.
  - reflexivity.
Qed.

Inductive opens : nat -> valuation -> poly_type -> term -> Prop :=
| opens_body f p a :
    read_simple f p = Some a -> opens 0 f p a
| opens_binder n f x u p a :
    opens n (bind_value f x u) p a ->
    opens (S n) f (poly_abs x p) a.

Definition substitution_agrees (f g : valuation) (env : list (nat * nat))
    (x : nat) (w : term) (p : poly_type) : Prop :=
  forall y, y < fresh_bound p ->
    g y = match resolve y env with
          | Some z => f z
          | None => if Nat.eqb x y then w else f y
          end.

Lemma read_simple_subst f g env next x u w p :
  read_simple f u = Some w ->
  substitution_agrees f g env x w p ->
  read_simple f (subst_at env next x u p) = read_simple g p.
Proof.
  intros Hu.
  unfold substitution_agrees.
  induction p; simpl; intros Hagree.
  - rewrite Hagree by lia.
    destruct (resolve x0 env), (Nat.eqb x x0); simpl; congruence.
  - rewrite IHp1, IHp2; try reflexivity; intros; apply Hagree; lia.
  - reflexivity.
Qed.

Lemma resolve_below env next y z :
  Forall (fun entry => snd entry < next) env ->
  resolve y env = Some z -> z < next.
Proof.
  intros H. induction H as [|[a b] env Hb Henv IH]; simpl.
  - discriminate.
  - destruct (Nat.eqb y a); [intros E; injection E as <-; exact Hb|exact IH].
Qed.

Lemma substitution_agrees_binder f g env next x y w v p :
  fresh_bound p <= next ->
  Forall (fun entry => snd entry < next) env ->
  substitution_agrees f g env x w (poly_abs y p) ->
  substitution_agrees (bind_value f next v) (bind_value g y v)
    ((y, next) :: env) x w p.
Proof.
  intros Hpn Henv Hagree z Hz. unfold bind_value. simpl.
  destruct (Nat.eqb y z) eqn:E.
  - apply Nat.eqb_eq in E. subst z. now rewrite !Nat.eqb_refl.
  - apply Nat.eqb_neq in E.
    assert (Hznext : z < next) by lia.
    assert (Ez : Nat.eqb z y = false) by (apply Nat.eqb_neq; congruence).
    rewrite Ez.
    rewrite Hagree by (change (z < Nat.max (S y) (fresh_bound p)); lia).
    destruct (resolve z env) as [k|] eqn:Ek.
    + pose proof (resolve_below _ _ _ _ Henv Ek).
      destruct (Nat.eqb next k) eqn:En;
        [apply Nat.eqb_eq in En; lia|reflexivity].
    + destruct (Nat.eqb x z); [reflexivity|].
      destruct (Nat.eqb next z) eqn:En;
        [apply Nat.eqb_eq in En; lia|reflexivity].
Qed.

Lemma opens_subst n g p a :
  opens n g p a ->
  forall f env next x u w,
    fresh_bound p <= next ->
    fresh_bound u <= next ->
    Forall (fun entry => snd entry < next) env ->
    read_simple f u = Some w ->
    substitution_agrees f g env x w p ->
    opens n f (subst_at env next x u p) a.
Proof.
  intros H.
  induction H as [g p a Hread|n g y v p a Hopen IH];
    intros f env next x u w Hp Hu Henv Hreadu Hagree.
  - constructor. rewrite (read_simple_subst _ _ _ _ _ _ _ _ Hreadu Hagree).
    exact Hread.
  - change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    assert (Hpn : fresh_bound p <= next) by
      (eapply Nat.le_trans; [apply Nat.le_max_r|exact Hp]).
    simpl. apply opens_binder with (u := v).
    eapply IH with (w := w).
    + lia.
    + lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv].
      simpl. intros entry Hentry. lia.
    + rewrite (read_simple_agree (bind_value f next v) f u); [exact Hreadu|].
      intros z Hz. unfold bind_value.
      destruct (Nat.eqb next z) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity].
    + now apply substitution_agrees_binder.
Qed.

Lemma opens_typable n :
  forall Gamma M p a,
    type_assignment Gamma M p -> opens n atom p a ->
    type_assignment Gamma M (simple_type a).
Proof.
  induction n as [|n IH]; intros Gamma M p a Htype Hview.
  - inversion Hview as [? ? ? Hread|]; subst.
    assert (Hdecode : forall p a, read_simple atom p = Some a -> p = simple_type a).
    { intro p'. induction p' as [x|s IHs t IHt|x p' IH]; simpl; intros b Hb.
      - now injection Hb as <-.
      - destruct (read_simple atom s) as [u|], (read_simple atom t) as [v|];
          try discriminate.
        injection Hb as <-. simpl. now rewrite (IHs u eq_refl), (IHt v eq_refl).
      - discriminate. }
    rewrite <- (Hdecode _ _ Hread). exact Htype.
  - inversion Hview as [|? ? x w s ? Hbody]; subst.
    apply (IH Gamma M (inst x (simple_type w) s) a).
    + exact (@type_assignment_inst Gamma M x s (simple_type w) Htype).
    + unfold inst.
      eapply opens_subst with (g := bind_value atom x w) (w := w).
      * exact Hbody.
      * apply Nat.le_max_r.
      * apply Nat.le_max_l.
      * constructor.
      * now rewrite read_simple_embed, substitute_atom.
      * intros y Hy. reflexivity.
Qed.

Fixpoint atoms_of (s : term) : list nat :=
  match s with
  | atom x => [x]
  | arr u v => atoms_of u ++ atoms_of v
  end.

Definition close_simple (s : term) : poly_type :=
  fold_right poly_abs (simple_type s) (atoms_of s).

Lemma substitute_atoms_agree f g s :
  (forall x, In x (atoms_of s) -> f x = g x) ->
  substitute f s = substitute g s.
Proof.
  induction s as [x|u IHu v IHv]; simpl; intros H.
  - now rewrite H by auto.
  - rewrite IHu, IHv; try reflexivity; intros; apply H;
      apply in_or_app; auto.
Qed.

Fixpoint bind_values (f psi : valuation) (xs : list nat) : valuation :=
  match xs with
  | [] => f
  | x :: ys => bind_values (bind_value f x (psi x)) psi ys
  end.

Lemma bind_values_out f psi xs x :
  ~ In x xs -> bind_values f psi xs x = f x.
Proof.
  revert f. induction xs as [|z zs IH]; simpl; intros f H; [reflexivity|].
  rewrite IH by tauto. unfold bind_value.
  destruct (Nat.eqb z x) eqn:E; [apply Nat.eqb_eq in E; tauto|reflexivity].
Qed.

Lemma bind_values_in f psi xs x :
  In x xs -> bind_values f psi xs x = psi x.
Proof.
  revert f. induction xs as [|y ys IH]; simpl; intros f H; [contradiction|].
  destruct H as [->|H]; [|now apply IH].
  destruct (in_dec Nat.eq_dec x ys) as [Hin|Hout]; [now apply IH|].
  rewrite bind_values_out by exact Hout. unfold bind_value. now rewrite Nat.eqb_refl.
Qed.

Lemma opens_close f psi xs s :
  opens (length xs) f (fold_right poly_abs (simple_type s) xs)
    (substitute (bind_values f psi xs) s).
Proof.
  revert f. induction xs as [|x xs IH]; intros f; simpl.
  - constructor. apply read_simple_embed.
  - apply opens_binder with (u := psi x). apply IH.
Qed.

Lemma close_simple_instance Gamma M s psi :
  type_assignment Gamma M (close_simple s) ->
  type_assignment Gamma M (simple_type (substitute psi s)).
Proof.
  intros Htype.
  pose proof (opens_close atom psi (atoms_of s) s) as Hview.
  erewrite substitute_atoms_agree in Hview; [|apply bind_values_in].
  eapply opens_typable; eassumption.
Qed.

Lemma solution_supplies_instances s t0 t1 :
  LU2SemiU (s, t0, t1) ->
  exists phi,
    type_assignment [close_simple (substitute phi s)] (pure_var 0)
      (simple_type (substitute phi t0)) /\
    type_assignment [close_simple (substitute phi s)] (pure_var 0)
      (simple_type (substitute phi t1)).
Proof.
  intros (phi & psi0 & psi1 & H0 & H1).
  exists phi. split.
  - rewrite <- H0. apply close_simple_instance, type_assignment_var. reflexivity.
  - rewrite <- H1. apply close_simple_instance, type_assignment_var. reflexivity.
Qed.

Definition related_values env (f g : valuation) : Prop :=
  forall x y, same_var env x y = true -> f x = g y.

Lemma related_values_binder env f g x y u :
  related_values env f g ->
  related_values ((x, y) :: env) (bind_value f x u) (bind_value g y u).
Proof.
  intros H a b Hvar. simpl in Hvar. unfold bind_value.
  destruct (Nat.eqb a x) eqn:Ea, (Nat.eqb b y) eqn:Eb;
    rewrite (Nat.eqb_sym x a), (Nat.eqb_sym y b), Ea, Eb;
    try discriminate; [reflexivity|now apply H].
Qed.

Lemma read_simple_alpha p q env f g :
  alpha_at env p q = true ->
  related_values env f g ->
  read_simple f p = read_simple g q.
Proof.
  revert q env f g. induction p; intros q env f g Halpha Hrel;
    destruct q; simpl in *; try discriminate; try reflexivity.
  - f_equal. now apply Hrel.
  - apply Bool.andb_true_iff in Halpha as [H1 H2].
    now rewrite (IHp1 _ _ f g H1 Hrel), (IHp2 _ _ f g H2 Hrel).
Qed.

Lemma opens_alpha n f p a :
  opens n f p a ->
  forall q env g, alpha_at env p q = true -> related_values env f g ->
    opens n g q a.
Proof.
  intros H. induction H as [f p a Hread|n f x u p a Hopen IH];
    intros q env g Halpha Hrel.
  - constructor. now rewrite <- (read_simple_alpha _ _ _ _ _ Halpha Hrel).
  - destruct q; simpl in Halpha; try discriminate.
    apply opens_binder with (u := u).
    eapply IH; [exact Halpha|now apply related_values_binder].
Qed.

Lemma read_simple_subst_inv f g env next x u w p a :
  (forall b, read_simple f u = Some b -> w = b) ->
  substitution_agrees f g env x w p ->
  read_simple f (subst_at env next x u p) = Some a ->
  read_simple g p = Some a.
Proof.
  intros Hu. unfold substitution_agrees.
  revert a. induction p; simpl; intros a Hagree Hread.
  - rewrite Hagree by lia.
    destruct (resolve x0 env), (Nat.eqb x x0); simpl in *; try assumption.
    now rewrite (Hu _ Hread).
  - destruct (read_simple f (subst_at env next x u p1)) as [r|] eqn:Hr,
      (read_simple f (subst_at env next x u p2)) as [s|] eqn:Hs;
      try discriminate.
    injection Hread as <-.
    assert (Er : read_simple g p1 = Some r) by
      (apply IHp1; [intros; apply Hagree; lia|reflexivity]).
    assert (Es : read_simple g p2 = Some s) by
      (apply IHp2; [intros; apply Hagree; lia|reflexivity]).
    now rewrite Er, Es.
  - discriminate.
Qed.

Definition instantiation_value (f : valuation) (u : poly_type) (a : term) : term :=
  match read_simple f u with Some w => w | None => a end.

Lemma opens_mono_value n f p a w :
  opens n f p a -> read_simple f p = Some w -> a = w.
Proof.
  intros H. destruct H; simpl; congruence.
Qed.

Lemma opens_subst_inv p :
  forall n f g env next x u a,
    fresh_bound p <= next ->
    fresh_bound u <= next ->
    Forall (fun entry => snd entry < next) env ->
    substitution_agrees f g env x (instantiation_value f u a) p ->
    opens n f (subst_at env next x u p) a ->
    exists m, opens m g p a.
Proof.
  induction p as [y|p IHp q IHq|y p IH];
    intros n f g env next x u a Hp Hu Henv Hagree Hview.
  - specialize (Hagree y ltac:(simpl; lia)).
    simpl in Hview.
    exists 0. apply opens_body. simpl. rewrite Hagree.
    destruct (resolve y env) as [z|], (Nat.eqb x y);
      try (f_equal; symmetry; eapply opens_mono_value; [exact Hview|reflexivity]).
    unfold instantiation_value.
    destruct (read_simple f u) as [w|] eqn:Hw; [|reflexivity].
    f_equal. symmetry. eapply opens_mono_value; eassumption.
  - simpl in Hview. inversion Hview as [? ? ? Hread|]; subst.
    exists 0. constructor.
    eapply read_simple_subst_inv with (w := instantiation_value f u a);
      try eassumption.
    intros b Hb. now unfold instantiation_value; rewrite Hb.
  - simpl in Hview.
    inversion Hview as [? ? ? Hread|n' ? ? v ? ? Hinner]; subst; try discriminate.
    change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    assert (Hpn : fresh_bound p <= next) by
      (eapply Nat.le_trans; [apply Nat.le_max_r|exact Hp]).
    edestruct IH with (f := bind_value f next v) (g := bind_value g y v)
      (env := (y, next) :: env) as [m Hbody]; try exact Hinner; try lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv].
      simpl. intros entry Hentry. lia.
    + unfold instantiation_value.
      rewrite (read_simple_agree (bind_value f next v) f u).
      * now apply substitution_agrees_binder.
      * intros z Hz. unfold bind_value.
        destruct (Nat.eqb next z) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity].
    + exists (S m). now apply opens_binder with (u := v).
Qed.

Lemma opens_inst_inv n f x u p a :
  opens n f (inst x u p) a ->
  exists m, opens m f (poly_abs x p) a.
Proof.
  unfold inst. intros H.
  edestruct (opens_subst_inv p) with (g := bind_value f x (instantiation_value f u a))
    as [m Hbody]; try exact H.
  - apply Nat.le_max_r.
  - apply Nat.le_max_l.
  - constructor.
  - intros y Hy. reflexivity.
  - exists (S m). now apply opens_binder with (u := instantiation_value f u a).
Qed.

Definition flip_pairs (env : list (nat * nat)) :=
  map (fun e => (snd e, fst e)) env.

Lemma same_var_flip env x y :
  same_var env x y = same_var (flip_pairs env) y x.
Proof.
  induction env as [|[l r] env IH]; simpl; [apply Nat.eqb_sym|].
  destruct (Nat.eqb x l), (Nat.eqb y r); simpl; assumption || reflexivity.
Qed.

Lemma alpha_at_flip env p q :
  alpha_at env p q = alpha_at (flip_pairs env) q p.
Proof.
  revert env q. induction p as [x|u IHu v IHv|x p IH];
    destruct q as [y|c d|y q]; intros; simpl; try reflexivity.
  - apply same_var_flip.
  - now rewrite IHu, IHv.
  - exact (IH ((x, y) :: env) q).
Qed.

Lemma alpha_symmetric p q : alpha p q -> alpha q p.
Proof.
  unfold alpha. now rewrite (alpha_at_flip [] p q).
Qed.

Lemma lookup_view Gamma M p :
  type_assignment Gamma M p ->
  forall x source n f a,
    M = pure_var x -> nth_error Gamma x = Some source ->
    opens n f p a -> exists m g, opens m g source a.
Proof.
  intros H.
  induction H as
    [ Gamma k p Hlookup
    | Gamma F A q p HF IHF HA IHA
    | Gamma N q p HN IHN
    | Gamma M s p HM IH Halpha
    | Gamma M y s u HM IH
    | Gamma M s y Hfree HM IH ];
    intros x source n f a E Hsource Hview; try discriminate.
  - injection E as ->. rewrite Hsource in Hlookup. injection Hlookup as ->.
    now exists n, f.
  - apply IH with (x := x) (n := n) (f := f); try assumption.
    eapply opens_alpha with (env := []); [exact Hview|now apply alpha_symmetric|].
    intros l r Hlr. simpl in Hlr. now apply Nat.eqb_eq in Hlr as ->.
  - destruct (opens_inst_inv _ _ _ _ _ _ Hview) as [m Hm].
    now apply IH with (x := x) (n := m) (f := f).
  - inversion Hview as [? ? ? Hread|m ? ? w ? ? Hm]; subst; try discriminate.
    now apply IH with (x := x) (n := m) (f := bind_value f y w).
Qed.

Lemma open_closed_simple s xs n f a :
  opens n f (fold_right poly_abs (simple_type s) xs) a ->
  exists psi, substitute psi s = a.
Proof.
  revert n f. induction xs as [|x xs IH]; simpl; intros n f H.
  - assert (Hmono : forall n f p a, opens n f p a ->
        forall s, p = simple_type s -> substitute f s = a).
    { intros m g p b Hop. destruct Hop as [g p b Hr|m g y w p b Hb].
      - intros t ->. now rewrite read_simple_embed in Hr; injection Hr.
      - intros t E. destruct t; discriminate. }
    exists f. exact (Hmono _ _ _ _ H s eq_refl).
  - inversion H as [? ? ? Hread|m ? ? w ? ? Hbody]; subst; try discriminate.
    exact (IH _ _ Hbody).
Qed.

Lemma lookup_simple_instance s t :
  type_assignment [close_simple s] (pure_var 0) (simple_type t) ->
  exists psi, substitute psi s = t.
Proof.
  intros H.
  assert (Ht : opens 0 atom (simple_type t) t).
  { constructor. now rewrite read_simple_embed, substitute_atom. }
  destruct (lookup_view _ _ _ H 0 (close_simple s) 0 atom t
    eq_refl eq_refl Ht) as [n [f Hf]].
  now apply open_closed_simple in Hf.
Qed.

Lemma solutions_as_lookup_instances s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists phi,
    type_assignment [close_simple (substitute phi s)] (pure_var 0)
      (simple_type (substitute phi t0)) /\
    type_assignment [close_simple (substitute phi s)] (pure_var 0)
      (simple_type (substitute phi t1)).
Proof.
  split; [apply solution_supplies_instances|].
  intros (phi & H0 & H1).
  destruct (lookup_simple_instance _ _ H0) as [psi0 E0].
  destruct (lookup_simple_instance _ _ H1) as [psi1 E1].
  now exists phi, psi0, psi1.
Qed.

(* A variable with a simple context entry can gain only vacuous quantifiers. *)
Inductive vacuous_prefix (body : poly_type) : poly_type -> Prop :=
| vacuous_body : vacuous_prefix body body
| vacuous_binder x p :
    free x body = false ->
    vacuous_prefix body p ->
    vacuous_prefix body (poly_abs x p).

Lemma unbound_same_var env x y :
  Forall (fun entry => fst entry <> x) env ->
  same_var env x y = true ->
  y = x /\ Forall (fun entry => snd entry <> x) env.
Proof.
  intros H. induction H as [|[a b] env Ha Henv IH]; simpl.
  - intros E. apply Nat.eqb_eq in E. split; [congruence|constructor].
  - simpl in Ha.
    assert (E : Nat.eqb x a = false) by (apply Nat.eqb_neq; congruence).
    rewrite E. destruct (Nat.eqb y b) eqn:Eb; [discriminate|].
    intros Hvar. destruct (IH Hvar) as [-> Hright].
    split; [reflexivity|constructor; [simpl; apply Nat.eqb_neq in Eb; congruence|exact Hright]].
Qed.

Lemma simple_alpha_vacuous s p env :
  Forall (fun entry => free (fst entry) (simple_type s) = false) env ->
  alpha_at env (simple_type s) p = true ->
  p = simple_type s /\
  Forall (fun entry => free (snd entry) (simple_type s) = false) env.
Proof.
  revert p. induction s as [x|s IHs t IHt]; intros p Hleft Halpha;
    destruct p; simpl in Halpha; try discriminate.
  - assert (Hleft' : Forall (fun entry => fst entry <> x) env).
    { eapply Forall_impl; [|exact Hleft].
      simpl. intros entry E. now apply Nat.eqb_neq in E. }
    destruct (unbound_same_var _ _ _ Hleft' Halpha) as [-> Hright].
    split; [reflexivity|].
    eapply Forall_impl; [|exact Hright].
    simpl. intros entry E. now apply Nat.eqb_neq.
  - apply Bool.andb_true_iff in Halpha as [Ha Hb].
    assert (Hs : Forall (fun entry => free (fst entry) (simple_type s) = false) env).
    { eapply Forall_impl; [|exact Hleft].
      simpl. intros entry H. now apply Bool.orb_false_iff in H as [? ?]. }
    assert (Ht : Forall (fun entry => free (fst entry) (simple_type t) = false) env).
    { eapply Forall_impl; [|exact Hleft].
      simpl. intros entry H. now apply Bool.orb_false_iff in H as [? ?]. }
    destruct (IHs _ Hs Ha) as [-> Hrs].
    destruct (IHt _ Ht Hb) as [-> Hrt].
    split; [reflexivity|].
    apply Forall_forall. intros entry Hentry. simpl.
    rewrite (proj1 (Forall_forall _ _) Hrs _ Hentry),
      (proj1 (Forall_forall _ _) Hrt _ Hentry).
    reflexivity.
Qed.

Lemma vacuous_alpha s p :
  vacuous_prefix (simple_type s) p ->
  forall q env,
    Forall (fun entry => free (fst entry) (simple_type s) = false) env ->
    alpha_at env p q = true ->
    vacuous_prefix (simple_type s) q /\
    Forall (fun entry => free (snd entry) (simple_type s) = false) env.
Proof.
  intros H. induction H as [|x p Hfree Hprefix IH];
    intros q env Hleft Halpha.
  - destruct (simple_alpha_vacuous _ _ _ Hleft Halpha) as [-> Hright].
    split; [constructor|exact Hright].
  - destruct q as [y|u v|y q]; simpl in Halpha; try discriminate.
    assert (Hleft' :
      Forall (fun entry => free (fst entry) (simple_type s) = false) ((x,y) :: env)).
    { constructor; [exact Hfree|exact Hleft]. }
    destruct (IH _ _ Hleft' Halpha) as [Hq Hright].
    inversion Hright as [|entry env' Hy Hr]; subst.
    split; [now apply vacuous_binder|exact Hr].
Qed.

Lemma simple_subst_vacuous s env next x u :
  free x (simple_type s) = false ->
  Forall (fun entry => free (fst entry) (simple_type s) = false) env ->
  subst_at env next x u (simple_type s) = simple_type s.
Proof.
  induction s as [y|s IHs t IHt]; simpl; intros Hfree Henv.
  - assert (Hnone : resolve y env = None).
    { induction Henv as [|[a b] env Ha Henv IH]; simpl; [reflexivity|].
      simpl in Ha. rewrite Nat.eqb_sym, Ha. exact IH. }
    now rewrite Hnone, Hfree.
  - apply Bool.orb_false_iff in Hfree as [Hs Ht].
    assert (Henvs : Forall (fun e => free (fst e) (simple_type s) = false) env).
    { eapply Forall_impl; [|exact Henv]. simpl. intros e H.
      now apply Bool.orb_false_iff in H as [? ?]. }
    assert (Henvt : Forall (fun e => free (fst e) (simple_type t) = false) env).
    { eapply Forall_impl; [|exact Henv]. simpl. intros e H.
      now apply Bool.orb_false_iff in H as [? ?]. }
    now rewrite (IHs Hs Henvs), (IHt Ht Henvt).
Qed.

Lemma absent_above_bound x p :
  fresh_bound p <= x -> free x p = false.
Proof.
  induction p as [y|u IHu v IHv|y p IH]; intros H.
  - simpl in *. apply Nat.eqb_neq. lia.
  - simpl. rewrite IHu, IHv; try reflexivity; simpl in H; lia.
  - change (Nat.max (S y) (fresh_bound p) <= x) in H.
    simpl. rewrite IH by lia. now destruct (Nat.eqb x y).
Qed.

Lemma vacuous_subst s p :
  vacuous_prefix (simple_type s) p ->
  forall env next x u,
    fresh_bound (simple_type s) <= next ->
    free x (simple_type s) = false ->
    Forall (fun entry => free (fst entry) (simple_type s) = false) env ->
    vacuous_prefix (simple_type s) (subst_at env next x u p).
Proof.
  intros H. induction H as [|y p Hy Hprefix IH];
    intros env next x u Hnext Hfree Henv.
  - rewrite simple_subst_vacuous by assumption. constructor.
  - simpl. apply vacuous_binder; [now apply absent_above_bound|].
    apply IH; [lia|assumption|now constructor].
Qed.

Lemma vacuous_prefix_bound s p :
  vacuous_prefix s p -> fresh_bound s <= fresh_bound p.
Proof.
  intros H. induction H; [reflexivity|].
  change (fresh_bound s <= Nat.max (S x) (fresh_bound p)). lia.
Qed.

Lemma lookup_vacuous Gamma M p :
  type_assignment Gamma M p ->
  forall x s,
    M = pure_var x -> nth_error Gamma x = Some (simple_type s) ->
    vacuous_prefix (simple_type s) p.
Proof.
  intros H.
  induction H as
    [ Gamma k p Hlookup
    | Gamma F A q p HF IHF HA IHA
    | Gamma N q p HN IHN
    | Gamma M q p HM IH Halpha
    | Gamma M y p u HM IH
    | Gamma M p y Hfree HM IH ];
    intros x s E Hsource; try discriminate.
  - injection E as ->. rewrite Hsource in Hlookup. injection Hlookup as ->.
    constructor.
  - exact (proj1 (vacuous_alpha s _ (IH _ _ E Hsource) p []
      (Forall_nil _) Halpha)).
  - specialize (IH _ _ E Hsource).
    assert (Hprefix : vacuous_prefix (simple_type s) p /\ free y (simple_type s) = false).
    { inversion IH; subst.
      - destruct s; discriminate.
      - auto. }
    destruct Hprefix as [Hp Hy].
    unfold inst. apply vacuous_subst; try assumption; [|constructor].
    pose proof (vacuous_prefix_bound _ _ Hp). lia.
  - apply vacuous_binder; [|now apply IH with (x := x)].
    apply (proj1 (Forall_forall _ _) Hfree).
    now apply nth_error_In in Hsource.
Qed.

Lemma lookup_simple_arrow Gamma x a b p q :
  nth_error Gamma x = Some (simple_type (arr a b)) ->
  type_assignment Gamma (pure_var x) (poly_arr p q) ->
  p = simple_type a /\ q = simple_type b.
Proof.
  intros Hlookup Htype.
  pose proof (lookup_vacuous _ _ _ Htype x (arr a b) eq_refl Hlookup) as H.
  inversion H; subst; split; reflexivity.
Qed.

Lemma application_types Gamma M p :
  type_assignment Gamma M p ->
  forall F A, M = pure_app F A ->
  exists s t, type_assignment Gamma F (poly_arr s t) /\ type_assignment Gamma A s.
Proof.
  intros H. induction H; intros F A E; try discriminate; eauto.
  injection E as <- <-. eauto.
Qed.

Definition lookup_test :=
  pure_app (pure_app (pure_var 0) (pure_var 2))
           (pure_app (pure_var 1) (pure_var 2)).

Definition test_environment s t0 t1 phi : environment :=
  [simple_type (arr (substitute phi t0) (arr (atom 0) (atom 0)));
   simple_type (arr (substitute phi t1) (atom 0));
   close_simple (substitute phi s)].

Lemma solutions_as_constrained_typability s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists phi p, type_assignment (test_environment s t0 t1 phi) lookup_test p.
Proof.
  split.
  - intros (phi & psi0 & psi1 & E0 & E1).
    exists phi, (poly_var 0).
    assert (H0 : type_assignment (test_environment s t0 t1 phi)
        (pure_var 2) (simple_type (substitute phi t0))).
    { rewrite <- E0. apply close_simple_instance, type_assignment_var. reflexivity. }
    assert (H1 : type_assignment (test_environment s t0 t1 phi)
        (pure_var 2) (simple_type (substitute phi t1))).
    { rewrite <- E1. apply close_simple_instance, type_assignment_var. reflexivity. }
    eapply (@type_assignment_app _ _ _ (poly_var 0)).
    + eapply type_assignment_app; [|exact H0]. apply type_assignment_var. reflexivity.
    + eapply type_assignment_app; [|exact H1]. apply type_assignment_var. reflexivity.
  - intros (phi & p & H).
    unfold lookup_test in H.
    destruct (application_types _ _ _ H _ _ eq_refl) as [u [v [H0 H1]]].
    destruct (application_types _ _ _ H0 _ _ eq_refl) as [a [b [F0 A0]]].
    destruct (application_types _ _ _ H1 _ _ eq_refl) as [c [d [F1 A1]]].
    destruct (lookup_simple_arrow (test_environment s t0 t1 phi) 0
      (substitute phi t0) (arr (atom 0) (atom 0)) _ _ eq_refl F0) as [-> _].
    destruct (lookup_simple_arrow (test_environment s t0 t1 phi) 1
      (substitute phi t1) (atom 0) _ _ eq_refl F1) as [-> _].
    destruct (lookup_view _ _ _ A0 2 (close_simple (substitute phi s)) 0 atom
      (substitute phi t0) eq_refl eq_refl) as [n0 [f0 Q0]].
    { constructor. now rewrite read_simple_embed, substitute_atom. }
    destruct (lookup_view _ _ _ A1 2 (close_simple (substitute phi s)) 0 atom
      (substitute phi t1) eq_refl eq_refl) as [n1 [f1 Q1]].
    { constructor. now rewrite read_simple_embed, substitute_atom. }
    apply open_closed_simple in Q0 as [psi0 E0].
    apply open_closed_simple in Q1 as [psi1 E1].
    now exists phi, psi0, psi1.
Qed.

(* The free variables of an unrestricted typing can all be assigned bottom.
   Types of variables bound inside the term are preserved. *)
Definition bottom_type := poly_abs 0 (poly_var 0).

Lemma bottom_lookup Gamma x p :
  nth_error Gamma x = Some bottom_type ->
  type_assignment Gamma (pure_var x) p.
Proof.
  intros H.
  change (type_assignment Gamma (pure_var x) (inst 0 p (poly_var 0))).
  exact (@type_assignment_inst Gamma (pure_var x) 0 (poly_var 0) p
    (type_assignment_var H)).
Qed.

Lemma replace_free_context Gamma M p :
  type_assignment Gamma M p ->
  forall before after, Gamma = before ++ after ->
    type_assignment (before ++ repeat bottom_type (length after)) M p.
Proof.
  intros H.
  induction H as
    [Gamma x p Hx
    |Gamma M N s p HM IHM HN IHN
    |Gamma M s p HM IH
    |Gamma M s p HM IH Hal
    |Gamma M x s t HM IH
    |Gamma M s x Hfree HM IH];
    intros before after E; subst Gamma.
  - destruct (Nat.lt_ge_cases x (length before)) as [Hbefore|Hafter].
    + apply type_assignment_var.
      rewrite nth_error_app1 in Hx |- * by exact Hbefore. exact Hx.
    + apply bottom_lookup.
      rewrite nth_error_app2 in Hx |- * by exact Hafter.
      apply nth_error_repeat. apply nth_error_Some. rewrite Hx. discriminate.
  - eapply type_assignment_app; [apply IHM|apply IHN]; reflexivity.
  - apply type_assignment_abs.
    change (type_assignment ((s :: before) ++ repeat bottom_type (length after)) M p).
    apply IH. reflexivity.
  - eapply type_assignment_alpha; [apply IH; reflexivity|exact Hal].
  - apply (@type_assignment_inst _ _ x s t). apply IH. reflexivity.
  - apply type_assignment_gen.
    + apply Forall_app in Hfree as [Hbefore _].
      apply Forall_app. split; [exact Hbefore|].
      apply Forall_forall. intros a Ha.
      apply repeat_spec in Ha. subst a.
      unfold bottom_type. simpl. now destruct (Nat.eqb x 0).
    + apply IH. reflexivity.
Qed.

Fixpoint free_context_size (M : pure_term) : nat :=
  match M with
  | pure_var x => S x
  | pure_app F A => Nat.max (free_context_size F) (free_context_size A)
  | pure_abs N => Nat.pred (free_context_size N)
  end.

Lemma typing_context_size Gamma M p :
  type_assignment Gamma M p -> free_context_size M <= length Gamma.
Proof.
  intros H. induction H; simpl in *; try lia.
  assert (x < length Gamma) by (apply nth_error_Some; rewrite H; discriminate).
  lia.
Qed.

Lemma restrict_context Gamma M p :
  type_assignment Gamma M p ->
  forall n, free_context_size M <= n ->
    type_assignment (firstn n Gamma) M p.
Proof.
  intros H.
  induction H as
    [Gamma x p Hx
    |Gamma M N s p HM IHM HN IHN
    |Gamma M s p HM IH
    |Gamma M s p HM IH Hal
    |Gamma M x s t HM IH
    |Gamma M s x Hfree HM IH]; intros n Hn.
  - apply type_assignment_var.
    rewrite nth_error_firstn. simpl in Hn.
    assert (E : Nat.ltb x n = true) by (apply Nat.ltb_lt; lia).
    now rewrite E.
  - simpl in Hn. eapply type_assignment_app; [apply IHM|apply IHN]; lia.
  - apply type_assignment_abs.
    change (type_assignment (firstn (S n) (s :: Gamma)) M p).
    apply IH. simpl in Hn. lia.
  - eapply type_assignment_alpha; [now apply IH|exact Hal].
  - apply (@type_assignment_inst _ _ x s t). now apply IH.
  - apply type_assignment_gen.
    + rewrite <- (firstn_skipn n Gamma) in Hfree.
      now apply Forall_app in Hfree as [? _].
    + now apply IH.
Qed.

Lemma typability_uniform_context M :
  SysF_TYP M <->
  exists p, type_assignment (repeat bottom_type (free_context_size M)) M p.
Proof.
  split.
  - intros (Gamma & p & Htype). exists p.
    pose proof (restrict_context _ _ _ Htype _ (Nat.le_refl _)) as Hcut.
    pose proof (replace_free_context _ _ _ Hcut [] _ eq_refl) as Hbottom.
    simpl in Hbottom.
    rewrite length_firstn, Nat.min_l in Hbottom;
      [exact Hbottom|now apply typing_context_size in Htype].
  - intros (p & Htype). now exists (repeat bottom_type (free_context_size M)), p.
Qed.

Fixpoint close_free_variables (n : nat) (M : pure_term) : pure_term :=
  match n with
  | 0 => M
  | S k => close_free_variables k (pure_abs M)
  end.

Lemma close_free_variables_typed n Gamma M p :
  type_assignment (repeat bottom_type n ++ Gamma) M p ->
  exists q, type_assignment Gamma (close_free_variables n M) q.
Proof.
  revert Gamma M p. induction n as [|n IH]; simpl; intros Gamma M p H.
  - now exists p.
  - exact (IH _ _ _ (type_assignment_abs H)).
Qed.

Lemma abstraction_has_body Gamma N p :
  type_assignment Gamma N p ->
  forall M, N = pure_abs M ->
    exists s t, type_assignment (s :: Gamma) M t.
Proof.
  intros H. induction H; intros B E; try discriminate; eauto.
  injection E as <-. eauto.
Qed.

Lemma typability_close_inverse n M :
  SysF_TYP (close_free_variables n M) -> SysF_TYP M.
Proof.
  revert M. induction n as [|n IH]; simpl; intros M H; [exact H|].
  destruct (IH (pure_abs M) H) as (Gamma & p & Habs).
  destruct (abstraction_has_body _ _ _ Habs M eq_refl) as (s & t & Hbody).
  now exists (s :: Gamma), t.
Qed.

Lemma typability_as_closed_typability M :
  SysF_TYP M <->
  exists p, type_assignment [] (close_free_variables (free_context_size M) M) p.
Proof.
  split.
  - rewrite typability_uniform_context. intros (p & Htype).
    apply (close_free_variables_typed (free_context_size M) [] M p).
    now rewrite app_nil_r.
  - intros (p & Htype).
    apply (typability_close_inverse (free_context_size M) M).
    now exists [], p.
Qed.

(* Erase quantifiers inside arrow fields and retain the choices made when
   opening a quantifier at the head of a type. Atom 0 marks erased binders. *)
Fixpoint erase_type (f : valuation) (p : poly_type) : term :=
  match p with
  | poly_var x => f x
  | poly_arr a b => arr (erase_type f a) (erase_type f b)
  | poly_abs x b => erase_type (bind_value f x (atom 0)) b
  end.

Lemma erase_type_agree f g p :
  (forall x, free x p = true -> f x = g x) ->
  erase_type f p = erase_type g p.
Proof.
  revert f g. induction p; simpl; intros f g H.
  - apply H. apply Nat.eqb_refl.
  - f_equal.
    + apply IHp1. intros y Hy. apply H. now rewrite Hy.
    + apply IHp2. intros y Hy. apply H. rewrite Hy. now destruct (free y p1).
  - apply IHp. intros y Hy. unfold bind_value.
    destruct (Nat.eqb x y) eqn:E; [reflexivity|].
    apply H. rewrite Nat.eqb_sym, E, Hy. reflexivity.
Qed.

Lemma free_below_bound x p : free x p = true -> x < fresh_bound p.
Proof.
  intros H. destruct (Nat.lt_ge_cases x (fresh_bound p)); [assumption|].
  now rewrite absent_above_bound in H.
Qed.

Lemma erase_type_alpha p q env f g :
  alpha_at env p q = true ->
  related_values env f g ->
  erase_type f p = erase_type g q.
Proof.
  revert q env f g. induction p; intros q env f g Halpha Hrel;
    destruct q; simpl in *; try discriminate.
  - now apply Hrel.
  - apply Bool.andb_true_iff in Halpha as [H1 H2].
    now rewrite (IHp1 _ _ f g H1 Hrel), (IHp2 _ _ f g H2 Hrel).
  - eapply IHp; [exact Halpha|now apply related_values_binder].
Qed.

Inductive type_view : valuation -> poly_type -> term -> Prop :=
| view_variable f x : type_view f (poly_var x) (f x)
| view_arrow f p q : type_view f (poly_arr p q)
    (arr (erase_type f p) (erase_type f q))
| view_forall f x p u a :
    type_view (bind_value f x u) p a -> type_view f (poly_abs x p) a.

Lemma erase_type_view f p : type_view f p (erase_type f p).
Proof.
  revert f. induction p; simpl; intros f.
  - constructor.
  - constructor.
  - apply view_forall with (u := atom 0). apply IHp.
Qed.

Lemma type_view_alpha f p a :
  type_view f p a ->
  forall q env g, alpha_at env p q = true -> related_values env f g ->
    type_view g q a.
Proof.
  intros H. induction H as [f x|f p q|f x p u a Hview IH];
    intros b env g Hal Hrel; destruct b; simpl in Hal; try discriminate.
  - rewrite (Hrel _ _ Hal). constructor.
  - apply Bool.andb_true_iff in Hal as [H1 H2].
    rewrite (erase_type_alpha _ _ _ _ _ H1 Hrel),
      (erase_type_alpha _ _ _ _ _ H2 Hrel).
    constructor.
  - apply view_forall with (u := u).
    eapply IH; [exact Hal|now apply related_values_binder].
Qed.

Lemma erase_type_subst p : forall f g env next x u,
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  substitution_agrees f g env x (erase_type f u) p ->
  erase_type f (subst_at env next x u p) = erase_type g p.
Proof.
  induction p as [y|p IHp q IHq|y p IH];
    intros f g env next x u Hp Hu Henv Hagree.
  - simpl. rewrite Hagree by (simpl; lia).
    now destruct (resolve y env), (Nat.eqb x y).
  - simpl in *. f_equal.
    + apply IHp; try assumption; try lia.
      intros z Hz. apply Hagree. simpl; lia.
    + apply IHq; try assumption; try lia.
      intros z Hz. apply Hagree. simpl; lia.
  - change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    simpl. apply IH.
    + lia.
    + lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. intros entry Hb. simpl in Hb. lia.
    + rewrite (erase_type_agree (bind_value f next (atom 0)) f u).
      * apply substitution_agrees_binder; assumption || lia.
      * intros z Hz. unfold bind_value.
        apply free_below_bound in Hz.
        destruct (Nat.eqb next z) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity].
Qed.

Fixpoint variable_head (p : poly_type) : bool :=
  match p with
  | poly_var _ => true
  | poly_arr _ _ => false
  | poly_abs _ q => variable_head q
  end.

Lemma type_view_subst_inv p : forall f g env next x u a,
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  substitution_agrees f g env x (if variable_head p then a else erase_type f u) p ->
  type_view f (subst_at env next x u p) a -> type_view g p a.
Proof.
  induction p as [y|p IHp q IHq|y p IH];
    intros f g env next x u a Hp Hu Henv Hagree Hview.
  - specialize (Hagree y ltac:(simpl; lia)). simpl in Hagree, Hview.
    destruct (resolve y env) as [b|].
    + inversion Hview; subst. rewrite <- Hagree. constructor.
    + destruct (Nat.eqb x y).
      * rewrite <- Hagree. constructor.
      * inversion Hview; subst. rewrite <- Hagree. constructor.
  - simpl in Hview. inversion Hview; subst.
    rewrite (erase_type_subst p f g env next x u),
      (erase_type_subst q f g env next x u);
      try constructor; try assumption; try (simpl in Hp; lia);
      unfold substitution_agrees in *; intros; apply Hagree; simpl; lia.
  - simpl in Hview. inversion Hview as [| |? ? ? v ? Hbody]; subst.
    change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    apply view_forall with (u := v).
    apply (IH (bind_value f next v) (bind_value g y v) ((y, next) :: env)
      (S next) x u a); [lia|lia| | |exact Hbody].
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. intros entry Hb. simpl in Hb. lia.
    + cbn [variable_head] in Hagree. destruct (variable_head p) eqn:Head.
      * eapply substitution_agrees_binder; try eassumption; lia.
      * rewrite (erase_type_agree (bind_value f next v) f u).
        -- eapply substitution_agrees_binder; try eassumption; lia.
        -- intros z Hz. unfold bind_value.
           apply free_below_bound in Hz.
           destruct (Nat.eqb next z) eqn:E;
             [apply Nat.eqb_eq in E; lia|reflexivity].
Qed.

Lemma type_view_inst_inv f x u p a :
  type_view f (inst x u p) a -> type_view f (poly_abs x p) a.
Proof.
  unfold inst. intros H.
  apply view_forall with (u := if variable_head p then a else erase_type f u).
  eapply type_view_subst_inv; [apply Nat.le_max_r|apply Nat.le_max_l|constructor| |exact H].
  intros y Hy. reflexivity.
Qed.

Definition agrees_on_context (f g : valuation) (Gamma : environment) : Prop :=
  forall x p, In p Gamma -> free x p = true -> f x = g x.

Lemma lookup_type_view Gamma M p :
  type_assignment Gamma M p ->
  forall x source f a,
    M = pure_var x -> nth_error Gamma x = Some source ->
    type_view f p a ->
    exists g, agrees_on_context f g Gamma /\ type_view g source a.
Proof.
  intros H.
  induction H as
    [Gamma k p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH];
    intros x source f a E Hsource Hview; try discriminate.
  - injection E as ->. rewrite Hsource in Hlookup. injection Hlookup as ->.
    exists f. split; [intros ? ? ? ?; reflexivity|assumption].
  - apply IH with (x := x); try assumption.
    eapply type_view_alpha with (env := []); [exact Hview|now apply alpha_symmetric|].
    intros l r Hlr. simpl in Hlr. now apply Nat.eqb_eq in Hlr as ->.
  - apply IH with (x := x); try assumption. now apply type_view_inst_inv in Hview.
  - inversion Hview as [| |? ? ? w ? Hb]; subst.
    destruct (IH _ _ _ _ eq_refl Hsource Hb) as [g [Hagree Hg]].
    exists g. split; [|exact Hg].
    intros z p Hp Hfp.
    rewrite <- (Hagree z p Hp Hfp). unfold bind_value.
    assert (Hneq : y <> z).
    { intros ->. pose proof (proj1 (Forall_forall _ _) Hfree p Hp).
      congruence. }
    apply Nat.eqb_neq in Hneq. now rewrite Hneq.
Qed.

Definition numbered_atoms : valuation := fun x => atom (S x).

Lemma erase_type_is_instance f p :
  exists psi, erase_type f p = substitute psi (erase_type numbered_atoms p).
Proof.
  exists (fun n => match n with 0 => atom 0 | S x => f x end).
  assert (H : forall p (f g psi : valuation),
      psi 0 = atom 0 -> (forall x, f x = substitute psi (g x)) ->
      erase_type f p = substitute psi (erase_type g p)).
  { clear f. intro p'. induction p' as [x|a IHa b IHb|x p' IH];
      simpl; intros f g psi H0 Hfg.
    - apply Hfg.
    - f_equal; [apply IHa|apply IHb]; assumption.
    - apply IH; [assumption|]. intros y. unfold bind_value.
      destruct (Nat.eqb x y); [simpl; congruence|apply Hfg]. }
  apply H; reflexivity.
Qed.

Fixpoint type_pattern (phi : nat -> poly_type) (s : term) : poly_type :=
  match s with
  | atom x => phi x
  | arr a b => poly_arr (type_pattern phi a) (type_pattern phi b)
  end.

Fixpoint type_names (p : poly_type) : list nat :=
  match p with
  | poly_var x => [x]
  | poly_arr a b => type_names a ++ type_names b
  | poly_abs _ a => type_names a
  end.

Definition close_type (p : poly_type) : poly_type :=
  fold_right poly_abs p (type_names p).

Lemma erase_type_pattern f phi s :
  erase_type f (type_pattern phi s) =
  substitute (fun x => erase_type f (phi x)) s.
Proof.
  induction s; simpl; [reflexivity|now rewrite IHs1, IHs2].
Qed.

Lemma view_closed_arrow f p q xs a :
  type_view f (fold_right poly_abs (poly_arr p q) xs) a ->
  exists g, a = erase_type g (poly_arr p q).
Proof.
  revert f. induction xs as [|x xs IH]; simpl; intros f H.
  - inversion H; subst. now exists f.
  - inversion H as [| |? ? ? v ? Hbody]; subst. exact (IH _ Hbody).
Qed.

Lemma lookup_erased_arrow Gamma x p q a b :
  nth_error Gamma x = Some (poly_arr p q) ->
  type_assignment Gamma (pure_var x) (poly_arr a b) ->
  erase_type numbered_atoms a = erase_type numbered_atoms p /\
  erase_type numbered_atoms b = erase_type numbered_atoms q.
Proof.
  intros Hlookup Htype.
  destruct (lookup_type_view _ _ _ Htype x _ numbered_atoms _
    eq_refl Hlookup (erase_type_view numbered_atoms (poly_arr a b)))
    as [g [Hagree Hview]].
  inversion Hview; subst.
  assert (E1 : erase_type g p = erase_type numbered_atoms p).
  { apply erase_type_agree. intros y Hy. symmetry.
    apply (Hagree y (poly_arr p q)); [now apply nth_error_In in Hlookup|].
    simpl. now rewrite Hy. }
  assert (E2 : erase_type g q = erase_type numbered_atoms q).
  { apply erase_type_agree. intros y Hy. symmetry.
    apply (Hagree y (poly_arr p q)); [now apply nth_error_In in Hlookup|].
    simpl. now rewrite Hy, Bool.orb_true_r. }
  now split.
Qed.

Definition poly_test_environment s t0 t1 phi : environment :=
  [poly_arr (type_pattern phi t0) (poly_arr (poly_var 0) (poly_var 0));
   poly_arr (type_pattern phi t1) (poly_var 0);
   close_type (type_pattern phi s)].

Lemma pattern_is_simple phi s :
  type_pattern (fun x => simple_type (phi x)) s = simple_type (substitute phi s).
Proof.
  induction s; simpl; [reflexivity|now rewrite IHs1, IHs2].
Qed.

Lemma simple_type_names s : type_names (simple_type s) = atoms_of s.
Proof.
  induction s; simpl; [reflexivity|now rewrite IHs1, IHs2].
Qed.


(* Self-application detects effective head polymorphism, even if the
   underlying type has quantifiers inside its arrow fields. *)
Definition has_no_head_binder (p : poly_type) : Prop :=
  match p with
  | poly_abs _ _ => False
  | _ => True
  end.

Lemma vacuous_prefix_free q p :
  vacuous_prefix q p -> forall x, free x p = free x q.
Proof.
  intros H. induction H as [|y p Hy Hprefix IH]; intros x; [reflexivity|].
  simpl. rewrite IH. destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. now rewrite Hy.
  - reflexivity.
Qed.

Lemma vacuous_prefix_view q p :
  vacuous_prefix q p -> has_no_head_binder q ->
  forall f a, type_view f p a -> a = erase_type f q.
Proof.
  intros H Hhead. induction H as [|x p Hfree Hprefix IH]; intros f a Hview.
  - destruct q; simpl in Hhead; [| |contradiction]; inversion Hview; reflexivity.
  - inversion Hview as [| |? ? ? u ? Hbody]; subst.
    rewrite (IH _ _ Hbody).
    apply erase_type_agree. intros y Hy.
    unfold bind_value. destruct (Nat.eqb x y) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst y. congruence.
Qed.

Lemma lookup_vacuous_view Gamma x source q p f a :
  nth_error Gamma x = Some source ->
  vacuous_prefix q source -> has_no_head_binder q ->
  type_assignment Gamma (pure_var x) p -> type_view f p a ->
  a = erase_type f q.
Proof.
  intros Hsource Hprefix Hhead Htype Hview.
  destruct (lookup_type_view _ _ _ Htype x source f a eq_refl Hsource Hview)
    as [g [Hagree Hg]].
  rewrite (vacuous_prefix_view _ _ Hprefix Hhead _ _ Hg).
  apply erase_type_agree. intros y Hy. symmetry.
  apply (Hagree y source).
  - now apply nth_error_In in Hsource.
  - now rewrite (vacuous_prefix_free _ _ Hprefix).
Qed.

Fixpoint effective_head_binder (p : poly_type) : bool :=
  match p with
  | poly_abs x q => orb (free x q) (effective_head_binder q)
  | _ => false
  end.

Lemma no_effective_binder_vacuous p :
  effective_head_binder p = false ->
  exists q, vacuous_prefix q p /\ has_no_head_binder q.
Proof.
  induction p as [x|a IHa b IHb|x p IH]; simpl; intros H.
  - exists (poly_var x). split; [constructor|exact I].
  - exists (poly_arr a b). split; [constructor|exact I].
  - apply Bool.orb_false_iff in H as [Hfree Hhead].
    destruct (IH Hhead) as [q [Hprefix Hq]].
    exists q. split; [|exact Hq].
    apply vacuous_binder; [|exact Hprefix].
    now rewrite <- (vacuous_prefix_free _ _ Hprefix).
Qed.

Lemma self_application_requires_head_polymorphism Gamma x p source :
  nth_error Gamma x = Some source ->
  type_assignment Gamma (pure_app (pure_var x) (pure_var x)) p ->
  effective_head_binder source = true.
Proof.
  intros Hsource Htype.
  destruct (effective_head_binder source) eqn:E; [reflexivity|].
  destruct (no_effective_binder_vacuous _ E) as [q [Hprefix Hhead]].
  destruct (application_types _ _ _ Htype _ _ eq_refl) as [s [t [Hfun Harg]]].
  pose proof (lookup_vacuous_view _ _ _ _ _ atom _
    Hsource Hprefix Hhead Hfun (erase_type_view atom (poly_arr s t))) as Efun.
  pose proof (lookup_vacuous_view _ _ _ _ _ atom _
    Hsource Hprefix Hhead Harg (erase_type_view atom s)) as Earg.
  rewrite <- Earg in Efun. simpl in Efun.
  assert (no_cycle : forall a b : term, arr a b <> a).
  { induction a; intros b Loop; [discriminate|].
    injection Loop as Eleft Eright. now apply (IHa1 a2). }
  exfalso. exact (no_cycle _ _ Efun).
Qed.

(* A head quantifier that changes only the output cannot justify self
   application. The input of the underlying function must also vary. *)
Fixpoint input_shape (p : poly_type) : poly_type :=
  match p with
  | poly_var x => poly_var x
  | poly_arr q _ => q
  | poly_abs _ q => input_shape q
  end.

Fixpoint input_has_bound_name (p : poly_type) : bool :=
  match p with
  | poly_abs x q => orb (free x (input_shape q)) (input_has_bound_name q)
  | _ => false
  end.

Lemma input_free_in_type p x :
  input_has_bound_name p = false ->
  free x (input_shape p) = true ->
  free x p = true.
Proof.
  induction p; simpl; intros H F.
  - exact F.
  - now rewrite F.
  - apply Bool.orb_false_iff in H as [Hname Htail].
    rewrite (IHp Htail F). destruct (Nat.eqb x x0) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst x. congruence.
Qed.

Lemma view_keeps_input p f a :
  input_has_bound_name p = false ->
  type_view f p a ->
  if variable_head p
  then a = erase_type f (input_shape p)
  else exists b, a = arr (erase_type f (input_shape p)) b.
Proof.
  intros Hshape Hview.
  induction Hview as [f x|f p q|f x p u a Hview IH]; simpl in *.
  - reflexivity.
  - now exists (erase_type f q).
  - apply Bool.orb_false_iff in Hshape as [Hname Htail].
    specialize (IH Htail).
    rewrite (erase_type_agree (bind_value f x u) f (input_shape p)) in IH.
    + exact IH.
    + intros z Hz. unfold bind_value. destruct (Nat.eqb x z) eqn:E; [|reflexivity].
      apply Nat.eqb_eq in E. subst z. congruence.
Qed.

Fixpoint type_arrows (p : poly_type) : nat :=
  match p with
  | poly_var _ => 0
  | poly_arr p q => S (type_arrows p + type_arrows q)
  | poly_abs _ p => type_arrows p
  end.

Fixpoint term_arrows (a : term) : nat :=
  match a with
  | atom _ => 0
  | arr s t => S (term_arrows s + term_arrows t)
  end.

Lemma erasure_arrow_lower_bound f p :
  type_arrows p <= term_arrows (erase_type f p).
Proof.
  revert f. induction p; simpl; intros f.
  - lia.
  - specialize (IHp1 f). specialize (IHp2 f). lia.
  - apply IHp.
Qed.

Lemma erasure_arrow_count p : term_arrows (erase_type atom p) = type_arrows p.
Proof.
  assert (H : forall p f, (forall x, term_arrows (f x) = 0) ->
    term_arrows (erase_type f p) = type_arrows p).
  { intro p'. induction p' as [x|a IHa b IHb|x p' IH]; simpl; intros f Hvar.
    - apply Hvar.
    - now rewrite IHa, IHb.
    - apply IH. intros y. unfold bind_value.
      destruct (Nat.eqb x y); [reflexivity|apply Hvar]. }
  now apply H.
Qed.

Lemma type_view_arrow_lower_bound f p a :
  type_view f p a -> type_arrows p <= term_arrows a.
Proof.
  intros H. induction H; simpl; try lia.
  pose proof (erasure_arrow_lower_bound f p).
  pose proof (erasure_arrow_lower_bound f q). lia.
Qed.

Lemma variable_head_input p :
  variable_head p = true -> exists x, input_shape p = poly_var x.
Proof.
  induction p; simpl; intros H; [eauto|discriminate|eauto].
Qed.

Lemma function_head_input p :
  variable_head p = false -> type_arrows (input_shape p) < type_arrows p.
Proof.
  induction p; simpl; intros H; [discriminate|lia|auto].
Qed.

Lemma self_application_requires_quantified_input Gamma x p source :
  nth_error Gamma x = Some source ->
  type_assignment Gamma (pure_app (pure_var x) (pure_var x)) p ->
  input_has_bound_name source = true.
Proof.
  intros Hsource Htype.
  destruct (input_has_bound_name source) eqn:E; [reflexivity|].
  exfalso.
  destruct (application_types _ _ _ Htype _ _ eq_refl) as [s [t [Hfun Harg]]].
  destruct (lookup_type_view _ _ _ Hfun x source atom _
    eq_refl Hsource (erase_type_view atom (poly_arr s t))) as [g [Hagree Hview]].
  pose proof (view_keeps_input _ _ _ E Hview) as Hin.
  assert (Einput : erase_type g (input_shape source) =
    erase_type atom (input_shape source)).
  { apply erase_type_agree. intros y Hy. symmetry.
    apply (Hagree y source); [now apply nth_error_In in Hsource|].
    now apply input_free_in_type. }
  rewrite Einput in Hin.
  destruct (variable_head source) eqn:Hhead.
  - destruct (variable_head_input _ Hhead) as [y Ey].
    rewrite Ey in Hin. discriminate.
  - destruct Hin as [b Hinput].
    change (arr (erase_type atom s) (erase_type atom t) =
      arr (erase_type atom (input_shape source)) b) in Hinput.
    injection Hinput as Es _.
    destruct (lookup_type_view _ _ _ Harg x source atom _
      eq_refl Hsource (erase_type_view atom s)) as [g' [_ Hview']].
    pose proof (type_view_arrow_lower_bound _ _ _ Hview') as Hsize.
    rewrite Es, erasure_arrow_count in Hsize.
    pose proof (function_head_input _ Hhead). lia.
Qed.

(* The observers in lookup_test may have head quantifiers in their output.
   Only the first-order view of each input must be fixed. *)
Definition stable_input (p : poly_type) (a : term) : Prop :=
  variable_head p = false /\ input_has_bound_name p = false /\
    erase_type numbered_atoms (input_shape p) = a.

Lemma lookup_stable_input Gamma x source a p q :
  nth_error Gamma x = Some source ->
  stable_input source a ->
  type_assignment Gamma (pure_var x) (poly_arr p q) ->
  erase_type numbered_atoms p = a.
Proof.
  intros Hsource (Hhead & Hnames & Hinput) Htype.
  destruct (lookup_type_view _ _ _ Htype x source numbered_atoms _
    eq_refl Hsource (erase_type_view numbered_atoms (poly_arr p q)))
    as [g [Hagree Hview]].
  pose proof (view_keeps_input _ _ _ Hnames Hview) as Hshape.
  rewrite Hhead in Hshape.
  destruct Hshape as [b Hshape].
  change (arr (erase_type numbered_atoms p) (erase_type numbered_atoms q) =
    arr (erase_type g (input_shape source)) b) in Hshape.
  injection Hshape as E _.
  rewrite E, <- Hinput.
  apply erase_type_agree. intros y Hy. symmetry.
  apply (Hagree y source).
  - now apply nth_error_In in Hsource.
  - now apply input_free_in_type.
Qed.

Lemma closed_pattern_instance s t phi f a :
  type_view f (close_type (type_pattern phi (arr s t))) a ->
  exists psi,
    substitute psi (substitute (fun i => erase_type numbered_atoms (phi i)) (arr s t)) = a.
Proof.
  unfold close_type. cbn [type_pattern].
  intros H. apply view_closed_arrow in H as [g E].
  destruct (erase_type_is_instance g (type_pattern phi (arr s t))) as [psi Hpsi].
  change (a = erase_type g (type_pattern phi (arr s t))) in E.
  rewrite Hpsi, erase_type_pattern in E.
  now exists psi.
Qed.

Lemma projected_lookup_sound s t0 t1 phi Gamma p q0 q1 source :
  nth_error Gamma 0 = Some q0 ->
  nth_error Gamma 1 = Some q1 ->
  nth_error Gamma 2 = Some source ->
  stable_input q0 (substitute phi t0) ->
  stable_input q1 (substitute phi t1) ->
  (forall f a, type_view f source a -> exists psi, substitute psi (substitute phi s) = a) ->
  type_assignment Gamma lookup_test p ->
  LU2SemiU (s, t0, t1).
Proof.
  intros L0 L1 Ls H0 H1 Hviews Htype.
  unfold lookup_test in Htype.
  destruct (application_types _ _ _ Htype _ _ eq_refl) as [u [v [M0 M1]]].
  destruct (application_types _ _ _ M0 _ _ eq_refl) as [a [b [F0 A0]]].
  destruct (application_types _ _ _ M1 _ _ eq_refl) as [c [d [F1 A1]]].
  pose proof (lookup_stable_input _ _ _ _ _ _ L0 H0 F0) as E0.
  pose proof (lookup_stable_input _ _ _ _ _ _ L1 H1 F1) as E1.
  destruct (lookup_type_view _ _ _ A0 2 source numbered_atoms _ eq_refl Ls
    (erase_type_view numbered_atoms a)) as [f0 [_ V0]].
  destruct (lookup_type_view _ _ _ A1 2 source numbered_atoms _ eq_refl Ls
    (erase_type_view numbered_atoms c)) as [f1 [_ V1]].
  rewrite E0 in V0. rewrite E1 in V1.
  destruct (Hviews _ _ V0) as [psi0 Q0].
  destruct (Hviews _ _ V1) as [psi1 Q1].
  now exists phi, psi0, psi1.
Qed.

Lemma solutions_as_polytype_constrained_typability s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists phi p, type_assignment (poly_test_environment s t0 t1 phi) lookup_test p.
Proof.
  split.
  - intros H.
    destruct (proj1 (solutions_as_constrained_typability s t0 t1) H)
      as (phi & p & Htype).
    exists (fun x => simple_type (phi x)), p.
    unfold poly_test_environment, close_type.
    repeat rewrite pattern_is_simple. rewrite simple_type_names.
    exact Htype.
  - intros (phi & p & H).
    destruct s as [x|s0 s1].
    { exists atom, (fun _ => t0), (fun _ => t1).
      simpl. now repeat rewrite substitute_atom. }
    apply (projected_lookup_sound (arr s0 s1) t0 t1
      (fun i => erase_type numbered_atoms (phi i))
      (poly_test_environment (arr s0 s1) t0 t1 phi) p
      (poly_arr (type_pattern phi t0) (poly_arr (poly_var 0) (poly_var 0)))
      (poly_arr (type_pattern phi t1) (poly_var 0))
      (close_type (type_pattern phi (arr s0 s1))));
      try reflexivity; try exact H.
    + unfold stable_input. simpl. repeat split.
      apply erase_type_pattern.
    + unfold stable_input. simpl. repeat split.
      apply erase_type_pattern.
    + exact (closed_pattern_instance s0 s1 phi).
Qed.

(* Follow the domain at every arrow, recording the depth of the binder
   that owns the final variable, or its name when it is free. *)
Definition left_name := (nat + nat)%type.

Definition bind_left (f : nat -> left_name) (x depth : nat) : nat -> left_name :=
  fun y => if Nat.eqb x y then inl depth else f y.

Fixpoint left_path (f : nat -> left_name) (depth : nat) (p : poly_type)
    : nat * left_name :=
  match p with
  | poly_var x => (depth, f x)
  | poly_arr a _ => left_path f (S depth) a
  | poly_abs x a => left_path (bind_left f x depth) depth a
  end.

Definition left_profile := left_path inr 0.

Lemma left_path_agree f g depth p :
  (forall x, f x = g x) -> left_path f depth p = left_path g depth p.
Proof.
  revert f g depth. induction p; simpl; intros f g depth H.
  - now rewrite H.
  - now apply IHp1.
  - apply IHp. intros z. unfold bind_left.
    destruct (Nat.eqb x z); [reflexivity|apply H].
Qed.

Lemma left_path_alpha p q env f g depth :
  alpha_at env p q = true ->
  (forall x y, same_var env x y = true -> f x = g y) ->
  left_path f depth p = left_path g depth q.
Proof.
  revert q env f g depth. induction p; intros q env f g depth Halpha Hrel;
    destruct q; simpl in *; try discriminate.
  - now rewrite (Hrel _ _ Halpha).
  - apply Bool.andb_true_iff in Halpha as [Ha Hb].
    exact (IHp1 _ env f g (S depth) Ha Hrel).
  - apply (IHp _ ((x, x0) :: env)); [exact Halpha|].
    intros x' y' Eq. simpl in Eq. unfold bind_left.
    rewrite (Nat.eqb_sym x x'), (Nat.eqb_sym x0 y').
    destruct (Nat.eqb x' x), (Nat.eqb y' x0);
      try discriminate; [reflexivity|now apply Hrel].
Qed.

Lemma left_profile_alpha p q :
  alpha p q -> left_profile p = left_profile q.
Proof.
  intros H. unfold left_profile.
  eapply left_path_alpha with (env := []); [exact H|].
  intros x y E. simpl in E. now apply Nat.eqb_eq in E as ->.
Qed.

Definition map_left_name (f : nat -> left_name) (k : left_name) : left_name :=
  match k with inl d => inl d | inr x => f x end.

Lemma left_path_map p f g depth :
  left_path (fun x => map_left_name f (g x)) depth p =
  (fst (left_path g depth p), map_left_name f (snd (left_path g depth p))).
Proof.
  revert f g depth. induction p; simpl; intros f g depth.
  - reflexivity.
  - apply IHp1.
  - rewrite <- IHp. apply left_path_agree. intros y. unfold bind_left.
    now destruct (Nat.eqb x y).
Qed.

Lemma left_profile_gen p x :
  left_profile (poly_abs x p) =
  (fst (left_profile p), map_left_name (bind_left inr x 0) (snd (left_profile p))).
Proof.
  unfold left_profile. simpl.
  exact (left_path_map p (bind_left inr x 0) inr 0).
Qed.

Lemma left_path_free p depth x :
  snd (left_path inr depth p) = inr x -> free x p = true.
Proof.
  revert depth. induction p; simpl; intros depth H.
  - injection H as <-. apply Nat.eqb_refl.
  - now rewrite (IHp1 _ H).
  - change (snd (left_path (fun z => map_left_name (bind_left inr x0 depth) (inr z))
      depth p) = inr x) in H.
    rewrite left_path_map in H. simpl in H.
    destruct (snd (left_path inr depth p)) as [d|y] eqn:Ey; [discriminate|].
    cbn [map_left_name] in H. unfold bind_left in H.
    destruct (Nat.eqb x0 y) eqn:E; [discriminate|].
    injection H as <-. rewrite Nat.eqb_sym, E, (IHp _ Ey). reflexivity.
Qed.

Lemma left_subst_preserved p f g env next x u depth excluded :
  fresh_bound p <= next ->
  Forall (fun entry => snd entry < next) env ->
  (forall y, y < fresh_bound p ->
    g y = match resolve y env with
          | Some z => f z
          | None => if Nat.eqb x y then excluded else f y
          end) ->
  snd (left_path g depth p) <> excluded ->
  left_path f depth (subst_at env next x u p) = left_path g depth p.
Proof.
  revert f g env next depth.
  induction p as [y|p IHp q IHq|y p IH]; intros f g env next depth Hp Henv Hagree Hleft.
  - simpl in *. rewrite Hagree by lia.
    destruct (resolve y env) eqn:Ey; [reflexivity|].
    destruct (Nat.eqb x y) eqn:E; [|reflexivity].
    exfalso. apply Hleft. rewrite Hagree by lia. now rewrite Ey, E.
  - simpl in *. eapply IHp; try assumption; try lia.
    intros z Hz. apply Hagree. simpl; lia.
  - change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    assert (Hpn : fresh_bound p <= next) by lia.
    simpl. apply IH; [lia| | |exact Hleft].
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. intros entry Hb. simpl in Hb. lia.
    + intros z Hz. unfold bind_left. simpl.
      destruct (Nat.eqb y z) eqn:E.
      * apply Nat.eqb_eq in E. subst z. now rewrite !Nat.eqb_refl.
      * assert (Ez : Nat.eqb z y = false) by now rewrite Nat.eqb_sym.
        rewrite Ez. rewrite Hagree by (change (z < Nat.max (S y) (fresh_bound p)); lia).
        destruct (resolve z env) as [k|] eqn:Ek.
        -- pose proof (resolve_below _ _ _ _ Henv Ek).
           destruct (Nat.eqb next k) eqn:En; [apply Nat.eqb_eq in En; lia|reflexivity].
        -- destruct (Nat.eqb x z); [reflexivity|].
           destruct (Nat.eqb next z) eqn:En; [apply Nat.eqb_eq in En; lia|reflexivity].
Qed.

Lemma left_profile_inst x u p :
  snd (left_profile (poly_abs x p)) <> inl 0 ->
  left_profile (inst x u p) = left_profile (poly_abs x p).
Proof.
  unfold left_profile, inst. simpl. intros H.
  apply (left_subst_preserved p inr (bind_left inr x 0) []
    (Nat.max (fresh_bound u) (fresh_bound p)) x u 0 (inl 0)).
  - apply Nat.le_max_r.
  - constructor.
  - intros y Hy. reflexivity.
  - exact H.
Qed.

Lemma lookup_left_profile Gamma M p :
  type_assignment Gamma M p ->
  forall x source, M = pure_var x ->
    nth_error Gamma x = Some source ->
    snd (left_profile source) <> inl 0 ->
    left_profile p = left_profile source.
Proof.
  intros H. induction H as
    [Gamma k p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH];
    intros x source E Hsource Hdepth; try discriminate.
  - injection E as ->. congruence.
  - rewrite <- (left_profile_alpha _ _ Halpha). now apply IH with (x := x).
  - specialize (IH _ _ E Hsource Hdepth).
    rewrite left_profile_inst, IH; [reflexivity|now rewrite IH].
  - specialize (IH _ _ E Hsource Hdepth).
    rewrite left_profile_gen, IH.
    destruct (left_profile source) as [depth [b|z]] eqn:EP; simpl.
    + reflexivity.
    + assert (Hnot : y <> z).
      { intros ->.
        assert (F : free z source = true).
        { apply (left_path_free _ 0). unfold left_profile in EP. now rewrite EP. }
        pose proof (@nth_error_In _ Gamma x source Hsource) as Hin.
        pose proof (proj1 (Forall_forall _ _) Hfree source Hin). congruence. }
      apply Nat.eqb_neq in Hnot. now unfold bind_left; rewrite Hnot.
Qed.

Fixpoint left_arrows (p : poly_type) : nat :=
  match p with
  | poly_var _ => 0
  | poly_arr a _ => S (left_arrows a)
  | poly_abs _ a => left_arrows a
  end.

Lemma left_path_length f depth p :
  fst (left_path f depth p) = depth + left_arrows p.
Proof.
  revert f depth. induction p; simpl; intros f depth.
  - lia.
  - rewrite IHp1. lia.
  - apply IHp.
Qed.

Lemma self_application_left_binding Gamma x p source :
  nth_error Gamma x = Some source ->
  type_assignment Gamma (pure_app (pure_var x) (pure_var x)) p ->
  snd (left_profile source) = inl 0.
Proof.
  intros Hsource Htype.
  destruct (left_profile source) as [l [k|y]] eqn:E;
    [destruct k; [reflexivity|]|];
    exfalso;
    assert (Hbad : snd (left_profile source) <> inl 0) by (rewrite E; discriminate);
    destruct (application_types _ _ _ Htype _ _ eq_refl) as [s [t [Hfun Harg]]];
    pose proof (lookup_left_profile _ _ _ Hfun x source eq_refl Hsource Hbad) as Ef;
    pose proof (lookup_left_profile _ _ _ Harg x source eq_refl Hsource Hbad) as Ea;
    rewrite <- Ea in Ef;
    apply (f_equal (@fst nat left_name)) in Ef;
    unfold left_profile in Ef; repeat rewrite left_path_length in Ef; simpl in Ef; lia.
Qed.

Definition delta_term := pure_abs (pure_app (pure_var 0) (pure_var 0)).

Definition shift_left_name (k : left_name) : left_name :=
  match k with inl d => inl (S d) | inr x => inr x end.

Lemma left_path_shift p f depth :
  left_path (fun x => shift_left_name (f x)) (S depth) p =
  (S (fst (left_path f depth p)), shift_left_name (snd (left_path f depth p))).
Proof.
  revert f depth. induction p; simpl; intros f depth.
  - reflexivity.
  - apply IHp1.
  - rewrite <- IHp. apply left_path_agree. intros y. unfold bind_left.
    now destruct (Nat.eqb x y).
Qed.

Lemma delta_left_binding Gamma M p :
  type_assignment Gamma M p -> M = delta_term ->
  snd (left_profile p) = inl 1.
Proof.
  intros H. induction H as
    [Gamma k p Hlook
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH]; intros E; try discriminate.
  - unfold delta_term in E. injection E as ->.
    pose proof (self_application_left_binding (s :: Gamma) 0 p s eq_refl HN) as Hin.
    unfold left_profile in *. simpl.
    change (snd (left_path (fun x => shift_left_name (inr x)) 1 s) = inl 1).
    rewrite left_path_shift. simpl. now rewrite Hin.
  - rewrite <- (left_profile_alpha _ _ Halpha). now apply IH.
  - rewrite left_profile_inst; [now apply IH|].
    rewrite IH by exact E. discriminate.
  - rewrite left_profile_gen. simpl. now rewrite IH.
Qed.

Lemma omega_untypable : ~ SysF_TYP (pure_app delta_term delta_term).
Proof.
  intros (Gamma & p & H).
  destruct (application_types _ _ _ H _ _ eq_refl) as [s [t [Hfun Harg]]].
  pose proof (delta_left_binding _ _ _ Hfun eq_refl) as Hf.
  pose proof (delta_left_binding _ _ _ Harg eq_refl) as Ha.
  unfold left_profile in *. simpl in Hf.
  change (snd (left_path (fun x => shift_left_name (inr x)) 1 s) = inl 1) in Hf.
  rewrite left_path_shift in Hf. simpl in Hf. rewrite Ha in Hf. discriminate.
Qed.

(* Keep the paths to occurrences of one binder. Substitution above that
   binder cannot add occurrences of it in an inserted type. *)
Fixpoint marked_tree (s : term) : option term :=
  match s with
  | atom x => if Nat.eqb x 1 then Some (atom 1) else None
  | arr l r =>
      match marked_tree l, marked_tree r with
      | None, None => None
      | Some a, None => Some (arr a (atom 0))
      | None, Some b => Some (arr (atom 0) b)
      | Some a, Some b => Some (arr a b)
      end
  end.

Definition binder_tree (x : nat) (p : poly_type) : option term :=
  marked_tree (erase_type (bind_value (fun _ => atom 0) x (atom 1)) p).

Lemma marked_erase_agree f g p :
  (forall x, free x p = true -> marked_tree (f x) = marked_tree (g x)) ->
  marked_tree (erase_type f p) = marked_tree (erase_type g p).
Proof.
  revert f g. induction p as [x|a IHa b IHb|x p IH]; simpl; intros f g H.
  - apply H. apply Nat.eqb_refl.
  - rewrite (IHa f g), (IHb f g); [reflexivity| |].
    + intros y Hy. apply H. rewrite Hy. now destruct (free y a).
    + intros y Hy. apply H. now rewrite Hy.
  - apply IH. intros y Hy. unfold bind_value.
    destruct (Nat.eqb x y) eqn:E; [reflexivity|].
    apply H. now rewrite Nat.eqb_sym, E, Hy.
Qed.

Lemma marked_erase_empty p :
  marked_tree (erase_type (fun _ => atom 0) p) = None.
Proof.
  induction p as [x|a IHa b IHb|x p IH]; simpl.
  - reflexivity.
  - now rewrite IHa, IHb.
  - rewrite <- IH at 1. apply marked_erase_agree.
    intros y _. unfold bind_value. now destruct (Nat.eqb x y).
Qed.

Lemma binder_tree_rename_subst y p env next x u :
  fresh_bound (poly_abs y p) <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  binder_tree next (subst_at ((y, next) :: env) (S next) x u p) =
  binder_tree y p.
Proof.
  intros Hp Hu Henv. change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
  unfold binder_tree.
  set (f := bind_value (fun _ => atom 0) next (atom 1)).
  set (g := bind_value (fun _ => atom 0) y (atom 1)).
  assert (Eu : erase_type f u = erase_type (fun _ => atom 0) u).
  { apply erase_type_agree. intros z Hz. apply free_below_bound in Hz.
    unfold f, bind_value. destruct (Nat.eqb next z) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. lia. }
  set (h := bind_value g x (erase_type f u)).
  assert (E : substitution_agrees f
     (fun z => if Nat.eqb z y then atom 1 else
       match resolve z env with Some _ => atom 0 | None => h z end)
     ((y, next) :: env) x (erase_type f u) p).
  { intros z Hz. simpl. destruct (Nat.eqb z y) eqn:E; unfold f, bind_value;
      [now rewrite Nat.eqb_refl|].
    destruct (resolve z env) as [w|] eqn:R.
    - pose proof (resolve_below _ _ _ _ Henv R).
      destruct (Nat.eqb next w) eqn:En; [|reflexivity].
      apply Nat.eqb_eq in En. lia.
    - unfold h, g, bind_value. rewrite (Nat.eqb_sym y z), E.
      destruct (Nat.eqb x z); [reflexivity|].
      destruct (Nat.eqb next z) eqn:En; [|reflexivity].
      apply Nat.eqb_eq in En. lia. }
  assert (Henv' : Forall (fun entry => snd entry < S next) ((y, next) :: env)).
  { constructor; [simpl; lia|].
    eapply Forall_impl; [|exact Henv]. simpl. lia. }
  rewrite (erase_type_subst p f _ ((y, next) :: env) (S next) x u
    ltac:(lia) ltac:(lia) Henv' E).
  apply marked_erase_agree. intros z _.
  unfold h, g, bind_value. rewrite (Nat.eqb_sym y z).
  destruct (Nat.eqb z y), (resolve z env), (Nat.eqb x z); simpl; try reflexivity.
  now rewrite Eu, marked_erase_empty.
Qed.

Fixpoint input_scope (p : poly_type) : bool * option term :=
  match p with
  | poly_abs _ body => input_scope body
  | poly_arr (poly_abs y body) _ => (true, binder_tree y body)
  | _ => (false, None)
  end.

Lemma input_scope_subst p env next x u :
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  fst (input_scope p) = true ->
  input_scope (subst_at env next x u p) = input_scope p.
Proof.
  revert env next. induction p as [y|a IHa b IHb|y p IH];
    intros env next Hp Hu Henv Hinput.
  - discriminate.
  - change (Nat.max (fresh_bound a) (fresh_bound b) <= next) in Hp.
    destruct a as [y|a b'|y body]; try discriminate.
    simpl. f_equal. apply binder_tree_rename_subst; [lia|assumption|assumption].
  - change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    simpl. apply IH; try assumption; try lia.
    constructor; [simpl; lia|].
    eapply Forall_impl; [|exact Henv]. simpl. lia.
Qed.

Lemma input_scope_inst x u p :
  fst (input_scope p) = true -> input_scope (inst x u p) = input_scope p.
Proof.
  unfold inst. apply input_scope_subst.
  - apply Nat.le_max_r.
  - apply Nat.le_max_l.
  - constructor.
Qed.

Lemma input_scope_alpha_at env p q :
  alpha_at env p q = true -> input_scope p = input_scope q.
Proof.
  revert env q. induction p as [x|a IHa b IHb|x p IH]; intros env q H;
    destruct q as [y|c d|y q]; simpl in H; try discriminate.
  - reflexivity.
  - apply Bool.andb_true_iff in H as [Ha _].
    destruct a as [x|a b'|x a], c as [y|c d'|y c];
      simpl in Ha; try discriminate; try reflexivity.
    cbn [input_scope]. f_equal.
    unfold binder_tree. f_equal.
    apply (erase_type_alpha a c ((x, y) :: env)); [exact Ha|].
    apply related_values_binder. intros z w _. reflexivity.
  - exact (IH ((x, y) :: env) q H).
Qed.

Lemma input_scope_left_binding p :
  snd (left_profile p) = inl 1 -> fst (input_scope p) = true.
Proof.
  induction p as [x|a IHa b IHb|x p IH]; intros H.
  - discriminate.
  - destruct a as [x|a c|x a]; [discriminate| |reflexivity].
    unfold left_profile in H. simpl in H.
    assert (F : forall p f n,
      (forall y, f y <> inl 1) -> 2 <= n -> snd (left_path f n p) <> inl 1).
    { induction p as [x|l IHl r IHr|x p IH]; simpl; intros f n Hf Hn.
      - apply Hf.
      - apply IHl; [assumption|lia].
      - apply IH; [|assumption].
        intros y. unfold bind_left. destruct (Nat.eqb x y);
          [intros E; injection E; lia|apply Hf]. }
    exfalso. exact (F a inr 2 ltac:(discriminate) (Nat.le_refl _) H).
  - simpl. apply IH. rewrite left_profile_gen in H. simpl in H.
    destruct (snd (left_profile p)) as [d|y] eqn:E; [exact H|].
    unfold map_left_name, bind_left in H.
    now destruct (Nat.eqb x y).
Qed.

Lemma lookup_input_scope Gamma M p :
  type_assignment Gamma M p ->
  forall x source, M = pure_var x ->
    nth_error Gamma x = Some source -> fst (input_scope source) = true ->
    input_scope p = input_scope source.
Proof.
  intros H. induction H as
    [Gamma k p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH];
    intros x source E Hsource Hdepth; try discriminate.
  - injection E as ->. congruence.
  - rewrite <- (input_scope_alpha_at [] _ _ Halpha). now apply IH with x.
  - specialize (IH _ _ E Hsource Hdepth).
    change (input_scope s = input_scope source) in IH.
    rewrite input_scope_inst, IH; [reflexivity|now rewrite IH].
  - simpl. now apply IH with x.
Qed.

Lemma delta_lookup_input_scope Gamma Delta source x p :
  type_assignment Delta delta_term source ->
  nth_error Gamma x = Some source -> type_assignment Gamma (pure_var x) p ->
  input_scope p = input_scope source.
Proof.
  intros HD Hsource Hp. eapply lookup_input_scope; try eassumption.
  - reflexivity.
  - apply input_scope_left_binding. eapply delta_left_binding; eauto.
Qed.

Lemma erase_simple_type f s :
  erase_type f (simple_type s) = substitute f s.
Proof.
  induction s; simpl; congruence.
Qed.

Lemma marked_uniform_tree s :
  marked_tree (substitute (fun _ => atom 1) s) =
  Some (substitute (fun _ => atom 1) s).
Proof.
  induction s; simpl; [reflexivity|now rewrite IHs1, IHs2].
Qed.

Definition tree_scheme s :=
  poly_abs 0 (poly_arr (poly_var 0) (simple_type (substitute (fun _ => atom 0) s))).

Definition tree_row s := Some (arr (atom 1) (substitute (fun _ => atom 1) s)).

Lemma tree_scheme_row s :
  binder_tree 0 (poly_arr (poly_var 0) (simple_type (substitute (fun _ => atom 0) s))) =
  tree_row s.
Proof.
  unfold binder_tree. cbn [erase_type]. rewrite erase_simple_type.
  assert (E : forall r,
    substitute (bind_value (fun _ => atom 0) 0 (atom 1))
      (substitute (fun _ => atom 0) r) = substitute (fun _ => atom 1) r).
  { induction r; simpl; [reflexivity|congruence]. }
  rewrite E. change (marked_tree (arr (atom 1) (substitute (fun _ => atom 1) s)) =
    tree_row s).
  simpl. now rewrite marked_uniform_tree.
Qed.

Lemma tree_scheme_self_app Gamma i s :
  nth_error Gamma i = Some (tree_scheme s) ->
  exists p, type_assignment Gamma (pure_app (pure_var i) (pure_var i)) p.
Proof.
  intros H. set (body := simple_type (substitute (fun _ => atom 0) s)).
  set (next := Nat.max (fresh_bound (tree_scheme s)) (fresh_bound (poly_arr (poly_var 0) body))).
  set (result := subst_at [] next 0 (tree_scheme s) body).
  exists result. apply (@type_assignment_app _ _ _ (tree_scheme s) result).
  - change (type_assignment Gamma (pure_var i) (inst 0 (tree_scheme s) (poly_arr (poly_var 0) body))).
    apply type_assignment_inst. now apply type_assignment_var.
  - now apply type_assignment_var.
Qed.

Lemma delta_carries_tree Gamma s :
  exists p, type_assignment Gamma delta_term p /\ input_scope p = (true, tree_row s).
Proof.
  destruct (tree_scheme_self_app (tree_scheme s :: Gamma) 0 s eq_refl) as [result H].
  exists (poly_arr (tree_scheme s) result). split.
  - now apply type_assignment_abs.
  - cbn [tree_scheme input_scope]. now rewrite tree_scheme_row.
Qed.

(* Each formal parameter of the probe has a protected binder in its type.
   A single type can therefore store a vector of trees. *)
Fixpoint probe_vector (n : nat) (p : poly_type) {struct p}
    : option (list (option term)) :=
  match n with
  | 0 => Some []
  | S k =>
      match p with
      | poly_var _ => None
      | poly_abs _ body => probe_vector n body
      | poly_arr (poly_abs y body) result =>
          option_map (cons (binder_tree y body)) (probe_vector k result)
      | poly_arr _ _ => None
      end
  end.

Lemma probe_vector_zero p : probe_vector 0 p = Some [].
Proof. now destruct p. Qed.

Lemma probe_vector_subst n p env next x u rows :
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  probe_vector n p = Some rows ->
  probe_vector n (subst_at env next x u p) = Some rows.
Proof.
  revert n env next rows.
  induction p as [y|a IHa b IHb|y p IH];
    intros [|n] env next rows Hp Hu Henv Hrows;
    try solve [now rewrite probe_vector_zero].
  - discriminate.
  - change (Nat.max (fresh_bound a) (fresh_bound b) <= next) in Hp.
    destruct a as [y|a b'|y body]; try discriminate.
    simpl in Hrows. destruct (probe_vector n b) as [tail|] eqn:E;
      [injection Hrows as <-|discriminate].
    simpl. rewrite (IHb n env next tail) by (try lia; assumption).
    now rewrite binder_tree_rename_subst by (try lia; assumption).
  - change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    cbn [subst_at probe_vector]. cbn [probe_vector] in Hrows.
    apply IH; try assumption; try lia.
    constructor; [simpl; lia|].
    eapply Forall_impl; [|exact Henv]. simpl. lia.
Qed.

Lemma probe_vector_alpha_at n env p q :
  alpha_at env p q = true -> probe_vector n p = probe_vector n q.
Proof.
  revert n env q. induction p as [x|a IHa b IHb|x p IH];
    intros [|n] env q H; try solve [now rewrite !probe_vector_zero];
    destruct q as [y|c d|y q]; simpl in H; try discriminate.
  - reflexivity.
  - apply Bool.andb_true_iff in H as [Ha Hb].
    destruct a as [x|a b'|x a], c as [y|c d'|y c];
      simpl in Ha; try discriminate; try reflexivity.
    simpl. rewrite (IHb n env d Hb). f_equal. f_equal.
    unfold binder_tree. f_equal.
    apply (erase_type_alpha a c ((x, y) :: env)); [exact Ha|].
    apply related_values_binder. intros z w _. reflexivity.
  - exact (IH (S n) ((x, y) :: env) q H).
Qed.

Fixpoint probe_body (sink n : nat) : pure_term :=
  match n with
  | 0 => pure_var sink
  | S k => pure_app (probe_body sink k) (pure_app (pure_var k) (pure_var k))
  end.

Lemma probe_body_self_application Gamma sink k p i :
  type_assignment Gamma (probe_body sink k) p -> i < k ->
  exists q, type_assignment Gamma (pure_app (pure_var i) (pure_var i)) q.
Proof.
  revert p i. induction k as [|k IH]; intros p i H Hi; [lia|].
  destruct (application_types _ _ _ H _ _ eq_refl) as (s & t & Hfun & Harg).
  destruct (Nat.eq_dec i k) as [->|Hne]; [now exists s|].
  eapply IH; [exact Hfun|lia].
Qed.

Lemma probe_body_bindings Gamma sink k p i :
  type_assignment Gamma (probe_body sink k) p -> i < k ->
  exists s, nth_error Gamma i = Some s /\ snd (left_profile s) = inl 0.
Proof.
  intros H Hi. destruct (probe_body_self_application _ _ _ _ _ H Hi) as [q Hq].
  destruct (nth_error Gamma i) as [s|] eqn:E.
  - exists s. split; [reflexivity|eapply self_application_left_binding; eassumption].
  - pose proof (typing_context_size _ _ _ Hq) as B.
    simpl in B. apply nth_error_None in E. lia.
Qed.

Lemma close_free_variables_succ n M :
  close_free_variables (S n) M = pure_abs (close_free_variables n M).
Proof.
  revert M. induction n; intros M; [reflexivity|exact (IHn (pure_abs M))].
Qed.

Lemma head_binding_is_forall p :
  snd (left_profile p) = inl 0 -> exists x q, p = poly_abs x q.
Proof.
  destruct p as [x|a b|x p]; intros H; try discriminate; [|eauto].
  unfold left_profile in H. simpl in H.
  assert (F : forall p f n,
    (forall y, f y <> inl 0) -> 1 <= n -> snd (left_path f n p) <> inl 0).
  { induction p as [x|l IHl r IHr|x p IH]; simpl; intros f n Hf Hn.
    - apply Hf.
    - apply IHl; [assumption|lia].
    - apply IH; [|assumption]. intros y. unfold bind_left.
      destruct (Nat.eqb x y); [intros E; injection E; lia|apply Hf]. }
  exfalso. exact (F a inr 1 ltac:(discriminate) (Nat.le_refl _) H).
Qed.

Lemma probe_binders_vector Gamma M p :
  type_assignment Gamma M p ->
  forall n sink k, n <= k -> M = close_free_variables n (probe_body sink k) ->
    (exists rows, probe_vector n p = Some rows) /\
    (forall j, j + n < k ->
       exists s, nth_error Gamma j = Some s /\ snd (left_profile s) = inl 0).
Proof.
  intros H. induction H as
    [Gamma x p Hx
    |Gamma F A s p HF IHF HA IHA
    |Gamma M s p HM IH
    |Gamma M s p HM IH Hal
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros n sink k Hn E.
  - destruct n as [|n]; [|rewrite close_free_variables_succ in E; discriminate].
    split; [exists []; apply probe_vector_zero|].
    intros j Hj. apply (probe_body_bindings Gamma sink k p j); [|lia].
    simpl in E. rewrite <- E. now apply type_assignment_var.
  - destruct n as [|n]; [|rewrite close_free_variables_succ in E; discriminate].
    split; [exists []; apply probe_vector_zero|].
    intros j Hj. apply (probe_body_bindings Gamma sink k p j); [|lia].
    simpl in E. rewrite <- E. eapply type_assignment_app; eassumption.
  - destruct n as [|n].
    + split; [exists []; apply probe_vector_zero|].
      intros j Hj. apply (probe_body_bindings Gamma sink k (poly_arr s p) j); [|lia].
      simpl in E. rewrite <- E. exact (type_assignment_abs HM).
    + rewrite close_free_variables_succ in E. injection E as E.
      destruct (IH n sink k ltac:(lia) E) as ([rows Hrows] & Hslots).
      destruct (Hslots 0 ltac:(lia)) as [r [Er Hr]]. simpl in Er. injection Er as ->.
      apply head_binding_is_forall in Hr as (x & a & ->).
      split.
      * exists (binder_tree x a :: rows). simpl. now rewrite Hrows.
      * intros j Hj. exact (Hslots (S j) ltac:(lia)).
  - destruct (IH n sink k Hn E) as ([rows Hrows] & Hslots).
    split; [exists rows|exact Hslots].
    now rewrite <- (probe_vector_alpha_at n [] _ _ Hal).
  - destruct (IH n sink k Hn E) as ([rows Hrows] & Hslots).
    split; [exists rows|exact Hslots].
    assert (Hs : probe_vector n s = Some rows)
      by (destruct n; [now destruct s|exact Hrows]).
    unfold inst. eapply probe_vector_subst; try exact Hs.
    + apply Nat.le_max_r.
    + apply Nat.le_max_l.
    + constructor.
  - destruct (IH n sink k Hn E) as ([rows Hrows] & Hslots).
    split; [exists rows|exact Hslots].
    destruct n; [now destruct s|exact Hrows].
Qed.

Lemma lookup_probe_vector Gamma M p :
  type_assignment Gamma M p ->
  forall n x source rows, M = pure_var x ->
    nth_error Gamma x = Some source -> probe_vector n source = Some rows ->
    probe_vector n p = Some rows.
Proof.
  intros H. induction H as
    [Gamma k p Hlook
    |Gamma F A s p HF IHF HA IHA
    |Gamma M s p HM IH
    |Gamma M s p HM IH Hal
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH];
    intros n x source rows E Hsource Hrows; try discriminate.
  - injection E as ->. now rewrite Hlook in Hsource; injection Hsource as <-.
  - rewrite <- (probe_vector_alpha_at n [] _ _ Hal). eauto.
  - specialize (IH _ _ _ _ E Hsource Hrows).
    assert (Hs : probe_vector n s = Some rows)
      by (destruct n; [now destruct s|exact IH]).
    unfold inst. eapply probe_vector_subst; try exact Hs.
    + apply Nat.le_max_r.
    + apply Nat.le_max_l.
    + constructor.
  - specialize (IH _ _ _ _ E Hsource Hrows).
    destruct n; [now destruct s|exact IH].
Qed.

Definition vector_probe n := close_free_variables n (probe_body n n).

Lemma vector_probe_retains_rows Gamma Delta n x source p :
  type_assignment Delta (vector_probe n) source ->
  nth_error Gamma x = Some source -> type_assignment Gamma (pure_var x) p ->
  exists rows, probe_vector n source = Some rows /\ probe_vector n p = Some rows.
Proof.
  intros HD Hsource Hp.
  destruct (probe_binders_vector _ _ _ HD n n n (Nat.le_refl n) eq_refl)
    as ([rows Hrows] & _).
  exists rows. split; [exact Hrows|eapply lookup_probe_vector; eauto].
Qed.

Lemma abstract_vector Gamma params M p :
  type_assignment (rev params ++ Gamma) M p ->
  type_assignment Gamma (close_free_variables (length params) M)
    (fold_right poly_arr p params).
Proof.
  revert Gamma. induction params as [|a params IH]; intros Gamma H; [exact H|].
  simpl length. rewrite close_free_variables_succ. simpl fold_right.
  apply type_assignment_abs. apply IH.
  simpl in H. now rewrite <- app_assoc in H.
Qed.

Lemma probe_body_typable Gamma sink k :
  nth_error Gamma sink = Some bottom_type ->
  (forall i, i < k -> exists p, type_assignment Gamma (pure_app (pure_var i) (pure_var i)) p) ->
  forall p, type_assignment Gamma (probe_body sink k) p.
Proof.
  intros Hsink. induction k as [|k IH]; intros Hprobe p.
  - now apply bottom_lookup.
  - destruct (Hprobe k ltac:(lia)) as [s Hs].
    simpl. eapply type_assignment_app; [|exact Hs].
    apply IH. intros i Hi. apply Hprobe. lia.
Qed.

Lemma vector_probe_carries Gamma trees :
  nth_error Gamma 0 = Some bottom_type ->
  exists p, type_assignment Gamma (vector_probe (length trees)) p /\
    probe_vector (length trees) p = Some (map tree_row trees).
Proof.
  intros Hsink. set (params := map tree_scheme trees).
  exists (fold_right poly_arr bottom_type params). split.
  - unfold vector_probe.
    assert (Hlen : length params = length trees) by apply length_map.
    rewrite <- Hlen. apply abstract_vector. apply probe_body_typable.
    + rewrite nth_error_app2, length_rev;
        [now rewrite Nat.sub_diag|rewrite length_rev; lia].
    + intros i Hi.
      assert (Hrev : i < length (rev params)) by (now rewrite length_rev).
      apply nth_error_Some in Hrev.
      destruct (nth_error (rev params) i) as [q|] eqn:Eq; [|contradiction].
      apply nth_error_In in Eq as Hin. apply (proj2 (in_rev _ _)) in Hin.
      apply in_map_iff in Hin as (s & <- & _).
      apply tree_scheme_self_app with s.
      now rewrite nth_error_app1 by (rewrite length_rev; lia).
  - unfold params. induction trees as [|s trees IH].
    + reflexivity.
    + cbn [length map fold_right probe_vector tree_scheme]. now rewrite IH, tree_scheme_row.
Qed.

Lemma left_arrows_subst_ge p env next x u :
  left_arrows p <= left_arrows (subst_at env next x u p).
Proof.
  revert env next. induction p as [y|a IHa b IHb|y p IH]; simpl; intros env next.
  - apply Nat.le_0_l.
  - apply le_n_S. apply IHa.
  - apply IH.
Qed.

Fixpoint result_left_arrows (p : poly_type) : nat :=
  match p with
  | poly_var _ => 0
  | poly_arr _ b => left_arrows b
  | poly_abs _ q => result_left_arrows q
  end.

Lemma result_left_arrows_subst_ge p env next x u :
  result_left_arrows p <= result_left_arrows (subst_at env next x u p).
Proof.
  revert env next. induction p as [y|a IHa b IHb|y p IH]; simpl; intros env next.
  - apply Nat.le_0_l.
  - apply left_arrows_subst_ge.
  - apply IH.
Qed.

Lemma left_arrows_alpha_at env p q :
  alpha_at env p q = true ->
  left_arrows p = left_arrows q /\ result_left_arrows p = result_left_arrows q.
Proof.
  revert env q. induction p as [x|a IHa b IHb|x p IH]; intros env q H;
    destruct q as [y|c d|y q]; simpl in *; try discriminate.
  - now split.
  - apply Bool.andb_true_iff in H as [Ha Hb].
    destruct (IHa _ _ Ha) as [Ea _]. destruct (IHb _ _ Hb) as [Eb _].
    now rewrite Ea, Eb.
  - exact (IH _ _ H).
Qed.

Lemma replay_lookup_empty Gamma M p :
  type_assignment Gamma M p ->
  forall i source V, M = pure_var i -> nth_error Gamma i = Some source ->
    type_assignment [] V source -> type_assignment [] V p.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros i source V E Hsource HV; try discriminate.
  - injection E as ->. congruence.
  - eapply type_assignment_alpha; [eapply IH; eassumption|exact Halpha].
  - apply type_assignment_inst. eapply IH; eassumption.
  - apply type_assignment_gen; [constructor|eapply IH; eassumption].
Qed.

Lemma lookup_left_arrows_ge Gamma M p :
  type_assignment Gamma M p ->
  forall i source, M = pure_var i -> nth_error Gamma i = Some source ->
    left_arrows source <= left_arrows p.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros i source E Hsource; try discriminate.
  - injection E as ->. rewrite Hlookup in Hsource. now injection Hsource as <-.
  - rewrite <- (proj1 (left_arrows_alpha_at [] _ _ Halpha)). eauto.
  - eapply Nat.le_trans with (m := left_arrows s);
      [exact (IH i source E Hsource)|apply left_arrows_subst_ge].
  - simpl. eauto.
Qed.

Lemma constant_result_left_arrows Gamma M p :
  type_assignment Gamma M p ->
  forall i source, M = pure_abs (pure_var (S i)) -> nth_error Gamma i = Some source ->
    left_arrows source <= result_left_arrows p.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros i source E Hsource; try discriminate.
  - injection E as ->. simpl. eapply lookup_left_arrows_ge;
      [exact HN|reflexivity|exact Hsource].
  - rewrite <- (proj2 (left_arrows_alpha_at [] _ _ Halpha)). eauto.
  - eapply Nat.le_trans with (m := result_left_arrows s);
      [exact (IH i source E Hsource)|apply result_left_arrows_subst_ge].
  - simpl. eauto.
Qed.

Lemma application_result_left_arrows Gamma M p :
  type_assignment Gamma M p ->
  forall F A lower, M = pure_app F A ->
    (forall s t, type_assignment Gamma F (poly_arr s t) ->
       type_assignment Gamma A s -> lower <= left_arrows t) ->
    lower <= left_arrows p.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros F' A' lower E Hlower; try discriminate.
  - injection E as <- <-. eauto.
  - rewrite <- (proj1 (left_arrows_alpha_at [] _ _ Halpha)). eauto.
  - eapply Nat.le_trans with (m := left_arrows s);
      [exact (IH F' A' lower E Hlower)|apply left_arrows_subst_ge].
  - simpl. eauto.
Qed.

Definition returning_probe_body :=
  pure_app (pure_abs (pure_var 1)) (pure_app (pure_var 0) (pure_var 0)).

Definition returning_probe := pure_abs returning_probe_body.

Lemma returning_probe_left_binding Gamma M p :
  type_assignment Gamma M p -> M = returning_probe ->
  snd (left_profile p) = inl 1.
Proof.
  intros H. induction H as
    [Gamma k p Hlook
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH]; intros E; try discriminate.
  - unfold returning_probe in E. injection E as ->.
    destruct (application_types _ _ _ HN _ _ eq_refl) as (a & b & Ha & Hself).
    pose proof (self_application_left_binding (s :: Gamma) 0 a s eq_refl Hself) as Hin.
    unfold left_profile in *. simpl.
    change (snd (left_path (fun x => shift_left_name (inr x)) 1 s) = inl 1).
    rewrite left_path_shift. simpl. now rewrite Hin.
  - rewrite <- (left_profile_alpha _ _ Halpha). now apply IH.
  - rewrite left_profile_inst; [now apply IH|]. rewrite IH by exact E. discriminate.
  - rewrite left_profile_gen. simpl. now rewrite IH.
Qed.

Lemma returning_probe_contract Gamma M p :
  type_assignment Gamma M p -> M = returning_probe ->
  left_arrows p <= S (result_left_arrows p).
Proof.
  intros H. induction H as
    [Gamma k p Hlook
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH]; intros E; try discriminate.
  - unfold returning_probe in E. injection E as ->.
    simpl. apply le_n_S.
    eapply application_result_left_arrows; [exact HN|reflexivity|].
    intros a b Hfun Harg.
    exact (constant_result_left_arrows _ _ _ Hfun 0 s eq_refl eq_refl).
  - destruct (left_arrows_alpha_at [] _ _ Halpha) as [Ea Eb].
    rewrite <- Ea, <- Eb. now apply IH.
  - pose proof (returning_probe_left_binding _ _ _ HM E) as Hb.
    pose proof (left_profile_inst y u s ltac:(rewrite Hb; discriminate)) as Hprof.
    unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
    repeat rewrite left_path_length in Hprof. simpl in Hprof.
    change (left_arrows (inst y u s) = left_arrows s) in Hprof.
    rewrite Hprof. specialize (IH E).
    pose proof (result_left_arrows_subst_ge s [] (Nat.max (fresh_bound u) (fresh_bound s)) y u) as Hr.
    change (result_left_arrows s <= result_left_arrows (inst y u s)) in Hr.
    simpl in IH. lia.
  - simpl. now apply IH.
Qed.

Lemma returning_probe_application_lower Gamma i source A p :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  type_assignment Gamma (pure_app (pure_var i) A) p ->
  left_arrows source <= S (left_arrows p).
Proof.
  intros Hsource Hlook Htype.
  apply returning_probe_left_binding in Hsource as Htag; [|reflexivity].
  assert (H : Nat.pred (left_arrows source) <= left_arrows p).
  { eapply application_result_left_arrows; [exact Htype|reflexivity|].
    intros s t Hfun Harg.
    pose proof (lookup_left_profile _ _ _ Hfun i source eq_refl Hlook
      ltac:(rewrite Htag; discriminate)) as Hprof.
    unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
    repeat rewrite left_path_length in Hprof. simpl in Hprof.
    assert (Hclosed : type_assignment [] returning_probe (poly_arr s t)).
    { eapply replay_lookup_empty; eauto. }
    pose proof (returning_probe_contract _ _ _ Hclosed eq_refl) as Hcontra.
    simpl in Hcontra. lia. }
  lia.
Qed.

Lemma returning_probe_cross_order Gamma i j s t A p :
  type_assignment [] returning_probe s -> type_assignment [] returning_probe t ->
  nth_error Gamma i = Some s -> nth_error Gamma j = Some t ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  left_arrows t <= left_arrows s.
Proof.
  intros Hs Ht Hi Hj Htype.
  destruct (application_types _ _ _ Htype _ _ eq_refl) as (a & b & Hfun & Harg).
  pose proof (returning_probe_application_lower _ _ _ _ _ Ht Hj Harg) as Hlower.
  pose proof (returning_probe_left_binding _ _ _ Hs eq_refl) as Htag.
  pose proof (lookup_left_profile _ _ _ Hfun i s eq_refl Hi
    ltac:(rewrite Htag; discriminate)) as Hprof.
  unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
  repeat rewrite left_path_length in Hprof. simpl in Hprof. lia.
Qed.

Lemma returning_probe_cross_equal Gamma i j s t A B p q :
  type_assignment [] returning_probe s -> type_assignment [] returning_probe t ->
  nth_error Gamma i = Some s -> nth_error Gamma j = Some t ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  type_assignment Gamma (pure_app (pure_var j) (pure_app (pure_var i) B)) q ->
  left_arrows s = left_arrows t.
Proof.
  intros Hs Ht Hi Hj H1 H2. apply Nat.le_antisymm;
    eapply returning_probe_cross_order; eassumption.
Qed.

Fixpoint arity_spine (n : nat) (p : poly_type) : poly_type :=
  match n with
  | 0 => p
  | S k => poly_arr (arity_spine k p) (poly_var 1)
  end.

Definition arity_scheme n := poly_abs 0 (arity_spine n (poly_var 0)).

Lemma arity_spine_inst n u :
  inst 0 u (arity_spine n (poly_var 0)) = arity_spine n u.
Proof.
  unfold inst.
  generalize (Nat.max (fresh_bound u) (fresh_bound (arity_spine n (poly_var 0)))).
  induction n; intros next; simpl; [reflexivity|now rewrite IHn].
Qed.

Lemma arity_spine_succ n p :
  arity_spine n (poly_arr p (poly_var 1)) = arity_spine (S n) p.
Proof.
  induction n; [reflexivity|simpl in *; now rewrite IHn].
Qed.

Lemma arity_scheme_self_app Gamma i n :
  nth_error Gamma i = Some (arity_scheme n) ->
  type_assignment Gamma (pure_app (pure_var i) (pure_var i)) (poly_var 1).
Proof.
  intros Hslot. assert (Hraw : type_assignment Gamma (pure_var i) (arity_scheme n))
    by now apply type_assignment_var.
  destruct n as [|n].
  - apply (@type_assignment_app _ _ _ (arity_scheme 0) (poly_var 1)); [|exact Hraw].
    change (type_assignment Gamma (pure_var i)
      (inst 0 (poly_arr (arity_scheme 0) (poly_var 1)) (poly_var 0))).
    exact (type_assignment_inst Hraw).
  - assert (Instances : forall u,
      type_assignment Gamma (pure_var i) (arity_spine (S n) u)).
    { intros u. rewrite <- arity_spine_inst. exact (type_assignment_inst Hraw). }
    apply (@type_assignment_app _ _ _ (arity_spine (S n) (poly_var 1)) (poly_var 1)).
    + pose proof (Instances (poly_arr (poly_var 1) (poly_var 1))) as Hfun.
      cbn [arity_spine] in Hfun. now rewrite arity_spine_succ in Hfun.
    + apply Instances.
Qed.

Lemma returning_probe_carries_arity Gamma n :
  type_assignment Gamma returning_probe (poly_arr (arity_scheme n) (arity_scheme n)) /\
  left_arrows (poly_arr (arity_scheme n) (arity_scheme n)) = S n.
Proof.
  split.
  - apply type_assignment_abs. unfold returning_probe_body.
    apply (@type_assignment_app _ _ _ (poly_var 1) (arity_scheme n)).
    + apply type_assignment_abs. now apply type_assignment_var.
    + exact (arity_scheme_self_app (arity_scheme n :: Gamma) 0 n eq_refl).
  - simpl. f_equal. induction n; simpl; [reflexivity|now rewrite IHn].
Qed.

Lemma type_view_agree f p a :
  type_view f p a ->
  forall g, (forall x, free x p = true -> f x = g x) -> type_view g p a.
Proof.
  intros H. induction H as [f x|f p q|f x p u a H IH]; intros g Hfree.
  - rewrite (Hfree x (Nat.eqb_refl x)). constructor.
  - rewrite (erase_type_agree f g p), (erase_type_agree f g q);
      [constructor| |].
    + intros x H. apply Hfree. simpl. rewrite H. now destruct (free x p).
    + intros x H. apply Hfree. simpl. now rewrite H.
  - apply view_forall with (u := u). apply IH.
    intros y Hy. unfold bind_value. destruct (Nat.eqb x y) eqn:E; [reflexivity|].
    apply Hfree. simpl. now rewrite Nat.eqb_sym, E, Hy.
Qed.

Lemma lookup_rigid_view Gamma M p :
  type_assignment Gamma M p ->
  forall i source f a, M = pure_var i -> nth_error Gamma i = Some source ->
    type_view f p a -> type_view f source a.
Proof.
  intros H i source f a E Hsource Hview.
  destruct (lookup_type_view _ _ _ H _ _ _ _ E Hsource Hview)
    as [g [Hcontext Hopen]].
  apply (type_view_agree _ _ _ Hopen). intros x Hx.
  symmetry. apply (Hcontext x source); [now apply nth_error_In in Hsource|exact Hx].
Qed.

Fixpoint arrow_front (p : poly_type) : option (poly_type * poly_type) :=
  match p with
  | poly_var _ => None
  | poly_arr a b => Some (a, b)
  | poly_abs _ q => arrow_front q
  end.

Lemma arrow_front_subst p a b env next x u :
  arrow_front p = Some (a, b) ->
  exists ren fresh,
    arrow_front (subst_at env next x u p) =
    Some (subst_at ren fresh x u a, subst_at ren fresh x u b).
Proof.
  revert env next. induction p as [y|c d|y p IH]; intros env next H; simpl in *.
  - discriminate.
  - injection H as -> ->. now exists env, next.
  - now apply IH.
Qed.

Lemma arrow_front_alpha_exists env p q :
  alpha_at env p q = true ->
  (exists a b, arrow_front p = Some (a, b)) ->
  exists c d, arrow_front q = Some (c, d).
Proof.
  revert env q. induction p; intros env q H (a & b & E); destruct q;
    simpl in *; try discriminate; eauto.
Qed.

Lemma abstraction_arrow_front Gamma M p :
  type_assignment Gamma M p -> forall N, M = pure_abs N ->
  exists a b, arrow_front p = Some (a, b).
Proof.
  intros H. induction H; intros N' E; try discriminate.
  - now exists s, t.
  - eapply arrow_front_alpha_exists; eauto.
  - destruct (IHtype_assignment N' E) as (a & b & Ha).
    unfold inst. destruct (arrow_front_subst s a b [] (Nat.max (fresh_bound t) (fresh_bound s)) x t Ha)
      as (env & next & Hfront). exists (subst_at env next x t a).
    now exists (subst_at env next x t b).
  - exact (IHtype_assignment _ E).
Qed.

Inductive result_view : valuation -> poly_type -> term -> Prop :=
| result_view_arr f s t a :
    type_view f t a -> result_view f (poly_arr s t) a
| result_view_abs f x p u a :
    result_view (bind_value f x u) p a -> result_view f (poly_abs x p) a.

Fixpoint variable_result (p : poly_type) : bool :=
  match p with
  | poly_var _ => false
  | poly_arr _ b => variable_head b
  | poly_abs _ q => variable_result q
  end.

Lemma result_view_alpha f p a :
  result_view f p a ->
  forall q env g, alpha_at env p q = true -> related_values env f g -> result_view g q a.
Proof.
  intros H. induction H as [f s t a H|f x p u a H IH];
    intros q env g Hal Hrel; destruct q; simpl in Hal; try discriminate.
  - apply Bool.andb_true_iff in Hal as [_ Ht].
    constructor. eapply type_view_alpha; eassumption.
  - eapply result_view_abs with (u := u).
    eapply IH; [exact Hal|now apply related_values_binder].
Qed.

Lemma result_view_subst_inv p : forall f g env next x u a dom cod,
  arrow_front p = Some (dom, cod) ->
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  substitution_agrees f g env x (if variable_result p then a else erase_type f u) p ->
  result_view f (subst_at env next x u p) a -> result_view g p a.
Proof.
  induction p as [y|p IHp q IHq|y p IH];
    intros f g env next x u a dom cod Hfront Hp Hu Henv Hagree Hview.
  - discriminate.
  - change (Nat.max (fresh_bound p) (fresh_bound q) <= next) in Hp.
    simpl in Hview. inversion Hview as [? ? ? ? Hbody|]; subst.
    constructor. eapply type_view_subst_inv; try eassumption; try lia.
    intros z Hz. apply Hagree. simpl. lia.
  - simpl in Hview. inversion Hview as [|? ? ? v ? Hbody]; subst.
    change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    apply result_view_abs with (u := v).
    apply (IH (bind_value f next v) (bind_value g y v) ((y, next) :: env)
      (S next) x u a dom cod); try assumption; try lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. intros entry Hentry. simpl in Hentry. lia.
    + cbn [variable_result] in Hagree. destruct (variable_result p) eqn:E.
      * eapply substitution_agrees_binder; try eassumption; lia.
      * rewrite (erase_type_agree (bind_value f next v) f u).
        -- eapply substitution_agrees_binder; try eassumption; lia.
        -- intros z Hz. unfold bind_value. apply free_below_bound in Hz.
           destruct (Nat.eqb next z) eqn:En; [apply Nat.eqb_eq in En; lia|reflexivity].
Qed.

Lemma result_view_inst_inv f x u p a :
  (exists dom cod, arrow_front p = Some (dom, cod)) ->
  result_view f (inst x u p) a -> result_view f (poly_abs x p) a.
Proof.
  intros (dom & cod & Hfront) Hview.
  set (v := if variable_result p then a else erase_type f u).
  apply result_view_abs with (u := v).
  eapply (result_view_subst_inv p f (bind_value f x v) [] _ x u a dom cod);
    try eassumption.
  - apply Nat.le_max_r.
  - apply Nat.le_max_l.
  - constructor.
  - intros z _. reflexivity.
Qed.

Lemma constant_result_view Gamma M p :
  type_assignment Gamma M p ->
  forall i source f a, M = pure_abs (pure_var (S i)) ->
    nth_error Gamma i = Some source -> result_view f p a -> type_view f source a.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros i source f a E Hsource Hview; try discriminate.
  - injection E as ->. inversion Hview; subst.
    eapply lookup_rigid_view; [exact HN|reflexivity|exact Hsource|exact H3].
  - eapply IH; try eassumption.
    eapply (result_view_alpha _ _ _ Hview s [] f).
    + now apply alpha_symmetric.
    + intros y z H. simpl in H. now apply Nat.eqb_eq in H as ->.
  - eapply IH; try eassumption. eapply result_view_inst_inv; [|exact Hview].
    exact (abstraction_arrow_front _ _ _ HM _ E).
  - inversion Hview as [|? ? ? v ? Hbody]; subst.
    apply (type_view_agree _ _ _ (IH _ _ _ _ eq_refl Hsource Hbody)).
    intros y Hy. unfold bind_value. destruct (Nat.eqb x y) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst y. exfalso.
    pose proof (proj1 (Forall_forall _ _) Hfree source (nth_error_In _ _ Hsource)).
    congruence.
Qed.

Lemma returning_body_view Gamma M p :
  type_assignment Gamma M p ->
  forall source f a, M = returning_probe_body ->
  nth_error Gamma 0 = Some source -> type_view f p a -> type_view f source a.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros source f a E Hsource Hview; try discriminate.
  - unfold returning_probe_body in E. injection E as -> ->.
    eapply constant_result_view; [exact HF|reflexivity|exact Hsource|].
    now constructor.
  - eapply IH; try eassumption.
    eapply (type_view_alpha _ _ _ Hview s [] f).
    + now apply alpha_symmetric.
    + intros y z H. simpl in H. now apply Nat.eqb_eq in H as ->.
  - eapply IH; try eassumption. now apply type_view_inst_inv in Hview.
  - inversion Hview as [| |? ? ? v ? Hbody]; subst.
    apply (type_view_agree _ _ _ (IH _ _ _ eq_refl Hsource Hbody)).
    intros y Hy. unfold bind_value. destruct (Nat.eqb x y) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. subst y. exfalso.
    pose proof (proj1 (Forall_forall _ _) Hfree source (nth_error_In _ _ Hsource)).
    congruence.
Qed.

Lemma related_values_resolve env f :
  related_values env
    (fun x => match resolve x env with Some y => f y | None => f x end) f.
Proof.
  intros x y H. induction env as [|[l r] env IH]; simpl in *.
  - now apply Nat.eqb_eq in H as ->.
  - destruct (Nat.eqb x l) eqn:E; [now apply Nat.eqb_eq in H as ->|].
    destruct (Nat.eqb y r); [discriminate|now apply IH].
Qed.

Lemma arrow_front_alpha_fields env p q s t a b :
  alpha_at env p q = true ->
  arrow_front p = Some (s, t) -> arrow_front q = Some (a, b) ->
  exists env', alpha_at env' s a = true /\ alpha_at env' t b = true.
Proof.
  revert env q. induction p as [x|l r|x p IH]; intros env q H H1 H2;
    destruct q as [y|c d|y q]; simpl in *; try discriminate.
  - injection H1 as -> ->. injection H2 as -> ->.
    exists env. now apply Bool.andb_true_iff in H.
  - eapply IH; eassumption.
Qed.

Lemma arrow_front_lengths p a b :
  arrow_front p = Some (a, b) ->
  left_arrows p = S (left_arrows a) /\ result_left_arrows p = left_arrows b.
Proof.
  induction p as [x|d c|x p IH]; simpl; intros H; try discriminate.
  - injection H as -> ->. now split.
  - now apply IH.
Qed.

Lemma variable_head_if_left_arrows p :
  0 < left_arrows p -> variable_head p = false.
Proof. induction p; simpl; intros H; [lia|reflexivity|now apply IHp]. Qed.

Lemma arrow_front_subst_fields p a b env next x u :
  arrow_front p = Some (a, b) ->
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  exists ren fresh,
    fresh_bound a <= fresh /\ fresh_bound b <= fresh /\ fresh_bound u <= fresh /\
    Forall (fun entry => snd entry < fresh) ren /\
    arrow_front (subst_at env next x u p) =
    Some (subst_at ren fresh x u a, subst_at ren fresh x u b).
Proof.
  revert env next.
  induction p as [y|c d|y p IH]; intros env next H Hp Hu Henv; try discriminate.
  - simpl in H. injection H as -> ->.
    change (Nat.max (fresh_bound a) (fresh_bound b) <= next) in Hp.
    exists env, next. repeat split; try assumption; try lia.
  - change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    cbn [subst_at arrow_front] in *. apply IH; try assumption; try lia.
    constructor; [simpl; lia|].
    eapply Forall_impl; [|exact Henv]. intros e He. simpl in He. lia.
Qed.

Lemma type_view_subst_forward p : forall f g env next x u a,
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  substitution_agrees f g env x (erase_type f u) p ->
  type_view g p a -> type_view f (subst_at env next x u p) a.
Proof.
  induction p as [y|p IHp q IHq|y p IH];
    intros f g env next x u a Hp Hu Henv Hagree Hview.
  - inversion Hview; subst. simpl. rewrite Hagree by (simpl; lia).
    destruct (resolve y env), (Nat.eqb x y); try constructor.
    apply erase_type_view.
  - change (Nat.max (fresh_bound p) (fresh_bound q) <= next) in Hp.
    inversion Hview; subst. simpl.
    rewrite <- (erase_type_subst p f g env next x u),
      <- (erase_type_subst q f g env next x u);
      try constructor; try assumption; try lia;
      intros z Hz; apply Hagree; change (z < Nat.max (fresh_bound p) (fresh_bound q)); lia.
  - inversion Hview as [| |? ? ? v ? Hbody]; subst.
    change (Nat.max (S y) (fresh_bound p) <= next) in Hp.
    simpl. apply view_forall with (u := v).
    apply (IH (bind_value f next v) (bind_value g y v) ((y, next) :: env)
      (S next) x u a); try assumption; try lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. intros entry Hentry. simpl in Hentry. lia.
    + rewrite (erase_type_agree (bind_value f next v) f u).
      * apply substitution_agrees_binder; assumption || lia.
      * intros z Hz. unfold bind_value. apply free_below_bound in Hz.
        destruct (Nat.eqb next z) eqn:En; [apply Nat.eqb_eq in En; lia|reflexivity].
Qed.

Lemma returning_probe_type_view Gamma M p :
  type_assignment Gamma M p -> M = returning_probe ->
  forall s t, arrow_front p = Some (s, t) -> 0 < left_arrows s ->
  forall f a, type_view f t a -> type_view f s a.
Proof.
  intros H. induction H as
    [Gamma k p Hlook
    |Gamma F A d p HF IHF HA IHA
    |Gamma N d p HN IHN
    |Gamma M q p HM IH Halpha
    |Gamma M x q u HM IH
    |Gamma M q x Hfree HM IH];
    intros E s t Hfront Hlength f a Hview; try discriminate.
  - unfold returning_probe in E. injection E as ->.
    simpl in Hfront. injection Hfront as <- <-.
    eapply returning_body_view; [exact HN|reflexivity|reflexivity|exact Hview].
  - destruct (abstraction_arrow_front _ _ _ HM _ E) as (s' & t' & Hraw).
    destruct (arrow_front_alpha_fields [] _ _ _ _ _ _ Halpha Hraw Hfront)
      as (env & Hs & Ht).
    set (g := fun y => match resolve y env with Some z => f z | None => f y end).
    assert (Hrel : related_values env g f) by apply related_values_resolve.
    refine (type_view_alpha g s' a _ s env f Hs Hrel).
    apply (IH E s' t' Hraw).
    + now rewrite (proj1 (left_arrows_alpha_at _ _ _ Hs)).
    + refine (type_view_alpha f t a Hview t' (flip_pairs env) g _ _).
      * now rewrite <- (alpha_at_flip env t' t).
      * intros y z Hzy. symmetry. apply Hrel.
        now rewrite (same_var_flip env z y).
  - destruct (abstraction_arrow_front _ _ _ HM _ E) as (s' & t' & Hraw).
    pose proof (returning_probe_left_binding _ _ _ HM E) as Htag.
    pose proof (left_profile_inst x u q ltac:(rewrite Htag; discriminate)) as Hprof.
    unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
    repeat rewrite left_path_length in Hprof. simpl in Hprof.
    destruct (arrow_front_lengths _ _ _ Hraw) as [Hs' Ht'].
    destruct (arrow_front_lengths _ _ _ Hfront) as [Hs Ht].
    simpl in Hs', Ht'.
    assert (Hlen' : 0 < left_arrows s') by lia.
    pose proof (returning_probe_contract _ _ _ HM E) as Hcontra.
    assert (Hvar : variable_head t' = false).
    { apply variable_head_if_left_arrows. simpl in Hcontra. lia. }
    destruct (arrow_front_subst_fields q s' t' [] (Nat.max (fresh_bound u) (fresh_bound q))
      x u Hraw (Nat.le_max_r _ _) (Nat.le_max_l _ _) (Forall_nil _))
      as (env & next & Hbs & Hbt & Hbu & Henv & Hsub).
    change (arrow_front (inst x u q) =
      Some (subst_at env next x u s', subst_at env next x u t')) in Hsub.
    rewrite Hfront in Hsub. injection Hsub as -> ->.
    set (g := fun y => match resolve y env with Some z => f z
      | None => if Nat.eqb x y then erase_type f u else f y end).
    eapply type_view_subst_forward with (g := g); [exact Hbs|exact Hbu|exact Henv| |].
    + intros y Hy. reflexivity.
    + apply (IH E s' t' Hraw Hlen'). eapply type_view_subst_inv;
        [exact Hbt|exact Hbu|exact Henv| |exact Hview].
      rewrite Hvar. intros y Hy. reflexivity.
  - eapply IH; eassumption.
Qed.

Lemma application_value_view Gamma M p :
  type_assignment Gamma M p ->
  forall F A f a, M = pure_app F A -> type_view f p a ->
  exists s t g, type_assignment Gamma F (poly_arr s t) /\
    type_assignment Gamma A s /\ type_view g t a.
Proof.
  intros H. induction H as
    [Gamma j p Hlookup
    |Gamma F A s p HF IHF HA IHA
    |Gamma N s p HN IHN
    |Gamma M s p HM IH Halpha
    |Gamma M x s u HM IH
    |Gamma M s x Hfree HM IH];
    intros F' A' f a E Hview; try discriminate.
  - injection E as <- <-. now exists s, p, f.
  - eapply IH; [exact E|].
    eapply (type_view_alpha _ _ _ Hview s [] f).
    + now apply alpha_symmetric.
    + intros y z H. simpl in H. now apply Nat.eqb_eq in H as ->.
  - exact (IH F' A' f a E (type_view_inst_inv _ _ _ _ _ Hview)).
  - inversion Hview as [| |? ? ? v ? Hbody]; subst.
    eapply IH; [reflexivity|exact Hbody].
Qed.

Lemma returning_application_view Gamma i source A p f a :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  1 < left_arrows source ->
  type_assignment Gamma (pure_app (pure_var i) A) p -> type_view f p a ->
  exists s t g, type_assignment Gamma (pure_var i) (poly_arr s t) /\ type_view g s a.
Proof.
  intros Hsource Hlook Hlength Htype Hview.
  destruct (application_value_view _ _ _ Htype _ _ _ _ eq_refl Hview)
    as (s & t & g & Hfun & Harg & Hout).
  exists s, t, g. split; [exact Hfun|].
  pose proof (returning_probe_left_binding _ _ _ Hsource eq_refl) as Htag.
  pose proof (lookup_left_profile _ _ _ Hfun i source eq_refl Hlook
    ltac:(rewrite Htag; discriminate)) as Hprof.
  unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
  repeat rewrite left_path_length in Hprof. simpl in Hprof.
  assert (Hclosed : type_assignment [] returning_probe (poly_arr s t)).
  { eapply replay_lookup_empty; eauto. }
  eapply returning_probe_type_view; [exact Hclosed|reflexivity|reflexivity|lia|exact Hout].
Qed.

Fixpoint exposed_left (p : poly_type) : option nat :=
  match p with
  | poly_var x => Some x
  | poly_arr l _ => exposed_left l
  | poly_abs x q =>
      match exposed_left q with
      | None => None
      | Some y => if Nat.eqb x y then None else Some y
      end
  end.

Fixpoint term_left_arrows (s : term) : nat :=
  match s with atom _ => 0 | arr l _ => S (term_left_arrows l) end.

Fixpoint term_left_atom (s : term) : nat :=
  match s with atom x => x | arr l _ => term_left_atom l end.

Lemma exposed_left_erase p x f :
  exposed_left p = Some x ->
  term_left_arrows (erase_type f p) = left_arrows p + term_left_arrows (f x) /\
  term_left_atom (erase_type f p) = term_left_atom (f x).
Proof.
  revert f. induction p as [y|l IHl r IHr|y p IH]; simpl; intros f H.
  - injection H as ->. now split.
  - destruct (IHl f H) as [Hl Ha]. now rewrite Hl, Ha.
  - destruct (exposed_left p) as [z|] eqn:Ep; try discriminate.
    destruct (Nat.eqb y z) eqn:Ey; try discriminate.
    injection H as ->. specialize (IH (bind_value f y (atom 0)) eq_refl).
    now unfold bind_value in IH; rewrite Ey in IH.
Qed.

Lemma exposed_left_view f p a :
  type_view f p a ->
  forall x, exposed_left p = Some x ->
    term_left_arrows a = left_arrows p + term_left_arrows (f x) /\
    term_left_atom a = term_left_atom (f x).
Proof.
  intros H. induction H as [f y|f s t|f y p u a H IH]; simpl; intros x E.
  - now injection E as ->.
  - destruct (exposed_left_erase _ _ f E) as [H1 H2]. now rewrite H1, H2.
  - destruct (exposed_left p) as [z|] eqn:Ep; try discriminate.
    destruct (Nat.eqb y z) eqn:Ey; try discriminate.
    injection E as ->. specialize (IH _ eq_refl).
    now unfold bind_value in IH; rewrite Ey in IH.
Qed.

Fixpoint mark_at (path : list bool) (s : term) : bool :=
  match path with
  | [] => match s with atom x => Nat.eqb x 1 | arr _ _ => false end
  | b :: rest =>
      match s with atom _ => false | arr l r => mark_at rest (if b then r else l) end
  end.

Definition marks_le (s t : term) := forall path, mark_at path s = true -> mark_at path t = true.

Lemma mark_at_marked_tree path s :
  mark_at path s =
  match marked_tree s with Some t => mark_at path t | None => false end.
Proof.
  revert path. induction s as [x|l IHl r IHr]; intros [|b path]; simpl.
  - now destruct (Nat.eqb x 1).
  - now destruct (Nat.eqb x 1).
  - now destruct (marked_tree l), (marked_tree r).
  - destruct b; [rewrite IHr|rewrite IHl];
      destruct (marked_tree l), (marked_tree r); try reflexivity;
      now destruct path.
Qed.

Lemma erase_marks_le p f g :
  (forall x, free x p = true -> marks_le (f x) (g x)) ->
  marks_le (erase_type f p) (erase_type g p).
Proof.
  revert f g. induction p as [x|l IHl r IHr|x p IH]; simpl; intros f g H.
  - apply H. apply Nat.eqb_refl.
  - intros [|b path] Hpath; [discriminate|].
    destruct b; simpl in *.
    + eapply IHr; [|exact Hpath]. intros y Hy. apply H. rewrite Hy.
      now destruct (free y l).
    + eapply IHl; [|exact Hpath]. intros y Hy. apply H. now rewrite Hy.
  - apply IH. intros y Hy. unfold bind_value. destruct (Nat.eqb x y) eqn:E.
    + intros path Hpath. exact Hpath.
    + apply H. now rewrite Nat.eqb_sym, E, Hy.
Qed.

Lemma erase_marks_view f p a :
  type_view f p a -> marks_le (erase_type f p) a.
Proof.
  intros H. induction H as [f x|f p q|f x p u a H IH]; simpl; try (intros path E; exact E).
  intros path E. apply IH.
  eapply erase_marks_le; [|exact E].
  intros y Hy. unfold bind_value. destruct (Nat.eqb x y) eqn:Ey.
  - now intros [|b rest].
  - intros addr Ha. exact Ha.
Qed.

Lemma first_binder_mark_transfer x p f a :
  type_view f (poly_abs x p) a -> exposed_left p = Some x ->
  term_left_arrows a = left_arrows p -> term_left_atom a = 1 ->
  marks_le (erase_type (bind_value (fun _ => atom 0) x (atom 1)) p) a.
Proof.
  intros H Hexposed Hlen Hatom.
  inversion H as [| |? ? ? u ? Hu]; subst.
  destruct (exposed_left_view _ _ _ Hu _ Hexposed) as [Ha Hb].
  unfold bind_value in Ha, Hb. rewrite Nat.eqb_refl in Ha, Hb.
  assert (E : u = atom 1).
  { destruct u as [y|l r]; simpl in *; [congruence|lia]. }
  subst u. intros path Hpath. apply (erase_marks_view _ _ _ Hu).
  eapply erase_marks_le; [|exact Hpath].
  intros y Hy. unfold bind_value. destruct (Nat.eqb x y).
  - intros addr E. exact E.
  - now intros [|b rest].
Qed.

Definition binder_marks x p := erase_type (bind_value (fun _ => atom 0) x (atom 1)) p.

Lemma erase_left_arrows_fixed p f :
  (forall x, term_left_arrows (f x) = 0) ->
  term_left_arrows (erase_type f p) = left_arrows p.
Proof.
  revert f. induction p as [x|l IHl r IHr|x p IH]; simpl; intros f H.
  - apply H.
  - now rewrite IHl.
  - apply IH. intros y. unfold bind_value. now destruct (Nat.eqb x y).
Qed.

Lemma erase_left_atom_exposed p f :
  term_left_atom (erase_type f p) =
    match exposed_left p with Some x => term_left_atom (f x) | None => 0 end.
Proof.
  revert f. induction p as [x|l IHl r IHr|x p IH]; simpl; intros f.
  - reflexivity.
  - apply IHl.
  - rewrite IH. destruct (exposed_left p) as [y|]; [|reflexivity].
    unfold bind_value. now destruct (Nat.eqb x y).
Qed.

Lemma binder_marks_length x p :
  term_left_arrows (binder_marks x p) = left_arrows p.
Proof.
  unfold binder_marks. apply erase_left_arrows_fixed.
  intros y. unfold bind_value. now destruct (Nat.eqb x y).
Qed.

Lemma binder_marks_owner x p :
  term_left_atom (binder_marks x p) = 1 <-> exposed_left p = Some x.
Proof.
  unfold binder_marks. rewrite erase_left_atom_exposed.
  destruct (exposed_left p) as [y|]; [|split; discriminate].
  unfold bind_value. destruct (Nat.eqb x y) eqn:E; simpl.
  - apply Nat.eqb_eq in E as ->. now split.
  - split; [discriminate|intros H; injection H as ->; now rewrite Nat.eqb_refl in E].
Qed.

Lemma mark_at_left_address s :
  mark_at (repeat false (term_left_arrows s)) s = Nat.eqb (term_left_atom s) 1.
Proof. induction s; simpl; auto. Qed.

Lemma input_scope_front p x d r :
  arrow_front p = Some (poly_abs x d, r) -> input_scope p = (true, binder_tree x d).
Proof.
  induction p as [y|p q|y p IH]; simpl; intros H; try discriminate.
  - now injection H as -> ->.
  - now apply IH.
Qed.

Lemma binder_tree_marks_equal x y p q :
  binder_tree x p = binder_tree y q ->
  forall path, mark_at path (binder_marks x p) = mark_at path (binder_marks y q).
Proof.
  intros H path. rewrite !mark_at_marked_tree.
  change (match binder_tree x p with Some s => mark_at path s | None => false end =
          match binder_tree y q with Some t => mark_at path t | None => false end).
  now rewrite H.
Qed.

Lemma returning_lookup_marks Gamma i P x d r s t :
  type_assignment [] returning_probe P -> arrow_front P = Some (poly_abs x d, r) ->
  exposed_left d = Some x -> nth_error Gamma i = Some P ->
  type_assignment Gamma (pure_var i) (poly_arr s t) ->
  exists y body,
    s = poly_abs y body /\ exposed_left body = Some y /\ left_arrows body = left_arrows d /\
    binder_tree y body = binder_tree x d.
Proof.
  intros HP Hfront Hown Hlook Hfun.
  pose proof (input_scope_front _ _ _ _ Hfront) as Hscope.
  pose proof (lookup_input_scope _ _ _ Hfun i P eq_refl Hlook
    ltac:(now rewrite Hscope)) as Hscoped.
  rewrite Hscope in Hscoped.
  destruct s as [y|b c|y body]; try discriminate.
  simpl in Hscoped. injection Hscoped as Hrow.
  pose proof (returning_probe_left_binding _ _ _ HP eq_refl) as Htag.
  pose proof (lookup_left_profile _ _ _ Hfun i P eq_refl Hlook
    ltac:(rewrite Htag; discriminate)) as Hprof.
  unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
  repeat rewrite left_path_length in Hprof. simpl in Hprof.
  destruct (arrow_front_lengths _ _ _ Hfront) as [Hlen _].
  assert (E : left_arrows body = left_arrows d) by (simpl in Hlen; lia).
  exists y, body. repeat split; try assumption.
  apply binder_marks_owner. apply Nat.eqb_eq.
  rewrite <- mark_at_left_address, binder_marks_length, E.
  rewrite (binder_tree_marks_equal _ _ _ _ Hrow).
  rewrite <- (binder_marks_length x d), mark_at_left_address.
  now rewrite (proj2 (binder_marks_owner x d) Hown).
Qed.

Lemma returning_probe_cross_marks Gamma i j P Q x y d e r s A p :
  type_assignment [] returning_probe P -> type_assignment [] returning_probe Q ->
  arrow_front P = Some (poly_abs x d, r) -> arrow_front Q = Some (poly_abs y e, s) ->
  exposed_left d = Some x -> exposed_left e = Some y ->
  nth_error Gamma i = Some P -> nth_error Gamma j = Some Q ->
  0 < left_arrows e -> left_arrows d = left_arrows e ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  marks_le (binder_marks y e) (binder_marks x d).
Proof.
  intros HP HQ Hd He Hxo Hyo Hi Hj Hpos Hlen Htype.
  destruct (application_types _ _ _ Htype _ _ eq_refl) as (a & b & Hfun & Harg).
  destruct (returning_lookup_marks _ _ _ _ _ _ _ _ HP Hd Hxo Hi Hfun)
    as (u & body & -> & Howner & Hlength & Hrow).
  assert (Hview : type_view (fun _ => atom 0) (poly_abs u body) (binder_marks u body)).
  { apply view_forall with (u := atom 1). apply erase_type_view. }
  assert (HposQ : 1 < left_arrows Q).
  { destruct (arrow_front_lengths _ _ _ He) as [E _]. simpl in E. lia. }
  destruct (returning_application_view _ _ _ _ _ _ _ HQ Hj HposQ Harg Hview)
    as (c & t & g & Hfun' & Hview').
  destruct (returning_lookup_marks _ _ _ _ _ _ _ _ HQ He Hyo Hj Hfun')
    as (v & content & -> & Howner' & Hlength' & Hrow').
  assert (Hmark : marks_le (binder_marks v content) (binder_marks u body)).
  { eapply first_binder_mark_transfer; [exact Hview'|exact Howner'| |].
    - rewrite binder_marks_length. lia.
    - now apply binder_marks_owner. }
  intros path Hpath.
  rewrite <- (binder_tree_marks_equal _ _ _ _ Hrow).
  apply Hmark. now rewrite (binder_tree_marks_equal _ _ _ _ Hrow').
Qed.

Lemma returning_probe_cross_mark_equivalence Gamma i j P Q x y d e r s A B p q :
  type_assignment [] returning_probe P -> type_assignment [] returning_probe Q ->
  arrow_front P = Some (poly_abs x d, r) -> arrow_front Q = Some (poly_abs y e, s) ->
  exposed_left d = Some x -> exposed_left e = Some y ->
  nth_error Gamma i = Some P -> nth_error Gamma j = Some Q ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  type_assignment Gamma (pure_app (pure_var j) (pure_app (pure_var i) B)) q ->
  forall path, mark_at path (binder_marks x d) = mark_at path (binder_marks y e).
Proof.
  intros HP HQ Hd He Hxo Hyo Hi Hj H1 H2.
  pose proof (returning_probe_cross_equal _ _ _ _ _ _ _ _ _ HP HQ Hi Hj H1 H2) as Hlen.
  destruct (arrow_front_lengths _ _ _ Hd) as [ED _].
  destruct (arrow_front_lengths _ _ _ He) as [EE _]. simpl in ED, EE.
  assert (Hleft : left_arrows d = left_arrows e) by lia.
  destruct (Nat.eq_dec (left_arrows e) 0) as [Hzero|Hpos].
  - assert (H : forall x p, left_arrows p = 0 -> exposed_left p = Some x ->
      binder_marks x p = atom 1).
    { intros z body Hzero' Howner.
      pose proof (binder_marks_length z body) as Hlength.
      pose proof (proj2 (binder_marks_owner z body) Howner) as Hatom.
      destruct (binder_marks z body); simpl in *; [congruence|lia]. }
    now rewrite (H x d), (H y e) by (try lia; assumption).
  - pose proof (returning_probe_cross_marks _ _ _ _ _ _ _ _ _ _ _ _ _
      HP HQ Hd He Hxo Hyo Hi Hj ltac:(lia) Hleft H1) as Hright.
    pose proof (returning_probe_cross_marks _ _ _ _ _ _ _ _ _ _ _ _ _
      HQ HP He Hd Hyo Hxo Hj Hi ltac:(lia) (eq_sym Hleft) H2) as Hleft'.
    intros path. destruct (mark_at path (binder_marks x d)) eqn:E.
    + symmetry. now apply Hleft'.
    + destruct (mark_at path (binder_marks y e)) eqn:F; [|reflexivity].
      specialize (Hright _ F). congruence.
Qed.

Lemma marked_tree_some_address s t :
  marked_tree s = Some t -> exists path, mark_at path s = true.
Proof.
  revert t. induction s as [x|l IHl r IHr]; simpl; intros t H.
  - destruct (Nat.eqb x 1) eqn:E; [now exists []|discriminate].
  - destruct (marked_tree l) as [u|] eqn:El.
    + destruct (IHl _ eq_refl) as [addr E]. now exists (false :: addr).
    + destruct (marked_tree r) as [v|] eqn:Er; [|discriminate].
      destruct (IHr _ eq_refl) as [addr E]. now exists (true :: addr).
Qed.

Lemma marked_tree_ext s t :
  (forall path, mark_at path s = mark_at path t) ->
  marked_tree s = marked_tree t.
Proof.
  revert t. induction s as [x|l IHl r IHr]; intros [y|c d] H; simpl.
  - exact (f_equal (fun b : bool => if b then Some (atom 1) else None) (H [])).
  - pose proof (H []) as E. simpl in E. rewrite E.
    destruct (marked_tree (arr c d)) as [tree|] eqn:Et; [|exact (eq_sym Et)].
    exfalso. destruct (marked_tree_some_address _ _ Et) as [[|b path] Hp].
    + discriminate.
    + now rewrite <- H in Hp.
  - pose proof (H []) as E. simpl in E. rewrite <- E.
    destruct (marked_tree (arr l r)) as [tree|] eqn:Et; [|exact Et].
    exfalso. destruct (marked_tree_some_address _ _ Et) as [[|b path] Hp].
    + discriminate.
    + now rewrite H in Hp.
  - rewrite (IHl c), (IHr d); [reflexivity| |].
    + intros path. exact (H (true :: path)).
    + intros path. exact (H (false :: path)).
Qed.

Lemma returning_probe_cross_marked_tree Gamma i j P Q x y d e r s A B p q :
  type_assignment [] returning_probe P -> type_assignment [] returning_probe Q ->
  arrow_front P = Some (poly_abs x d, r) -> arrow_front Q = Some (poly_abs y e, s) ->
  exposed_left d = Some x -> exposed_left e = Some y ->
  nth_error Gamma i = Some P -> nth_error Gamma j = Some Q ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  type_assignment Gamma (pure_app (pure_var j) (pure_app (pure_var i) B)) q ->
  binder_tree x d = binder_tree y e.
Proof.
  intros HP HQ Hd He Hxo Hyo Hi Hj H1 H2.
  change (marked_tree (binder_marks x d) = marked_tree (binder_marks y e)).
  apply marked_tree_ext.
  exact (returning_probe_cross_mark_equivalence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    HP HQ Hd He Hxo Hyo Hi Hj H1 H2).
Qed.

(* The first binder need not own the leftmost leaf. Find its owner among
   the leading binders before taking the protected tree. *)
Fixpoint leading_owner (p : poly_type) : option (nat * poly_type) :=
  match p with
  | poly_abs x q =>
      match exposed_left q with
      | Some y => if Nat.eqb x y then Some (x, q) else leading_owner q
      | None => leading_owner q
      end
  | _ => None
  end.

Lemma exposed_left_alpha_at env p q :
  alpha_at env p q = true ->
  match exposed_left p, exposed_left q with
  | None, None => True
  | Some x, Some y => same_var env x y = true
  | _, _ => False
  end.
Proof.
  revert env q. induction p as [x|a IHa b IHb|x p IH]; intros env q H;
    destruct q as [y|c d|y q]; simpl in *; try discriminate.
  - exact H.
  - apply Bool.andb_true_iff in H as [Ha _]. now apply IHa.
  - specialize (IH ((x, y) :: env) q H).
    destruct (exposed_left p) as [z|], (exposed_left q) as [w|];
      simpl in *; try contradiction; try exact I.
    rewrite (Nat.eqb_sym z x), (Nat.eqb_sym w y) in IH.
    now destruct (Nat.eqb x z), (Nat.eqb y w).
Qed.

Lemma leading_owner_exposed_none p x body :
  leading_owner p = Some (x, body) -> exposed_left p = None.
Proof.
  induction p as [y|a b|y p IH]; simpl; intros H; try discriminate.
  destruct (exposed_left p) eqn:E; [|reflexivity].
  destruct (Nat.eqb y n); [reflexivity|].
  exact (IH H).
Qed.

Lemma exposed_left_subst_owned p env next x u y z :
  Forall (fun entry => snd entry < next) env ->
  resolve y env = Some z -> exposed_left p = Some y ->
  exposed_left (subst_at env next x u p) = Some z.
Proof.
  revert env next. induction p as [v|a IHa b IHb|v p IH]; simpl;
    intros env next Henv Hres Hexp.
  - injection Hexp as ->. now rewrite Hres.
  - now apply IHa.
  - destruct (exposed_left p) as [w|] eqn:E; try discriminate.
    destruct (Nat.eqb v w) eqn:Ev; try discriminate.
    injection Hexp as <-.
    assert (Henv' : Forall (fun entry => snd entry < S next) ((v, next) :: env)).
    { constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. intros entry He. simpl in He. lia. }
    rewrite (IH ((v, next) :: env) (S next)); [|exact Henv'| |reflexivity].
    + pose proof (resolve_below _ _ _ _ Henv Hres) as Hz.
      destruct (Nat.eqb next z) eqn:Ez; [apply Nat.eqb_eq in Ez; lia|reflexivity].
    + simpl. now rewrite Nat.eqb_sym, Ev.
Qed.

Lemma leading_owner_subst p env next x u y body :
  fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  leading_owner p = Some (y, body) ->
  exists z body', leading_owner (subst_at env next x u p) = Some (z, body') /\
    binder_tree z body' = binder_tree y body.
Proof.
  revert env next.
  induction p as [v|a b|v p IH]; intros env next Hp Hu Henv Howner; try discriminate.
  change (Nat.max (S v) (fresh_bound p) <= next) in Hp.
  assert (Henv' : Forall (fun entry => snd entry < S next) ((v, next) :: env)).
  { constructor; [simpl; lia|].
    eapply Forall_impl; [|exact Henv]. intros entry He. simpl in He. lia. }
  assert (Hold : leading_owner p = Some (y, body) \/ exposed_left p = Some v).
  { simpl in Howner. destruct (exposed_left p) as [w|] eqn:E; [|now left].
    destruct (Nat.eqb v w) eqn:Ev; [right|now left].
    now apply Nat.eqb_eq in Ev as ->. }
  destruct Hold as [Hold|Hcurrent].
  - destruct (IH ((v, next) :: env) (S next) ltac:(lia) ltac:(lia) Henv' Hold)
      as (z & body' & Hmark & Htree).
    exists z, body'. simpl. rewrite (leading_owner_exposed_none _ _ _ Hmark).
    now split.
  - simpl in Howner. rewrite Hcurrent, Nat.eqb_refl in Howner. injection Howner as <- <-.
    exists next, (subst_at ((v, next) :: env) (S next) x u p). split.
    + simpl. rewrite (exposed_left_subst_owned p ((v, next) :: env) (S next) x u v next);
        try assumption.
      * now rewrite Nat.eqb_refl.
      * simpl. now rewrite Nat.eqb_refl.
    + apply binder_tree_rename_subst; [change (Nat.max (S v) (fresh_bound p) <= next); lia|assumption|assumption].
Qed.

Lemma leading_owner_alpha_at env p q x body :
  alpha_at env p q = true ->
  leading_owner p = Some (x, body) ->
  exists y body', leading_owner q = Some (y, body') /\ binder_tree y body' = binder_tree x body.
Proof.
  revert env q.
  induction p as [v|a b|v p IH]; intros env q H Howner; try discriminate.
  destruct q as [w|c d|w q]; simpl in H; try discriminate.
  pose proof (exposed_left_alpha_at _ _ _ H) as E.
  simpl in Howner. simpl.
  destruct (exposed_left p) as [b|] eqn:Ep, (exposed_left q) as [d|] eqn:Eq;
    try contradiction.
  - simpl in E. rewrite (Nat.eqb_sym b v), (Nat.eqb_sym d w) in E.
    destruct (Nat.eqb v b), (Nat.eqb w d); try discriminate.
    + injection Howner as <- <-. exists w, q. split; [reflexivity|].
      unfold binder_tree. f_equal. symmetry.
      apply (erase_type_alpha p q ((v, w) :: env)); [exact H|].
      apply related_values_binder. intros l r _. reflexivity.
    + eapply IH; eassumption.
  - eapply IH; eassumption.
Qed.

Lemma leading_owner_exists p :
  snd (left_profile p) = inl 0 -> exists x d, leading_owner p = Some (x, d).
Proof.
  assert (E : forall p, forall x,
    exposed_left p = Some x <-> snd (left_profile p) = inr x).
  { intro q. induction q as [y|l IHl r IHr|y q IH]; intros x.
    - change (Some y = Some x <-> inr y = (@inr nat nat x)).
      split; congruence.
    - cbn [exposed_left]. rewrite IHl.
      unfold left_profile at 2. simpl.
      change (snd (left_profile l) = inr x <->
        snd (left_path (fun k => shift_left_name (inr k)) 1 l) = inr x).
      rewrite left_path_shift. simpl.
      change (snd (left_profile l) = inr x <-> shift_left_name (snd (left_profile l)) = inr x).
      destruct (snd (left_profile l)) as [n|z]; [split; discriminate|reflexivity].
    - rewrite left_profile_gen. simpl.
      destruct (exposed_left q) as [z|] eqn:Ep.
      + pose proof (proj1 (IH z) eq_refl) as E. rewrite E. simpl.
        unfold bind_left. destruct (Nat.eqb y z); split; congruence.
      + destruct (snd (left_profile q)) as [n|z] eqn:Hp.
        * split; discriminate.
        * exact (False_rect _ (ltac:(pose proof (proj2 (IH z) eq_refl) as E; discriminate))). }
  induction p as [y|l IHl r IHr|y p IH]; intros H.
  - discriminate.
  - destruct (head_binding_is_forall _ H) as [x [q Hq]]. discriminate.
  - simpl. rewrite left_profile_gen in H. simpl in H.
    destruct (exposed_left p) as [z|] eqn:Ep.
    + rewrite (proj1 (E p z) Ep) in H. simpl in H. unfold bind_left in H.
      destruct (Nat.eqb y z); [eauto|discriminate].
    + destruct (snd (left_profile p)) as [n|z] eqn:Hp; simpl in H.
      * now apply IH.
      * pose proof (proj2 (E p z) Hp). congruence.
Qed.

Lemma leading_owner_shape p x body :
  leading_owner p = Some (x, body) ->
  exposed_left body = Some x /\ left_arrows p = left_arrows body.
Proof.
  induction p as [y|l r|y p IH]; simpl; intros H; try discriminate.
  destruct (exposed_left p) as [z|] eqn:Ep; [|now apply IH].
  destruct (Nat.eqb y z) eqn:E; [|now apply IH].
  injection H as -> ->. apply Nat.eqb_eq in E as ->. now split.
Qed.

Definition owner_input (p : poly_type) : option (option term) :=
  match arrow_front p with
  | Some (a, _) => option_map (fun '(x, b) => binder_tree x b) (leading_owner a)
  | None => None
  end.

Lemma owner_input_subst p row env next x u :
  owner_input p = Some row -> fresh_bound p <= next -> fresh_bound u <= next ->
  Forall (fun entry => snd entry < next) env ->
  owner_input (subst_at env next x u p) = Some row.
Proof.
  unfold owner_input. intros H Hp Hu Henv.
  destruct (arrow_front p) as [[a b]|] eqn:E; [|discriminate].
  destruct (leading_owner a) as [[y body]|] eqn:Ey; [|discriminate].
  injection H as <-.
  destruct (arrow_front_subst_fields p a b env next x u E Hp Hu Henv)
    as (ren & fresh & Hba & Hbb & Hbu & Hren & Hsub).
  rewrite Hsub.
  destruct (leading_owner_subst a ren fresh x u y body Hba Hbu Hren Ey)
    as (z & body' & Howner & Htree).
  rewrite Howner. cbn. now rewrite Htree.
Qed.

Lemma owner_input_alpha p q row :
  alpha p q -> owner_input p = Some row -> owner_input q = Some row.
Proof.
  unfold owner_input. intros Halpha H.
  destruct (arrow_front p) as [[a b]|] eqn:E; [|discriminate].
  destruct (leading_owner a) as [[y body]|] eqn:Ey; [|discriminate].
  injection H as <-.
  destruct (arrow_front_alpha_exists [] _ _ Halpha ltac:(eauto)) as (c & d & E').
  destruct (arrow_front_alpha_fields [] _ _ _ _ _ _ Halpha E E') as (env & Hc & Hd).
  destruct (leading_owner_alpha_at _ _ _ _ _ Hc Ey) as (z & body' & Howner & Htree).
  rewrite E', Howner. cbn. now rewrite Htree.
Qed.

Lemma lookup_owner_input Gamma M p :
  type_assignment Gamma M p ->
  forall i source row, M = pure_var i -> nth_error Gamma i = Some source ->
  owner_input source = Some row -> owner_input p = Some row.
Proof.
  intros H. induction H as
    [Gamma k p Hlook
    |Gamma F A s p HF IHF HA IHA
    |Gamma M s p HM IH
    |Gamma M s p HM IH Hal
    |Gamma M y s u HM IH
    |Gamma M s y Hfree HM IH];
    intros i source row E Hsource Hrow; try discriminate.
  - injection E as ->. rewrite Hlook in Hsource. now injection Hsource as <-.
  - eapply owner_input_alpha; [exact Hal|]. eapply IH; eassumption.
  - specialize (IH _ _ _ E Hsource Hrow).
    change (owner_input s = Some row) in IH. unfold inst.
    eapply owner_input_subst; [exact IH|apply Nat.le_max_r|apply Nat.le_max_l|constructor].
  - exact (IH _ _ _ E Hsource Hrow).
Qed.

Lemma arrow_front_owner_binding p a b :
  arrow_front p = Some (a, b) -> snd (left_profile p) = inl 1 ->
  snd (left_profile a) = inl 0.
Proof.
  induction p as [x|l r|x p IH]; intros Hfront Htag; try discriminate.
  - simpl in Hfront. injection Hfront as -> ->.
    unfold left_profile in Htag. simpl in Htag.
    change (snd (left_path (fun z => shift_left_name (inr z)) 1 a) = inl 1) in Htag.
    rewrite left_path_shift in Htag. simpl in Htag.
    change (shift_left_name (snd (left_profile a)) = inl 1) in Htag.
    destruct (snd (left_profile a)) as [n|y]; [|discriminate].
    destruct n; [reflexivity|discriminate].
  - apply IH; [exact Hfront|].
    rewrite left_profile_gen in Htag. simpl in Htag.
    destruct (snd (left_profile p)) as [n|y]; [exact Htag|].
    unfold map_left_name, bind_left in Htag. now destruct (Nat.eqb x y).
Qed.

Lemma leading_owner_canonical_view p x body :
  leading_owner p = Some (x, body) ->
  type_view (fun _ => atom 0) p (binder_marks x body).
Proof.
  induction p as [y|l r|y p IH]; simpl; intros H; try discriminate.
  destruct (exposed_left p) as [z|] eqn:E.
  - destruct (Nat.eqb y z) eqn:Ey.
    + injection H as <- <-. apply view_forall with (u := atom 1). apply erase_type_view.
    + apply view_forall with (u := atom 0). eapply type_view_agree; [exact (IH H)|].
      intros v _. unfold bind_value. now destruct (Nat.eqb y v).
  - apply view_forall with (u := atom 0). eapply type_view_agree; [exact (IH H)|].
    intros v _. unfold bind_value. now destruct (Nat.eqb y v).
Qed.

Lemma leading_owner_mark_transfer p x body f a :
  leading_owner p = Some (x, body) -> type_view f p a ->
  term_left_arrows a = left_arrows p -> term_left_atom a = 1 ->
  marks_le (binder_marks x body) a.
Proof.
  revert f a. induction p as [y|l r|y p IH]; intros f a H Hview Hlen Hatom; try discriminate.
  inversion Hview as [| |? ? ? v ? Hbody]; subst.
  simpl in H, Hlen. destruct (exposed_left p) as [z|] eqn:E; [|eauto].
  destruct (Nat.eqb y z) eqn:Ey; [|eauto].
  injection H as <- <-. apply Nat.eqb_eq in Ey as ->.
  eapply first_binder_mark_transfer; eassumption.
Qed.

Lemma returning_lookup_owner Gamma i P d r x body s t :
  type_assignment [] returning_probe P -> arrow_front P = Some (d, r) ->
  leading_owner d = Some (x, body) -> nth_error Gamma i = Some P ->
  type_assignment Gamma (pure_var i) (poly_arr s t) ->
  exists y body',
    leading_owner s = Some (y, body') /\ left_arrows body' = left_arrows body /\
    binder_tree y body' = binder_tree x body.
Proof.
  intros HP Hfront Howner Hlook Hfun.
  assert (Hscope : owner_input P = Some (binder_tree x body)).
  { unfold owner_input. now rewrite Hfront, Howner. }
  pose proof (lookup_owner_input _ _ _ Hfun i P _ eq_refl Hlook Hscope) as Hactual.
  cbn [owner_input arrow_front] in Hactual.
  destruct (leading_owner s) as [[y body']|] eqn:Hown'; [|discriminate].
  injection Hactual as Hrow. exists y, body'. repeat split; try assumption.
  pose proof (returning_probe_left_binding _ _ _ HP eq_refl) as Htag.
  pose proof (lookup_left_profile _ _ _ Hfun i P eq_refl Hlook
    ltac:(rewrite Htag; discriminate)) as Hprof.
  unfold left_profile in Hprof. apply (f_equal (@fst _ _)) in Hprof.
  repeat rewrite left_path_length in Hprof. simpl in Hprof.
  destruct (arrow_front_lengths _ _ _ Hfront) as [Hlen _].
  destruct (leading_owner_shape _ _ _ Howner) as [_ Hlength].
  destruct (leading_owner_shape _ _ _ Hown') as [_ Hlength']. lia.
Qed.

Lemma returning_probe_cross_owner_order Gamma i j P Q d e r s x y body subtree A p :
  type_assignment [] returning_probe P -> type_assignment [] returning_probe Q ->
  arrow_front P = Some (d, r) -> arrow_front Q = Some (e, s) ->
  leading_owner d = Some (x, body) -> leading_owner e = Some (y, subtree) ->
  nth_error Gamma i = Some P -> nth_error Gamma j = Some Q ->
  0 < left_arrows e -> left_arrows d = left_arrows e ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  marks_le (binder_marks y subtree) (binder_marks x body).
Proof.
  intros HP HQ Hd He Hxo Hyo Hi Hj Hpos Hlen Htype.
  destruct (application_types _ _ _ Htype _ _ eq_refl) as (a & b & Hfun & Harg).
  destruct (returning_lookup_owner _ _ _ _ _ _ _ _ _ HP Hd Hxo Hi Hfun)
    as (u & body' & Howner & Hlength & Hrow).
  pose proof (leading_owner_canonical_view _ _ _ Howner) as Hview.
  assert (HposQ : 1 < left_arrows Q).
  { destruct (arrow_front_lengths _ _ _ He) as [E _]. lia. }
  destruct (returning_application_view _ _ _ _ _ _ _ HQ Hj HposQ Harg Hview)
    as (c & t & g & Hfun' & Hview').
  destruct (returning_lookup_owner _ _ _ _ _ _ _ _ _ HQ He Hyo Hj Hfun')
    as (v & content & Howner' & Hlength' & Hrow').
  assert (Hmark : marks_le (binder_marks v content) (binder_marks u body')).
  { destruct (leading_owner_shape _ _ _ Howner) as [Hx' Hd'].
    destruct (leading_owner_shape _ _ _ Howner') as [Hy' He'].
    destruct (leading_owner_shape _ _ _ Hxo) as [_ Hd0].
    destruct (leading_owner_shape _ _ _ Hyo) as [_ He0].
    eapply leading_owner_mark_transfer; [exact Howner'|exact Hview'| |].
    - rewrite binder_marks_length. lia.
    - now apply binder_marks_owner. }
  intros path Hpath. rewrite <- (binder_tree_marks_equal _ _ _ _ Hrow).
  apply Hmark. now rewrite (binder_tree_marks_equal _ _ _ _ Hrow').
Qed.

Lemma returning_probe_cross_owner_equal Gamma i j P Q A B p q :
  type_assignment [] returning_probe P -> type_assignment [] returning_probe Q ->
  nth_error Gamma i = Some P -> nth_error Gamma j = Some Q ->
  type_assignment Gamma (pure_app (pure_var i) (pure_app (pure_var j) A)) p ->
  type_assignment Gamma (pure_app (pure_var j) (pure_app (pure_var i) B)) q ->
  exists row, owner_input P = Some row /\ owner_input Q = Some row.
Proof.
  intros HP HQ Hi Hj H1 H2.
  destruct (abstraction_arrow_front _ _ _ HP _ eq_refl) as (d & r & Hd).
  destruct (abstraction_arrow_front _ _ _ HQ _ eq_refl) as (e & s & He).
  destruct (leading_owner_exists d) as (x & body & Hx).
  { eapply arrow_front_owner_binding; [exact Hd|].
    eapply returning_probe_left_binding; [exact HP|reflexivity]. }
  destruct (leading_owner_exists e) as (y & subtree & Hy).
  { eapply arrow_front_owner_binding; [exact He|].
    eapply returning_probe_left_binding; [exact HQ|reflexivity]. }
  destruct (arrow_front_lengths _ _ _ Hd) as [ED _].
  destruct (arrow_front_lengths _ _ _ He) as [EE _].
  pose proof (returning_probe_cross_equal _ _ _ _ _ _ _ _ _ HP HQ Hi Hj H1 H2) as Hlen.
  assert (Hleft : left_arrows d = left_arrows e) by lia.
  exists (binder_tree x body). unfold owner_input. rewrite Hd, He, Hx, Hy.
  split; [reflexivity|]. cbn [option_map]. f_equal. symmetry.
  change (marked_tree (binder_marks x body) = marked_tree (binder_marks y subtree)).
  apply marked_tree_ext.
  destruct (Nat.eq_dec (left_arrows e) 0) as [Hzero|Hpos].
  - assert (H : forall p x d, left_arrows p = 0 ->
      leading_owner p = Some (x, d) -> binder_marks x d = atom 1).
    { intros a z t Hz Howner. destruct (leading_owner_shape _ _ _ Howner) as [Hown Hlen'].
      pose proof (binder_marks_length z t) as Hlength.
      pose proof (proj2 (binder_marks_owner z t) Hown) as Hatom.
      destruct (binder_marks z t); simpl in *; [congruence|lia]. }
    now rewrite (H d x body), (H e y subtree) by (try lia; assumption).
  - pose proof (returning_probe_cross_owner_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      HP HQ Hd He Hx Hy Hi Hj ltac:(lia) Hleft H1) as Hright.
    pose proof (returning_probe_cross_owner_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      HQ HP He Hd Hy Hx Hj Hi ltac:(lia) (eq_sym Hleft) H2) as Hleft'.
    intros path. destruct (mark_at path (binder_marks x body)) eqn:E.
    + symmetry. now apply Hleft'.
    + destruct (mark_at path (binder_marks y subtree)) eqn:F; [|reflexivity].
      specialize (Hright _ F). congruence.
Qed.

(* A continuation type places both arguments of a binary constructor in
   positive positions. Atom 0 is reserved for the continuation result. *)
Fixpoint continuation_term (s : term) : term :=
  match s with
  | atom x => atom (S x)
  | arr l r => arr (arr (continuation_term l) (atom 0)) (continuation_term r)
  end.

Definition continuation_value (f : valuation) (x : nat) : term :=
  match x with 0 => atom 0 | S y => continuation_term (f y) end.

Lemma continuation_substitute f s :
  substitute (continuation_value f) (continuation_term s) =
  continuation_term (substitute f s).
Proof. induction s; simpl; congruence. Qed.

Definition respects_marker (f : valuation) :=
  f 0 = atom 0 /\ forall x, f (S x) <> atom 0.

Lemma continuation_value_respects_marker f : respects_marker (continuation_value f).
Proof.
  split; [reflexivity|]. intros x. simpl.
  now destruct (f x).
Qed.

Definition is_marker (s : term) : bool :=
  match s with atom 0 => true | _ => false end.

Fixpoint erase_continuations (s : term) : term :=
  match s with
  | atom x => atom x
  | arr l r =>
      if is_marker r then erase_continuations l
      else arr (erase_continuations l) (erase_continuations r)
  end.

Lemma respects_marker_substitute f s :
  respects_marker f -> is_marker (substitute f s) = is_marker s.
Proof.
  intros [H0 Hs]. destruct s as [[|x]|a b]; simpl; try reflexivity.
  - now rewrite H0.
  - specialize (Hs x). destruct (f (S x)) as [[|y]|a b]; [contradiction|reflexivity|reflexivity].
Qed.

Lemma erase_continuations_substitute f s :
  respects_marker f ->
  erase_continuations (substitute f s) =
  substitute (fun x => erase_continuations (f x)) (erase_continuations s).
Proof.
  intros H. induction s as [x|l IHl r IHr]; simpl; [reflexivity|].
  rewrite respects_marker_substitute by exact H.
  now destruct (is_marker r); rewrite IHl, ?IHr.
Qed.

Lemma erase_continuations_pattern f s :
  respects_marker f ->
  erase_continuations (substitute f (continuation_term s)) =
  substitute (fun x => erase_continuations (f (S x))) s.
Proof.
  intros H. induction s as [x|l IHl r IHr]; simpl; [reflexivity|].
  rewrite (respects_marker_substitute f (continuation_term r) H).
  rewrite (proj1 H). simpl. rewrite IHl.
  assert (E : is_marker (continuation_term r) = false) by now destruct r.
  now rewrite E, IHr.
Qed.

Lemma continuation_semi_unification s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists f g0 g1, respects_marker f /\ respects_marker g0 /\ respects_marker g1 /\
    substitute g0 (substitute f (continuation_term s)) = substitute f (continuation_term t0) /\
    substitute g1 (substitute f (continuation_term s)) = substitute f (continuation_term t1).
Proof.
  split.
  - intros (f & g0 & g1 & H0 & H1).
    exists (continuation_value f), (continuation_value g0), (continuation_value g1).
    repeat split; try apply continuation_value_respects_marker;
      repeat rewrite continuation_substitute; congruence.
  - intros (f & g0 & g1 & Hf & Hg0 & Hg1 & E0 & E1).
    exists (fun x => erase_continuations (f (S x))),
      (fun x => erase_continuations (g0 x)), (fun x => erase_continuations (g1 x)).
    split.
    + apply (f_equal erase_continuations) in E0.
      rewrite erase_continuations_substitute in E0 by exact Hg0.
      now rewrite !erase_continuations_pattern in E0 by exact Hf.
    + apply (f_equal erase_continuations) in E1.
      rewrite erase_continuations_substitute in E1 by exact Hg1.
      now rewrite !erase_continuations_pattern in E1 by exact Hf.
Qed.

Fixpoint produce_continuation (producer : nat -> nat) (s : term) : pure_term :=
  match s with
  | atom x => pure_var (producer x)
  | arr l r =>
      pure_abs
        (pure_app (pure_abs (produce_continuation (fun x => S (S (producer x))) r))
          (pure_app (pure_var 0) (produce_continuation (fun x => S (producer x)) l)))
  end.

Fixpoint consume_continuation (marker : nat) (consumer : nat -> nat)
    (s : term) (subject : pure_term) : pure_term :=
  match s with
  | atom x => pure_app (pure_var (consumer x)) subject
  | arr l r =>
      consume_continuation marker consumer r
        (pure_app subject
          (pure_abs
            (pure_app (pure_abs (pure_var (S (S marker))))
              (consume_continuation (S marker) (fun x => S (consumer x)) l (pure_var 0)))))
  end.

Definition continuation_type (f : valuation) (s : term) : poly_type :=
  simple_type (continuation_term (substitute f s)).

Lemma produce_continuation_from s Gamma f producer source :
  (forall Gamma' i x, nth_error Gamma' i = Some (source x) ->
    type_assignment Gamma' (pure_var i) (continuation_type f (atom x))) ->
  (forall x, nth_error Gamma (producer x) = Some (source x)) ->
  type_assignment Gamma (produce_continuation producer s) (continuation_type f s).
Proof.
  intros Hlookup. revert Gamma producer.
  induction s as [x|l IHl r IHr]; intros Gamma producer H.
  - apply Hlookup. apply H.
  - change (type_assignment Gamma (produce_continuation producer (arr l r))
      (poly_arr (poly_arr (continuation_type f l) (poly_var 0)) (continuation_type f r))).
    apply type_assignment_abs. apply (@type_assignment_app _ _ _ (poly_var 0)).
    + apply type_assignment_abs. now apply IHr.
    + apply (@type_assignment_app _ _ _ (continuation_type f l)).
      * now apply type_assignment_var.
      * now apply IHl.
Qed.

Lemma produce_continuation_typed s Gamma f producer :
  (forall x, nth_error Gamma (producer x) = Some (continuation_type f (atom x))) ->
  type_assignment Gamma (produce_continuation producer s) (continuation_type f s).
Proof.
  apply produce_continuation_from with (source := fun x => continuation_type f (atom x)).
  intros Gamma' i x H. now apply type_assignment_var.
Qed.

Lemma consume_continuation_typed s Gamma f producer_marker consumer subject :
  nth_error Gamma producer_marker = Some (poly_var 0) ->
  (forall x, nth_error Gamma (consumer x) =
    Some (poly_arr (continuation_type f (atom x)) (poly_var 0))) ->
  type_assignment Gamma subject (continuation_type f s) ->
  type_assignment Gamma (consume_continuation producer_marker consumer s subject) (poly_var 0).
Proof.
  revert Gamma producer_marker consumer subject.
  induction s as [x|l IHl r IHr]; intros Gamma marker consumer subject Hmarker Hconsumer Hsubject.
  - simpl. apply (@type_assignment_app _ _ _ (continuation_type f (atom x)));
      [now apply type_assignment_var|exact Hsubject].
  - cbn [consume_continuation]. apply IHr; try assumption.
    apply (@type_assignment_app _ _ _ (poly_arr (continuation_type f l) (poly_var 0))).
    + exact Hsubject.
    + apply type_assignment_abs. apply (@type_assignment_app _ _ _ (poly_var 0)).
      * apply type_assignment_abs. now apply type_assignment_var.
      * apply IHl; [exact Hmarker|exact Hconsumer|now apply type_assignment_var].
Qed.

Definition continuation_names s := filter (fun x => negb (Nat.eqb x 0)) (atoms_of s).

Definition continuation_scheme s := fold_right poly_abs (simple_type s) (continuation_names s).

Lemma continuation_scheme_instance Gamma M s g :
  g 0 = atom 0 -> type_assignment Gamma M (continuation_scheme s) ->
  type_assignment Gamma M (simple_type (substitute g s)).
Proof.
  intros H0 Htype.
  pose proof (opens_close atom g (continuation_names s) s) as Hview.
  assert (E : substitute (bind_values atom g (continuation_names s)) s = substitute g s).
  { apply substitute_atoms_agree. intros x Hx. destruct x.
    - rewrite bind_values_out; [now rewrite H0|].
      unfold continuation_names. intros Hin. apply filter_In in Hin as [_ Htest].
      discriminate.
    - apply bind_values_in. unfold continuation_names. apply filter_In. now split. }
  rewrite E in Hview. eapply opens_typable; eassumption.
Qed.

Lemma free_simple_type x s :
  free x (simple_type s) = true <-> In x (atoms_of s).
Proof.
  induction s; simpl.
  - rewrite Nat.eqb_eq. split; [now left|intros [H|[]]; now symmetry].
  - now rewrite Bool.orb_true_iff, IHs1, IHs2, in_app_iff.
Qed.

Lemma free_fold_type_abs x xs p :
  free x (fold_right poly_abs p xs) = true -> free x p = true /\ ~ In x xs.
Proof.
  induction xs as [|y xs IH]; simpl; intros H.
  - now split.
  - apply Bool.andb_true_iff in H as [Hfresh Hrest]. apply Bool.negb_true_iff in Hfresh.
    apply Nat.eqb_neq in Hfresh. destruct (IH Hrest) as [Hbody Hnot].
    split; [exact Hbody|]. intros [->|Hin]; contradiction.
Qed.

Lemma continuation_scheme_only_marker s x :
  x <> 0 -> free x (continuation_scheme s) = false.
Proof.
  intros Hx. destruct (free x (continuation_scheme s)) eqn:E; [|reflexivity].
  unfold continuation_scheme in E. apply free_fold_type_abs in E as [H Hnot].
  apply free_simple_type in H.
  exfalso. apply Hnot. unfold continuation_names. apply filter_In. split; [exact H|].
  apply Bool.negb_true_iff. now apply Nat.eqb_neq.
Qed.

Lemma continuation_scheme_generalize Gamma M s :
  Forall (fun a => forall x, x <> 0 -> free x a = false) Gamma ->
  type_assignment Gamma M (simple_type s) ->
  type_assignment Gamma M (continuation_scheme s).
Proof.
  intros Hctx HM. unfold continuation_scheme.
  assert (Hnames : Forall (fun x => x <> 0) (continuation_names s)).
  { apply Forall_forall. unfold continuation_names. intros x Hin.
    apply filter_In in Hin as [_ H]. apply Bool.negb_true_iff, Nat.eqb_neq in H. exact H. }
  induction Hnames as [|x xs Hx Hxs IH]; simpl; [exact HM|].
  apply type_assignment_gen; [|exact IH].
  eapply Forall_impl; [|exact Hctx]. now intros a Ha; apply Ha.
Qed.

Lemma produce_generalized_continuation s Gamma f producer :
  Forall (fun a => forall x, x <> 0 -> free x a = false) Gamma ->
  (forall x, nth_error Gamma (producer x) =
    Some (continuation_scheme (continuation_term (f x)))) ->
  type_assignment Gamma (produce_continuation producer s)
    (continuation_scheme (continuation_term (substitute f s))).
Proof.
  intros Hctx Hproducer. apply continuation_scheme_generalize; [exact Hctx|].
  apply (produce_continuation_from s Gamma f producer
    (fun x => continuation_scheme (continuation_term (f x)))); [|exact Hproducer].
  intros Gamma' i x H. unfold continuation_type. simpl.
  rewrite <- (substitute_atom (continuation_term (f x))).
  apply continuation_scheme_instance; [reflexivity|now apply type_assignment_var].
Qed.

(* At a continuation input, retain only the domain. Give a variable two
   names so both interpretations commute with an arbitrary substitution. *)
Fixpoint decode_continuation (input : bool) (s : term) : term :=
  match s with
  | atom x => atom (x + x + if input then 1 else 0)
  | arr l r =>
      if input then decode_continuation false l
      else arr (decode_continuation true l) (decode_continuation false r)
  end.

Definition decoded_value (f : valuation) (x : nat) : term :=
  decode_continuation (Nat.odd x) (f (Nat.div2 x)).

Lemma decoded_value_index f x (mode : bool) :
  decoded_value f (x + x + if mode then 1 else 0) = decode_continuation mode (f x).
Proof.
  assert (H : x + x = 2 * x) by lia.
  unfold decoded_value. destruct mode; rewrite H.
  - now rewrite Nat.odd_odd, Nat.div2_odd'.
  - rewrite Nat.add_0_r. now rewrite Nat.odd_even, Nat.div2_double.
Qed.

Lemma decode_continuation_substitute f s mode :
  decode_continuation mode (substitute f s) =
  substitute (decoded_value f) (decode_continuation mode s).
Proof.
  revert mode. induction s as [x|l IHl r IHr]; intros mode.
  - change (decode_continuation mode (f x) =
      decoded_value f (x + x + if mode then 1 else 0)).
    symmetry. apply decoded_value_index.
  - destruct mode; simpl; now rewrite IHl, ?IHr.
Qed.

Lemma decode_continuation_pattern f s :
  decode_continuation false (substitute f (continuation_term s)) =
  substitute (fun x => decode_continuation false (f (S x))) s.
Proof. induction s; simpl; congruence. Qed.

Lemma unrestricted_continuation_semi_unification s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists f g0 g1,
    substitute g0 (substitute f (continuation_term s)) = substitute f (continuation_term t0) /\
    substitute g1 (substitute f (continuation_term s)) = substitute f (continuation_term t1).
Proof.
  split.
  - intros (f & g0 & g1 & H0 & H1).
    exists (continuation_value f), (continuation_value g0), (continuation_value g1).
    split; repeat rewrite continuation_substitute; congruence.
  - intros (f & g0 & g1 & H0 & H1).
    exists (fun x => decode_continuation false (f (S x))), (decoded_value g0), (decoded_value g1).
    split.
    + apply (f_equal (decode_continuation false)) in H0.
      now rewrite decode_continuation_substitute, !decode_continuation_pattern in H0.
    + apply (f_equal (decode_continuation false)) in H1.
      now rewrite decode_continuation_substitute, !decode_continuation_pattern in H1.
Qed.

Lemma resolve_in_destinations env x y :
  resolve x env = Some y -> In y (map snd env).
Proof.
  induction env as [|[a b] env IH]; simpl; intros H; try discriminate.
  destruct (Nat.eqb x a).
  - injection H as ->. now left.
  - right. now apply IH.
Qed.

Lemma resolved_variable_alpha env x y :
  NoDup (map snd env) -> resolve x env = Some y ->
  same_var (flip_pairs env) y x = true.
Proof.
  induction env as [|[a b] env IH]; simpl; intros Hdistinct Hres; try discriminate.
  inversion Hdistinct as [|? ? Hfresh Htail]; subst.
  destruct (Nat.eqb x a) eqn:E.
  - injection Hres as <-. now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb y b) eqn:Ey.
    + apply Nat.eqb_eq in Ey as ->. exfalso. apply Hfresh.
      now apply resolve_in_destinations in Hres.
    + now apply IH.
Qed.

Lemma unresolved_variable_alpha env x :
  resolve x env = None -> ~ In x (map snd env) ->
  same_var (flip_pairs env) x x = true.
Proof.
  induction env as [|[a b] env IH]; simpl; intros Hres Hfresh.
  - apply Nat.eqb_refl.
  - destruct (Nat.eqb x a) eqn:E; [discriminate|].
    destruct (Nat.eqb x b) eqn:Eb.
    + apply Nat.eqb_eq in Eb as ->. exfalso. apply Hfresh. now left.
    + apply IH; [exact Hres|]. intros H. apply Hfresh. now right.
Qed.

Lemma subst_unused_renames p env next lower x u :
  fresh_bound p <= lower -> lower <= next -> lower <= x ->
  NoDup (map snd env) ->
  Forall (fun entry => lower <= snd entry < next) env ->
  alpha_at (flip_pairs env) (subst_at env next x u p) p = true.
Proof.
  revert env next.
  induction p as [y|l IHl r IHr|y p IH]; intros env next Hp Hnext Hx Hdistinct Henv.
  - cbn [subst_at]. destruct (resolve y env) as [z|] eqn:E.
    + simpl. now apply resolved_variable_alpha.
    + assert (Hneq : Nat.eqb x y = false) by (apply Nat.eqb_neq; simpl in Hp; lia).
      rewrite Hneq. simpl. apply unresolved_variable_alpha; [exact E|].
      intros Hy. apply in_map_iff in Hy as [e [He Hin]].
      pose proof (proj1 (Forall_forall _ _) Henv e Hin) as Hbound.
      simpl in Hp, Hbound. lia.
  - change (Nat.max (fresh_bound l) (fresh_bound r) <= lower) in Hp.
    simpl. apply Bool.andb_true_iff. split; [apply IHl|apply IHr]; try assumption; lia.
  - change (Nat.max (S y) (fresh_bound p) <= lower) in Hp.
    change (alpha_at (flip_pairs ((y, next) :: env))
      (subst_at ((y, next) :: env) (S next) x u p) p = true).
    apply IH; try lia; [|].
    + simpl. constructor; [|exact Hdistinct].
      intros E. apply in_map_iff in E as [e [He Hin]].
      pose proof (proj1 (Forall_forall _ _) Henv e Hin) as Hbound. simpl in Hbound. lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. simpl. lia.
Qed.

Lemma same_var_diagonal env x :
  Forall (fun e => fst e = snd e) env -> same_var env x x = true.
Proof.
  intros H. induction H as [|[a b] env E H IH]; simpl in *.
  - apply Nat.eqb_refl.
  - subst b. now destruct (Nat.eqb x a).
Qed.

Lemma alpha_at_diagonal env p :
  Forall (fun e => fst e = snd e) env -> alpha_at env p p = true.
Proof.
  revert env. induction p as [x|a IHa b IHb|x p IH]; simpl; intros env H.
  - now apply same_var_diagonal.
  - now rewrite IHa, IHb.
  - apply IH. now constructor.
Qed.

Lemma guarded_self_scheme_instance Gamma M x result u :
  fresh_bound result <= x ->
  type_assignment Gamma M
    (poly_abs x (poly_arr (poly_arr (poly_var x) result) result)) ->
  type_assignment Gamma M (poly_arr (poly_arr u result) result).
Proof.
  intros Hfresh Htype.
  eapply type_assignment_alpha; [exact (@type_assignment_inst _ _ _ _ u Htype)|].
  set (body := poly_arr (poly_arr (poly_var x) result) result).
  set (next := Nat.max (fresh_bound u) (fresh_bound body)).
  assert (Hnext : fresh_bound result <= next).
  { unfold next, body. change
      (fresh_bound result <= Nat.max (fresh_bound u)
        (Nat.max (Nat.max (S x) (fresh_bound result)) (fresh_bound result))). lia. }
  change (alpha_at [] (subst_at [] next x u body)
    (poly_arr (poly_arr u result) result) = true).
  cbn [body subst_at resolve]. rewrite Nat.eqb_refl.
  cbn [alpha_at].
  assert (E : alpha_at [] (subst_at [] next x u result) result = true).
  { exact (subst_unused_renames result [] next (fresh_bound result) x u
      (Nat.le_refl _) Hnext Hfresh (NoDup_nil _) (Forall_nil _)). }
  now rewrite E, (alpha_at_diagonal [] u (Forall_nil _)).
Qed.

Definition self_feed (M : pure_term) := pure_app delta_term M.

Lemma self_feed_typed Gamma M x result :
  fresh_bound result <= x ->
  type_assignment Gamma M
    (poly_abs x (poly_arr (poly_arr (poly_var x) result) result)) ->
  type_assignment Gamma (self_feed M) result.
Proof.
  intros Hfresh HM. set (scheme := poly_abs x (poly_arr (poly_arr (poly_var x) result) result)).
  unfold self_feed, delta_term.
  apply (@type_assignment_app _ _ _ scheme).
  - apply type_assignment_abs.
    set (input := poly_arr (poly_arr (poly_var x) result) result).
    apply (@type_assignment_app _ _ _ input).
    + apply guarded_self_scheme_instance with (x := x); [exact Hfresh|].
      now apply type_assignment_var.
    + apply guarded_self_scheme_instance with (x := x); [exact Hfresh|].
      now apply type_assignment_var.
  - exact HM.
Qed.

(* Locally nameless type syntax for exposing a lambda's parameter types
   under universal quantifiers. *)
Inductive indexed_type : Type :=
| indexed_free : nat -> indexed_type
| indexed_bound : nat -> indexed_type
| indexed_arrow : indexed_type -> indexed_type -> indexed_type
| indexed_forall : indexed_type -> indexed_type.

Fixpoint binder_index (names : list nat) (x : nat) : option nat :=
  match names with
  | [] => None
  | y :: rest => if Nat.eqb x y then Some 0 else option_map S (binder_index rest x)
  end.

Fixpoint index_type (names : list nat) (p : poly_type) : indexed_type :=
  match p with
  | poly_var x =>
      match binder_index names x with
      | Some i => indexed_bound i
      | None => indexed_free x
      end
  | poly_arr a b => indexed_arrow (index_type names a) (index_type names b)
  | poly_abs x q => indexed_forall (index_type (x :: names) q)
  end.

Fixpoint index_open (depth : nat) (u p : indexed_type) : indexed_type :=
  match p with
  | indexed_free x => indexed_free x
  | indexed_bound i => if Nat.eqb i depth then u else indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_open depth u a) (index_open depth u b)
  | indexed_forall q => indexed_forall (index_open (S depth) u q)
  end.

Fixpoint index_close (depth x : nat) (p : indexed_type) : indexed_type :=
  match p with
  | indexed_free y => if Nat.eqb y x then indexed_bound depth else indexed_free y
  | indexed_bound i => indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_close depth x a) (index_close depth x b)
  | indexed_forall q => indexed_forall (index_close (S depth) x q)
  end.

Fixpoint index_free (x : nat) (p : indexed_type) : bool :=
  match p with
  | indexed_free y => Nat.eqb x y
  | indexed_bound _ => false
  | indexed_arrow a b => orb (index_free x a) (index_free x b)
  | indexed_forall q => index_free x q
  end.

Definition index_variable names x := index_type names (poly_var x).

Lemma index_variable_alpha env x y :
  same_var env x y = true ->
  index_variable (map fst env) x = index_variable (map snd env) y.
Proof.
  unfold index_variable. induction env as [|[a b] env IH]; simpl; intros H.
  - now apply Nat.eqb_eq in H as ->.
  - destruct (Nat.eqb x a), (Nat.eqb y b); try discriminate; try reflexivity.
    specialize (IH H). cbn [index_type] in IH.
    destruct (binder_index (map fst env) x) eqn:Ex,
      (binder_index (map snd env) y) eqn:Ey;
      try rewrite Ex in IH; try rewrite Ey in IH; simpl in *; congruence.
Qed.

Lemma index_type_alpha_at env p q :
  alpha_at env p q = true -> index_type (map fst env) p = index_type (map snd env) q.
Proof.
  revert env q. induction p as [x|l IHl r IHr|x p IH];
    intros env q H; destruct q as [y|a b|y q]; simpl in *; try discriminate.
  - exact (index_variable_alpha env x y H).
  - apply Bool.andb_true_iff in H as [Hl Hr]. now rewrite (IHl _ _ Hl), (IHr _ _ Hr).
  - f_equal. exact (IH ((x, y) :: env) q H).
Qed.

Lemma binder_index_append_some names suffix x i :
  binder_index names x = Some i -> binder_index (names ++ suffix) x = Some i.
Proof.
  revert i. induction names as [|y names IH]; simpl; intros i H; try discriminate.
  destruct (Nat.eqb x y); [exact H|].
  destruct (binder_index names x) as [j|] eqn:E; [|discriminate].
  now rewrite (IH j eq_refl).
Qed.

Lemma binder_index_append_last names x y :
  binder_index names y = None ->
  binder_index (names ++ [x]) y =
    if Nat.eqb y x then Some (length names) else None.
Proof.
  induction names as [|z names IH]; simpl; intros H.
  - now destruct (Nat.eqb y x).
  - destruct (Nat.eqb y z); [discriminate|].
    destruct (binder_index names y); [discriminate|].
    rewrite (IH eq_refl). now destruct (Nat.eqb y x).
Qed.

Lemma index_type_close names x p :
  index_type (names ++ [x]) p = index_close (length names) x (index_type names p).
Proof.
  revert names. induction p as [y|a IHa b IHb|y p IH]; intros names; simpl.
  - destruct (binder_index names y) as [i|] eqn:E.
    + now rewrite (binder_index_append_some _ _ _ _ E).
    + rewrite binder_index_append_last by exact E.
      cbn [index_close]. now destruct (Nat.eqb y x).
  - now rewrite IHa, IHb.
  - f_equal. exact (IH (y :: names)).
Qed.

Lemma binder_index_none names x :
  binder_index names x = None <-> ~ In x names.
Proof.
  induction names as [|y names IH]; simpl.
  - tauto.
  - destruct (Nat.eqb x y) eqn:E.
    + apply Nat.eqb_eq in E as ->. split; [discriminate|tauto].
    + apply Nat.eqb_neq in E.
      destruct (binder_index names x).
      * split; [discriminate|]. intros Hnot.
        assert (~ In x names) by (intros Hin; apply Hnot; now right).
        now apply IH in H.
      * split; [|reflexivity]. intros _ [Hy|Hin].
        -- now apply E.
        -- exact (proj1 IH eq_refl Hin).
Qed.

Lemma index_type_free names x p :
  index_free x (index_type names p) =
  andb (free x p) (match binder_index names x with None => true | _ => false end).
Proof.
  revert names. induction p as [y|a IHa b IHb|y p IH]; intros names; simpl.
  - destruct (Nat.eqb x y) eqn:E.
    + apply Nat.eqb_eq in E as ->. destruct (binder_index names y); simpl; now rewrite ?Nat.eqb_refl.
    + destruct (binder_index names y), (binder_index names x); simpl; now rewrite ?E.
  - rewrite IHa, IHb. now destruct (binder_index names x), (free x a), (free x b).
  - rewrite IH. simpl. destruct (Nat.eqb x y), (binder_index names x), (free x p); reflexivity.
Qed.

Lemma binder_index_append_none names suffix x :
  binder_index suffix x = None -> binder_index (names ++ suffix) x = binder_index names x.
Proof.
  induction names as [|y names IH]; simpl; intros H; [exact H|].
  now rewrite IH.
Qed.

Lemma index_type_fresh_suffix p names suffix lower :
  fresh_bound p <= lower -> Forall (fun x => lower <= x) suffix ->
  index_type (names ++ suffix) p = index_type names p.
Proof.
  revert names. induction p as [x|a IHa b IHb|x p IH]; intros names Hp Hfresh.
  - simpl. rewrite binder_index_append_none; [reflexivity|].
    apply binder_index_none. intros Hin.
    pose proof (proj1 (Forall_forall _ _) Hfresh x Hin) as Hx.
    simpl in Hp. simpl in Hx. lia.
  - change (Nat.max (fresh_bound a) (fresh_bound b) <= lower) in Hp.
    simpl. now rewrite IHa, IHb by (assumption || lia).
  - change (Nat.max (S x) (fresh_bound p) <= lower) in Hp.
    simpl. f_equal. apply (IH (x :: names)); assumption || lia.
Qed.

Lemma paired_binder_index env x y :
  NoDup (map snd env) -> resolve x env = Some y ->
  binder_index (map fst env) x = binder_index (map snd env) y.
Proof.
  induction env as [|[l r] env IH]; simpl; intros Hdistinct Hres; try discriminate.
  inversion Hdistinct as [|? ? Hfresh Htail]; subst.
  destruct (Nat.eqb x l).
  - injection Hres as <-. now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb y r) eqn:E.
    + apply Nat.eqb_eq in E as ->. exfalso. apply Hfresh.
      now apply resolve_in_destinations in Hres.
    + now rewrite (IH Htail Hres).
Qed.

Lemma binder_index_resolve_none env x :
  binder_index (map fst env) x = None <-> resolve x env = None.
Proof.
  induction env as [|[l r] env IH]; simpl; [tauto|].
  destruct (Nat.eqb x l); [split; discriminate|].
  rewrite <- IH. destruct (binder_index (map fst env) x); [split; discriminate|tauto].
Qed.

Lemma binder_index_length names x i :
  binder_index names x = Some i -> i < length names.
Proof.
  revert i. induction names as [|y names IH]; simpl; intros i H; try discriminate.
  destruct (Nat.eqb x y); [injection H as <-; lia|].
  destruct (binder_index names x) as [j|] eqn:E; [|discriminate].
  injection H as <-. specialize (IH _ eq_refl). lia.
Qed.

Lemma index_type_inst_at p env next lower x u :
  fresh_bound p <= lower -> fresh_bound u <= lower -> lower <= next ->
  NoDup (map snd env) -> Forall (fun e => lower <= snd e < next) env ->
  index_type (map snd env) (subst_at env next x u p) =
  index_open (length env) (index_type [] u) (index_type (map fst env ++ [x]) p).
Proof.
  revert env next. induction p as [y|a IHa b IHb|y p IH]; intros env next Hp Hu Hnext Hdistinct Henv.
  - simpl fresh_bound in Hp. cbn [subst_at index_type].
    destruct (resolve y env) as [z|] eqn:E.
    + cbn [index_type].
      pose proof (paired_binder_index _ _ _ Hdistinct E) as Hindex.
      destruct (binder_index (map fst env) y) as [i|] eqn:Ei.
      * rewrite (binder_index_append_some _ _ _ _ Ei), <- Hindex.
        simpl. assert (Hlt : i < length env).
        { rewrite <- (length_map fst env). now apply binder_index_length in Ei. }
        assert (Hneq : Nat.eqb i (length env) = false) by (apply Nat.eqb_neq; lia).
        now rewrite Hneq.
      * apply binder_index_resolve_none in Ei. congruence.
    + pose proof (proj2 (binder_index_resolve_none env y) E) as Enone.
      rewrite (binder_index_append_last _ _ _ Enone), (Nat.eqb_sym y x).
      destruct (Nat.eqb x y) eqn:Exy.
      * simpl. rewrite length_map, Nat.eqb_refl.
        apply (index_type_fresh_suffix u [] (map snd env) lower); [exact Hu|].
        apply Forall_map. eapply Forall_impl; [|exact Henv].
        intros [a b] Hentry. simpl in *. lia.
      * simpl. assert (Hnone : binder_index (map snd env) y = None).
        { apply binder_index_none. intros Hy. apply in_map_iff in Hy as [e [He Hin]].
          pose proof (proj1 (Forall_forall _ _) Henv e Hin) as Hbounds. simpl in Hbounds. lia. }
        now rewrite Hnone.
  - change (Nat.max (fresh_bound a) (fresh_bound b) <= lower) in Hp.
    simpl. now rewrite (IHa env next ltac:(lia) Hu Hnext Hdistinct Henv),
      (IHb env next ltac:(lia) Hu Hnext Hdistinct Henv).
  - change (Nat.max (S y) (fresh_bound p) <= lower) in Hp.
    change (indexed_forall (index_type (map snd ((y, next) :: env))
      (subst_at ((y, next) :: env) (S next) x u p)) =
      indexed_forall (index_open (length ((y, next) :: env)) (index_type [] u)
        (index_type (map fst ((y, next) :: env) ++ [x]) p))).
    f_equal. apply IH; try assumption; try lia.
    + simpl. constructor; [|exact Hdistinct].
      intros E. apply in_map_iff in E as [e [He Hin]].
      pose proof (proj1 (Forall_forall _ _) Henv e Hin) as Hbounds. simpl in Hbounds. lia.
    + constructor; [simpl; lia|].
      eapply Forall_impl; [|exact Henv]. simpl. lia.
Qed.

Lemma index_type_inst x u p :
  index_type [] (inst x u p) = index_open 0 (index_type [] u) (index_type [x] p).
Proof.
  unfold inst.
  apply (index_type_inst_at p [] _ (Nat.max (fresh_bound u) (fresh_bound p)) x u);
    try constructor; try apply Nat.le_max_l; try apply Nat.le_max_r; reflexivity.
Qed.

Lemma index_variable_alpha_inv env x y :
  index_variable (map fst env) x = index_variable (map snd env) y ->
  same_var env x y = true.
Proof.
  unfold index_variable. induction env as [|[a b] env IH]; simpl; intros H.
  - inversion H. apply Nat.eqb_refl.
  - destruct (Nat.eqb x a), (Nat.eqb y b); simpl in *; try reflexivity.
    + destruct (binder_index (map snd env) y); discriminate.
    + destruct (binder_index (map fst env) x); discriminate.
    + apply IH. cbn [index_type].
      destruct (binder_index (map fst env) x) eqn:Ex,
        (binder_index (map snd env) y) eqn:Ey;
        try rewrite Ex in H; try rewrite Ey in H; simpl in H; congruence.
Qed.

Lemma index_type_alpha_at_inv env p q :
  index_type (map fst env) p = index_type (map snd env) q ->
  alpha_at env p q = true.
Proof.
  revert env q. induction p as [x|l IHl r IHr|x p IH];
    intros env q H; destruct q as [y|a b|y q]; simpl in *;
    try solve [destruct (binder_index (map fst env) x); discriminate];
    try solve [destruct (binder_index (map snd env) y); discriminate]; try discriminate.
  - exact (index_variable_alpha_inv env x y H).
  - injection H as H1 H2. apply Bool.andb_true_iff. split; [now apply IHl|now apply IHr].
  - injection H as H. exact (IH ((x, y) :: env) q H).
Qed.

Fixpoint index_scoped (n : nat) (p : indexed_type) : Prop :=
  match p with
  | indexed_free _ => True
  | indexed_bound i => i < n
  | indexed_arrow a b => and (index_scoped n a) (index_scoped n b)
  | indexed_forall q => index_scoped (S n) q
  end.

Lemma index_type_scoped names p : index_scoped (length names) (index_type names p).
Proof.
  revert names. induction p as [x|a IHa b IHb|x p IH]; intros names; simpl.
  - destruct (binder_index names x) eqn:E; simpl; [now apply binder_index_length in E|exact I].
  - now split.
  - exact (IH (x :: names)).
Qed.

Inductive indexed_assignment : nat -> list indexed_type -> pure_term -> indexed_type -> Prop :=
| indexed_assign_var Gamma x p :
    nth_error Gamma x = Some p -> indexed_assignment 0 Gamma (pure_var x) p
| indexed_assign_app n m Gamma F A s t :
    indexed_assignment n Gamma F (indexed_arrow s t) ->
    indexed_assignment m Gamma A s ->
    indexed_assignment (S (Nat.max n m)) Gamma (pure_app F A) t
| indexed_assign_abs n Gamma M s t :
    index_scoped 0 s ->
    indexed_assignment n (s :: Gamma) M t ->
    indexed_assignment (S n) Gamma (pure_abs M) (indexed_arrow s t)
| indexed_assign_gen n Gamma M x p :
    Forall (fun q => index_free x q = false) Gamma ->
    indexed_assignment n Gamma M p ->
    indexed_assignment (S n) Gamma M (indexed_forall (index_close 0 x p))
| indexed_assign_inst n Gamma M p u :
    index_scoped 0 u -> indexed_assignment n Gamma M (indexed_forall p) ->
    indexed_assignment (S n) Gamma M (index_open 0 u p).

Lemma type_assignment_indexes Gamma M p :
  type_assignment Gamma M p ->
  exists n, indexed_assignment n (map (index_type []) Gamma) M (index_type [] p).
Proof.
  intros H. induction H as
    [Gamma x p Hlook
    |Gamma F A s p HF [n IHF] HA [m IHA]
    |Gamma M s p HM [n IH]
    |Gamma M s p HM [n IH] Hal
    |Gamma M x s u HM [n IH]
    |Gamma M s x Hfree HM [n IH]].
  - exists 0. apply indexed_assign_var. now rewrite nth_error_map, Hlook.
  - exists (S (Nat.max n m)). eapply indexed_assign_app; eassumption.
  - exists (S n). apply indexed_assign_abs; [exact (index_type_scoped [] s)|exact IH].
  - exists n. pose proof (index_type_alpha_at [] _ _ Hal) as E.
    change (index_type [] s = index_type [] p) in E. now rewrite <- E.
  - exists (S n). rewrite index_type_inst. apply indexed_assign_inst; [|exact IH].
    exact (index_type_scoped [] u).
  - exists (S n). cbn [index_type].
    change (index_type [x] s) with (index_type ([] ++ [x]) s).
    rewrite index_type_close. apply indexed_assign_gen; [|exact IH].
    apply Forall_map. eapply Forall_impl; [|exact Hfree].
    intros q Hq. now rewrite index_type_free, Hq.
Qed.

Fixpoint index_replace (x : nat) (u p : indexed_type) : indexed_type :=
  match p with
  | indexed_free y => if Nat.eqb y x then u else indexed_free y
  | indexed_bound i => indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_replace x u a) (index_replace x u b)
  | indexed_forall q => indexed_forall (index_replace x u q)
  end.

Lemma index_scoped_raise p n m : index_scoped n p -> n <= m -> index_scoped m p.
Proof.
  revert n m. induction p; simpl; intros n0 m H Hle; try lia; try exact I.
  - destruct H. split; eauto.
  - apply IHp with (n := S n0); [assumption|lia].
Qed.

Lemma index_open_inert p n depth u :
  index_scoped n p -> n <= depth -> index_open depth u p = p.
Proof.
  revert n depth. induction p; simpl; intros n0 depth H Hle; try reflexivity.
  - assert (E : Nat.eqb n depth = false) by (apply Nat.eqb_neq; lia). now rewrite E.
  - destruct H. f_equal; eauto.
  - f_equal. apply IHp with (n := S n0); [assumption|lia].
Qed.

Lemma index_open_scoped p n u :
  index_scoped (S n) p -> index_scoped 0 u -> index_scoped n (index_open n u p).
Proof.
  revert n. induction p; simpl; intros m H Hu; try exact I.
  - destruct (Nat.eqb n m) eqn:E.
    + eapply index_scoped_raise; [exact Hu|lia].
    + apply Nat.eqb_neq in E. simpl. lia.
  - destruct H. split; eauto.
  - now apply IHp.
Qed.

Lemma index_close_scoped p n x :
  index_scoped n p -> index_scoped (S n) (index_close n x p).
Proof.
  revert n. induction p; simpl; intros m H.
  - destruct (Nat.eqb n x); simpl; [lia|exact I].
  - lia.
  - destruct H. split; eauto.
  - now apply IHp.
Qed.

Lemma index_replace_scoped p n x u :
  index_scoped n p -> index_scoped 0 u -> index_scoped n (index_replace x u p).
Proof.
  revert n. induction p; simpl; intros m H Hu.
  - destruct (Nat.eqb n x); [eapply index_scoped_raise; [exact Hu|lia]|exact I].
  - exact H.
  - destruct H. split; eauto.
  - now apply IHp.
Qed.

Lemma index_close_inert p n x :
  index_free x p = false -> index_close n x p = p.
Proof.
  revert n. induction p; simpl; intros m H; try reflexivity.
  - now rewrite Nat.eqb_sym, H.
  - apply Bool.orb_false_iff in H as [Ha Hb]. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_replace_inert p x u :
  index_free x p = false -> index_replace x u p = p.
Proof.
  induction p; simpl; intros H; try reflexivity.
  - now rewrite Nat.eqb_sym, H.
  - apply Bool.orb_false_iff in H as [Ha Hb]. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_close_no_free p depth x : index_free x (index_close depth x p) = false.
Proof.
  revert depth. induction p; simpl; intros depth.
  - destruct (Nat.eqb n x) eqn:E; simpl; [reflexivity|now rewrite Nat.eqb_sym, E].
  - reflexivity.
  - now rewrite IHp1, IHp2.
  - apply IHp.
Qed.

Lemma index_replace_preserves_absence p x y u :
  index_free y p = false -> index_free y u = false ->
  index_free y (index_replace x u p) = false.
Proof.
  induction p; simpl; intros Hp Hu; try assumption.
  - now destruct (Nat.eqb n x).
  - apply Bool.orb_false_iff in Hp as [Ha Hb]. now rewrite IHp1, IHp2.
  - now apply IHp.
Qed.

Lemma index_replace_open p depth x u v :
  index_scoped 0 u ->
  index_replace x u (index_open depth v p) =
  index_open depth (index_replace x u v) (index_replace x u p).
Proof.
  revert depth. induction p; simpl; intros depth Hu.
  - destruct (Nat.eqb n x); [symmetry; eapply index_open_inert; eauto with arith|reflexivity].
  - now destruct (Nat.eqb n depth).
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_replace_close p depth x y u :
  x <> y -> index_free y u = false ->
  index_replace x u (index_close depth y p) =
  index_close depth y (index_replace x u p).
Proof.
  revert depth. induction p; simpl; intros depth Hxy Hu.
  - destruct (Nat.eqb n y) eqn:Ey.
    + apply Nat.eqb_eq in Ey as ->. destruct (Nat.eqb y x) eqn:E;
        [|cbn [index_close index_replace]; now rewrite Nat.eqb_refl].
      apply Nat.eqb_eq in E. congruence.
    + destruct (Nat.eqb n x) eqn:E;
        [simpl; rewrite E; symmetry; now apply index_close_inert|simpl; now rewrite E, Ey].
  - reflexivity.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_open_close p depth x u :
  index_scoped depth p ->
  index_open depth u (index_close depth x p) = index_replace x u p.
Proof.
  revert depth. induction p; simpl; intros depth H.
  - destruct (Nat.eqb n x); [simpl; now rewrite Nat.eqb_refl|reflexivity].
  - assert (E : Nat.eqb n depth = false) by (apply Nat.eqb_neq; lia). now rewrite E.
  - destruct H. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Definition exchange_names (x y z : nat) : nat :=
  if Nat.eqb z x then y else if Nat.eqb z y then x else z.

Lemma exchange_involutive x y z :
  exchange_names x y (exchange_names x y z) = z.
Proof.
  unfold exchange_names.
  destruct (Nat.eqb z x) eqn:E.
  - apply Nat.eqb_eq in E as ->.
    destruct (Nat.eqb y x) eqn:Eyx; [now apply Nat.eqb_eq in Eyx|now rewrite Nat.eqb_refl].
  - destruct (Nat.eqb z y) eqn:F.
    + apply Nat.eqb_eq in F as ->. now rewrite Nat.eqb_refl.
    + now rewrite E, F.
Qed.

Lemma exchange_injective x y : forall u v, exchange_names x y u = exchange_names x y v -> u = v.
Proof. intros u v H. now rewrite <- (exchange_involutive x y u), H, exchange_involutive. Qed.

Fixpoint index_rename (r : nat -> nat) (p : indexed_type) : indexed_type :=
  match p with
  | indexed_free x => indexed_free (r x)
  | indexed_bound i => indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_rename r a) (index_rename r b)
  | indexed_forall q => indexed_forall (index_rename r q)
  end.

Lemma rename_eqb r (H : forall x y, r x = r y -> x = y) x y :
  Nat.eqb (r x) (r y) = Nat.eqb x y.
Proof.
  destruct (Nat.eqb x y) eqn:E.
  - now apply Nat.eqb_eq in E as ->; rewrite Nat.eqb_refl.
  - apply Nat.eqb_neq in E. apply Nat.eqb_neq. intuition.
Qed.

Lemma index_rename_free r p x :
  (forall x y, r x = r y -> x = y) -> index_free (r x) (index_rename r p) = index_free x p.
Proof.
  induction p; simpl; intros H; try reflexivity.
  - now apply rename_eqb.
  - now rewrite IHp1, IHp2.
  - now apply IHp.
Qed.

Lemma index_rename_close r p n x :
  (forall x y, r x = r y -> x = y) ->
  index_rename r (index_close n x p) = index_close n (r x) (index_rename r p).
Proof.
  revert n. induction p; simpl; intros depth H; try reflexivity.
  - rewrite rename_eqb by exact H. now destruct (Nat.eqb n x).
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_rename_open r p n u :
  index_rename r (index_open n u p) = index_open n (index_rename r u) (index_rename r p).
Proof.
  revert n. induction p; simpl; intros depth; try reflexivity.
  - now destruct (Nat.eqb n depth).
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_rename_scoped r p n :
  index_scoped n p -> index_scoped n (index_rename r p).
Proof. revert n. induction p; simpl; intros m H; try exact H; firstorder. Qed.

Lemma index_exchange_inert p x y :
  index_free x p = false -> index_free y p = false -> index_rename (exchange_names x y) p = p.
Proof.
  induction p; simpl; intros Hx Hy; try reflexivity.
  - unfold exchange_names. now rewrite (Nat.eqb_sym n x), (Nat.eqb_sym n y), Hx, Hy.
  - apply Bool.orb_false_iff in Hx as [Hxl Hxr].
    apply Bool.orb_false_iff in Hy as [Hyl Hyr]. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_close_exchange p n x y :
  index_free y p = false -> index_close n y (index_rename (exchange_names x y) p) = index_close n x p.
Proof.
  revert n. induction p; simpl; intros m H; try reflexivity.
  - unfold exchange_names. rewrite (Nat.eqb_sym n y), H.
    destruct (Nat.eqb n x); simpl; now rewrite ?Nat.eqb_refl, ?(Nat.eqb_sym n y), ?H.
  - apply Bool.orb_false_iff in H as [Ha Hb]. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Fixpoint index_limit (p : indexed_type) : nat :=
  match p with
  | indexed_free x => S x
  | indexed_bound _ => 0
  | indexed_arrow a b => Nat.max (index_limit a) (index_limit b)
  | indexed_forall q => index_limit q
  end.

Lemma index_free_above p x : index_limit p <= x -> index_free x p = false.
Proof.
  induction p; intros H; simpl in *; try reflexivity.
  - apply Nat.eqb_neq. lia.
  - rewrite IHp1, IHp2 by lia. reflexivity.
  - now apply IHp.
Qed.

Lemma index_context_fresh Gamma p u x y :
  exists z, z <> x /\ z <> y /\ index_free z p = false /\ index_free z u = false /\
    Forall (fun q => index_free z q = false) Gamma.
Proof.
  set (limit := fold_right (fun q b => Nat.max (index_limit q) b) 0 Gamma).
  set (z := S (x + y + index_limit p + index_limit u + limit)).
  exists z. repeat split; try (unfold z; lia); try (apply index_free_above; unfold z; lia).
  assert (Hlim : forall q, In q Gamma -> index_limit q <= limit).
  { unfold limit. intro q. induction Gamma as [|a Gamma IH]; simpl; intros H;
      [contradiction|]. destruct H as [->|H]; [lia|specialize (IH H); lia]. }
  apply Forall_forall. intros q Hq. apply index_free_above. specialize (Hlim _ Hq).
  unfold z. lia.
Qed.

Lemma indexed_assignment_rename n Gamma M p r :
  (forall x y, r x = r y -> x = y) ->
  indexed_assignment n Gamma M p ->
  indexed_assignment n (map (index_rename r) Gamma) M (index_rename r p).
Proof.
  intros Hinj H. induction H.
  - apply indexed_assign_var. now rewrite nth_error_map, H.
  - eapply indexed_assign_app; eassumption.
  - apply indexed_assign_abs; [now apply index_rename_scoped|exact IHindexed_assignment].
  - simpl. rewrite index_rename_close by exact Hinj.
    apply indexed_assign_gen; [|assumption].
    apply Forall_map. eapply Forall_impl; [|exact H].
    intros a Ha. now rewrite index_rename_free.
  - rewrite index_rename_open. apply indexed_assign_inst; [|assumption].
    now apply index_rename_scoped.
Qed.

Lemma index_context_map_id Gamma (f : indexed_type -> indexed_type) :
  Forall (fun q => f q = q) Gamma -> map f Gamma = Gamma.
Proof. intros H. induction H; simpl; [reflexivity|now rewrite H, IHForall]. Qed.

Lemma indexed_assignment_replace n Gamma M p x u :
  indexed_assignment n Gamma M p -> index_scoped 0 u ->
  indexed_assignment n (map (index_replace x u) Gamma) M (index_replace x u p).
Proof.
  revert Gamma M p x u. induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros Gamma M p x u H Hu. inversion H; subst.
  - apply indexed_assign_var. now rewrite nth_error_map, H0.
  - simpl. eapply indexed_assign_app with (s := index_replace x u s).
    + exact (IH n0 ltac:(lia) Gamma F (indexed_arrow s p) x u H0 Hu).
    + exact (IH m ltac:(lia) Gamma A s x u H1 Hu).
  - simpl. apply indexed_assign_abs.
    + eapply index_replace_scoped; eassumption.
    + change (indexed_assignment n0 (map (index_replace x u) (s :: Gamma)) M0 (index_replace x u t)).
      eapply IH; try eassumption; lia.
  - rename x0 into y. destruct (Nat.eq_dec x y) as [->|Hxy].
    + assert (E : map (index_replace y u) Gamma = Gamma).
      { apply index_context_map_id. eapply Forall_impl; [|eassumption].
        intros a Ha. now apply index_replace_inert. }
      rewrite E, index_replace_inert; [exact H|simpl; apply index_close_no_free].
    + destruct (index_context_fresh Gamma p0 u x y) as (z & Hzx & Hzy & Hzp & Hzu & Hzctx).
      set (r := index_rename (exchange_names y z)).
      assert (Ectx : map r Gamma = Gamma).
      { apply index_context_map_id. apply Forall_forall. intros a Ha.
        apply index_exchange_inert;
          [eapply (proj1 (Forall_forall _ _) H0); exact Ha|
           exact (proj1 (Forall_forall _ _) Hzctx _ Ha)]. }
      assert (Hren : indexed_assignment n0 Gamma M (r p0)).
      { rewrite <- Ectx at 1. apply indexed_assignment_rename;
          [apply exchange_injective|eassumption]. }
      change (indexed_assignment (S n0) (map (index_replace x u) Gamma) M
        (indexed_forall (index_replace x u (index_close 0 y p0)))).
      rewrite <- (index_close_exchange p0 0 y z Hzp),
        index_replace_close by (assumption || congruence).
      apply indexed_assign_gen.
      * apply Forall_map. eapply Forall_impl; [|exact Hzctx].
        intros a Ha. now apply index_replace_preserves_absence.
      * eapply IH; [lia|exact Hren|exact Hu].
  - rewrite index_replace_open by exact Hu.
    apply indexed_assign_inst.
    + eapply index_replace_scoped; eassumption.
    + change (indexed_assignment n0 (map (index_replace x u) Gamma) M
        (index_replace x u (indexed_forall p0))).
      eapply IH; try eassumption; lia.
Qed.

Lemma indexed_assignment_scoped n Gamma M p :
  indexed_assignment n Gamma M p ->
  Forall (index_scoped 0) Gamma -> index_scoped 0 p.
Proof.
  intros H. induction H; intros Hclosed.
  - apply nth_error_In in H. exact (proj1 (Forall_forall _ _) Hclosed _ H).
  - exact (proj2 (IHindexed_assignment1 Hclosed)).
  - simpl. split; [assumption|apply IHindexed_assignment; now constructor].
  - simpl. apply index_close_scoped. now apply IHindexed_assignment.
  - apply index_open_scoped; [exact (IHindexed_assignment Hclosed)|exact H].
Qed.

Inductive indexed_exposes_arrow : indexed_type -> indexed_type -> indexed_type -> Prop :=
| indexed_exposes_front a b : indexed_exposes_arrow (indexed_arrow a b) a b
| indexed_exposes_inst p u a b :
    index_scoped 0 u -> indexed_exposes_arrow (index_open 0 u p) a b ->
    indexed_exposes_arrow (indexed_forall p) a b.

Lemma indexed_abstraction_exposure n Gamma M p :
  Forall (index_scoped 0) Gamma -> indexed_assignment n Gamma (pure_abs M) p ->
  forall a b, indexed_exposes_arrow p a b ->
  exists m, indexed_assignment m (a :: Gamma) M b.
Proof.
  revert Gamma M p.
  induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros Gamma M p Hctx H a b Hview. inversion H; subst.
  - inversion Hview; subst. eauto.
  - inversion Hview as [|? u ? ? Hu Hrest]; subst.
    assert (Hp : index_scoped 0 p0) by (eapply indexed_assignment_scoped; eassumption).
    rewrite index_open_close in Hrest by exact Hp.
    assert (E : map (index_replace x u) Gamma = Gamma).
    { apply index_context_map_id. eapply Forall_impl; [|eassumption].
      intros q Hq. now apply index_replace_inert. }
    assert (Ht : indexed_assignment n0 Gamma (pure_abs M) (index_replace x u p0)).
    { rewrite <- E at 1. eapply indexed_assignment_replace; eassumption. }
    eapply IH; try eassumption; lia.
  - eapply (IH n0); [lia|exact Hctx|eassumption|].
    eapply indexed_exposes_inst; eassumption.
Qed.

Fixpoint name_type (next : nat) (names : list nat) (p : indexed_type) : poly_type :=
  match p with
  | indexed_free x => poly_var x
  | indexed_bound i => poly_var (nth i names 0)
  | indexed_arrow a b => poly_arr (name_type next names a) (name_type next names b)
  | indexed_forall q => poly_abs next (name_type (S next) (next :: names) q)
  end.

Lemma binder_index_nth names i :
  NoDup names -> i < length names -> binder_index names (nth i names 0) = Some i.
Proof.
  revert i. induction names as [|x names IH]; intros [|i] Hdistinct Hi; simpl in *; try lia.
  - now rewrite Nat.eqb_refl.
  - inversion Hdistinct as [|? ? Hfresh Htail]; subst.
    assert (E : Nat.eqb (nth i names 0) x = false).
    { apply Nat.eqb_neq. intros E. apply Hfresh. rewrite <- E. apply nth_In. lia. }
    now rewrite E, IH by (assumption || lia).
Qed.

Lemma index_name_type p names lower next :
  index_scoped (length names) p -> index_limit p <= lower -> lower <= next ->
  NoDup names -> Forall (fun x => lower <= x < next) names ->
  index_type names (name_type next names p) = p.
Proof.
  revert names next. induction p as [x|i|a IHa b IHb|p IH];
    intros names next Hscope Hlim Hnext Hdistinct Hrange.
  - simpl. assert (E : binder_index names x = None).
    { apply binder_index_none. intros Hin.
      pose proof (proj1 (Forall_forall _ _) Hrange x Hin) as Hx.
      simpl in Hlim, Hx. lia. }
    now rewrite E.
  - simpl. now rewrite binder_index_nth.
  - simpl in Hscope. destruct Hscope as [Hs Ht].
    change (Nat.max (index_limit a) (index_limit b) <= lower) in Hlim.
    simpl. now rewrite IHa, IHb by (assumption || lia).
  - simpl. f_equal. apply IH; try assumption; try lia.
    + constructor; [|exact Hdistinct]. intros Hin.
      pose proof (proj1 (Forall_forall _ _) Hrange next Hin) as Hr. simpl in Hr. lia.
    + constructor; [lia|]. eapply Forall_impl; [|exact Hrange]. simpl. lia.
Qed.

Lemma index_type_preimage p :
  index_scoped 0 p -> exists q, index_type [] q = p.
Proof.
  intros H. exists (name_type (index_limit p) [] p).
  apply (index_name_type p [] (index_limit p)); try constructor; try lia; exact H.
Qed.

Lemma index_context_scoped Gamma : Forall (index_scoped 0) (map (index_type []) Gamma).
Proof.
  apply Forall_map. apply Forall_forall. intros p _. exact (index_type_scoped [] p).
Qed.

Lemma index_assignment_to_named n Gamma M p :
  indexed_assignment n Gamma M p ->
  forall Gamma' p', map (index_type []) Gamma' = Gamma -> index_type [] p' = p ->
  type_assignment Gamma' M p'.
Proof.
  intros H. induction H; intros Gamma' p' HG Hp.
  - subst Gamma. rewrite nth_error_map in H.
    destruct (nth_error Gamma' x) as [q|] eqn:E; simpl in H; try discriminate.
    injection H as Hq. eapply type_assignment_alpha; [exact (type_assignment_var E)|].
    apply (index_type_alpha_at_inv []).
    change (index_type [] q = index_type [] p'). now rewrite Hq, Hp.
  - subst Gamma. pose proof (index_context_scoped Gamma') as Hctx.
    destruct (indexed_assignment_scoped _ _ _ _ H Hctx) as [Hsc _].
    destruct (index_type_preimage s Hsc) as [q Hq].
    eapply (@type_assignment_app _ _ _ q).
    + apply IHindexed_assignment1; [reflexivity|]. simpl. now rewrite Hq, Hp.
    + now apply IHindexed_assignment2.
  - destruct (index_type_preimage s H) as [a Ha].
    assert (Hctx : Forall (index_scoped 0) (s :: Gamma)).
    { constructor; [exact H|]. rewrite <- HG. apply index_context_scoped. }
    pose proof (indexed_assignment_scoped _ _ _ _ H0 Hctx) as Ht.
    destruct (index_type_preimage t Ht) as [b Hb].
    apply (@type_assignment_alpha _ _ (poly_arr a b)).
    + apply type_assignment_abs. apply IHindexed_assignment; [|exact Hb].
      simpl. now rewrite HG, Ha.
    + apply (index_type_alpha_at_inv []). simpl. now rewrite Ha, Hb, Hp.
  - assert (Hctx := index_context_scoped Gamma'). rewrite HG in Hctx.
    destruct (index_type_preimage p (indexed_assignment_scoped _ _ _ _ H0 Hctx))
      as [q Hq].
    apply (@type_assignment_alpha _ _ (poly_abs x q)).
    + apply type_assignment_gen.
      * rewrite <- HG in H. apply Forall_map in H.
        eapply Forall_impl; [|exact H]. intros a Ha.
        change (index_free x (index_type [] a) = false) in Ha.
        rewrite index_type_free in Ha. simpl in Ha.
        now rewrite Bool.andb_true_r in Ha.
      * now apply IHindexed_assignment.
    + apply (index_type_alpha_at_inv []). simpl. rewrite Hp.
      pose proof (index_type_close [] x q) as Eq.
      change (index_type [x] q = index_close 0 x (index_type [] q)) in Eq.
      now rewrite Eq, Hq.
  - assert (Hctx := index_context_scoped Gamma'). rewrite HG in Hctx.
    destruct (index_type_preimage (indexed_forall p) (indexed_assignment_scoped _ _ _ _ H0 Hctx))
      as [q Hq].
    destruct q as [y|a b|y q]; simpl in Hq; try discriminate.
    injection Hq as Hq.
    destruct (index_type_preimage u H) as [u' Hu'].
    eapply type_assignment_alpha.
    + apply (@type_assignment_inst _ _ y q u'). apply IHindexed_assignment; [exact HG|].
      simpl. now rewrite Hq.
    + apply (index_type_alpha_at_inv []). cbn [map].
      now rewrite index_type_inst, Hq, Hu', Hp.
Qed.

Lemma abstraction_type_inversion Gamma M a b :
  type_assignment Gamma (pure_abs M) (poly_arr a b) ->
  type_assignment (a :: Gamma) M b.
Proof.
  intros H. destruct (type_assignment_indexes _ _ _ H) as [n Hn].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) Hn
    _ _ (indexed_exposes_front _ _)) as [m Hbody].
  eapply index_assignment_to_named; [exact Hbody|reflexivity|reflexivity].
Qed.

Definition application_probe := pure_abs (pure_abs (pure_app (pure_var 1) (pure_var 0))).

Lemma application_probe_input_binding Gamma operator argument result :
  type_assignment [] delta_term operator ->
  type_assignment Gamma application_probe (poly_arr operator (poly_arr argument result)) ->
  snd (left_profile argument) = inl 0.
Proof.
  intros Hoperator Hprobe.
  apply abstraction_type_inversion in Hprobe. apply abstraction_type_inversion in Hprobe.
  destruct (application_types _ _ _ Hprobe _ _ eq_refl) as (a & b & Hfun & Harg).
  assert (Hdelta : type_assignment [] delta_term (poly_arr a b)).
  { eapply replay_lookup_empty; [exact Hfun|reflexivity|reflexivity|exact Hoperator]. }
  pose proof (delta_left_binding _ _ _ Hdelta eq_refl) as Ha.
  unfold left_profile in Ha. simpl in Ha.
  change (snd (left_path (fun x => shift_left_name (inr x)) 1 a) = inl 1) in Ha.
  rewrite left_path_shift in Ha. simpl in Ha.
  change (shift_left_name (snd (left_profile a)) = inl 1) in Ha.
  assert (Ha0 : snd (left_profile a) = inl 0).
  { destruct (snd (left_profile a)) as [[|n]|x]; [reflexivity|discriminate|discriminate]. }
  destruct (snd (left_profile argument)) as [[|n]|x] eqn:E; [reflexivity| |].
  all: exfalso;
    pose proof (lookup_left_profile _ _ _ Harg 0 argument eq_refl eq_refl
      ltac:(rewrite E; discriminate)) as Earg;
    now rewrite Earg, E in Ha0.
Qed.

Lemma indexed_generalization_instance n Gamma M p x u :
  Forall (index_scoped 0) Gamma ->
  Forall (fun q => index_free x q = false) Gamma ->
  indexed_assignment n Gamma M p -> index_scoped 0 u ->
  indexed_assignment n Gamma M (index_open 0 u (index_close 0 x p)).
Proof.
  intros Hctx Hfree H Hu.
  rewrite index_open_close by (eapply indexed_assignment_scoped; eassumption).
  assert (E : map (index_replace x u) Gamma = Gamma).
  { apply index_context_map_id. eapply Forall_impl; [|exact Hfree].
    intros q Hq. now apply index_replace_inert. }
  rewrite <- E at 1. now apply indexed_assignment_replace.
Qed.

Lemma indexed_lookup_exposure n Gamma M p :
  indexed_assignment n Gamma M p ->
  Forall (index_scoped 0) Gamma ->
  forall i source a b, M = pure_var i -> nth_error Gamma i = Some source ->
  indexed_exposes_arrow p a b -> indexed_exposes_arrow source a b.
Proof.
  revert Gamma M p. induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros Gamma M p H Hctx i source a b E Hlook Hview.
  inversion H; subst; try discriminate.
  - injection H3 as ->. now rewrite H0 in Hlook; injection Hlook as <-.
  - inversion Hview as [|? u ? ? Hu Hrest]; subst.
    eapply (IH n0); [lia| |exact Hctx|reflexivity|exact Hlook|exact Hrest].
    eapply indexed_generalization_instance; eassumption.
  - eapply (IH n0); [lia|eassumption|exact Hctx|reflexivity|exact Hlook|].
    eapply indexed_exposes_inst; eassumption.
Qed.

Lemma indexed_application_exposure n Gamma M p :
  indexed_assignment n Gamma M p -> Forall (index_scoped 0) Gamma ->
  forall F A a b, M = pure_app F A -> indexed_exposes_arrow p a b ->
  exists k r d e, indexed_assignment d Gamma F (indexed_arrow k r) /\
    indexed_assignment e Gamma A k /\ indexed_exposes_arrow r a b.
Proof.
  revert Gamma M p. induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros Gamma M p H Hctx F A a b E Hview. inversion H; subst; try discriminate.
  - match goal with E : pure_app _ _ = pure_app _ _ |- _ => inversion E; subst end.
    eauto 8.
  - inversion Hview as [|? u ? ? Hu Hrest]; subst.
    eapply (IH n0); [lia| |exact Hctx|reflexivity|exact Hrest].
    eapply indexed_generalization_instance; eassumption.
  - eapply (IH n0); [lia|eassumption|exact Hctx|reflexivity|].
    eapply indexed_exposes_inst; eassumption.
Qed.

Lemma two_argument_exposure Gamma h source A P Q :
  nth_error Gamma h = Some source ->
  type_assignment Gamma (pure_app (pure_var h) A) (poly_arr P Q) ->
  exists k r n,
    indexed_assignment n (map (index_type []) Gamma) A k /\
    indexed_exposes_arrow (index_type [] source) k r /\
    indexed_exposes_arrow r (index_type [] P) (index_type [] Q).
Proof.
  intros Hlook Htype. destruct (type_assignment_indexes _ _ _ Htype) as [n H].
  destruct (indexed_application_exposure _ _ _ _ H (index_context_scoped Gamma)
    _ _ _ _ eq_refl (indexed_exposes_front _ _)) as (k & r & d & e & Hfun & Harg & Hview).
  exists k, r, e. split; [exact Harg|]. split; [|exact Hview].
  eapply indexed_lookup_exposure; [exact Hfun|apply index_context_scoped|reflexivity| |constructor].
  now rewrite nth_error_map, Hlook.
Qed.

Lemma index_recover_delta Gamma n k :
  indexed_assignment n (map (index_type []) Gamma) delta_term k ->
  exists operator, index_type [] operator = k /\ type_assignment [] delta_term operator.
Proof.
  intros H. pose proof (indexed_assignment_scoped _ _ _ _ H (index_context_scoped _)) as Hk.
  destruct (index_type_preimage k Hk) as [operator E].
  exists operator. split; [exact E|].
  pose proof (index_assignment_to_named _ _ _ _ H Gamma operator eq_refl E) as Hnamed.
  exact (restrict_context _ _ _ Hnamed 0 (Nat.le_refl 0)).
Qed.

Lemma probe_delta_selected_argument Gamma Gamma' h source P Q :
  type_assignment Gamma' application_probe source ->
  nth_error Gamma h = Some source ->
  type_assignment Gamma (pure_app (pure_var h) delta_term) (poly_arr P Q) ->
  snd (left_profile P) = inl 0.
Proof.
  intros Hprobe Hlook Htype.
  destruct (two_argument_exposure _ _ _ _ _ _ Hlook Htype)
    as (k & r & n & Hdelta & Hfront & Hrest).
  destruct (index_recover_delta _ _ _ Hdelta) as (operator & Hop & Hoper).
  destruct (type_assignment_indexes _ _ _ Hprobe) as [n' HI].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) HI _ _ Hfront)
    as [m Hinner].
  assert (Hctx : Forall (index_scoped 0) (k :: map (index_type []) Gamma')).
  { rewrite <- Hop. constructor; [exact (index_type_scoped [] operator)|apply index_context_scoped]. }
  destruct (indexed_abstraction_exposure _ _ _ _ Hctx Hinner _ _ Hrest) as [m' Hbody].
  assert (Hnamed : type_assignment (P :: operator :: Gamma')
      (pure_app (pure_var 1) (pure_var 0)) Q).
  { eapply index_assignment_to_named; [exact Hbody|simpl; now rewrite Hop|reflexivity]. }
  apply (application_probe_input_binding Gamma' operator P Q); [exact Hoper|].
  now apply type_assignment_abs, type_assignment_abs.
Qed.

(* A parameter slot can only be changed by instantiations of binders
   outside that slot. Existing internal binders stay in their scope. *)
Inductive external_instance (depth : nat) : indexed_type -> indexed_type -> Prop :=
| external_free x : external_instance depth (indexed_free x) (indexed_free x)
| external_bound i : external_instance depth (indexed_bound i) (indexed_bound i)
| external_insert i u :
    depth <= i -> index_scoped 0 u -> external_instance depth (indexed_bound i) u
| external_arrow a a' b b' :
    external_instance depth a a' -> external_instance depth b b' ->
    external_instance depth (indexed_arrow a b) (indexed_arrow a' b')
| external_forall p q :
    external_instance (S depth) p q ->
    external_instance depth (indexed_forall p) (indexed_forall q).

Lemma external_instance_refl depth p : external_instance depth p p.
Proof. revert depth. induction p; intros depth; constructor; auto. Qed.

Lemma external_instance_lower d p q :
  external_instance d p q -> forall d', d' <= d -> external_instance d' p q.
Proof.
  intros H. induction H; intros d' Hd.
  - constructor.
  - constructor.
  - apply external_insert; [lia|assumption].
  - constructor; auto.
  - apply external_forall. apply IHexternal_instance. lia.
Qed.

Lemma external_instance_scoped d p q :
  external_instance d p q -> index_scoped d p -> q = p.
Proof.
  intros H. induction H; simpl; intros Hsc; try reflexivity; try lia.
  - destruct Hsc. f_equal; auto.
  - f_equal. now apply IHexternal_instance.
Qed.

Lemma external_instance_trans d p q r :
  external_instance d p q -> external_instance d q r -> external_instance d p r.
Proof.
  intros H. revert r. induction H; intros r' Hr; try exact Hr.
  - pose proof (external_instance_scoped _ _ _ Hr
      (index_scoped_raise _ _ _ H0 (Nat.le_0_l _))) as ->.
    now apply external_insert.
  - inversion Hr; subst. constructor; auto.
  - inversion Hr; subst. constructor; auto.
Qed.

Lemma external_instance_open p d n u :
  d <= n -> index_scoped 0 u -> external_instance d p (index_open n u p).
Proof.
  revert d n. induction p; simpl; intros d m Hd Hu.
  - constructor.
  - destruct (Nat.eqb n m) eqn:E.
    + apply Nat.eqb_eq in E as ->. now apply external_insert.
    + apply external_bound.
  - constructor; auto.
  - constructor. apply IHp; [lia|exact Hu].
Qed.

Fixpoint indexed_front (p : indexed_type) : option (indexed_type * indexed_type) :=
  match p with
  | indexed_free _ | indexed_bound _ => None
  | indexed_arrow a b => Some (a, b)
  | indexed_forall q => indexed_front q
  end.

Lemma external_instance_front d p q a b :
  external_instance d p q -> indexed_front p = Some (a, b) ->
  exists a' b', indexed_front q = Some (a', b') /\
    external_instance d a a' /\ external_instance d b b'.
Proof.
  intros H. induction H; simpl; intros E; try discriminate.
  - injection E as <- <-. now exists a', b'.
  - destruct (IHexternal_instance E) as (a' & b' & Eq & Ha & Hb).
    exists a', b'. split; [exact Eq|]. split.
    + eapply external_instance_lower; [exact Ha|lia].
    + eapply external_instance_lower; [exact Hb|lia].
Qed.

Lemma indexed_exposes_external p a b :
  indexed_exposes_arrow p a b ->
  forall s t, indexed_front p = Some (s, t) ->
  external_instance 0 s a /\ external_instance 0 t b.
Proof.
  intros H. induction H; simpl; intros s t Hfront.
  - injection Hfront as <- <-. split; apply external_instance_refl.
  - destruct (external_instance_front 0 p (index_open 0 u p) s t
      (external_instance_open p 0 0 u (Nat.le_refl _) H) Hfront)
      as (s' & t' & E & Hs & Ht).
    destruct (IHindexed_exposes_arrow s' t' E) as [H1 H2].
    split; eapply external_instance_trans; eassumption.
Qed.

Lemma indexed_close_front p a b depth x :
  indexed_front p = Some (a, b) ->
  exists d, indexed_front (index_close depth x p) =
    Some (index_close d x a, index_close d x b).
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - injection H as <- <-. now exists depth.
  - now apply IHp.
Qed.

Lemma indexed_abstraction_front n Gamma M p :
  indexed_assignment n Gamma M p -> forall N, M = pure_abs N ->
  exists a b, indexed_front p = Some (a,b).
Proof.
  intros H. induction H; intros N E; try discriminate.
  - now exists s, t.
  - destruct (IHindexed_assignment _ E) as (s & t & Hfront).
    destruct (indexed_close_front _ _ _ 0 x Hfront) as (d & Ed).
    now exists (index_close d x s), (index_close d x t).
  - destruct (IHindexed_assignment _ E) as (s & t & Hfront).
    destruct (external_instance_front 0 p (index_open 0 u p) s t
      (external_instance_open p 0 0 u (Nat.le_refl _) H) Hfront)
      as (s' & t' & Hfront' & _ & _).
    now exists s', t'.
Qed.

Lemma indexed_two_abstraction_front n Gamma M p :
  indexed_assignment n Gamma M p -> forall N, M = pure_abs (pure_abs N) ->
  exists k r x y, indexed_front p = Some (k, r) /\ indexed_front r = Some (x, y).
Proof.
  intros H. induction H; intros N E; try discriminate.
  - injection E as ->.
    destruct (indexed_abstraction_front _ _ _ _ H0 _ eq_refl) as (a & b & Hfront).
    now exists s, t, a, b.
  - destruct (IHindexed_assignment _ E) as (k & r & a & b & Hfront & Hrest).
    destruct (indexed_close_front _ _ _ 0 x Hfront) as (d & Ed).
    destruct (indexed_close_front _ _ _ d x Hrest) as (d' & Ed').
    now exists (index_close d x k), (index_close d x r),
      (index_close d' x a), (index_close d' x b).
  - destruct (IHindexed_assignment _ E) as (k & r & x & y & Hfront & Hrest).
    destruct (external_instance_front 0 p (index_open 0 u p) k r
      (external_instance_open p 0 0 u (Nat.le_refl _) H) Hfront)
      as (k' & r' & Hfront' & _ & Hr).
    destruct (external_instance_front _ _ _ _ _ Hr Hrest)
      as (x' & y' & Hrest' & _ & _).
    now exists k', r', x', y'.
Qed.

Lemma selected_argument_external Gamma h source A P Q k r x y :
  nth_error Gamma h = Some source ->
  indexed_front (index_type [] source) = Some (k, r) ->
  indexed_front r = Some (x, y) ->
  type_assignment Gamma (pure_app (pure_var h) A) (poly_arr P Q) ->
  external_instance 0 x (index_type [] P).
Proof.
  intros Hlook Hfront Hrest Htype.
  destruct (two_argument_exposure _ _ _ _ _ _ Hlook Htype)
    as (k' & r' & n & _ & Hfirst & Hsecond).
  destruct (indexed_exposes_external _ _ _ Hfirst _ _ Hfront) as [_ Hr].
  destruct (external_instance_front _ _ _ _ _ Hr Hrest)
    as (x' & y' & Er & Hx & _).
  destruct (indexed_exposes_external _ _ _ Hsecond _ _ Er) as [Hp _].
  eapply external_instance_trans; eassumption.
Qed.

Fixpoint indexed_left (owners : list nat) (depth : nat) (p : indexed_type) :
    nat * option left_name :=
  match p with
  | indexed_free x => (depth, Some (inr x))
  | indexed_bound i => (depth, option_map inl (nth_error owners i))
  | indexed_arrow a _ => indexed_left owners (S depth) a
  | indexed_forall q => indexed_left (depth :: owners) depth q
  end.

Lemma resolve_by_index env x :
  resolve x env =
  match binder_index (map fst env) x with
  | Some i => nth_error (map snd env) i
  | None => None
  end.
Proof.
  induction env as [|[a b] env IH]; simpl; [reflexivity|].
  destruct (Nat.eqb x a); [reflexivity|].
  rewrite IH. now destruct (binder_index (map fst env) x).
Qed.

Definition named_owner env x :=
  match resolve x env with Some d => inl d | None => inr x end.

Lemma indexed_left_named env depth p :
  indexed_left (map snd env) depth (index_type (map fst env) p) =
  (fst (left_path (named_owner env) depth p), Some (snd (left_path (named_owner env) depth p))).
Proof.
  revert env depth. induction p as [x|a IHa b IHb|x p IH]; simpl; intros env depth.
  - unfold named_owner. rewrite resolve_by_index.
    destruct (binder_index (map fst env) x) as [i|] eqn:E; [|reflexivity].
    simpl. destruct (nth_error (map snd env) i) as [d|] eqn:En; [reflexivity|].
    apply nth_error_None in En. apply binder_index_length in E.
    rewrite length_map in En, E. lia.
  - apply IHa.
  - pose proof (IH ((x, depth) :: env) depth) as H.
    simpl in H. rewrite H.
    assert (E : left_path (named_owner ((x, depth) :: env)) depth p =
      left_path (bind_left (named_owner env) x depth) depth p).
    { apply left_path_agree. intros y. unfold named_owner, bind_left.
      simpl. rewrite (Nat.eqb_sym y x). now destruct (Nat.eqb x y). }
    now rewrite E.
Qed.

Lemma indexed_left_profile p :
  indexed_left [] 0 (index_type [] p) = (fst (left_profile p), Some (snd (left_profile p))).
Proof. exact (indexed_left_named [] 0 p). Qed.

Lemma indexed_left_locally_owned p owners tail depth lower k :
  index_scoped (length owners) p ->
  Forall (fun d => lower <= d) owners -> lower <= depth ->
  snd (indexed_left (owners ++ tail) depth p) = Some (inl k) -> lower <= k.
Proof.
  revert owners depth. induction p as [x|i|a IHa b IHb|p IH];
    intros owners depth Hsc Howners Hdepth Hk.
  - discriminate.
  - simpl in Hk, Hsc. rewrite nth_error_app1 in Hk by assumption.
    destruct (nth_error owners i) as [d|] eqn:E; [|discriminate].
    injection Hk as ->. apply nth_error_In in E.
    exact (proj1 (Forall_forall _ _) Howners _ E).
  - simpl in *. destruct Hsc as [Ha _].
    apply (IHa owners (S depth)); [exact Ha|exact Howners|lia|exact Hk].
  - simpl in Hsc, Hk.
    exact (IH (depth :: owners) depth Hsc (Forall_cons depth Hdepth Howners) Hdepth Hk).
Qed.

Lemma external_instance_preserves_local d p q :
  external_instance d p q ->
  forall owners depth, length owners = d ->
  snd (indexed_left owners depth p) <> None ->
  indexed_left owners depth p = indexed_left owners depth q.
Proof.
  intros H. induction H; intros owners level Hlen Hknown; simpl in *; try reflexivity.
  - assert (E : nth_error owners i = None) by (apply nth_error_None; lia).
    now rewrite E in Hknown.
  - now apply IHexternal_instance1.
  - apply IHexternal_instance; [simpl; lia|exact Hknown].
Qed.

Lemma external_instance_added_owner d p q :
  external_instance d p q ->
  forall owners depth k, length owners = d ->
  snd (indexed_left owners depth p) = None ->
  snd (indexed_left owners depth q) = Some (inl k) ->
  fst (indexed_left owners depth p) <= k.
Proof.
  intros H. induction H; intros owners level j Hlen Hunknown Hj; simpl in *; try congruence.
  - exact (indexed_left_locally_owned u [] owners level level j H0
      (Forall_nil _) (Nat.le_refl _) Hj).
  - now eapply IHexternal_instance1.
  - eapply IHexternal_instance; [simpl; lia|exact Hunknown|exact Hj].
Qed.

Inductive schematic_atom (depth : nat) : indexed_type -> Prop :=
| schematic_atom_bound i : depth <= i -> schematic_atom depth (indexed_bound i)
| schematic_atom_forall p : schematic_atom (S depth) p ->
    schematic_atom depth (indexed_forall p).

Lemma external_left_atom p owners depth :
  fst (indexed_left owners depth p) = depth ->
  snd (indexed_left owners depth p) = None ->
  schematic_atom (length owners) p.
Proof.
  revert owners depth.
  induction p as [x|i|a IHa b IHb|p IH]; intros owners depth Hlen Hnone.
  - discriminate.
  - simpl in Hnone. destruct (nth_error owners i) eqn:E; [discriminate|].
    constructor. now apply nth_error_None.
  - exfalso. clear IHa IHb Hnone. revert owners depth Hlen.
    assert (H : forall p owners depth, depth <= fst (indexed_left owners depth p)).
    { intro p. induction p; simpl; intros owners depth; try lia.
      - specialize (IHp1 owners (S depth)). lia.
      - apply IHp. }
    intros owners depth Hlen. simpl in Hlen. specialize (H a owners (S depth)). lia.
  - constructor. exact (IH (depth :: owners) depth Hlen Hnone).
Qed.

Lemma probe_forces_schematic_argument Gamma Gamma' h source left right :
  type_assignment Gamma' application_probe source ->
  nth_error Gamma h = Some source ->
  type_assignment Gamma
    (pure_app (pure_app (pure_var h) delta_term) (pure_abs (pure_var 0))) left ->
  type_assignment Gamma
    (pure_app (pure_app (pure_var h) (pure_abs (pure_var 0))) delta_term) right ->
  exists k r a b,
    indexed_front (index_type [] source) = Some (k, r) /\
    indexed_front r = Some (a, b) /\ schematic_atom 0 a.
Proof.
  intros Hprobe Hlook Hleft Hright.
  destruct (type_assignment_indexes _ _ _ Hprobe) as [n Hindex].
  destruct (indexed_two_abstraction_front _ _ _ _ Hindex _ eq_refl)
    as (k & r & a & b & Hfirst & Hsecond).
  exists k, r, a, b. repeat split; try assumption.
  destruct (application_types _ _ _ Hleft _ _ eq_refl) as (u & v & H1 & Harg1).
  destruct (application_types _ _ _ Hright _ _ eq_refl) as (u' & v' & H2 & Harg2).
  pose proof (probe_delta_selected_argument _ _ _ _ _ _ Hprobe Hlook H1) as H0.
  pose proof (delta_left_binding _ _ _ Harg2 eq_refl) as Htag.
  pose proof (selected_argument_external _ _ _ _ _ _ _ _ _ _ Hlook Hfirst Hsecond H1) as He1.
  pose proof (selected_argument_external _ _ _ _ _ _ _ _ _ _ Hlook Hfirst Hsecond H2) as He2.
  assert (Hnone : snd (indexed_left [] 0 a) = None).
  { destruct (snd (indexed_left [] 0 a)) as [o|] eqn:E; [|reflexivity].
    exfalso.
    pose proof (external_instance_preserves_local _ _ _ He1 [] 0 eq_refl ltac:(congruence)) as E1.
    pose proof (external_instance_preserves_local _ _ _ He2 [] 0 eq_refl ltac:(congruence)) as E2.
    apply (f_equal (@snd _ _)) in E1, E2.
    rewrite indexed_left_profile in E1, E2. simpl in E1, E2.
    rewrite H0 in E1. rewrite Htag in E2.
    rewrite E1 in E2. discriminate. }
  apply (external_left_atom a [] 0); [|exact Hnone].
  apply Nat.le_antisymm; [|lia].
  apply (external_instance_added_owner _ _ _ He1 [] 0 0 eq_refl Hnone).
  now rewrite indexed_left_profile, H0.
Qed.

Fixpoint index_atomize (depth x : nat) (p : indexed_type) : indexed_type :=
  match p with
  | indexed_free y => indexed_free y
  | indexed_bound i => if Nat.leb depth i then indexed_free x else indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_atomize depth x a) (index_atomize depth x b)
  | indexed_forall q => indexed_forall (index_atomize (S depth) x q)
  end.

Fixpoint indexed_size (p : indexed_type) : nat :=
  match p with
  | indexed_free _ | indexed_bound _ => 1
  | indexed_arrow a b => S (indexed_size a + indexed_size b)
  | indexed_forall q => S (indexed_size q)
  end.

Lemma indexed_size_open_atom p n x :
  indexed_size (index_open n (indexed_free x) p) = indexed_size p.
Proof.
  revert n. induction p; simpl; intros depth; try reflexivity.
  - now destruct (Nat.eqb n depth).
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_atomize_open p d n x :
  d <= n -> index_atomize d x (index_open n (indexed_free x) p) = index_atomize d x p.
Proof.
  revert d n. induction p; simpl; intros d m H; try reflexivity.
  - destruct (Nat.eqb n m) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E as ->. simpl. now rewrite (proj2 (Nat.leb_le _ _) H).
  - now rewrite IHp1, IHp2.
  - rewrite IHp; [reflexivity|lia].
Qed.

Lemma index_atomize_twice p d n x :
  d <= n -> index_atomize d x (index_atomize n x p) = index_atomize d x p.
Proof.
  revert d n. induction p; simpl; intros d m H; try reflexivity.
  - destruct (Nat.leb m n) eqn:E; [|reflexivity].
    apply Nat.leb_le in E. simpl. now rewrite (proj2 (Nat.leb_le d n) ltac:(lia)).
  - now rewrite IHp1, IHp2.
  - rewrite IHp; [reflexivity|lia].
Qed.

Lemma indexed_open_front p a b depth u :
  indexed_front p = Some (a, b) ->
  exists d, depth <= d /\
    indexed_front (index_open depth u p) = Some (index_open d u a, index_open d u b).
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - injection H as <- <-. exists depth. now split.
  - destruct (IHp (S depth) H) as (d & Hd & Ed). exists d. split; [lia|exact Ed].
Qed.

Lemma indexed_atomize_front p a b depth x :
  indexed_front p = Some (a, b) ->
  exists d, indexed_front (index_atomize depth x p) =
    Some (index_atomize d x a, index_atomize d x b).
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - injection H as <- <-. now exists depth.
  - now apply IHp.
Qed.

Lemma index_atomize_inert p d x :
  index_scoped d p -> index_atomize d x p = p.
Proof.
  revert d. induction p; simpl; intros d H; try reflexivity.
  - now rewrite (proj2 (Nat.leb_gt _ _) H).
  - destruct H. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma indexed_atomize_exposure p a b x :
  index_scoped 0 p -> indexed_front p = Some (a, b) ->
  indexed_exposes_arrow p (index_atomize 0 x a) (index_atomize 0 x b).
Proof.
  remember (indexed_size p) as n eqn:En. revert p a b En.
  induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros p a b En Hsc H. destruct p as [y|i|l r|p]; try discriminate.
  - simpl in H, Hsc. injection H as <- <-.
    destruct Hsc. rewrite !index_atomize_inert by assumption. apply indexed_exposes_front.
  - simpl in H, En. apply indexed_exposes_inst with (u := indexed_free x); [exact I|].
    destruct (indexed_open_front _ _ _ 0 (indexed_free x) H) as (d & Hd & E).
    pose proof (IH (indexed_size (index_open 0 (indexed_free x) p))
      ltac:(rewrite indexed_size_open_atom; lia) _ _ _ eq_refl
      (index_open_scoped p 0 (indexed_free x) Hsc I) E) as Hview.
    now rewrite !index_atomize_open in Hview by lia.
Qed.

Fixpoint vacuous_type (n x : nat) : poly_type :=
  match n with
  | 0 => poly_var x
  | S k => poly_abs (S x) (vacuous_type k x)
  end.

Lemma vacuous_type_prefix n x : vacuous_prefix (poly_var x) (vacuous_type n x).
Proof.
  induction n; simpl; [apply vacuous_body|].
  apply vacuous_binder; [|exact IHn].
  change (Nat.eqb (S x) x = false). apply Nat.eqb_neq. lia.
Qed.

Lemma vacuous_type_index n x names :
  binder_index names x = None ->
  index_type names (vacuous_type n x) = Nat.iter n indexed_forall (indexed_free x).
Proof.
  revert names. induction n as [|n IH]; intros names H; simpl.
  - now rewrite H.
  - f_equal. apply IH. cbn [binder_index]. rewrite H.
    now rewrite (proj2 (Nat.eqb_neq x (S x)) ltac:(lia)).
Qed.

Lemma schematic_atom_atomize depth p x :
  schematic_atom depth p ->
  exists n, index_atomize depth x p = Nat.iter n indexed_forall (indexed_free x).
Proof.
  intros H. induction H.
  - exists 0. simpl. now rewrite (proj2 (Nat.leb_le _ _) H).
  - destruct IHschematic_atom as [n Hn]. exists (S n). simpl. now rewrite Hn.
Qed.

Definition atom_parameter_probe (M : pure_term) : pure_term :=
  pure_abs (pure_abs
    (pure_app (pure_abs (pure_app (pure_var 2) (pure_var 1))) M)).

Lemma atom_parameter_binding Gamma M operator argument result :
  type_assignment [] delta_term operator ->
  type_assignment Gamma (atom_parameter_probe M) (poly_arr operator (poly_arr argument result)) ->
  snd (left_profile argument) = inl 0.
Proof.
  intros Hoperator Hprobe.
  apply abstraction_type_inversion in Hprobe. apply abstraction_type_inversion in Hprobe.
  destruct (application_types _ _ _ Hprobe _ _ eq_refl) as (a & b & Hconst & Harg).
  apply abstraction_type_inversion in Hconst.
  destruct (application_types _ _ _ Hconst _ _ eq_refl) as (d & e & Hfun & Hx).
  assert (Hdelta : type_assignment [] delta_term (poly_arr d e)).
  { eapply replay_lookup_empty; [exact Hfun|reflexivity|reflexivity|exact Hoperator]. }
  pose proof (delta_left_binding _ _ _ Hdelta eq_refl) as Hd.
  unfold left_profile in Hd. simpl in Hd.
  change (snd (left_path (fun x => shift_left_name (inr x)) 1 d) = inl 1) in Hd.
  rewrite left_path_shift in Hd. simpl in Hd.
  change (shift_left_name (snd (left_profile d)) = inl 1) in Hd.
  assert (Hd0 : snd (left_profile d) = inl 0).
  { destruct (snd (left_profile d)) as [[|n]|x]; [reflexivity|discriminate|discriminate]. }
  destruct (snd (left_profile argument)) as [[|n]|x] eqn:E; [reflexivity| |].
  all: exfalso;
    pose proof (lookup_left_profile _ _ _ Hx 1 argument eq_refl eq_refl
      ltac:(rewrite E; discriminate)) as Ex; now rewrite Ex, E in Hd0.
Qed.

Lemma atom_parameter_delta_selected Gamma Gamma' h source M P Q :
  type_assignment Gamma' (atom_parameter_probe M) source ->
  nth_error Gamma h = Some source ->
  type_assignment Gamma (pure_app (pure_var h) delta_term) (poly_arr P Q) ->
  snd (left_profile P) = inl 0.
Proof.
  intros Hprobe Hlook Htype.
  destruct (two_argument_exposure _ _ _ _ _ _ Hlook Htype)
    as (k & r & n & Hdelta & Hfront & Hrest).
  destruct (index_recover_delta _ _ _ Hdelta) as (operator & Hop & Hoper).
  destruct (type_assignment_indexes _ _ _ Hprobe) as [n' HI].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) HI _ _ Hfront)
    as [m Hinner].
  assert (Hctx : Forall (index_scoped 0) (k :: map (index_type []) Gamma')).
  { rewrite <- Hop. constructor; [exact (index_type_scoped [] operator)|apply index_context_scoped]. }
  destruct (indexed_abstraction_exposure _ _ _ _ Hctx Hinner _ _ Hrest) as [m' Hbody].
  assert (Hnamed : type_assignment (P :: operator :: Gamma')
      (pure_app (pure_abs (pure_app (pure_var 2) (pure_var 1))) M) Q).
  { eapply index_assignment_to_named; [exact Hbody|simpl; now rewrite Hop|reflexivity]. }
  apply (atom_parameter_binding Gamma' M operator P Q); [exact Hoper|].
  now apply type_assignment_abs, type_assignment_abs.
Qed.

Lemma atom_parameter_schematic GammaLeft GammaRight Gamma' hLeft hRight
    source M left right :
  type_assignment Gamma' (atom_parameter_probe M) source ->
  nth_error GammaLeft hLeft = Some source -> nth_error GammaRight hRight = Some source ->
  type_assignment GammaLeft
    (pure_app (pure_app (pure_var hLeft) delta_term) (pure_abs (pure_var 0))) left ->
  type_assignment GammaRight
    (pure_app (pure_app (pure_var hRight) (pure_abs (pure_var 0))) delta_term) right ->
  exists k r a b,
    indexed_front (index_type [] source) = Some (k, r) /\
    indexed_front r = Some (a, b) /\ schematic_atom 0 a.
Proof.
  intros Hprobe HlookL HlookR Hleft Hright.
  destruct (type_assignment_indexes _ _ _ Hprobe) as [n Hindex].
  destruct (indexed_two_abstraction_front _ _ _ _ Hindex _ eq_refl)
    as (k & r & a & b & Hfirst & Hsecond).
  exists k, r, a, b. repeat split; try assumption.
  destruct (application_types _ _ _ Hleft _ _ eq_refl) as (u & v & H1 & Harg1).
  destruct (application_types _ _ _ Hright _ _ eq_refl) as (u' & v' & H2 & Harg2).
  pose proof (atom_parameter_delta_selected _ _ _ _ _ _ _ Hprobe HlookL H1) as H0.
  pose proof (delta_left_binding _ _ _ Harg2 eq_refl) as Htag.
  pose proof (selected_argument_external _ _ _ _ _ _ _ _ _ _ HlookL Hfirst Hsecond H1) as He1.
  pose proof (selected_argument_external _ _ _ _ _ _ _ _ _ _ HlookR Hfirst Hsecond H2) as He2.
  assert (Hnone : snd (indexed_left [] 0 a) = None).
  { destruct (snd (indexed_left [] 0 a)) as [o|] eqn:E; [|reflexivity].
    exfalso.
    pose proof (external_instance_preserves_local _ _ _ He1 [] 0 eq_refl ltac:(congruence)) as E1.
    pose proof (external_instance_preserves_local _ _ _ He2 [] 0 eq_refl ltac:(congruence)) as E2.
    apply (f_equal (@snd _ _)) in E1, E2.
    rewrite indexed_left_profile in E1, E2. simpl in E1, E2.
    rewrite H0 in E1. rewrite Htag in E2. rewrite E1 in E2. discriminate. }
  apply (external_left_atom a [] 0); [|exact Hnone].
  apply Nat.le_antisymm; [|lia].
  apply (external_instance_added_owner _ _ _ He1 [] 0 0 eq_refl Hnone).
  now rewrite indexed_left_profile, H0.
Qed.

Lemma indexed_exposure_scoped p a b :
  indexed_exposes_arrow p a b -> index_scoped 0 p ->
  index_scoped 0 a /\ index_scoped 0 b.
Proof.
  intros H. induction H; intros Hsc; [exact Hsc|].
  apply IHindexed_exposes_arrow. now apply index_open_scoped.
Qed.

Definition identity_term := pure_abs (pure_var 0).

Definition atom_parameter_test (M : pure_term) : pure_term :=
  pure_app
    (pure_abs
      (pure_app
        (pure_abs (pure_app (pure_app (pure_var 1) identity_term) delta_term))
        (pure_app (pure_app (pure_var 0) delta_term) identity_term)))
    (atom_parameter_probe M).

Lemma atom_parameter_test_sound Gamma M p :
  type_assignment Gamma (atom_parameter_test M) p ->
  forall x, exists n operator result,
    type_assignment (vacuous_type n x :: operator :: Gamma) M result.
Proof.
  intros H x. unfold atom_parameter_test in H.
  destruct (application_types _ _ _ H _ _ eq_refl) as (source & t & Hfun & Hprobe).
  apply abstraction_type_inversion in Hfun.
  destruct (application_types _ _ _ Hfun _ _ eq_refl) as (a & b & Hconst & Hleft).
  apply abstraction_type_inversion in Hconst.
  destruct (atom_parameter_schematic (source :: Gamma) (a :: source :: Gamma)
    Gamma 0 1 source M a b Hprobe eq_refl eq_refl Hleft Hconst)
    as (k & r & arg & res & Hfront & Hrest & Hschematic).
  destruct (type_assignment_indexes _ _ _ Hprobe) as [n Hindex].
  pose proof (index_type_scoped [] source) as Hp.
  pose proof (indexed_atomize_exposure _ _ _ x Hp Hfront) as Hexp.
  destruct (indexed_exposure_scoped _ _ _ Hexp Hp) as [Hk Hr].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) Hindex _ _ Hexp)
    as [m Hinner].
  assert (Hctx : Forall (index_scoped 0) (index_atomize 0 x k :: map (index_type []) Gamma)).
  { constructor; [exact Hk|apply index_context_scoped]. }
  destruct (indexed_atomize_front _ _ _ 0 x Hrest) as (d & Er).
  pose proof (indexed_atomize_exposure _ _ _ x Hr Er) as Hexp'.
  rewrite !index_atomize_twice in Hexp' by lia.
  destruct (indexed_exposure_scoped _ _ _ Hexp' Hr) as [_ Hres].
  destruct (indexed_abstraction_exposure _ _ _ _ Hctx Hinner _ _ Hexp') as [m' Hbody].
  destruct (schematic_atom_atomize _ _ x Hschematic) as [q Hq].
  destruct (index_type_preimage _ Hk) as [operator Hoperator].
  destruct (index_type_preimage _ Hres) as [result Hresult].
  assert (Hnamed : type_assignment (vacuous_type q x :: operator :: Gamma)
      (pure_app (pure_abs (pure_app (pure_var 2) (pure_var 1))) M) result).
  { eapply index_assignment_to_named; [exact Hbody| |exact Hresult].
    simpl. rewrite vacuous_type_index by reflexivity. now rewrite Hq, Hoperator. }
  destruct (application_types _ _ _ Hnamed _ _ eq_refl) as (atM & out & _ & HM).
  now exists q, operator, atM.
Qed.

Definition identity_scheme := poly_abs 0 (poly_arr (poly_var 0) (poly_var 0)).

Lemma identity_scheme_typed Gamma : type_assignment Gamma identity_term identity_scheme.
Proof.
  set (z := fold_right (fun a b => Nat.max (fresh_bound a) b) 1 Gamma).
  assert (Hbound : forall a, In a Gamma -> fresh_bound a <= z).
  { unfold z. intro a. induction Gamma as [|b Gamma IH]; simpl; intros H;
      [contradiction|]. destruct H as [->|H]; [lia|specialize (IH H); lia]. }
  apply (@type_assignment_alpha _ _ (poly_abs z (poly_arr (poly_var z) (poly_var z)))).
  - apply type_assignment_gen.
    + apply Forall_forall. intros a Ha. apply absent_above_bound, Hbound, Ha.
    + apply type_assignment_abs. now apply type_assignment_var.
  - unfold alpha, identity_scheme. simpl. now rewrite Nat.eqb_refl.
Qed.

Lemma identity_instance Gamma a :
  type_assignment Gamma identity_term (poly_arr a a).
Proof. apply type_assignment_abs. now apply type_assignment_var. Qed.

Lemma delta_identity_typed Gamma :
  type_assignment Gamma delta_term (poly_arr identity_scheme identity_scheme).
Proof.
  apply type_assignment_abs. apply (@type_assignment_app _ _ _ identity_scheme).
  - change (type_assignment (identity_scheme :: Gamma) (pure_var 0)
      (inst 0 identity_scheme (poly_arr (poly_var 0) (poly_var 0)))).
    apply type_assignment_inst. now apply type_assignment_var.
  - now apply type_assignment_var.
Qed.

Definition atom_probe_scheme x :=
  poly_abs x (poly_arr (poly_arr (poly_var x) (poly_var x)) (poly_arr (poly_var x) (poly_var x))).

Lemma atom_probe_call Gamma i x a F A :
  nth_error Gamma i = Some (atom_probe_scheme x) ->
  type_assignment Gamma F (poly_arr a a) -> type_assignment Gamma A a ->
  type_assignment Gamma (pure_app (pure_app (pure_var i) F) A) a.
Proof.
  intros Hvar HF HA.
  apply (@type_assignment_app _ _ _ a); [|exact HA].
  apply (@type_assignment_app _ _ _ (poly_arr a a)); [|exact HF].
  assert (E : inst x a (poly_arr (poly_arr (poly_var x) (poly_var x))
    (poly_arr (poly_var x) (poly_var x))) = poly_arr (poly_arr a a) (poly_arr a a)).
  { unfold inst. cbn [subst_at resolve]. now rewrite Nat.eqb_refl. }
  rewrite <- E. apply type_assignment_inst. now apply type_assignment_var.
Qed.

Lemma atom_parameter_test_complete Gamma M x p :
  Forall (fun a => free x a = false) Gamma ->
  type_assignment (poly_var x :: poly_arr (poly_var x) (poly_var x) :: Gamma) M p ->
  type_assignment Gamma (atom_parameter_test M) (poly_arr identity_scheme identity_scheme).
Proof.
  intros Hfresh HM.
  assert (Hprobe : type_assignment Gamma (atom_parameter_probe M) (atom_probe_scheme x)).
  { apply type_assignment_gen; [exact Hfresh|].
    apply type_assignment_abs, type_assignment_abs.
    apply (@type_assignment_app _ _ _ p); [|exact HM].
    apply type_assignment_abs. apply (@type_assignment_app _ _ _ (poly_var x));
      now apply type_assignment_var. }
  unfold atom_parameter_test.
  apply (@type_assignment_app _ _ _ (atom_probe_scheme x)); [|exact Hprobe].
  apply type_assignment_abs. apply (@type_assignment_app _ _ _ identity_scheme).
  - apply type_assignment_abs.
    apply atom_probe_call with (x := x); [reflexivity|apply identity_instance|apply delta_identity_typed].
  - apply atom_probe_call with (x := x); [reflexivity|apply delta_identity_typed|apply identity_scheme_typed].
Qed.

Lemma returning_probe_exact_result Gamma payload result a b :
  type_assignment Gamma returning_probe (poly_arr payload result) ->
  indexed_exposes_arrow (index_type [] result) a b ->
  indexed_exposes_arrow (index_type [] payload) a b.
Proof.
  intros H Hview. apply abstraction_type_inversion in H.
  destruct (type_assignment_indexes _ _ _ H) as [n Hbody].
  destruct (indexed_application_exposure _ _ _ _ Hbody
    (index_context_scoped (payload :: Gamma)) _ _ _ _ eq_refl Hview)
    as (d & r & nd & nr & Hf & Harg & Hout).
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped (payload :: Gamma))
    Hf _ _ (indexed_exposes_front _ _)) as [m Hret].
  assert (Hd : index_scoped 0 d).
  { eapply indexed_assignment_scoped; [exact Harg|apply index_context_scoped]. }
  eapply indexed_lookup_exposure; [exact Hret| |reflexivity|reflexivity|exact Hout].
  constructor; [exact Hd|apply index_context_scoped].
Qed.

Lemma returning_probe_application_exact Gamma i source M n p a b :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  indexed_assignment n (map (index_type []) Gamma) (pure_app (pure_var i) M) p ->
  indexed_exposes_arrow p a b ->
  exists payload result,
    type_assignment Gamma M payload /\
    type_assignment [] returning_probe (poly_arr payload result) /\
    type_assignment Gamma (pure_var i) (poly_arr payload result) /\
    indexed_exposes_arrow (index_type [] payload) a b.
Proof.
  intros Hsource Hvar H Hview. pose proof (index_context_scoped Gamma) as Hctx.
  destruct (indexed_application_exposure _ _ _ _ H Hctx _ _ _ _ eq_refl Hview)
    as (d & r & nd & nr & Hf & Harg & Hout).
  destruct (indexed_assignment_scoped _ _ _ _ Hf Hctx) as [Hd Hr].
  destruct (index_type_preimage d Hd) as [payload Hd'].
  destruct (index_type_preimage r Hr) as [result Hr'].
  assert (Hop : type_assignment Gamma (pure_var i) (poly_arr payload result)).
  { eapply index_assignment_to_named; [exact Hf|reflexivity|simpl; now rewrite Hd', Hr']. }
  assert (Hreturn : type_assignment [] returning_probe (poly_arr payload result)).
  { eapply replay_lookup_empty; [exact Hop|reflexivity|exact Hvar|exact Hsource]. }
  exists payload, result. split.
  - eapply index_assignment_to_named; [exact Harg|reflexivity|exact Hd'].
  - repeat split; try assumption. eapply returning_probe_exact_result; [exact Hreturn|].
    now rewrite Hr'.
Qed.

Lemma returning_probe_two_arguments Gamma i source M A B result :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  type_assignment Gamma
    (pure_app (pure_app (pure_app (pure_var i) M) A) B) result ->
  exists payload output da db tailFirst tailSecond,
    type_assignment Gamma M payload /\
    type_assignment [] returning_probe (poly_arr payload output) /\
    type_assignment Gamma (pure_var i) (poly_arr payload output) /\
    type_assignment Gamma A da /\ type_assignment Gamma B db /\
    indexed_exposes_arrow (index_type [] payload) (index_type [] da) tailFirst /\
    indexed_exposes_arrow tailFirst (index_type [] db) tailSecond.
Proof.
  intros Hsource Hvar H.
  destruct (application_types _ _ _ H _ _ eq_refl) as (db & t & Hfun & Hb).
  destruct (type_assignment_indexes _ _ _ Hfun) as [n Hn].
  destruct (indexed_application_exposure _ _ _ _ Hn (index_context_scoped Gamma) _ _ _ _
    eq_refl (indexed_exposes_front _ _)) as (k & r & nd & na & Hcall & Ha & Htail).
  destruct (indexed_assignment_scoped _ _ _ _ Hcall (index_context_scoped _)) as [Hk _].
  destruct (index_type_preimage _ Hk) as [da HE].
  destruct (returning_probe_application_exact _ _ _ _ _ _ _ _ Hsource Hvar Hcall
    (indexed_exposes_front _ _)) as (p & out & Hm & Hl & Hv & Hshape).
  exists p, out, da, db, r, (index_type [] t).
  repeat split; try assumption.
  - eapply index_assignment_to_named; [exact Ha|reflexivity|exact HE].
  - now rewrite HE.
Qed.

Fixpoint indexed_heads (p : indexed_type) : nat :=
  match p with indexed_forall q => S (indexed_heads q) | _ => 0 end.

Fixpoint index_skolem (depth : nat) (names : nat -> nat) (p : indexed_type) : indexed_type :=
  match p with
  | indexed_free x => indexed_free x
  | indexed_bound i =>
      if Nat.leb depth i then indexed_free (names (i - depth)) else indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_skolem depth names a) (index_skolem depth names b)
  | indexed_forall q => indexed_forall (index_skolem (S depth) names q)
  end.

Lemma index_skolem_inert p depth names :
  index_scoped depth p -> index_skolem depth names p = p.
Proof.
  revert depth. induction p; simpl; intros depth H; try reflexivity.
  - now rewrite (proj2 (Nat.leb_gt _ _) H).
  - destruct H. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_skolem_open p d n names :
  d <= n ->
  index_skolem d names (index_open n (indexed_free (names (n - d))) p) = index_skolem d names p.
Proof.
  revert d n. induction p; simpl; intros d m H; try reflexivity.
  - destruct (Nat.eqb n m) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E as ->. simpl. now rewrite (proj2 (Nat.leb_le _ _) H).
  - now rewrite IHp1, IHp2.
  - change (names (m - d)) with (names (S m - S d)).
    rewrite IHp; [reflexivity|lia].
Qed.

Lemma indexed_open_front_exact p a b depth u :
  indexed_front p = Some (a, b) ->
  indexed_front (index_open depth u p) =
    Some (index_open (depth + indexed_heads p) u a, index_open (depth + indexed_heads p) u b).
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - injection H as <- <-. now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. now apply IHp.
Qed.

Lemma indexed_skolem_exposure p a b names :
  index_scoped 0 p -> indexed_front p = Some (a, b) ->
  indexed_exposes_arrow p (index_skolem 0 names a) (index_skolem 0 names b).
Proof.
  remember (indexed_size p) as n eqn:En. revert p a b En.
  induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros p a b En Hsc H. destruct p as [y|i|l r|p]; try discriminate.
  - simpl in H, Hsc. injection H as <- <-.
    destruct Hsc. rewrite !index_skolem_inert by assumption. apply indexed_exposes_front.
  - simpl in H, En.
    set (x := names (indexed_heads p)).
    apply indexed_exposes_inst with (u := indexed_free x); [exact I|].
    pose proof (indexed_open_front_exact _ _ _ 0 (indexed_free x) H) as E.
    pose proof (IH (indexed_size (index_open 0 (indexed_free x) p))
      ltac:(rewrite indexed_size_open_atom; lia) _ _ _ eq_refl
      (index_open_scoped p 0 (indexed_free x) Hsc I) E) as Hview.
    cbn [Nat.add] in Hview. unfold x in Hview.
    pose proof (index_skolem_open a 0 (indexed_heads p) names (Nat.le_0_l _)) as Ea.
    pose proof (index_skolem_open b 0 (indexed_heads p) names (Nat.le_0_l _)) as Eb.
    rewrite Nat.sub_0_r in Ea, Eb. now rewrite Ea, Eb in Hview.
Qed.

Lemma indexed_skolem_front p a b depth names :
  indexed_front p = Some (a, b) ->
  indexed_front (index_skolem depth names p) =
    Some (index_skolem (depth + indexed_heads p) names a,
      index_skolem (depth + indexed_heads p) names b).
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - injection H as <- <-. now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. now apply IHp.
Qed.

Lemma index_skolem_combine p depth n f g :
  index_skolem depth g (index_skolem (depth + n) f p) =
  index_skolem depth (fun i => if Nat.ltb i n then g i else f (i - n)) p.
Proof.
  revert depth. induction p; simpl; intros depth; try reflexivity.
  - destruct (Nat.leb (depth+n) n0) eqn:E; destruct (Nat.leb depth n0) eqn:F.
    + apply Nat.leb_le in E, F.
      assert (Hlt : Nat.ltb (n0 - depth) n = false) by (apply Nat.ltb_ge; lia).
      simpl. rewrite Hlt. f_equal. f_equal. lia.
    + apply Nat.leb_le in E. apply Nat.leb_gt in F. lia.
    + apply Nat.leb_gt in E. pose proof (proj1 (Nat.leb_le _ _) F) as Hd.
      assert (Hlt : Nat.ltb (n0 - depth) n = true)
        by (apply Nat.ltb_lt; lia).
      simpl. now rewrite F, Hlt.
    + simpl. now rewrite F.
  - now rewrite IHp1, IHp2.
  - exact (f_equal indexed_forall (IHp (S depth))).
Qed.

Lemma indexed_two_skolem_exposures p k r a b f g :
  index_scoped 0 p -> indexed_front p = Some (k, r) -> indexed_front r = Some (a, b) ->
  let h i := if Nat.ltb i (indexed_heads r) then g i else f (i - indexed_heads r) in
  indexed_exposes_arrow p (index_skolem 0 f k) (index_skolem 0 f r) /\
  indexed_exposes_arrow (index_skolem 0 f r) (index_skolem 0 h a) (index_skolem 0 h b).
Proof.
  intros Hsc Hk Ha h.
  pose proof (indexed_skolem_exposure _ _ _ f Hsc Hk) as Hfirst. split; [exact Hfirst|].
  destruct (indexed_exposure_scoped _ _ _ Hfirst Hsc) as [_ Hr].
  pose proof (indexed_skolem_front _ _ _ 0 f Ha) as Et. cbn [Nat.add] in Et.
  pose proof (indexed_skolem_exposure _ _ _ g Hr Et) as H.
  pose proof (index_skolem_combine a 0 (indexed_heads r) f g) as Ea.
  pose proof (index_skolem_combine b 0 (indexed_heads r) f g) as Eb.
  cbn [Nat.add] in Ea, Eb. now rewrite Ea, Eb in H.
Qed.

Lemma indexed_lookup_rigid_left n Gamma M p :
  indexed_assignment n (map (index_type []) Gamma) M p ->
  forall i source x, M = pure_var i -> nth_error Gamma i = Some source ->
  snd (indexed_left [] 0 (index_type [] source)) = Some (inr x) ->
  indexed_left [] 0 p = indexed_left [] 0 (index_type [] source).
Proof.
  intros H i source x E Hlook Hleft.
  destruct (index_type_preimage _ (indexed_assignment_scoped _ _ _ _ H (index_context_scoped _)))
    as [q Hq].
  pose proof (index_assignment_to_named _ _ _ _ H Gamma q eq_refl Hq) as Hnamed.
  rewrite indexed_left_profile in Hleft. simpl in Hleft. injection Hleft as Hleft.
  pose proof (lookup_left_profile _ _ _ Hnamed i source E Hlook
    ltac:(rewrite Hleft; discriminate)) as Hprofile.
  rewrite <- Hq, !indexed_left_profile. now rewrite Hprofile.
Qed.

Definition index_shell n p := Nat.iter n indexed_forall p.

Lemma schematic_atom_shell depth p :
  schematic_atom depth p ->
  exists n j, p = index_shell n (indexed_bound (n + depth + j)).
Proof.
  intros H. induction H as [depth i Hi|depth p H IH].
  - exists 0, (i - depth). simpl. f_equal. lia.
  - destruct IH as [n [j E]]. exists (S n), j. simpl. rewrite E.
    f_equal. f_equal. f_equal. lia.
Qed.

Lemma index_shell_scoped n p depth :
  index_scoped depth (index_shell n p) <-> index_scoped (n + depth) p.
Proof.
  revert depth. induction n; simpl; intros depth; [tauto|].
  unfold index_shell in *. simpl. rewrite IHn.
  now replace (n + S depth) with (S (n + depth)) by lia.
Qed.

Lemma index_shell_free_limit n y : index_limit (index_shell n (indexed_free y)) = S y.
Proof. induction n; simpl; [reflexivity|exact IHn]. Qed.

Lemma index_shell_free_left n x owners depth :
  indexed_left owners depth (index_shell n (indexed_free x)) = (depth, Some (inr x)).
Proof.
  revert owners. induction n; simpl; intros owners; [reflexivity|].
  exact (IHn (depth :: owners)).
Qed.

Lemma index_skolem_shell n p f depth :
  index_skolem depth f (index_shell n p) = index_shell n (index_skolem (n + depth) f p).
Proof.
  revert depth. induction n; simpl; intros depth; [reflexivity|].
  change (indexed_forall (index_skolem (S depth) f (index_shell n p)) =
    indexed_forall (index_shell n (index_skolem (S (n + depth)) f p))).
  rewrite IHn. now replace (n + S depth) with (S (n + depth)) by lia.
Qed.

Fixpoint indexed_left_arrows (p : indexed_type) : nat :=
  match p with
  | indexed_arrow a _ => S (indexed_left_arrows a)
  | indexed_forall q => indexed_left_arrows q
  | _ => 0
  end.

Lemma indexed_left_length owners depth p :
  fst (indexed_left owners depth p) = depth + indexed_left_arrows p.
Proof.
  revert owners depth. induction p; simpl; intros owners depth; try lia.
  - rewrite IHp1. lia.
  - apply IHp.
Qed.

Lemma index_skolem_left_arrows p d f :
  indexed_left_arrows (index_skolem d f p) = indexed_left_arrows p.
Proof.
  revert d. induction p; simpl; intros d; try reflexivity.
  - now destruct (Nat.leb d n).
  - now rewrite IHp1.
  - apply IHp.
Qed.

Lemma no_left_arrows_shell p :
  indexed_left_arrows p = 0 ->
  exists n, (exists x, p = index_shell n (indexed_free x)) \/
    (exists i, p = index_shell n (indexed_bound i)).
Proof.
  induction p; simpl; intros H; try discriminate.
  - exists 0. left. now exists n.
  - exists 0. right. now exists n.
  - destruct (IHp H) as [n [[x E]|[i E]]]; exists (S n).
    + left. exists x. now rewrite E.
    + right. exists i. now rewrite E.
Qed.

Lemma skolem_free_shell_origin p f z :
  indexed_left [] 0 (index_skolem 0 f p) = (0, Some (inr z)) ->
  (exists n, p = index_shell n (indexed_free z)) \/
  (exists n i, p = index_shell n (indexed_bound (n+i)) /\ f i = z).
Proof.
  intros H. assert (H0 : indexed_left_arrows p = 0).
  { apply (f_equal (@fst _ _)) in H. rewrite indexed_left_length, index_skolem_left_arrows in H.
    exact H. }
  destruct (no_left_arrows_shell _ H0) as [n [[x ->]|[i ->]]];
    rewrite index_skolem_shell in H; rewrite Nat.add_0_r in H; simpl in H.
  - rewrite index_shell_free_left in H. inversion H. left. now exists n.
  - destruct (Nat.leb n i) eqn:E.
    + rewrite index_shell_free_left in H. inversion H.
      right. exists n, (i-n). apply Nat.leb_le in E. split; [|congruence].
      now replace (n + (i - n)) with i by lia.
    + assert (F : forall n i owners depth,
        snd (indexed_left owners depth (index_shell n (indexed_bound i))) <> Some (inr z)).
      { intro m. induction m; simpl; intros j owners depth.
        - now destruct (nth_error owners j).
        - apply IHm. }
      exfalso. apply (F n i [] 0). now rewrite H.
Qed.

Lemma indexed_front_scoped p a b d :
  indexed_front p = Some (a, b) -> index_scoped d p ->
  index_scoped (indexed_heads p + d) a /\ index_scoped (indexed_heads p + d) b.
Proof.
  revert d. induction p; simpl; intros d H Hsc; try discriminate.
  - now injection H as <- <-.
  - specialize (IHp (S d) H Hsc).
    now replace (indexed_heads p + S d) with (S (indexed_heads p + d)) in IHp by lia.
Qed.

Definition left_selector := pure_abs (pure_abs (pure_var 1)).
Definition right_selector := pure_abs (pure_abs (pure_var 0)).

Lemma left_selector_binder_return Gamma D a r b t :
  type_assignment Gamma left_selector D ->
  indexed_front (index_type [] D) = Some (a, r) ->
  indexed_front r = Some (b, t) ->
  schematic_atom 0 a ->
  exists n m j,
    a = index_shell n (indexed_bound (n + j)) /\
    t = index_shell m (indexed_bound (m + (indexed_heads r + j))).
Proof.
  intros H Hfront Hr Ha.
  destruct (schematic_atom_shell _ _ Ha) as (n & j & Ea).
  rewrite Nat.add_0_r in Ea.
  set (z := S (index_limit t)).
  set (f := fun i => if Nat.eqb i j then z else 0).
  set (g := fun _ : nat => 0).
  set (h := fun i => if Nat.ltb i (indexed_heads r) then g i else f (i - indexed_heads r)).
  pose proof (index_type_scoped [] D) as Hclosed.
  destruct (indexed_two_skolem_exposures _ _ _ _ _ f g Hclosed Hfront Hr)
    as [Hfirst Hsecond].
  change (indexed_exposes_arrow (index_skolem 0 f r) (index_skolem 0 h b)
    (index_skolem 0 h t)) in Hsecond.
  assert (HfirstArg : index_skolem 0 f a = index_type [] (vacuous_type n z)).
  { rewrite Ea, index_skolem_shell, Nat.add_0_r. cbn [index_skolem].
    rewrite (proj2 (Nat.leb_le n (n + j)) ltac:(lia)).
    replace (n + j - n) with j by lia. unfold f. rewrite Nat.eqb_refl.
    now rewrite vacuous_type_index by reflexivity. }
  rewrite HfirstArg in Hfirst.
  destruct (indexed_exposure_scoped _ _ _ Hfirst Hclosed) as [Ha' Hr'].
  destruct (indexed_exposure_scoped _ _ _ Hsecond Hr') as [Hb' Ht'].
  destruct (type_assignment_indexes _ _ _ H) as [q Hq].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) Hq _ _ Hfirst)
    as [m' Hinner].
  assert (Hctx : Forall (index_scoped 0) (index_type [] (vacuous_type n z) :: map (index_type []) Gamma))
    by (constructor; [exact Ha'|apply index_context_scoped]).
  destruct (indexed_abstraction_exposure _ _ _ _ Hctx Hinner _ _ Hsecond) as [n' Hbody].
  destruct (index_type_preimage _ Hb') as [argument Earg].
  rewrite <- Earg in Hbody.
  change (indexed_assignment n'
    (map (index_type []) (argument :: vacuous_type n z :: Gamma))
    (pure_var 1) (index_skolem 0 h t)) in Hbody.
  assert (E : indexed_left [] 0 (index_type [] (vacuous_type n z)) = (0, Some (inr z))).
  { rewrite vacuous_type_index by reflexivity. apply index_shell_free_left. }
  pose proof (indexed_lookup_rigid_left _ _ _ _ Hbody 1 (vacuous_type n z) z eq_refl eq_refl
    ltac:(now rewrite E)) as Ebody.
  rewrite E in Ebody.
  destruct (skolem_free_shell_origin _ _ _ Ebody) as [[m Em]|[m [i [Em Ei]]]].
  - exfalso. assert (E' : index_limit t = S z) by now rewrite Em, index_shell_free_limit.
    unfold z in E'. lia.
  - exists n, m, j. split; [exact Ea|].
    unfold h, g, f in Ei.
    destruct (Nat.ltb i (indexed_heads r)) eqn:El; [unfold z in Ei; lia|].
    destruct (Nat.eqb (i - indexed_heads r) j) eqn:Ej; [|unfold z in Ei; lia].
    apply Nat.ltb_ge in El. apply Nat.eqb_eq in Ej.
    now replace (indexed_heads r + j) with i by lia.
Qed.

Inductive indexed_exposes_free : indexed_type -> nat -> Prop :=
| indexed_exposes_free_atom x : indexed_exposes_free (indexed_free x) x
| indexed_exposes_free_inst p u x :
    index_scoped 0 u -> indexed_exposes_free (index_open 0 u p) x ->
    indexed_exposes_free (indexed_forall p) x.

Lemma indexed_lookup_exposes_free n Gamma M p :
  indexed_assignment n Gamma M p ->
  Forall (index_scoped 0) Gamma ->
  forall i source x, M = pure_var i -> nth_error Gamma i = Some source ->
  indexed_exposes_free p x -> indexed_exposes_free source x.
Proof.
  revert Gamma M p. induction n as [n IH] using (well_founded_induction_type Nat.lt_wf_0).
  intros Gamma M p H Hctx i source x E Hlook Hview.
  inversion H; subst; try discriminate.
  - injection H3 as ->. now rewrite H0 in Hlook; injection Hlook as <-.
  - inversion Hview as [|? u ? Hu Hrest]; subst.
    eapply (IH n0); [lia| |exact Hctx|reflexivity|exact Hlook|exact Hrest].
    eapply indexed_generalization_instance; eassumption.
  - eapply (IH n0); [lia|eassumption|exact Hctx|reflexivity|exact Hlook|].
    eapply indexed_exposes_free_inst; eassumption.
Qed.

Lemma indexed_exposes_free_front p x :
  indexed_exposes_free p x -> indexed_front p = None.
Proof.
  intros H. induction H; [reflexivity|].
  simpl. destruct (indexed_front p) as [[a b]|] eqn:E; [|reflexivity].
  destruct (external_instance_front 0 p (index_open 0 u p) a b
    (external_instance_open p 0 0 u (Nat.le_refl _) H) E) as (? & ? & E' & _).
  congruence.
Qed.

Lemma indexed_front_none_left p : indexed_front p = None -> indexed_left_arrows p = 0.
Proof. induction p; simpl; intros H; try reflexivity; try discriminate. now apply IHp. Qed.

Lemma index_shell_free_scoped n x : index_scoped 0 (index_shell n (indexed_free x)).
Proof. apply index_shell_scoped. exact I. Qed.

Lemma indexed_exposes_shell_free n x :
  indexed_exposes_free (index_shell n (indexed_free x)) x.
Proof.
  induction n as [|n IH]; [constructor|].
  change (indexed_exposes_free (indexed_forall (index_shell n (indexed_free x))) x).
  apply indexed_exposes_free_inst with (u := indexed_free x); [exact I|].
  rewrite (index_open_inert _ 0 0 _ (index_shell_free_scoped n x) (Nat.le_refl _)).
  exact IH.
Qed.

Lemma index_shell_exposes_unique n x y :
  indexed_exposes_free (index_shell n (indexed_free x)) y -> x = y.
Proof.
  induction n as [|n IH]; intros H.
  - inversion H. reflexivity.
  - change (indexed_exposes_free (indexed_forall (index_shell n (indexed_free x))) y) in H.
    inversion H as [|? u ? Hu Hrest]; subst.
    rewrite (index_open_inert _ 0 0 _ (index_shell_free_scoped n x) (Nat.le_refl _)) in Hrest.
    now apply IH.
Qed.

Lemma indexed_exposes_free_shell p x :
  indexed_exposes_free p x -> index_scoped 0 p ->
  (exists n, p = index_shell n (indexed_free x)) \/
  (exists n i, i < n /\ p = index_shell n (indexed_bound i)).
Proof.
  intros H Hsc.
  destruct (no_left_arrows_shell _ (indexed_front_none_left _ (indexed_exposes_free_front _ _ H)))
    as [n [[y E]|[i E]]]; subst p.
  - left. apply index_shell_exposes_unique in H as ->. now exists n.
  - right. exists n, i. split; [|reflexivity].
    apply index_shell_scoped in Hsc. now rewrite Nat.add_0_r in Hsc.
Qed.

Lemma index_skolem_bound_shell_inv p d f n i :
  index_skolem d f p = index_shell n (indexed_bound i) ->
  p = index_shell n (indexed_bound i).
Proof.
  revert p d. induction n; intros p d H; destruct p; simpl in *; try discriminate.
  - now destruct (Nat.leb d n).
  - now destruct (Nat.leb d n0).
  - injection H as H. f_equal. now apply IHn with (d := S d).
Qed.

Lemma right_selector_binder_argument Gamma D a r b t n m j :
  type_assignment Gamma right_selector D ->
  indexed_front (index_type [] D) = Some (a, r) ->
  indexed_front r = Some (b, t) ->
  a = index_shell n (indexed_bound (n + j)) ->
  t = index_shell m (indexed_bound (m + (indexed_heads r + j))) ->
  (exists u, b = index_shell u (indexed_bound (u + (indexed_heads r + j)))) \/
  (exists u i, i < u /\ b = index_shell u (indexed_bound i)).
Proof.
  intros H Hfront Hr Ea Et.
  set (z := S (index_limit b)).
  set (f := fun i => if Nat.eqb i j then z else 0).
  set (g := fun _ : nat => 0).
  set (h := fun i => if Nat.ltb i (indexed_heads r) then g i else f (i - indexed_heads r)).
  pose proof (index_type_scoped [] D) as Hclosed.
  destruct (indexed_two_skolem_exposures _ _ _ _ _ f g Hclosed Hfront Hr)
    as [Hfirst Hsecond].
  change (indexed_exposes_arrow (index_skolem 0 f r) (index_skolem 0 h b)
    (index_skolem 0 h t)) in Hsecond.
  assert (Hout : index_skolem 0 h t = index_shell m (indexed_free z)).
  { rewrite Et, index_skolem_shell, Nat.add_0_r. cbn [index_skolem].
    rewrite (proj2 (Nat.leb_le m (m + (indexed_heads r + j))) ltac:(lia)).
    replace (m + (indexed_heads r + j) - m) with (indexed_heads r + j) by lia.
    unfold h, f. assert (El : Nat.ltb (indexed_heads r + j) (indexed_heads r) = false).
    { apply Nat.ltb_ge. lia. }
    rewrite El. replace (indexed_heads r + j - indexed_heads r) with j by lia.
    now rewrite Nat.eqb_refl. }
  rewrite Hout in Hsecond.
  destruct (indexed_exposure_scoped _ _ _ Hfirst Hclosed) as [Ha' Hr'].
  destruct (indexed_exposure_scoped _ _ _ Hsecond Hr') as [Hb' Ht'].
  destruct (type_assignment_indexes _ _ _ H) as [q Hq].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) Hq _ _ Hfirst)
    as [m' Hinner].
  assert (Hctx : Forall (index_scoped 0) (index_skolem 0 f a :: map (index_type []) Gamma))
    by (constructor; [exact Ha'|apply index_context_scoped]).
  destruct (indexed_abstraction_exposure _ _ _ _ Hctx Hinner _ _ Hsecond) as [n' Hbody].
  pose proof (indexed_lookup_exposes_free _ _ _ _ Hbody (Forall_cons _ Hb' Hctx) 0
    (index_skolem 0 h b) z eq_refl eq_refl (indexed_exposes_shell_free _ _)) as HE.
  destruct (indexed_exposes_free_shell _ _ HE Hb') as [[u Eu]|(u & i & Hlt & Eu)].
  - assert (E : indexed_left [] 0 (index_skolem 0 h b) = (0, Some (inr z)))
      by (rewrite Eu; apply index_shell_free_left).
    destruct (skolem_free_shell_origin _ _ _ E) as [[v Ev]|[v [i [Ev Ei]]]].
    + exfalso. assert (Hb : index_limit b = S z) by now rewrite Ev, index_shell_free_limit.
      unfold z in Hb. lia.
    + left. exists v. unfold h, g, f in Ei.
      destruct (Nat.ltb i (indexed_heads r)) eqn:El; [unfold z in Ei; lia|].
      destruct (Nat.eqb (i - indexed_heads r) j) eqn:Ej; [|unfold z in Ei; lia].
      apply Nat.ltb_ge in El. apply Nat.eqb_eq in Ej.
      now replace (indexed_heads r + j) with i by lia.
  - right. exists u, i. split; [exact Hlt|].
    exact (index_skolem_bound_shell_inv _ _ _ _ _ Eu).
Qed.

Lemma external_instance_left_length depth p q :
  external_instance depth p q -> indexed_left_arrows p <= indexed_left_arrows q.
Proof. intros H. induction H; simpl; try lia. Qed.

Lemma indexed_left_known_append p owners suffix depth :
  snd (indexed_left owners depth p) <> None ->
  indexed_left (owners ++ suffix) depth p = indexed_left owners depth p.
Proof.
  revert owners depth. induction p; simpl; intros owners depth H; try reflexivity.
  - destruct (nth_error owners n) eqn:E; [|contradiction].
    rewrite nth_error_app1; [now rewrite E|now apply nth_error_Some; rewrite E].
  - now apply IHp1.
  - exact (IHp (depth :: owners) depth H).
Qed.

Lemma indexed_left_shift p owners depth :
  indexed_left (map S owners) (S depth) p =
  (S (fst (indexed_left owners depth p)),
    option_map shift_left_name (snd (indexed_left owners depth p))).
Proof.
  revert owners depth. induction p; simpl; intros owners depth.
  - reflexivity.
  - rewrite nth_error_map. now destruct (nth_error owners n).
  - apply IHp1.
  - exact (IHp (depth :: owners) depth).
Qed.

Lemma indexed_left_front p a b owners depth :
  indexed_front p = Some (a, b) ->
  indexed_left owners depth p = indexed_left (repeat depth (indexed_heads p) ++ owners) (S depth) a.
Proof.
  revert owners depth. induction p; simpl; intros owners depth H; try discriminate.
  - now injection H as <- <-.
  - rewrite IHp by exact H. f_equal.
    generalize (indexed_heads p). intros n. induction n; simpl; [reflexivity|now rewrite IHn].
Qed.

Lemma indexed_guarded_atom_parameter p a b :
  indexed_front p = Some (a, b) ->
  snd (indexed_left [] 0 p) = Some (inl 0) ->
  indexed_left_arrows a = 0 ->
  schematic_atom 0 a.
Proof.
  intros Hfront Howner Hlen. apply (external_left_atom a [] 0).
  - now rewrite indexed_left_length, Hlen.
  - rewrite (indexed_left_front _ _ _ [] 0 Hfront) in Howner.
    rewrite app_nil_r in Howner.
    destruct (snd (indexed_left [] 0 a)) as [o|] eqn:E; [|reflexivity].
    exfalso.
    pose proof (indexed_left_shift a [] 0) as Eshift.
    change (indexed_left [] 1 a =
      (S (fst (indexed_left [] 0 a)), option_map shift_left_name (snd (indexed_left [] 0 a)))) in Eshift.
    rewrite E in Eshift.
    pose proof (indexed_left_known_append a [] (repeat 0 (indexed_heads p)) 1
      ltac:(now rewrite Eshift)) as Eadd.
    simpl in Eadd. rewrite Eadd, Eshift in Howner.
    now destruct o as [d|x].
Qed.

Lemma returning_probe_guarded_payload Gamma p q :
  type_assignment Gamma returning_probe (poly_arr p q) ->
  snd (indexed_left [] 0 (index_type [] p)) = Some (inl 0).
Proof.
  intros H.
  pose proof (returning_probe_left_binding _ _ _ H eq_refl) as E.
  unfold left_profile in E. simpl in E.
  change (snd (left_path (fun x => shift_left_name (inr x)) 1 p) = inl 1) in E.
  rewrite left_path_shift in E. simpl in E.
  change (shift_left_name (snd (left_profile p)) = inl 1) in E.
  rewrite indexed_left_profile. simpl.
  destruct (snd (left_profile p)) as [[|d]|x]; [reflexivity|discriminate|discriminate].
Qed.

Lemma external_instance_front_depth d p q a b :
  external_instance d p q -> indexed_front p = Some (a, b) ->
  exists a' b', indexed_front q = Some (a', b') /\
    indexed_heads p = indexed_heads q /\
    external_instance (indexed_heads p + d) a a' /\
    external_instance (indexed_heads p + d) b b'.
Proof.
  intros H. induction H; simpl; intros E; try discriminate.
  - injection E as <- <-. now exists a', b'.
  - destruct (IHexternal_instance E) as (a' & b' & Eq & Hlen & Ha & Hb).
    exists a', b'. repeat split; try assumption; try lia.
    + now replace (S (indexed_heads p + depth)) with (indexed_heads p + S depth) by lia.
    + now replace (S (indexed_heads p + depth)) with (indexed_heads p + S depth) by lia.
Qed.

Lemma external_instance_guarded_front depth p q owners level a b :
  external_instance depth p q -> length owners = depth ->
  snd (indexed_left owners level p) <> None ->
  indexed_front q = Some (a, b) -> exists a' b', indexed_front p = Some (a', b').
Proof.
  intros H. revert owners level. induction H; simpl; intros owners level Hlen Howner Hq;
    try discriminate.
  - assert (E : nth_error owners i = None) by (apply nth_error_None; lia).
    now rewrite E in Howner.
  - now exists a0, b0.
  - apply (IHexternal_instance (level :: owners) level); [simpl; lia|exact Howner|exact Hq].
Qed.

Lemma external_instance_nonclosed_front depth p q a b :
  external_instance depth p q -> ~ index_scoped 0 q ->
  indexed_front q = Some (a, b) -> exists a' b', indexed_front p = Some (a', b').
Proof.
  intros H. induction H; simpl; intros Hsc Hfront; try discriminate; try contradiction.
  - now exists a0, b0.
  - apply IHexternal_instance; [|exact Hfront].
    intros Hq. apply Hsc. eapply index_scoped_raise; [exact Hq|lia].
Qed.

Lemma external_instance_shell_bound_inv depth p n j :
  external_instance depth p (index_shell n (indexed_bound (n+j))) ->
  p = index_shell n (indexed_bound (n+j)).
Proof.
  revert depth p j. induction n as [|n IH]; intros depth p j H.
  - cbn [index_shell Nat.iter Nat.add] in H. inversion H; subst; simpl in *; try reflexivity; lia.
  - change (external_instance depth p
      (indexed_forall (index_shell n (indexed_bound (S n + j))))) in H.
    inversion H; subst.
    + match goal with Hsc : index_scoped 0 (indexed_forall _) |- _ =>
        change (index_scoped 1 (index_shell n (indexed_bound (S n + j)))) in Hsc;
        apply index_shell_scoped in Hsc; simpl in Hsc; lia end.
    + change (indexed_forall p0 = indexed_forall (index_shell n (indexed_bound (S n + j)))).
      f_equal. replace (S n + j) with (n + S j) in * by lia.
      apply (IH (S depth) p0 (S j)).
      replace (n + S j) with (S (n+j)) by lia. exact H2.
Qed.

Lemma selector_payload_transfer raw d0 d1 a r b t na nt j :
  external_instance 0 raw d0 -> external_instance 0 raw d1 ->
  snd (indexed_left [] 0 raw) = Some (inl 0) -> index_scoped 0 d0 ->
  indexed_front d0 = Some (a, r) -> indexed_front r = Some (b, t) ->
  a = index_shell na (indexed_bound (na + j)) ->
  t = index_shell nt (indexed_bound (nt + (indexed_heads r + j))) ->
  exists rq bq,
    indexed_front d1 = Some (a, rq) /\ indexed_front rq = Some (bq, t) /\
    indexed_heads rq = indexed_heads r.
Proof.
  intros H0 H1 Hguard Hclosed Hp Hr Ha Ht.
  destruct (external_instance_guarded_front 0 raw d0 [] 0 a r H0 eq_refl
    ltac:(rewrite Hguard; discriminate) Hp) as (rawA & rawR & Eraw).
  destruct (external_instance_front_depth _ _ _ _ _ H0 Eraw)
    as (a' & r' & Eq & Ecount & Hea & Her).
  rewrite Hp in Eq. injection Eq as E1 E2. subst a' r'.
  assert (Ea : rawA = a).
  { rewrite Ha in Hea |- *. eapply external_instance_shell_bound_inv; exact Hea. }
  subst rawA.
  assert (HrOpen : ~ index_scoped 0 r).
  { intros Hsc. destruct (indexed_front_scoped _ _ _ _ Hr Hsc) as [_ Hbad].
    rewrite Ht in Hbad.
    apply (proj1 (index_shell_scoped nt _ (indexed_heads r + 0))) in Hbad.
    simpl in Hbad. lia. }
  destruct (external_instance_nonclosed_front _ _ _ _ _ Her HrOpen Hr)
    as (rawB & rawT & Erest).
  destruct (external_instance_front_depth _ _ _ _ _ Her Erest)
    as (b' & t' & E' & Eheads & Heb & Het).
  rewrite Hr in E'. injection E' as E3 E4. subst b' t'.
  assert (Et : rawT = t).
  { rewrite Ht in Het |- *. eapply external_instance_shell_bound_inv; exact Het. }
  subst rawT.
  destruct (external_instance_front_depth _ _ _ _ _ H1 Eraw)
    as (aq & rq & Eq' & _ & Haq & Hrq).
  destruct (indexed_front_scoped _ _ _ _ Hp Hclosed) as [Hasc Hrsc].
  rewrite <- Ecount in Hasc, Hrsc.
  assert (E : aq = a) by (eapply external_instance_scoped; eassumption).
  subst aq.
  destruct (external_instance_front_depth _ _ _ _ _ Hrq Erest)
    as (bq & tq & Eres & Ehead & Hbq & Htq).
  destruct (indexed_front_scoped _ _ _ _ Hr Hrsc) as [_ Htsc].
  rewrite <- Eheads in Htsc.
  assert (E : tq = t) by (eapply external_instance_scoped; eassumption).
  subst tq. exists rq, bq. repeat split; try assumption. congruence.
Qed.

Fixpoint index_replace_external (depth : nat) (values : list indexed_type) (p : indexed_type) :
    indexed_type :=
  match p with
  | indexed_free x => indexed_free x
  | indexed_bound i =>
      if Nat.leb depth i then
        match nth_error values (i - depth) with Some u => u | None => indexed_bound i end
      else indexed_bound i
  | indexed_arrow a b =>
      indexed_arrow (index_replace_external depth values a) (index_replace_external depth values b)
  | indexed_forall q => indexed_forall (index_replace_external (S depth) values q)
  end.

Lemma index_replace_external_nil p depth : index_replace_external depth [] p = p.
Proof.
  revert depth. induction p; simpl; intros depth; try reflexivity.
  - destruct (Nat.leb depth n); [now destruct (n-depth)|reflexivity].
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_replace_external_inert p depth values :
  index_scoped depth p -> index_replace_external depth values p = p.
Proof.
  revert depth. induction p; simpl; intros depth H; try reflexivity.
  - now rewrite (proj2 (Nat.leb_gt depth n) H).
  - destruct H; now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_replace_external_open_last p depth values u :
  index_scoped 0 u ->
  index_replace_external depth values (index_open (depth + length values) u p) =
  index_replace_external depth (values ++ [u]) p.
Proof.
  revert depth. induction p; simpl; intros depth Hu; try reflexivity.
  - destruct (Nat.eqb n (depth + length values)) eqn:E.
    + apply Nat.eqb_eq in E as ->. simpl.
      rewrite index_replace_external_inert by (eapply index_scoped_raise; [exact Hu|lia]).
      rewrite (proj2 (Nat.leb_le depth (depth + length values)) ltac:(lia)).
      replace (depth + length values - depth) with (length values) by lia.
      rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
    + simpl. destruct (Nat.leb depth n) eqn:Hdn; [|reflexivity].
      destruct (Nat.lt_ge_cases (n - depth) (length values)) as [Hlt|Hge].
      * now rewrite nth_error_app1.
      * apply Nat.eqb_neq in E. apply Nat.leb_le in Hdn.
        rewrite nth_error_app2 by lia.
        replace (nth_error values (n - depth)) with (@None indexed_type)
          by (symmetry; apply nth_error_None; lia).
        assert (Hgt : 0 < n - depth - length values) by lia.
        now destruct (n - depth - length values) as [|k]; [lia|destruct k].
  - now rewrite IHp1, IHp2.
  - exact (f_equal indexed_forall (IHp (S depth) Hu)).
Qed.

Lemma index_replace_external_combine p depth inner outer :
  Forall (index_scoped 0) outer ->
  index_replace_external depth inner (index_replace_external (depth + length inner) outer p) =
  index_replace_external depth (inner ++ outer) p.
Proof.
  revert depth. induction p; simpl; intros depth H; try reflexivity.
  - destruct (Nat.leb (depth + length inner) n) eqn:En.
    + apply Nat.leb_le in En. rewrite (proj2 (Nat.leb_le depth n) ltac:(lia)).
      rewrite nth_error_app2 by lia.
      replace (n - depth - length inner) with (n - (depth + length inner)) by lia.
      destruct (nth_error outer (n - (depth + length inner))) as [u|] eqn:E.
      * apply nth_error_In in E.
        apply index_replace_external_inert.
        eapply index_scoped_raise; [exact (proj1 (Forall_forall _ _) H _ E)|lia].
      * simpl. rewrite (proj2 (Nat.leb_le depth n) ltac:(lia)).
        now replace (nth_error inner (n-depth)) with (@None indexed_type)
          by (symmetry; apply nth_error_None; lia).
    + apply Nat.leb_gt in En. simpl. destruct (Nat.leb depth n) eqn:Ed; [|reflexivity].
      apply Nat.leb_le in Ed. now rewrite nth_error_app1 by lia.
  - now rewrite IHp1, IHp2.
  - exact (f_equal indexed_forall (IHp (S depth) H)).
Qed.

Lemma indexed_exposes_list p a b :
  indexed_exposes_arrow p a b ->
  forall s t, indexed_front p = Some (s, t) ->
    exists values, length values = indexed_heads p /\ Forall (index_scoped 0) values /\
      a = index_replace_external 0 values s /\ b = index_replace_external 0 values t.
Proof.
  intros H. induction H; simpl; intros s t Hfront.
  - injection Hfront as <- <-. exists []. simpl.
    rewrite !index_replace_external_nil. repeat split. constructor.
  - pose proof (indexed_open_front_exact _ _ _ 0 u Hfront) as E. cbn [Nat.add] in E.
    destruct (IHindexed_exposes_arrow _ _ E) as (values & Hlen & Hvalues & Ha & Hb).
    destruct (external_instance_front_depth _ _ _ _ _
      (external_instance_open p 0 0 u (Nat.le_refl _) H) Hfront)
      as (s' & t' & _ & Eheads & _ & _).
    exists (values ++ [u]).
    assert (Elen : length values = indexed_heads p) by congruence.
    split; [rewrite length_app; simpl; lia|]. split.
    + apply Forall_app. split; [exact Hvalues|repeat constructor; exact H].
    + rewrite <- Elen in Ha, Hb.
      change (index_open (0 + length values) u s) with (index_open (length values) u s) in Ha.
      change (index_open (0 + length values) u t) with (index_open (length values) u t) in Hb.
      split; [exact (eq_trans Ha (index_replace_external_open_last s 0 values u H))|
              exact (eq_trans Hb (index_replace_external_open_last t 0 values u H))].
Qed.

Lemma external_values_front p a b depth values :
  indexed_front p = Some (a, b) ->
  indexed_heads (index_replace_external depth values p) = indexed_heads p /\
  indexed_front (index_replace_external depth values p) =
    Some (index_replace_external (depth + indexed_heads p) values a,
          index_replace_external (depth + indexed_heads p) values b).
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - injection H as <- <-. now rewrite Nat.add_0_r.
  - destruct (IHp (S depth) H) as [E1 E2]. split; [now rewrite E1|].
    now rewrite Nat.add_succ_r.
Qed.

Lemma indexed_two_exposes_lists p a r b t x rx y ry :
  indexed_front p = Some (a, r) -> indexed_front r = Some (b, t) ->
  indexed_exposes_arrow p x rx -> indexed_exposes_arrow rx y ry ->
  exists first second,
    length first = indexed_heads p /\ length second = indexed_heads r /\
    Forall (index_scoped 0) first /\ Forall (index_scoped 0) second /\
    x = index_replace_external 0 first a /\ y = index_replace_external 0 (second ++ first) b.
Proof.
  intros Hfront Hr Hcall Hnext.
  destruct (indexed_exposes_list _ _ _ Hcall _ _ Hfront)
    as (first & Hfirst & HscFirst & Hx & ->).
  destruct (external_values_front r b t 0 first Hr) as [Edepth Er].
  destruct (indexed_exposes_list _ _ _ Hnext _ _ Er)
    as (second & Hsecond & HscSecond & Hy & _).
  exists first, second. repeat split; try assumption; try congruence.
  change (index_replace_external (0 + indexed_heads r) first b) with
    (index_replace_external (indexed_heads r) first b) in Hy.
  assert (E : length second = indexed_heads r) by congruence.
  rewrite <- E in Hy.
  exact (eq_trans Hy (index_replace_external_combine b 0 second first HscFirst)).
Qed.

Lemma indexed_two_exposes_codomain p a r b t x rx y ry :
  indexed_front p = Some (a, r) -> indexed_front r = Some (b, t) ->
  indexed_exposes_arrow p x rx -> indexed_exposes_arrow rx y ry ->
  exists first second,
    length first = indexed_heads p /\ length second = indexed_heads r /\
    Forall (index_scoped 0) first /\ Forall (index_scoped 0) second /\
    x = index_replace_external 0 first a /\
    y = index_replace_external 0 (second ++ first) b /\
    ry = index_replace_external 0 (second ++ first) t.
Proof.
  intros Hfront Hr Hcall Hnext.
  destruct (indexed_exposes_list _ _ _ Hcall _ _ Hfront)
    as (first & Hfirst & HscFirst & Hx & ->).
  destruct (external_values_front r b t 0 first Hr) as [Edepth Er].
  destruct (indexed_exposes_list _ _ _ Hnext _ _ Er)
    as (second & Hsecond & HscSecond & Hy & Hry).
  assert (E : length second = indexed_heads r) by congruence.
  exists first, second. repeat split; try assumption.
  all: rewrite <- E in Hy, Hry;
    rewrite <- index_replace_external_combine by exact HscFirst;
    assumption.
Qed.

Lemma index_replace_external_shell n j depth xs u :
  nth_error xs j = Some u ->
  index_replace_external depth xs (index_shell n (indexed_bound (n + depth + j))) = index_shell n u.
Proof.
  revert depth. induction n; simpl; intros depth H.
  - rewrite (proj2 (Nat.leb_le depth (depth+j)) ltac:(lia)).
    replace (depth + j - depth) with j by lia. now rewrite H.
  - f_equal. replace (S (n + depth + j)) with (n + S depth + j) by lia.
    now apply IHn.
Qed.

Lemma index_shell_drop n h Gamma M p :
  index_scoped 0 p -> indexed_assignment h Gamma M (index_shell n p) ->
  exists k, indexed_assignment k Gamma M p.
Proof.
  revert h. induction n; simpl; intros h Hp H; [now exists h|].
  assert (Hsc : index_scoped 0 (index_shell n p)).
  { apply (proj2 (index_shell_scoped n p 0)).
    eapply index_scoped_raise; [exact Hp|lia]. }
  pose proof (indexed_assign_inst h Gamma M (index_shell n p) (indexed_free 0) I H) as Hnext.
  rewrite (index_open_inert _ 0 0 _ Hsc (Nat.le_refl _)) in Hnext.
  eapply IHn; eassumption.
Qed.

Lemma indexed_left_bound_append p owners rest depth d :
  Forall (fun k => k <> d) rest ->
  snd (indexed_left (owners ++ rest) depth p) = Some (inl d) ->
  snd (indexed_left owners depth p) = Some (inl d).
Proof.
  revert owners depth. induction p; simpl; intros owners depth Hrest H; try discriminate.
  - destruct (Nat.lt_ge_cases n (length owners)) as [Hlt|Hge].
    + now rewrite nth_error_app1 in H.
    + rewrite nth_error_app2 in H by exact Hge.
      destruct (nth_error rest (n - length owners)) as [k|] eqn:E; [|discriminate].
      injection H as ->. apply nth_error_In in E.
      pose proof (proj1 (Forall_forall _ _) Hrest d E). contradiction.
  - now apply IHp1.
  - now apply (IHp (depth :: owners) depth).
Qed.

Lemma indexed_returner_input_binding p a b :
  indexed_front p = Some (a, b) ->
  snd (indexed_left [] 0 p) = Some (inl 1) ->
  snd (indexed_left [] 0 a) = Some (inl 0).
Proof.
  intros Hfront Htag. rewrite (indexed_left_front _ _ _ [] 0 Hfront) in Htag.
  change (snd (indexed_left ([] ++ repeat 0 (indexed_heads p) ++ []) 1 a) = Some (inl 1)) in Htag.
  rewrite app_nil_r in Htag.
  assert (Hrest : Forall (fun k => k <> 1) (repeat 0 (indexed_heads p))).
  { apply Forall_forall. intros k Hin. apply repeat_spec in Hin as ->. discriminate. }
  pose proof (indexed_left_bound_append a [] _ 1 1 Hrest Htag) as Ha.
  pose proof (indexed_left_shift a [] 0) as E. simpl in E.
  rewrite E in Ha. simpl in Ha.
  destruct (snd (indexed_left [] 0 a)) as [[[|k]|x]|]; [reflexivity|discriminate|discriminate|discriminate].
Qed.

Lemma vacuous_atomic_profile a x :
  vacuous_prefix (poly_var x) a -> left_profile a = (0, inr x).
Proof.
  intros H. induction H as [|y p Hy Hp IH].
  - reflexivity.
  - rewrite left_profile_gen, IH. simpl in Hy |- *. unfold bind_left. now rewrite Hy.
Qed.

Lemma selector_calibrated_fields Gamma Delta i i' marker x markType source p
    d1 out1 da db rA rB N :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  nth_error Delta i' = Some source ->
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma
    (pure_app (pure_app (pure_var i) left_selector) (pure_var marker)) p ->
  type_assignment Delta right_selector d1 ->
  type_assignment [] returning_probe (poly_arr d1 out1) ->
  type_assignment Delta (pure_var i') (poly_arr d1 out1) ->
  type_assignment Delta (pure_abs N) db ->
  indexed_exposes_arrow (index_type [] d1) (index_type [] da) rA ->
  indexed_exposes_arrow rA (index_type [] db) rB ->
  exists u na nb nt, index_scoped 0 u /\
    index_type [] da = index_shell na u /\
    index_type [] db = index_shell nb u /\
    rB = index_shell nt u.
Proof.
  intros Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Hright Hret1 Hfun1 Hdb Hexp1 Hexp2.
  destruct (application_types _ _ _ Hcalibrate _ _ eq_refl) as (am & rm & Hcal & Hmark).
  destruct (type_assignment_indexes _ _ _ Hcal) as [n Hn].
  destruct (returning_probe_application_exact _ _ _ _ _ _ _ _ Hsource Hvar Hn
    (indexed_exposes_front _ _)) as (d0 & out0 & Hleft & Hret0 & Hfun0 & Hexp0).
  destruct (type_assignment_indexes _ _ _ Hsource) as [ns Hs].
  destruct (indexed_abstraction_front _ _ _ _ Hs _ eq_refl) as (rawD & tail & Hraw).
  assert (HrawGuard : snd (indexed_left [] 0 rawD) = Some (inl 0)).
  { apply (indexed_returner_input_binding _ _ _ Hraw).
    rewrite indexed_left_profile. simpl.
    now rewrite (returning_probe_left_binding _ _ _ Hsource eq_refl). }
  destruct (type_assignment_indexes _ _ _ Hfun0) as [nf0 Hf0].
  destruct (type_assignment_indexes _ _ _ Hfun1) as [nf1 Hf1].
  assert (Hlook : nth_error (map (index_type []) Gamma) i = Some (index_type [] source)).
  { now rewrite nth_error_map, Hvar. }
  assert (Hlook' : nth_error (map (index_type []) Delta) i' = Some (index_type [] source)).
  { now rewrite nth_error_map, Hvar'. }
  pose proof (indexed_lookup_exposure _ _ _ _ Hf0 (index_context_scoped Gamma) i _ _ _
    eq_refl Hlook (indexed_exposes_front _ _)) as Hc0.
  pose proof (indexed_lookup_exposure _ _ _ _ Hf1 (index_context_scoped Delta) i' _ _ _
    eq_refl Hlook' (indexed_exposes_front _ _)) as Hc1.
  destruct (indexed_exposes_external _ _ _ Hc0 _ _ Hraw) as [Hd0 _].
  destruct (indexed_exposes_external _ _ _ Hc1 _ _ Hraw) as [Hd1 _].
  destruct (type_assignment_indexes _ _ _ Hleft) as [np Hp].
  destruct (indexed_two_abstraction_front _ _ _ _ Hp _ eq_refl)
    as (a0 & r0 & b0 & t0 & Hfront & Hrest).
  assert (Hlemma : indexed_left_arrows (index_type [] am) = 0).
  { pose proof (vacuous_atomic_profile _ _ HmarkerType) as HmarkProfile.
    pose proof (lookup_left_profile _ _ _ Hmark marker markType eq_refl Hmarker
      ltac:(rewrite HmarkProfile; discriminate)) as E.
    pose proof (indexed_left_profile am) as Ei.
    rewrite HmarkProfile in E. apply (f_equal (@fst _ _)) in Ei, E. simpl in Ei, E.
    rewrite indexed_left_length in Ei. simpl in Ei. lia. }
  destruct (indexed_exposes_external _ _ _ Hexp0 _ _ Hfront) as [Ha0 _].
  assert (Hasc : schematic_atom 0 a0).
  { eapply indexed_guarded_atom_parameter;
      [exact Hfront|exact (returning_probe_guarded_payload _ _ _ Hret0)|].
    pose proof (external_instance_left_length _ _ _ Ha0) as Hlen.
    change (indexed_left_arrows a0 <= indexed_left_arrows (index_type [] am)) in Hlen. lia. }
  destruct (left_selector_binder_return _ _ _ _ _ _ Hleft Hfront Hrest Hasc)
    as (na & nt & j & EA & ET).
  destruct (selector_payload_transfer _ _ _ _ _ _ _ _ _ _ Hd0 Hd1 HrawGuard
    (index_type_scoped [] d0) Hfront Hrest EA ET) as (r1 & b1 & Hfront1 & Hrest1 & EC).
  rewrite <- EC in ET.
  destruct (indexed_two_exposes_codomain _ _ _ _ _ _ _ _ _ Hfront1 Hrest1 Hexp1 Hexp2)
    as (first & second & HlenF & HlenS & HscF & HscS & Ea & Eb & Eout).
  change (length first = indexed_heads (index_type [] d1)) in HlenF.
  assert (Hj : j < length first).
  { destruct (indexed_front_scoped _ _ _ _ Hfront1 (index_type_scoped [] d1)) as [HscA _].
    rewrite EA in HscA.
    apply (proj1 (index_shell_scoped na _ (indexed_heads (index_type [] d1) + 0))) in HscA.
    simpl in HscA. lia. }
  assert (Hin : nth_error first j <> None) by (now apply nth_error_Some).
  destruct (nth_error first j) as [u|] eqn:En; [|contradiction].
  assert (Hu : index_scoped 0 u).
  { apply nth_error_In in En as Hinu. exact (proj1 (Forall_forall _ _) HscF _ Hinu). }
  assert (Ea' : index_type [] da = index_shell na u).
  { rewrite Ea, EA.
    pose proof (index_replace_external_shell na j 0 first u En) as Hshell.
    now rewrite Nat.add_0_r in Hshell. }
  destruct (right_selector_binder_argument _ _ _ _ _ _ _ _ _ Hright Hfront1 Hrest1 EA ET)
    as [[nb EB]|(nb & bi & Hbi & EB)].
  - assert (E : nth_error (second ++ first) (indexed_heads r1 + j) = Some u).
    { rewrite nth_error_app2 by lia.
      now replace (indexed_heads r1 + j - length second) with j by lia. }
    exists u, na, nb, nt. repeat split; try assumption.
    + rewrite Eb, EB.
      pose proof (index_replace_external_shell nb _ 0 _ u E) as Hshell.
      now rewrite Nat.add_0_r in Hshell.
    + rewrite Eout, ET.
      pose proof (index_replace_external_shell nt _ 0 _ u E) as Hshell.
      now rewrite Nat.add_0_r in Hshell.
  - exfalso. rewrite EB in Eb.
    rewrite index_replace_external_inert in Eb.
    + destruct (type_assignment_indexes _ _ _ Hdb) as [nDb Hdb'].
      rewrite Eb in Hdb'. destruct (indexed_abstraction_front _ _ _ _ Hdb' _ eq_refl) as (s & t & E).
      assert (Enone : forall k, indexed_front (index_shell k (indexed_bound bi)) = None).
      { intro k. induction k; [reflexivity|exact IHk]. }
      now rewrite Enone in E.
    + apply (proj2 (index_shell_scoped nb (indexed_bound bi) 0)). simpl.
      now rewrite Nat.add_0_r.
Qed.

Lemma selector_a_common_type Gamma Delta i i' marker x markType source M N p q :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  nth_error Delta i' = Some source ->
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma
    (pure_app (pure_app (pure_var i) left_selector) (pure_var marker)) p ->
  type_assignment Delta
    (pure_app (pure_app (pure_app (pure_var i') right_selector) M) (pure_abs N)) q ->
  exists t, type_assignment Delta M t /\ type_assignment Delta (pure_abs N) t.
Proof.
  intros Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Htest.
  destruct (returning_probe_two_arguments _ _ _ _ _ _ _ Hsource Hvar' Htest)
    as (d1 & out1 & da & db & rA & rB & Hright & Hret1 & Hfun1 & Hda & Hdb & Hexp1 & Hexp2).
  destruct (selector_calibrated_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Hright Hret1 Hfun1 Hdb Hexp1 Hexp2)
    as (u & na & nb & nt & Hu & Ea & Eb & _).
  destruct (type_assignment_indexes _ _ _ Hda) as [nda Hda'].
  destruct (type_assignment_indexes _ _ _ Hdb) as [ndb Hdb'].
  rewrite Ea in Hda'. rewrite Eb in Hdb'.
  destruct (index_shell_drop _ _ _ _ _ Hu Hda') as [na' HM].
  destruct (index_shell_drop _ _ _ _ _ Hu Hdb') as [nb' HN].
  destruct (index_type_preimage _ Hu) as [t Ht].
  exists t. split; eapply index_assignment_to_named;
    [exact HM|reflexivity|exact Ht|exact HN|reflexivity|exact Ht].
Qed.

Lemma indexed_assignment_exposure n Gamma M p a b :
  indexed_assignment n Gamma M p -> indexed_exposes_arrow p a b ->
  exists m, indexed_assignment m Gamma M (indexed_arrow a b).
Proof.
  intros H E. revert n H.
  induction E; intros n Htype; [now exists n|].
  apply IHE with (n := S n).
  now apply indexed_assign_inst.
Qed.

Inductive indexed_result_steps (Gamma : list indexed_type) (p : indexed_type) :
  indexed_type -> Prop :=
| indexed_result_refl : indexed_result_steps Gamma p p
| indexed_result_gen q x :
    indexed_result_steps Gamma p q ->
    Forall (fun t => index_free x t = false) Gamma ->
    indexed_result_steps Gamma p (indexed_forall (index_close 0 x q))
| indexed_result_inst q t :
    indexed_result_steps Gamma p (indexed_forall q) -> index_scoped 0 t ->
    indexed_result_steps Gamma p (index_open 0 t q).

Lemma indexed_result_steps_type Gamma M p q :
  indexed_result_steps Gamma p q ->
  forall n, indexed_assignment n Gamma M p ->
  exists m, indexed_assignment m Gamma M q.
Proof.
  intros H. induction H; intros n Hn.
  - now exists n.
  - destruct (IHindexed_result_steps _ Hn) as [m Hm].
    exists (S m). now apply indexed_assign_gen.
  - destruct (IHindexed_result_steps _ Hn) as [m Hm].
    exists (S m). now apply indexed_assign_inst.
Qed.

Lemma indexed_result_steps_tail Gamma s p q :
  indexed_result_steps (s :: Gamma) p q -> indexed_result_steps Gamma p q.
Proof.
  intros H. remember (s :: Gamma) as Delta eqn:E.
  induction H.
  - constructor.
  - apply indexed_result_gen; [now apply IHindexed_result_steps|].
    rewrite E in H0. exact (Forall_inv_tail H0).
  - apply indexed_result_inst; [now apply IHindexed_result_steps|exact H0].
Qed.

Lemma indexed_application_result n Gamma M p :
  indexed_assignment n Gamma M p ->
  forall F A, M = pure_app F A ->
  exists d r nf na,
    indexed_assignment nf Gamma F (indexed_arrow d r) /\
    indexed_assignment na Gamma A d /\
    indexed_result_steps Gamma r p.
Proof.
  intros H. induction H; intros f a E; try discriminate.
  - injection E as <- <-.
    exists s, t, n, m. repeat split; try assumption. constructor.
  - destruct (IHindexed_assignment _ _ E) as (d & r & nf & na & Hf & Ha & Hsteps).
    exists d, r, nf, na. repeat split; try assumption. now apply indexed_result_gen.
  - destruct (IHindexed_assignment _ _ E) as (d & r & nf & na & Hf & Ha & Hsteps).
    exists d, r, nf, na. repeat split; try assumption. now apply indexed_result_inst.
Qed.

Lemma index_shell_free k p x : index_free x (index_shell k p) = index_free x p.
Proof. induction k; [reflexivity|exact IHk]. Qed.

Lemma index_shell_add k n Gamma M p :
  index_scoped 0 p -> indexed_assignment n Gamma M p ->
  exists h, indexed_assignment h Gamma M (index_shell k p).
Proof.
  intros Hscope H. induction k as [|k [h Hk]]; [now exists n|].
  set (q := index_shell k p) in Hk |- *.
  set (bound := fold_right (fun t b => Nat.max (index_limit t) b) (index_limit q) Gamma).
  assert (Hbound : index_limit q <= bound /\ forall t, In t Gamma -> index_limit t <= bound).
  { unfold bound. clear H Hk. induction Gamma as [|a Gamma [IHq IHctx]]; simpl.
    - split; [lia|contradiction].
    - split; [lia|]. intros t [<-|Ht]; [lia|specialize (IHctx _ Ht); lia]. }
  assert (Eq : index_close 0 bound q = q).
  { apply index_close_inert. apply index_free_above. exact (proj1 Hbound). }
  exists (S h). change (indexed_assignment (S h) Gamma M (indexed_forall q)).
  rewrite <- Eq. apply indexed_assign_gen; [|exact Hk].
  apply Forall_forall. intros t Ht. apply index_free_above. now apply Hbound.
Qed.

Lemma indexed_assignment_strip_shell_context n Gamma M p :
  indexed_assignment n Gamma M p ->
  forall Delta,
  Forall (index_scoped 0) Delta ->
  Forall2 (fun a b => exists k, a = index_shell k b) Gamma Delta ->
  exists h, indexed_assignment h Delta M p.
Proof.
  intros H. induction H; intros Delta HD HR.
  - assert (Hnth : forall Gamma Delta x a,
        Forall2 (fun s t => exists k, s = index_shell k t) Gamma Delta ->
        nth_error Gamma x = Some a ->
        exists b k, nth_error Delta x = Some b /\ a = index_shell k b).
    { intros G D i a HR'. revert i a. induction HR'; intros [|i] a Ha; simpl in *; try discriminate.
      - injection Ha as <-. destruct H0 as [k E]. now exists y, k.
      - now apply IHHR'. }
    destruct (Hnth _ _ _ _ HR H) as (b & k & Hb & ->).
    apply index_shell_add with (n := 0).
    + apply nth_error_In in Hb. exact (proj1 (Forall_forall _ _) HD _ Hb).
    + now apply indexed_assign_var.
  - destruct (IHindexed_assignment1 _ HD HR) as [h Hf].
    destruct (IHindexed_assignment2 _ HD HR) as [k Ha].
    exists (S (Nat.max h k)). eapply indexed_assign_app; eassumption.
  - destruct (IHindexed_assignment (s :: Delta)) as [h Hm].
    + now constructor.
    + constructor; [now exists 0|exact HR].
    + exists (S h). now apply indexed_assign_abs.
  - destruct (IHindexed_assignment _ HD HR) as [h Hnext].
    exists (S h). apply indexed_assign_gen; [|exact Hnext].
    clear -H HR. induction HR; [constructor|].
    inversion H; subst. destruct H0 as [k E]. rewrite E, index_shell_free in H3.
    constructor; [exact H3|now apply IHHR].
  - destruct (IHindexed_assignment _ HD HR) as [h Hnext].
    exists (S h). now apply indexed_assign_inst.
Qed.

Lemma selector_common_result Gamma Delta i i' marker x markType source M N p q :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  nth_error Delta i' = Some source ->
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma
    (pure_app (pure_app (pure_var i) left_selector) (pure_var marker)) p ->
  type_assignment Delta
    (pure_app (pure_app (pure_app (pure_var i') right_selector) M) (pure_abs N)) q ->
  type_assignment Delta M q /\ type_assignment Delta (pure_abs N) q.
Proof.
  intros Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Htest.
  pose proof (index_context_scoped Delta) as Hctx.
  destruct (type_assignment_indexes _ _ _ Htest) as [n H].
  destruct (indexed_application_result _ _ _ _ H _ _ eq_refl)
    as (db & tail & nf & nn & Hfun & Hn & Htail).
  destruct (indexed_application_exposure _ _ _ _ Hfun Hctx _ _ _ _
    eq_refl (indexed_exposes_front _ _))
    as (da & middle & nc & nm & Hcall & Hm & Hmiddle).
  pose proof (indexed_assignment_scoped _ _ _ _ Hm Hctx) as Hda.
  pose proof (indexed_assignment_scoped _ _ _ _ Hn Hctx) as Hdb.
  destruct (index_type_preimage _ Hda) as [da' Ea].
  destruct (index_type_preimage _ Hdb) as [db' Eb].
  assert (HnamedN : type_assignment Delta (pure_abs N) db').
  { eapply index_assignment_to_named; [exact Hn|reflexivity|exact Eb]. }
  destruct (returning_probe_application_exact _ _ _ _ _ _ _ _ Hsource Hvar' Hcall
    (indexed_exposes_front _ _)) as (d1 & out1 & Hright & Hret1 & Hfun1 & Hexp1).
  rewrite <- Ea in Hexp1. rewrite <- Eb in Hmiddle.
  destruct (selector_calibrated_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Hright Hret1 Hfun1 HnamedN Hexp1 Hmiddle)
    as (u & na & nb & nt & Hu & E1 & E2 & E3).
  rewrite Ea in E1. rewrite Eb in E2. rewrite E1 in Hm. rewrite E2 in Hn.
  rewrite E3 in Htail.
  destruct (index_shell_drop _ _ _ _ _ Hu Hm) as [m Hm'].
  destruct (index_shell_drop _ _ _ _ _ Hu Hn) as [k Hn'].
  destruct (index_shell_add nt _ _ _ _ Hu Hm') as [m' Hm''].
  destruct (index_shell_add nt _ _ _ _ Hu Hn') as [k' Hn''].
  destruct (indexed_result_steps_type _ _ _ _ Htail _ Hm'') as [v Hv].
  destruct (indexed_result_steps_type _ _ _ _ Htail _ Hn'') as [w Hw].
  split; eapply index_assignment_to_named;
    [exact Hv|reflexivity|reflexivity|exact Hw|reflexivity|reflexivity].
Qed.

Lemma selector_partial_diagonal Gamma Delta i i' marker x markType source N L R p a b :
  type_assignment [] returning_probe source -> nth_error Gamma i = Some source ->
  nth_error Delta i' = Some source ->
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma
    (pure_app (pure_app (pure_var i) left_selector) (pure_var marker)) p ->
  type_assignment Delta (pure_app (pure_app (pure_var i') right_selector) N) (poly_arr a b) ->
  type_assignment Delta (pure_abs L) a ->
  type_assignment Delta (pure_abs R) (poly_arr a b) ->
  exists u, type_assignment Delta N u /\ type_assignment Delta (pure_abs R) (poly_arr u u).
Proof.
  intros Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Htest HL HR.
  pose proof (index_context_scoped Delta) as Hctx.
  destruct (type_assignment_indexes _ _ _ Htest) as [n H].
  destruct (indexed_application_exposure _ _ _ _ H Hctx _ _ _ _
    eq_refl (indexed_exposes_front _ _)) as (da & middle & nc & nm & Hcall & Hm & Hmiddle).
  destruct (index_type_preimage _ (indexed_assignment_scoped _ _ _ _ Hm Hctx)) as [da' Ea].
  destruct (returning_probe_application_exact _ _ _ _ _ _ _ _ Hsource Hvar' Hcall
    (indexed_exposes_front _ _)) as (d1 & out1 & Hright & Hret1 & Hfun1 & Hexp1).
  rewrite <- Ea in Hexp1.
  destruct (selector_calibrated_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hsource Hvar Hvar' Hmarker HmarkerType Hcalibrate Hright Hret1 Hfun1 HL Hexp1 Hmiddle)
    as (u & na & nb & nt & Hu & E1 & E2 & E3).
  rewrite Ea in E1. rewrite E1 in Hm.
  destruct (index_shell_drop _ _ _ _ _ Hu Hm) as [m Hm'].
  apply abstraction_type_inversion in HR.
  destruct (type_assignment_indexes _ _ _ HR) as [k Hk].
  change (indexed_assignment k (index_type [] a :: map (index_type []) Delta) R
    (index_type [] b)) in Hk.
  change (index_type [] b = index_shell nt u) in E3.
  rewrite E2, E3 in Hk.
  destruct (index_shell_drop _ _ _ _ _ Hu Hk) as [v Hv].
  assert (Hctx' : Forall (index_scoped 0) (u :: map (index_type []) Delta)) by now constructor.
  assert (HshellCtx : Forall2 (fun a b => exists k, a = index_shell k b)
    (index_shell nb u :: map (index_type []) Delta) (u :: map (index_type []) Delta)).
  { constructor; [now exists nb|].
    generalize (map (index_type []) Delta). intros ts.
    clear -ts. induction ts as [|a ts IH]; constructor; [now exists 0|exact IH]. }
  destruct (indexed_assignment_strip_shell_context _ _ _ _ Hv _ Hctx' HshellCtx) as [w Hw].
  destruct (index_type_preimage _ Hu) as [t Ht].
  exists t. split.
  - eapply index_assignment_to_named; [exact Hm'|reflexivity|exact Ht].
  - apply type_assignment_abs.
    eapply index_assignment_to_named; [exact Hw|simpl; now rewrite Ht|exact Ht].
Qed.

Definition lift_term_renaming (f : nat -> nat) (i : nat) :=
  match i with 0 => 0 | S j => S (f j) end.

Fixpoint rename_pure (f : nat -> nat) (M : pure_term) : pure_term :=
  match M with
  | pure_var i => pure_var (f i)
  | pure_app P Q => pure_app (rename_pure f P) (rename_pure f Q)
  | pure_abs P => pure_abs (rename_pure (lift_term_renaming f) P)
  end.

Lemma type_assignment_rename_pure Gamma M p :
  type_assignment Gamma M p ->
  forall Delta f,
  (forall i a, nth_error Gamma i = Some a -> nth_error Delta (f i) = Some a) ->
  (forall x, Forall (fun q => free x q = false) Gamma ->
    Forall (fun q => free x q = false) Delta) ->
  type_assignment Delta (rename_pure f M) p.
Proof.
  intros H. induction H; intros Delta f Hlook Hfresh; simpl.
  - apply type_assignment_var. now apply Hlook.
  - eapply type_assignment_app; eauto.
  - apply type_assignment_abs. apply IHtype_assignment.
    + intros [|i] a Hl; simpl in *; [exact Hl|now apply Hlook].
    + intros x Hl. inversion Hl; subst. constructor; [assumption|now apply Hfresh].
  - eapply type_assignment_alpha; [eauto|eassumption].
  - apply type_assignment_inst. eauto.
  - apply type_assignment_gen; eauto.
Qed.

Lemma type_assignment_unrename_pure Delta M p :
  type_assignment Delta M p ->
  forall Gamma N f, M = rename_pure f N ->
  (forall i a, nth_error Delta (f i) = Some a -> nth_error Gamma i = Some a) ->
  (forall x, Forall (fun q => free x q = false) Delta ->
    Forall (fun q => free x q = false) Gamma) ->
  type_assignment Gamma N p.
Proof.
  intros H. induction H; intros Gamma' N' f E Hlook Hfresh.
  - destruct N'; simpl in E; try discriminate.
    injection E as ->. apply type_assignment_var. now apply Hlook.
  - destruct N'; simpl in E; try discriminate.
    injection E as E1 E2. eapply type_assignment_app; eauto.
  - destruct N'; simpl in E; try discriminate.
    injection E as E. apply type_assignment_abs.
    eapply IHtype_assignment; [exact E| |].
    + intros [|i] a Hl; simpl in *; [exact Hl|now apply Hlook].
    + intros x Hl. inversion Hl; subst. constructor; [assumption|now apply Hfresh].
  - eapply type_assignment_alpha; [eauto|eassumption].
  - apply type_assignment_inst. eauto.
  - apply type_assignment_gen; eauto.
Qed.

Lemma drop_renaming_two Gamma a b M p :
  type_assignment (a :: b :: Gamma) (rename_pure (fun i => S (S i)) M) p ->
  type_assignment Gamma M p.
Proof.
  intros H. eapply type_assignment_unrename_pure; [exact H|reflexivity| |].
  - exact (fun i _ E => E).
  - intros x F. exact (Forall_inv_tail (Forall_inv_tail F)).
Qed.

Definition common_type_test (marker : nat) (M N : pure_term) :=
  pure_app
    (pure_abs
      (pure_app
        (pure_abs
          (pure_app (pure_app (pure_app (pure_var 1) right_selector)
            (rename_pure (fun i => S (S i)) M)) (rename_pure (fun i => S (S i)) N)))
        (pure_app (pure_app (pure_var 0) left_selector) (pure_var (S marker)))))
    returning_probe.

Lemma common_type_test_sound Gamma marker x markType M N p :
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma (common_type_test marker M (pure_abs N)) p ->
  exists t, type_assignment Gamma M t /\ type_assignment Gamma (pure_abs N) t.
Proof.
  intros Hmarker HmarkerType H. unfold common_type_test in H.
  destruct (application_types _ _ _ H _ _ eq_refl) as (source & out & Hfun & Hret).
  apply abstraction_type_inversion in Hfun.
  destruct (application_types _ _ _ Hfun _ _ eq_refl) as (a & b & Hconst & Hcalibrate).
  apply abstraction_type_inversion in Hconst.
  assert (Hsource : type_assignment [] returning_probe source).
  { exact (restrict_context _ _ _ Hret 0 (Nat.le_refl 0)). }
  change (nth_error (source :: Gamma) (S marker) = Some markType) in Hmarker.
  destruct (selector_a_common_type (source :: Gamma) (a :: source :: Gamma)
    0 1 (S marker) x markType source _ _ a b Hsource eq_refl eq_refl Hmarker HmarkerType
    Hcalibrate Hconst)
    as (t & HM & HN).
  exists t. split.
  - exact (drop_renaming_two _ _ _ _ _ HM).
  - exact (drop_renaming_two _ _ _ (pure_abs N) _ HN).
Qed.

Lemma abstraction_application_result Gamma N M p :
  type_assignment Gamma (pure_app (pure_abs N) M) p ->
  exists s r, type_assignment Gamma M s /\ type_assignment (s :: Gamma) N r /\
    indexed_result_steps (map (index_type []) Gamma) (index_type [] r) (index_type [] p).
Proof.
  intros H. pose proof (index_context_scoped Gamma) as Hctx.
  destruct (type_assignment_indexes _ _ _ H) as [n Hn].
  destruct (indexed_application_result _ _ _ _ Hn _ _ eq_refl)
    as (s & t & nf & nm & Hf & Hm & Hresult).
  destruct (indexed_abstraction_exposure _ _ _ _ Hctx Hf _ _
    (indexed_exposes_front _ _)) as [nb Hb].
  destruct (index_type_preimage _ (indexed_assignment_scoped _ _ _ _ Hm Hctx)) as [s' Es].
  assert (Ht : index_scoped 0 t).
  { eapply indexed_assignment_scoped; [exact Hb|]. constructor; [|exact Hctx].
    exact (indexed_assignment_scoped _ _ _ _ Hm Hctx). }
  destruct (index_type_preimage _ Ht) as [t' Et].
  exists s', t'. repeat split.
  - eapply index_assignment_to_named; [exact Hm|reflexivity|exact Es].
  - eapply index_assignment_to_named; [exact Hb|simpl; now rewrite Es|exact Et].
  - now rewrite Et.
Qed.

Lemma indexed_result_steps_named Gamma M p q :
  indexed_result_steps (map (index_type []) Gamma) (index_type [] p) (index_type [] q) ->
  type_assignment Gamma M p -> type_assignment Gamma M q.
Proof.
  intros H Htype. destruct (type_assignment_indexes _ _ _ Htype) as [n Hn].
  destruct (indexed_result_steps_type _ _ _ _ H n Hn) as [m Hm].
  eapply index_assignment_to_named; [exact Hm|reflexivity|reflexivity].
Qed.

Fixpoint index_arrow_count (p : indexed_type) : nat :=
  match p with
  | indexed_arrow a b => S (index_arrow_count a + index_arrow_count b)
  | indexed_forall q => index_arrow_count q
  | _ => 0
  end.

Fixpoint index_uses_parameter (i : nat) (p : indexed_type) : bool :=
  match p with
  | indexed_bound j => Nat.eqb i j
  | indexed_arrow a b => orb (index_uses_parameter i a) (index_uses_parameter i b)
  | indexed_forall q => index_uses_parameter (S i) q
  | _ => false
  end.

Lemma index_arrow_count_close p depth x :
  index_arrow_count (index_close depth x p) = index_arrow_count p.
Proof.
  revert depth. induction p; intros depth; simpl; try congruence.
  destruct (Nat.eqb x n), (Nat.eqb n x); reflexivity.
Qed.

Lemma index_arrow_count_open p depth u :
  index_arrow_count p <= index_arrow_count (index_open depth u p).
Proof.
  revert depth. induction p; intros depth; simpl; try lia.
  - specialize (IHp1 depth). specialize (IHp2 depth). lia.
  - apply IHp.
Qed.

Lemma index_arrow_count_steps Gamma p q :
  indexed_result_steps Gamma p q -> index_arrow_count p <= index_arrow_count q.
Proof.
  intros H. induction H.
  - reflexivity.
  - simpl. now rewrite index_arrow_count_close.
  - change (index_arrow_count p <= index_arrow_count q) in IHindexed_result_steps.
    etransitivity; [exact IHindexed_result_steps|]. apply index_arrow_count_open.
Qed.

Lemma index_external_arrow_count p depth values :
  index_arrow_count p <= index_arrow_count (index_replace_external depth values p).
Proof.
  revert depth. induction p; intros depth; simpl; try lia.
  - specialize (IHp1 depth). specialize (IHp2 depth). lia.
  - apply IHp.
Qed.

Lemma index_external_arrow_count_used p depth values j u :
  nth_error values j = Some u ->
  index_uses_parameter (depth + j) p = true ->
  index_arrow_count p + index_arrow_count u <=
    index_arrow_count (index_replace_external depth values p).
Proof.
  revert depth. induction p; intros depth Hvalue Hused; simpl in *; try discriminate.
  - apply Nat.eqb_eq in Hused. subst n.
    rewrite (proj2 (Nat.leb_le depth (depth + j))) by lia.
    replace (depth + j - depth) with j by lia. now rewrite Hvalue.
  - apply Bool.orb_true_iff in Hused as [Ha|Hb].
    + specialize (IHp1 depth Hvalue Ha).
      pose proof (index_external_arrow_count p2 depth values). lia.
    + specialize (IHp2 depth Hvalue Hb).
      pose proof (index_external_arrow_count p1 depth values). lia.
  - apply IHp; [exact Hvalue|]. now rewrite Nat.add_succ_l.
Qed.

Lemma anchored_external_specialization Gamma baseline q values j u :
  indexed_result_steps Gamma (index_replace_external 0 values baseline) q ->
  index_arrow_count q <= index_arrow_count baseline ->
  nth_error values j = Some u ->
  index_uses_parameter j baseline = true ->
  index_arrow_count u = 0.
Proof.
  intros Hsteps Hcount Hvalue Hused.
  pose proof (index_arrow_count_steps _ _ _ Hsteps).
  pose proof (index_external_arrow_count_used baseline 0 values j u Hvalue Hused).
  lia.
Qed.

Lemma index_open_keeps_free p depth u x :
  index_free x p = true -> index_free x (index_open depth u p) = true.
Proof.
  revert depth. induction p; intros depth H; simpl in *; try discriminate; try exact H.
  - apply Bool.orb_true_iff in H as [H|H]; apply Bool.orb_true_iff.
    + left. now apply IHp1.
    + right. now apply IHp2.
  - now apply IHp.
Qed.

Lemma index_close_other_free p depth x y :
  x <> y -> index_free x (index_close depth y p) = index_free x p.
Proof.
  revert depth. induction p; simpl; intros depth H.
  - destruct (Nat.eqb n y) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E as <-. simpl. symmetry. now apply Nat.eqb_neq.
  - reflexivity.
  - now rewrite IHp1, IHp2.
  - now apply IHp.
Qed.

Lemma indexed_result_steps_keeps_context_name Gamma p q x a :
  indexed_result_steps Gamma p q ->
  In a Gamma -> index_free x a = true ->
  index_free x p = true -> index_free x q = true.
Proof.
  intros Hsteps Hctx Hfree Hp. induction Hsteps.
  - exact Hp.
  - simpl. rewrite index_close_other_free; [exact IHHsteps|].
    intros <-. pose proof (proj1 (Forall_forall _ _) H a Hctx). congruence.
  - apply index_open_keeps_free. exact IHHsteps.
Qed.

Lemma indexed_lookup_result n Gamma M p :
  indexed_assignment n Gamma M p ->
  forall i a, M = pure_var i -> nth_error Gamma i = Some a ->
  indexed_result_steps Gamma a p.
Proof.
  intros H. induction H; intros i a E Hlookup; try discriminate.
  - injection E as <-. rewrite H in Hlookup. injection Hlookup as <-. constructor.
  - apply indexed_result_gen; [now apply IHindexed_assignment with (i := i)|exact H].
  - apply indexed_result_inst; [now apply IHindexed_assignment with (i := i)|exact H].
Qed.

Fixpoint index_map_free (F : nat -> indexed_type) (p : indexed_type) : indexed_type :=
  match p with
  | indexed_free x => F x
  | indexed_bound i => indexed_bound i
  | indexed_arrow a b => indexed_arrow (index_map_free F a) (index_map_free F b)
  | indexed_forall q => indexed_forall (index_map_free F q)
  end.

Fixpoint index_map_parameters (F : nat -> indexed_type) (depth : nat)
    (values : list indexed_type) (p : indexed_type) : indexed_type :=
  match p with
  | indexed_free x => F x
  | indexed_bound i =>
      if Nat.leb depth i then
        match nth_error values (i - depth) with Some u => u | None => indexed_bound i end
      else indexed_bound i
  | indexed_arrow a b => indexed_arrow
      (index_map_parameters F depth values a) (index_map_parameters F depth values b)
  | indexed_forall q => indexed_forall (index_map_parameters F (S depth) values q)
  end.

Definition index_update (F : nat -> indexed_type) (x : nat) (u : indexed_type) y :=
  if Nat.eqb y x then u else F y.

Lemma index_map_free_scoped F p depth :
  (forall x, index_scoped 0 (F x)) ->
  index_scoped depth p -> index_scoped depth (index_map_free F p).
Proof.
  intros HF. revert depth. induction p; simpl; intros depth Hp; try assumption.
  - eapply index_scoped_raise; [apply HF|lia].
  - destruct Hp. split; auto.
  - auto.
Qed.

Lemma index_map_free_identity p :
  index_map_free indexed_free p = p.
Proof. induction p; simpl; congruence. Qed.

Lemma index_map_parameters_free F depth values p :
  index_scoped depth p ->
  index_map_parameters F depth values p = index_map_free F p.
Proof.
  revert depth. induction p; simpl; intros depth H; try reflexivity.
  - now rewrite (proj2 (Nat.leb_gt depth n) H).
  - destruct H. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_map_parameters_bound depth values p :
  index_map_parameters indexed_free depth values p = index_replace_external depth values p.
Proof.
  revert depth. induction p; simpl; intros depth; try reflexivity.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_map_parameters_close F x u p depth values :
  index_scoped (depth + length values) p ->
  index_map_parameters F depth (values ++ [u]) (index_close (depth + length values) x p) =
  index_map_parameters (index_update F x u) depth values p.
Proof.
  revert depth. induction p; intros depth Hscope; simpl in *.
  - unfold index_update. destruct (Nat.eqb n x); simpl; [|reflexivity].
    rewrite (proj2 (Nat.leb_le depth (depth + length values))) by lia.
    replace (depth + length values - depth) with (length values) by lia.
    rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - destruct (Nat.leb depth n) eqn:E; [|reflexivity].
    apply Nat.leb_le in E. rewrite nth_error_app1 by lia. reflexivity.
  - destruct Hscope. now rewrite IHp1, IHp2.
  - change (index_scoped (S (depth + length values)) p) in Hscope.
    now apply (f_equal indexed_forall (IHp (S depth) Hscope)).
Qed.

Lemma index_map_parameters_open F u p depth values :
  index_scoped 0 u ->
  index_map_parameters F depth values (index_open (depth + length values) u p) =
  index_map_parameters F depth (values ++ [index_map_free F u]) p.
Proof.
  revert depth. induction p; intros depth Hu; simpl in *; try reflexivity.
  - destruct (Nat.eqb n (depth + length values)) eqn:E.
    + apply Nat.eqb_eq in E as ->. rewrite index_map_parameters_free
        by (eapply index_scoped_raise; [exact Hu|lia]).
      rewrite (proj2 (Nat.leb_le depth (depth + length values)) ltac:(lia)).
      replace (depth + length values - depth) with (length values) by lia.
      rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
    + simpl. destruct (Nat.leb depth n) eqn:Ed; [|reflexivity].
      apply Nat.leb_le in Ed. apply Nat.eqb_neq in E.
      destruct (Nat.lt_ge_cases (n - depth) (length values)) as [Hlt|Hge].
      * now rewrite nth_error_app1.
      * rewrite nth_error_app2 by lia.
        replace (nth_error values (n - depth)) with (@None indexed_type)
          by (symmetry; apply nth_error_None; lia).
        assert (Hpos : 0 < n - depth - length values) by lia.
        now destruct (n - depth - length values) as [|k]; [lia|destruct k].
  - now rewrite IHp1, IHp2.
  - exact (f_equal indexed_forall (IHp (S depth) Hu)).
Qed.

Lemma indexed_close_front_fields p a b depth x :
  indexed_front p = Some (a, b) ->
  indexed_front (index_close depth x p) =
    Some (index_close (depth + indexed_heads p) x a,
          index_close (depth + indexed_heads p) x b).
Proof.
  revert depth. induction p; simpl; intros depth E; try discriminate.
  - injection E as <- <-. now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. now apply IHp.
Qed.

Lemma indexed_heads_close p depth x :
  indexed_heads (index_close depth x p) = indexed_heads p.
Proof.
  revert depth. induction p; simpl; intros depth; try reflexivity.
  - now destruct (Nat.eqb n x).
  - now rewrite IHp.
Qed.

Lemma indexed_heads_open_front p a b depth u :
  indexed_front p = Some (a, b) ->
  indexed_heads (index_open depth u p) = indexed_heads p.
Proof.
  revert depth. induction p; simpl; intros depth H; try discriminate.
  - reflexivity.
  - now rewrite IHp.
Qed.

Lemma indexed_result_steps_scoped Gamma p q :
  indexed_result_steps Gamma p q -> index_scoped 0 p -> index_scoped 0 q.
Proof.
  intros H Hp. induction H; simpl in *; try assumption.
  - now apply index_close_scoped.
  - now apply index_open_scoped.
Qed.

Lemma indexed_result_steps_front Gamma p q a b :
  indexed_result_steps Gamma p q -> indexed_front p = Some (a, b) ->
  exists c d, indexed_front q = Some (c, d).
Proof.
  intros H Hp. induction H.
  - now exists a, b.
  - destruct IHindexed_result_steps as (c & d & E).
    simpl. eauto using indexed_close_front_fields.
  - destruct IHindexed_result_steps as (c & d & E).
    simpl in E. eauto using indexed_open_front_exact.
Qed.

Definition index_fixes_context (Gamma : list indexed_type) (F : nat -> indexed_type) :=
  forall t, In t Gamma -> forall x, index_free x t = true -> F x = indexed_free x.

Lemma indexed_result_steps_front_substitution Gamma p a b q :
  indexed_result_steps Gamma p q ->
  index_scoped 0 p -> indexed_front p = Some (a, b) ->
  forall c d values F,
    indexed_front q = Some (c, d) -> length values = indexed_heads q ->
    Forall (index_scoped 0) values ->
    (forall x, index_scoped 0 (F x)) -> index_fixes_context Gamma F ->
    exists G initial, (forall x, index_scoped 0 (G x)) /\ index_fixes_context Gamma G /\
      length initial = indexed_heads p /\ Forall (index_scoped 0) initial /\
      index_map_parameters G 0 initial a = index_map_parameters F 0 values c /\
      index_map_parameters G 0 initial b = index_map_parameters F 0 values d.
Proof.
  intros H Hsource Hfront.
  induction H; intros c d values F E Hlen Hv HF Hfix.
  - rewrite Hfront in E. injection E as <- <-.
    now exists F, values.
  - destruct (indexed_result_steps_front _ _ _ _ _ H Hfront) as (c' & d' & E').
    pose proof (indexed_close_front_fields _ _ _ 0 x E') as Eclose.
    simpl in E, Hlen. rewrite Eclose in E. injection E as <- <-.
    rewrite indexed_heads_close in Hlen.
    destruct values using rev_ind; [simpl in Hlen; lia|].
    rewrite length_app in Hlen. simpl in Hlen.
    assert (Htail : length values = indexed_heads q) by lia.
    apply Forall_app in Hv as [Hvalues Hlast].
    assert (Hx : index_scoped 0 x0) by exact (Forall_inv Hlast).
    assert (HF' : forall y, index_scoped 0 (index_update F x x0 y)).
    { intros y. unfold index_update. now destruct (Nat.eqb y x). }
    assert (Hfix' : index_fixes_context Gamma (index_update F x x0)).
    { intros t Ht y Hy. unfold index_update.
      destruct (Nat.eqb y x) eqn:E; [|exact (Hfix t Ht y Hy)].
      apply Nat.eqb_eq in E as ->.
      pose proof (proj1 (Forall_forall _ _) H0 t Ht) as E. congruence. }
    destruct (indexed_front_scoped _ _ _ _ E'
      (indexed_result_steps_scoped _ _ _ H Hsource)) as [Hc Hd].
    rewrite !Nat.add_0_r in Hc, Hd.
    rewrite <- Htail in Hc, Hd |- *.
    rewrite !index_map_parameters_close by assumption.
    exact (IHindexed_result_steps _ _ _ _ E' Htail Hvalues HF' Hfix').
  - destruct (indexed_result_steps_front _ _ _ _ _ H Hfront) as (c' & d' & E').
    change (indexed_front q = Some (c', d')) in E'.
    pose proof (indexed_open_front_exact _ _ _ 0 t E') as Eopen.
    rewrite Eopen in E. injection E as <- <-.
    rewrite (indexed_heads_open_front _ _ _ _ _ E') in Hlen.
    rewrite <- Hlen. rewrite !index_map_parameters_open by exact H0.
    apply IHindexed_result_steps; [exact E'| | |exact HF|exact Hfix].
    + simpl. rewrite length_app. simpl. lia.
    + apply Forall_app. split; [exact Hv|]. constructor; [|constructor].
      now apply index_map_free_scoped.
Qed.

Lemma index_map_free_agree p F G :
  (forall x, index_free x p = true -> F x = G x) ->
  index_map_free F p = index_map_free G p.
Proof.
  induction p; simpl; intros H; try reflexivity.
  - apply H. apply Nat.eqb_refl.
  - f_equal.
    + apply IHp1. intros x Hx. apply H. now rewrite Hx.
    + apply IHp2. intros x Hx. apply H. now rewrite Hx, Bool.orb_true_r.
  - f_equal. now apply IHp.
Qed.

Lemma index_map_free_open F p depth v :
  (forall x, index_scoped 0 (F x)) ->
  index_map_free F (index_open depth v p) =
    index_open depth (index_map_free F v) (index_map_free F p).
Proof.
  intros HF. revert depth. induction p; simpl; intros depth.
  - symmetry. eapply index_open_inert; [apply HF|lia].
  - now destruct (Nat.eqb n depth).
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma index_map_free_close F p depth x y :
  index_free y (index_map_free F p) = false ->
  index_map_free F (index_close depth x p) =
    index_close depth y (index_map_free (index_update F x (indexed_free y)) p).
Proof.
  revert depth. induction p; simpl; intros depth Hfresh.
  - unfold index_update. destruct (Nat.eqb n x); simpl.
    + now rewrite Nat.eqb_refl.
    + symmetry. now apply index_close_inert.
  - reflexivity.
  - apply Bool.orb_false_iff in Hfresh as [Ha Hb]. now rewrite IHp1, IHp2.
  - now rewrite IHp.
Qed.

Lemma indexed_assignment_map_free n Gamma M p V :
  (forall x, index_scoped 0 (V x)) ->
  indexed_assignment n Gamma M p ->
  exists m, indexed_assignment m (map (index_map_free V) Gamma) M (index_map_free V p).
Proof.
  intros HF H. revert V HF.
  induction H; intros V HF; simpl.
  - exists 0. apply indexed_assign_var. now rewrite nth_error_map, H.
  - destruct (IHindexed_assignment1 V HF) as [k Hf].
    destruct (IHindexed_assignment2 V HF) as [l Ha].
    exists (S (Nat.max k l)). eapply indexed_assign_app; eassumption.
  - destruct (IHindexed_assignment V HF) as [k Hm]. exists (S k).
    apply indexed_assign_abs; [now apply index_map_free_scoped|exact Hm].
  - set (y := fold_right (fun q b => Nat.max (index_limit (index_map_free V q)) b)
      (index_limit (index_map_free V p)) Gamma).
    assert (Hy : index_limit (index_map_free V p) <= y /\
        forall q, In q Gamma -> index_limit (index_map_free V q) <= y).
    { unfold y. clear -Gamma p V. induction Gamma as [|a Gamma [IH1 IH2]]; simpl.
      - split; [lia|contradiction].
      - split; [lia|]. intros q [<-|Hq]; [lia|specialize (IH2 _ Hq); lia]. }
    set (G := index_update V x (indexed_free y)).
    assert (HG : forall a, index_scoped 0 (G a)).
    { intros a. unfold G, index_update. now destruct (Nat.eqb a x). }
    assert (E : map (index_map_free G) Gamma = map (index_map_free V) Gamma).
    { apply map_ext_in. intros q Hq. apply index_map_free_agree.
      intros a Ha. unfold G, index_update. destruct (Nat.eqb a x) eqn:E; [|reflexivity].
      apply Nat.eqb_eq in E as ->.
      pose proof (proj1 (Forall_forall _ _) H q Hq). congruence. }
    destruct (IHindexed_assignment G HG) as [k Hk].
    exists (S k). rewrite E in Hk.
    rewrite (index_map_free_close V p 0 x y) by (apply index_free_above; exact (proj1 Hy)).
    apply indexed_assign_gen; [|exact Hk].
    apply Forall_forall. intros q Hq. apply in_map_iff in Hq as (r & <- & Hr).
    apply index_free_above. now apply Hy.
  - destruct (IHindexed_assignment V HF) as [k Hk].
    exists (S k). rewrite index_map_free_open by exact HF.
    apply indexed_assign_inst; [now apply index_map_free_scoped|exact Hk].
Qed.

Lemma identity_preserves_parameter_names Gamma p q x :
  type_assignment Gamma identity_term (poly_arr p q) ->
  free x p = true -> free x q = true.
Proof.
  intros H Hfree. apply abstraction_type_inversion in H.
  destruct (type_assignment_indexes _ _ _ H) as [n Hn].
  pose proof (indexed_lookup_result _ _ _ _ Hn 0 (index_type [] p) eq_refl eq_refl) as Hlookup.
  pose proof (index_type_free [] x p) as Ep.
  pose proof (index_type_free [] x q) as Eq.
  simpl in Ep, Eq. rewrite !Bool.andb_true_r in Ep, Eq.
  rewrite <- Ep in Hfree. rewrite <- Eq.
  eapply indexed_result_steps_keeps_context_name;
    [exact Hlookup|simpl; now left|exact Hfree|exact Hfree].
Qed.

Lemma application_probe_result_has_arrow Gamma p q :
  type_assignment Gamma application_probe (poly_arr p q) ->
  exists a b, indexed_front (index_type [] q) = Some (a, b).
Proof.
  intros H. apply abstraction_type_inversion in H.
  destruct (type_assignment_indexes _ _ _ H) as [n Hn].
  exact (indexed_abstraction_front _ _ _ _ Hn _ eq_refl).
Qed.

Lemma anchored_application_values n Gamma M i source input output q :
  indexed_assignment n Gamma (pure_app (pure_var i) M) q ->
  Forall (index_scoped 0) Gamma ->
  nth_error Gamma i = Some source ->
  indexed_front source = Some (input, output) ->
  index_arrow_count q <= index_arrow_count output ->
  exists k values,
    length values = indexed_heads source /\
    Forall (index_scoped 0) values /\
    indexed_assignment k Gamma M (index_replace_external 0 values input) /\
    indexed_result_steps Gamma (index_replace_external 0 values output) q /\
    forall j u, nth_error values j = Some u ->
      index_uses_parameter j output = true -> index_arrow_count u = 0.
Proof.
  intros H Hctx Hlookup Hfront Hcount.
  destruct (indexed_application_result _ _ _ _ H _ _ eq_refl)
    as (a & b & nf & na & Hf & Ha & Hsteps).
  pose proof (indexed_lookup_exposure _ _ _ _ Hf Hctx _ _ _ _
    eq_refl Hlookup (indexed_exposes_front _ _)) as E.
  destruct (indexed_exposes_list _ _ _ E _ _ Hfront) as (values & Hlen & Hvalues & -> & ->).
  exists na, values. repeat split; try assumption.
  intros j u Hnth Hocc. eapply anchored_external_specialization; eassumption.
Qed.

Lemma common_type_test_result Gamma marker x markType M N p :
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma (common_type_test marker M (pure_abs N)) p ->
  type_assignment Gamma M p /\ type_assignment Gamma (pure_abs N) p.
Proof.
  intros Hmarker HmarkerType H. unfold common_type_test in H.
  destruct (abstraction_application_result _ _ _ _ H) as (source & t & Hret & Htest & Hlast).
  destruct (abstraction_application_result _ _ _ _ Htest) as (r & q & Hcalibrate & Hconst & Hmiddle).
  pose proof (restrict_context _ _ _ Hret 0 (Nat.le_refl 0)) as Hsource.
  change (nth_error (source :: Gamma) (S marker) = Some markType) in Hmarker.
  destruct (selector_common_result (source :: Gamma) (r :: source :: Gamma)
    0 1 (S marker) x markType source _ _ r q
    Hsource eq_refl eq_refl Hmarker HmarkerType Hcalibrate Hconst) as (HM & HN).
  simpl in Hmiddle. apply indexed_result_steps_tail in Hmiddle.
  split; eapply indexed_result_steps_named; [exact Hlast| |exact Hlast|];
    eapply indexed_result_steps_named; [exact Hmiddle| |exact Hmiddle|].
  - exact (drop_renaming_two _ _ _ _ _ HM).
  - exact (drop_renaming_two _ _ _ (pure_abs N) _ HN).
Qed.

Lemma common_type_test_arrow Gamma marker x markType M N p a b :
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma (common_type_test marker M (pure_abs N)) p ->
  indexed_exposes_arrow (index_type [] p) (index_type [] a) (index_type [] b) ->
  type_assignment Gamma M (poly_arr a b) /\ type_assignment Gamma (pure_abs N) (poly_arr a b).
Proof.
  intros Hmarker HmarkerType H E.
  destruct (common_type_test_result _ _ _ _ _ _ _ Hmarker HmarkerType H) as [HM HN].
  split.
  - destruct (type_assignment_indexes _ _ _ HM) as [n Hm].
    destruct (indexed_assignment_exposure _ _ _ _ _ _ Hm E) as [m Hm'].
    eapply index_assignment_to_named; [exact Hm'|reflexivity|reflexivity].
  - destruct (type_assignment_indexes _ _ _ HN) as [n Hn].
    destruct (indexed_assignment_exposure _ _ _ _ _ _ Hn E) as [m Hn'].
    eapply index_assignment_to_named; [exact Hn'|reflexivity|reflexivity].
Qed.

Definition selector_scheme := poly_abs 0 (poly_arr (poly_var 0) (poly_arr (poly_var 0) (poly_var 0))).

Lemma selector_scheme_instance Gamma M a :
  type_assignment Gamma M selector_scheme ->
  type_assignment Gamma M (poly_arr a (poly_arr a a)).
Proof.
  intros H.
  change (type_assignment Gamma M (inst 0 a (poly_arr (poly_var 0) (poly_arr (poly_var 0) (poly_var 0))))).
  exact (@type_assignment_inst _ _ _ _ a H).
Qed.

Lemma selector_scheme_closed x : free x selector_scheme = false.
Proof. unfold selector_scheme. simpl. now destruct (Nat.eqb x 0). Qed.

Lemma selectors_typed Gamma :
  type_assignment Gamma left_selector selector_scheme /\
  type_assignment Gamma right_selector selector_scheme.
Proof.
  set (z := fold_right (fun q n => Nat.max (fresh_bound q) n) 0 Gamma).
  assert (Hz : Forall (fun q => free z q = false) Gamma).
  { assert (Hb : forall q, In q Gamma -> fresh_bound q <= z).
    { unfold z. intro q. induction Gamma as [|a Gamma IH]; simpl; intros H;
        [contradiction|]. destruct H as [->|H]; [lia|specialize (IH H); lia]. }
    apply Forall_forall. intros q Hq. now apply absent_above_bound, Hb. }
  assert (E : alpha (poly_abs z (poly_arr (poly_var z) (poly_arr (poly_var z) (poly_var z))))
      selector_scheme).
  { unfold alpha, selector_scheme. simpl. now rewrite Nat.eqb_refl. }
  split;
    apply (@type_assignment_alpha _ _ (poly_abs z
      (poly_arr (poly_var z) (poly_arr (poly_var z) (poly_var z)))));
    [apply type_assignment_gen; [exact Hz|]; do 2 apply type_assignment_abs;
      now apply type_assignment_var|exact E|
     apply type_assignment_gen; [exact Hz|]; do 2 apply type_assignment_abs;
      now apply type_assignment_var|exact E].
Qed.

Lemma returning_probe_selector_typed Gamma :
  type_assignment Gamma returning_probe (poly_arr selector_scheme selector_scheme).
Proof.
  apply type_assignment_abs. unfold returning_probe_body.
  apply (@type_assignment_app _ _ _ (poly_arr selector_scheme selector_scheme)).
  - apply type_assignment_abs. now apply type_assignment_var.
  - apply (@type_assignment_app _ _ _ selector_scheme).
    + apply selector_scheme_instance. now apply type_assignment_var.
    + now apply type_assignment_var.
Qed.

Lemma common_type_test_complete Gamma marker x M N p :
  nth_error Gamma marker = Some (poly_var x) ->
  type_assignment Gamma M p -> type_assignment Gamma N p ->
  type_assignment Gamma (common_type_test marker M N) p.
Proof.
  intros Hmarker HM HN. unfold common_type_test.
  set (carrier := poly_arr selector_scheme selector_scheme).
  apply (@type_assignment_app _ _ _ carrier); [|apply returning_probe_selector_typed].
  apply type_assignment_abs.
  apply (@type_assignment_app _ _ _ (poly_arr (poly_var x) (poly_var x))).
  - apply type_assignment_abs.
    assert (Hfresh : forall y, Forall (fun q => free y q = false) Gamma ->
      Forall (fun q => free y q = false) (poly_arr (poly_var x) (poly_var x) :: carrier :: Gamma)).
    { intros y Hy.
      pose proof (proj1 (Forall_forall _ _) Hy _ (nth_error_In _ _ Hmarker)) as Hx.
      constructor; [simpl in *; now rewrite Hx|]. constructor; [|exact Hy].
      change (orb (free y selector_scheme) (free y selector_scheme) = false).
      now rewrite selector_scheme_closed. }
    apply (@type_assignment_app _ _ _ p).
    + apply (@type_assignment_app _ _ _ p).
      * apply selector_scheme_instance. apply (@type_assignment_app _ _ _ selector_scheme).
        -- now apply type_assignment_var.
        -- exact (proj2 (selectors_typed _)).
      * eapply type_assignment_rename_pure; [exact HM| |exact Hfresh].
        exact (fun i _ E => E).
    + eapply type_assignment_rename_pure; [exact HN| |exact Hfresh].
      exact (fun i _ E => E).
  - apply (@type_assignment_app _ _ _ (poly_var x)).
    + apply selector_scheme_instance. apply (@type_assignment_app _ _ _ selector_scheme).
      * now apply type_assignment_var.
      * exact (proj1 (selectors_typed _)).
    + now apply type_assignment_var.
Qed.

Definition simultaneous_type_test (marker : nat) (M N : pure_term) : pure_term :=
  pure_app
    (common_type_test marker
      (pure_abs (rename_pure S M)) (pure_abs (rename_pure S N)))
    (pure_var marker).

Lemma simultaneous_type_test_sound Gamma marker x markType M N p :
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma (simultaneous_type_test marker M N) p ->
  type_assignment Gamma M p /\ type_assignment Gamma N p.
Proof.
  intros Hmarker HmarkerType H. unfold simultaneous_type_test in H.
  destruct (type_assignment_indexes _ _ _ H) as [n Hn].
  destruct (indexed_application_result _ _ _ _ Hn _ _ eq_refl)
    as (a & b & nf & na & Hfun & Harg & Hsteps).
  destruct (indexed_assignment_scoped _ _ _ _ Hfun (index_context_scoped _)) as [Ha Hb].
  destruct (index_type_preimage _ Ha) as [a' Ea].
  destruct (index_type_preimage _ Hb) as [b' Eb].
  assert (Htest : type_assignment Gamma
    (common_type_test marker (pure_abs (rename_pure S M)) (pure_abs (rename_pure S N)))
    (poly_arr a' b')).
  { eapply index_assignment_to_named; [exact Hfun|reflexivity|simpl; now rewrite Ea, Eb]. }
  rewrite <- Eb in Hsteps.
  destruct (common_type_test_result _ _ _ _ _ _ _ Hmarker HmarkerType Htest) as [HM HN].
  apply abstraction_type_inversion in HM, HN.
  assert (Hdrop : forall R,
      type_assignment (a' :: Gamma) (rename_pure S R) b' -> type_assignment Gamma R p).
  { intros R HR. eapply indexed_result_steps_named; [exact Hsteps|].
    eapply type_assignment_unrename_pure; [exact HR|reflexivity| |].
    - exact (fun i _ E => E).
    - intros y HF. exact (Forall_inv_tail HF). }
  split; now apply Hdrop.
Qed.

Lemma simultaneous_type_test_complete Gamma marker x M N p :
  nth_error Gamma marker = Some (poly_var x) ->
  type_assignment Gamma M p -> type_assignment Gamma N p ->
  type_assignment Gamma (simultaneous_type_test marker M N) p.
Proof.
  intros Hmarker HM HN. unfold simultaneous_type_test.
  assert (Hlift : forall R, type_assignment Gamma R p ->
    type_assignment Gamma (pure_abs (rename_pure S R)) (poly_arr (poly_var x) p)).
  { intros R H. apply type_assignment_abs.
    eapply type_assignment_rename_pure; [exact H|exact (fun i _ E => E)|].
    intros y Hy. constructor; [|exact Hy].
    exact (proj1 (Forall_forall _ _) Hy _ (nth_error_In _ _ Hmarker)). }
  apply (@type_assignment_app _ _ _ (poly_var x)).
  - apply common_type_test_complete with (x := x); [exact Hmarker|now apply Hlift|now apply Hlift].
  - now apply type_assignment_var.
Qed.

Fixpoint simultaneous_type_tests (marker : nat) (tests : list pure_term) (last : pure_term) : pure_term :=
  match tests with
  | [] => last
  | M :: rest => simultaneous_type_test marker M (simultaneous_type_tests marker rest last)
  end.

Lemma simultaneous_type_tests_sound Gamma marker x markType tests last p :
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma (simultaneous_type_tests marker tests last) p ->
  Forall (fun M => type_assignment Gamma M p) (tests ++ [last]).
Proof.
  intros Hmarker Hmark. induction tests as [|M tests IH]; simpl; intros H.
  - now constructor.
  - destruct (simultaneous_type_test_sound _ _ _ _ _ _ _ Hmarker Hmark H) as [HM Hrest].
    constructor; [exact HM|now apply IH].
Qed.

Lemma simultaneous_type_tests_complete Gamma marker x tests last p :
  nth_error Gamma marker = Some (poly_var x) ->
  Forall (fun M => type_assignment Gamma M p) (tests ++ [last]) ->
  type_assignment Gamma (simultaneous_type_tests marker tests last) p.
Proof.
  intros Hmarker. induction tests as [|M tests IH]; simpl; intros H.
  - exact (Forall_inv H).
  - apply simultaneous_type_test_complete with (x := x).
    + exact Hmarker.
    + exact (Forall_inv H).
    + apply IH. exact (Forall_inv_tail H).
Qed.

Definition diagonal_type_test (marker : nat) (N R : pure_term) : pure_term :=
  let shiftedN := rename_pure (fun i => S (S i)) N in
  let shiftedR := rename_pure (fun i => S (S i)) R in
  pure_app
    (pure_abs
      (pure_app
        (pure_abs
          (pure_app
            (common_type_test (S (S marker))
              (pure_app (pure_app (pure_var 1) right_selector) shiftedN) shiftedR)
            shiftedN))
        (pure_app (pure_app (pure_var 0) left_selector) (pure_var (S marker)))))
    returning_probe.

Lemma diagonal_type_test_sound Gamma marker x markType N R p :
  nth_error Gamma marker = Some markType -> vacuous_prefix (poly_var x) markType ->
  type_assignment Gamma (diagonal_type_test marker (pure_abs N) (pure_abs R)) p ->
  exists u, type_assignment Gamma (pure_abs N) u /\
    type_assignment Gamma (pure_abs R) (poly_arr u u).
Proof.
  intros Hmarker HmarkerType H. unfold diagonal_type_test in H.
  destruct (application_types _ _ _ H _ _ eq_refl) as (source & out & Hret' & Hret).
  apply abstraction_type_inversion in Hret'.
  destruct (application_types _ _ _ Hret' _ _ eq_refl) as (s & v & Hbody & Hcalibrate).
  apply abstraction_type_inversion in Hbody.
  destruct (application_types _ _ _ Hbody _ _ eq_refl) as (a & b & Htest & Harg).
  pose proof (restrict_context _ _ _ Hret 0 (Nat.le_refl 0)) as Hsource.
  change (nth_error (source :: Gamma) (S marker) = Some markType) in Hmarker.
  destruct (common_type_test_arrow (s :: source :: Gamma) (S (S marker)) x markType
    _ _ (poly_arr a b) a b Hmarker HmarkerType Htest
    (indexed_exposes_front _ _)) as (Hpartial & HR).
  destruct (selector_partial_diagonal (source :: Gamma) (s :: source :: Gamma) 0 1
    (S marker) x markType source _ _ _ s a b Hsource eq_refl eq_refl
    Hmarker HmarkerType Hcalibrate Hpartial Harg HR) as (u & HN & HR').
  exists u. split; eapply drop_renaming_two; eassumption.
Qed.

Lemma diagonal_type_test_complete Gamma marker x N R u :
  nth_error Gamma marker = Some (poly_var x) ->
  type_assignment Gamma N u -> type_assignment Gamma R (poly_arr u u) ->
  type_assignment Gamma (diagonal_type_test marker N R) u.
Proof.
  intros Hmarker HN HR. unfold diagonal_type_test.
  set (carrier := poly_arr selector_scheme selector_scheme).
  set (s := poly_arr (poly_var x) (poly_var x)).
  assert (Hfresh : forall y, Forall (fun q => free y q = false) Gamma ->
      Forall (fun q => free y q = false) (s :: carrier :: Gamma)).
  { intros y Hy.
    constructor.
    - pose proof (proj1 (Forall_forall _ _) Hy _ (nth_error_In _ _ Hmarker)) as E.
      unfold s. simpl in E |- *. now rewrite E.
    - constructor; [|exact Hy]. unfold carrier. simpl.
      change (orb (free y selector_scheme) (free y selector_scheme) = false).
      now rewrite selector_scheme_closed. }
  assert (Hlift : forall M p, type_assignment Gamma M p ->
    type_assignment (s :: carrier :: Gamma) (rename_pure (fun i => S (S i)) M) p).
  { intros M p HM. eapply type_assignment_rename_pure; [exact HM| |exact Hfresh].
    exact (fun i _ E => E). }
  apply (@type_assignment_app _ _ _ carrier); [|apply returning_probe_selector_typed].
  apply type_assignment_abs.
  apply (@type_assignment_app _ _ _ s).
  - apply type_assignment_abs. apply (@type_assignment_app _ _ _ u); [|exact (Hlift _ _ HN)].
    apply common_type_test_complete with (x := x); [exact Hmarker| |now apply Hlift].
    apply (@type_assignment_app _ _ _ u); [|now apply Hlift].
    apply selector_scheme_instance.
    apply (@type_assignment_app _ _ _ selector_scheme).
    + now apply type_assignment_var.
    + exact (proj2 (selectors_typed _)).
  - apply (@type_assignment_app _ _ _ (poly_var x)).
    + apply selector_scheme_instance.
      apply (@type_assignment_app _ _ _ selector_scheme).
      * now apply type_assignment_var.
      * exact (proj1 (selectors_typed _)).
    + now apply type_assignment_var.
Qed.

Lemma type_assignment_rename_bound Gamma M p :
  type_assignment Gamma M p ->
  exists bound, forall Delta f,
    (forall i a, nth_error Gamma i = Some a -> nth_error Delta (f i) = Some a) ->
    (forall x, x < bound -> Forall (fun q => free x q = false) Gamma ->
      Forall (fun q => free x q = false) Delta) ->
    type_assignment Delta (rename_pure f M) p.
Proof.
  intros H. induction H as
    [Gamma x p Hlook
    |Gamma F A s t HF [b1 IH1] HA [b2 IH2]
    |Gamma M s t HM [b IH]
    |Gamma M s t HM [b IH] Hal
    |Gamma M x s t HM [b IH]
    |Gamma M s x Hfresh HM [b IH]].
  - exists 0. intros Delta f Hlookup _. simpl. apply type_assignment_var. now apply Hlookup.
  - exists (Nat.max b1 b2). intros Delta f Hlookup Hfree. simpl.
    eapply type_assignment_app; [apply IH1|apply IH2]; try assumption.
    all: intros y Hy Hctx; apply Hfree; [lia|exact Hctx].
  - exists b. intros Delta f Hlookup Hfree. simpl. apply type_assignment_abs. apply IH.
    + intros [|i] a Hl; simpl in *; [exact Hl|now apply Hlookup].
    + intros x Hx Hctx. inversion Hctx; subst. constructor; [assumption|now apply Hfree].
  - exists b. intros Delta f Hlookup Hfree.
    eapply type_assignment_alpha; [now apply IH|exact Hal].
  - exists b. intros Delta f Hlookup Hfree.
    apply type_assignment_inst. now apply IH.
  - exists (Nat.max (S x) b). intros Delta f Hlookup Hfree.
    apply type_assignment_gen; [apply Hfree; [lia|exact Hfresh]|].
    apply IH; [exact Hlookup|]. intros y Hy Hctx. apply Hfree; [lia|exact Hctx].
Qed.

Definition common_type_problem (pair : pure_term * pure_term) : Prop :=
  let '(M,N) := pair in exists Gamma p, type_assignment Gamma M p /\ type_assignment Gamma N p.

Definition compile_common_type (pair : pure_term * pure_term) : pure_term :=
  let '(M,N) := pair in
  atom_parameter_test (common_type_test 0
    (pure_abs (rename_pure (fun i => S (S (S i))) M))
    (pure_abs (rename_pure (fun i => S (S (S i))) N))).

Lemma compile_common_type_sound M N :
  SysF_TYP (compile_common_type (M,N)) -> common_type_problem (M,N).
Proof.
  intros (Gamma & p & H).
  destruct (atom_parameter_test_sound _ _ _ H 0) as (n & op & result & Htest).
  set (Delta := vacuous_type n 0 :: op :: Gamma) in Htest.
  destruct (common_type_test_sound Delta 0 0 (vacuous_type n 0) _ _ _
    eq_refl (vacuous_type_prefix n 0) Htest) as (common & HM & HN).
  destruct (type_assignment_indexes _ _ _ HM) as [nM Hm].
  destruct (type_assignment_indexes _ _ _ HN) as [nN Hn].
  destruct (indexed_abstraction_front _ _ _ _ Hm _ eq_refl) as (a & b & Hshape).
  pose proof (index_type_scoped [] common) as Hsc.
  pose proof (indexed_atomize_exposure _ _ _ 0 Hsc Hshape) as Hview.
  destruct (indexed_exposure_scoped _ _ _ Hview Hsc) as [Hasc Hbsc].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) Hm _ _ Hview)
    as [m HbodyM].
  destruct (indexed_abstraction_exposure _ _ _ _ (index_context_scoped _) Hn _ _ Hview)
    as [k HbodyN].
  destruct (index_type_preimage _ Hasc) as [a' Ea].
  destruct (index_type_preimage _ Hbsc) as [b' Eb].
  pose proof (index_assignment_to_named _ _ _ _ HbodyM (a' :: Delta) b'
    ltac:(simpl; now rewrite Ea) Eb) as HM'.
  pose proof (index_assignment_to_named _ _ _ _ HbodyN (a' :: Delta) b'
    ltac:(simpl; now rewrite Ea) Eb) as HN'.
  exists Gamma, b'. unfold Delta in *.
  split; eapply type_assignment_unrename_pure with (f := fun i => S (S (S i)));
    [exact HM'|reflexivity| | |exact HN'|reflexivity| |].
  - exact (fun i _ E => E).
  - intros x F. exact (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail F))).
  - exact (fun i _ E => E).
  - intros x F. exact (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail F))).
Qed.

Lemma compile_common_type_complete M N :
  common_type_problem (M,N) -> SysF_TYP (compile_common_type (M,N)).
Proof.
  intros (Gamma & p & HM & HN).
  destruct (type_assignment_rename_bound _ _ _ HM) as [m Hm].
  destruct (type_assignment_rename_bound _ _ _ HN) as [n Hn].
  set (bound := fold_right (fun q b => Nat.max (fresh_bound q) b) 0 Gamma).
  set (x := Nat.max (Nat.max m n) bound).
  assert (Hb : forall q, In q Gamma -> fresh_bound q <= bound).
  { unfold bound. clear x bound HM HN Hm Hn. intro q. induction Gamma as [|a Gamma IH]; simpl; intros Hin;
      [contradiction|]. destruct Hin as [->|Hin]; [lia|specialize (IH Hin); lia]. }
  assert (Hfresh : Forall (fun q => free x q = false) Gamma).
  { apply Forall_forall. intros q Hq. apply absent_above_bound.
    specialize (Hb _ Hq). unfold x. lia. }
  set (Delta := poly_var x :: poly_arr (poly_var x) (poly_var x) :: Gamma).
  assert (Htransport : forall y, y < Nat.max m n ->
    Forall (fun q => free y q = false) Gamma ->
    Forall (fun q => free y q = false) (selector_scheme :: Delta)).
  { intros y Hy HG.
    assert (E : Nat.eqb y x = false) by (apply Nat.eqb_neq; unfold x; lia).
    unfold Delta. constructor; [apply selector_scheme_closed|].
    constructor; [simpl; now rewrite E|].
    constructor; [simpl; now rewrite E|exact HG]. }
  exists Gamma, (poly_arr identity_scheme identity_scheme).
  apply atom_parameter_test_complete with (x := x) (p := poly_arr selector_scheme p);
    [exact Hfresh|].
  apply common_type_test_complete with (x := x); [reflexivity| |].
  - apply type_assignment_abs. apply Hm.
    + exact (fun i _ E => E).
    + intros y Hy. apply Htransport. lia.
  - apply type_assignment_abs. apply Hn.
    + exact (fun i _ E => E).
    + intros y Hy. apply Htransport. lia.
Qed.

Lemma common_type_reduction : common_type_problem ⪯ SysF_TYP.
Proof.
  exists compile_common_type. intros [M N]. split.
  - apply compile_common_type_complete.
  - apply compile_common_type_sound.
Qed.

Definition recursive_type_problem (pair : pure_term * pure_term) : Prop :=
  let '(N, M) := pair in
  exists Gamma u,
    type_assignment Gamma (pure_abs N) u /\ type_assignment (u :: Gamma) M u.

Definition compile_recursive_type (pair : pure_term * pure_term) : pure_term :=
  let '(N, M) := pair in
  atom_parameter_test
    (diagonal_type_test 0
      (rename_pure (fun i => S (S i)) (pure_abs N))
      (rename_pure (fun i => S (S i)) (pure_abs M))).

Lemma compile_recursive_type_sound N M :
  SysF_TYP (compile_recursive_type (N, M)) -> recursive_type_problem (N, M).
Proof.
  intros (Gamma & p & H).
  destruct (atom_parameter_test_sound _ _ _ H 0) as (n & op & result & Htest).
  destruct (diagonal_type_test_sound (vacuous_type n 0 :: op :: Gamma) 0 0
    (vacuous_type n 0) _ _ _ eq_refl (vacuous_type_prefix n 0) Htest) as (u & HN & HM).
  exists Gamma, u. split.
  - exact (drop_renaming_two _ _ _ (pure_abs N) _ HN).
  - apply abstraction_type_inversion.
    exact (drop_renaming_two _ _ _ (pure_abs M) _ HM).
Qed.

Lemma compile_recursive_type_complete N M :
  recursive_type_problem (N, M) -> SysF_TYP (compile_recursive_type (N, M)).
Proof.
  intros (Gamma & u & HN & HM).
  pose proof (type_assignment_abs HM) as HR.
  destruct (type_assignment_rename_bound _ _ _ HN) as [n Hn].
  destruct (type_assignment_rename_bound _ _ _ HR) as [m Hm].
  set (limit := fold_right (fun q b => Nat.max (fresh_bound q) b) 0 Gamma).
  set (x := Nat.max (Nat.max n m) limit).
  assert (Hlimit : forall q, In q Gamma -> fresh_bound q <= limit).
  { unfold limit. clear -Gamma. intros q. induction Gamma as [|a Gamma IH]; simpl.
    - contradiction.
    - intros [<-|Hq]; [lia|specialize (IH Hq); lia]. }
  assert (Hfresh : Forall (fun q => free x q = false) Gamma).
  { apply Forall_forall. intros q Hq. apply absent_above_bound.
    specialize (Hlimit _ Hq). unfold x. lia. }
  assert (Htransport : forall y, y < Nat.max n m ->
      Forall (fun q => free y q = false) Gamma ->
      Forall (fun q => free y q = false) (poly_var x :: poly_arr (poly_var x) (poly_var x) :: Gamma)).
  { intros y Hy Hctx.
    assert (E : Nat.eqb y x = false) by (apply Nat.eqb_neq; unfold x; lia).
    constructor; [exact E|]. constructor; [simpl; now rewrite E|exact Hctx]. }
  exists Gamma, (poly_arr identity_scheme identity_scheme).
  apply atom_parameter_test_complete with (x := x) (p := u); [exact Hfresh|].
  apply diagonal_type_test_complete with (x := x); [reflexivity| |].
  - apply Hn; [exact (fun i _ E => E)|].
    intros y Hy. apply Htransport. lia.
  - apply Hm; [exact (fun i _ E => E)|].
    intros y Hy. apply Htransport. lia.
Qed.

Lemma recursive_type_reduction : recursive_type_problem ⪯ SysF_TYP.
Proof.
  exists compile_recursive_type. intros [N M]. split.
  - apply compile_recursive_type_complete.
  - apply compile_recursive_type_sound.
Qed.

Theorem reduction : LU2SemiU ⪯ SysF_TYP.
