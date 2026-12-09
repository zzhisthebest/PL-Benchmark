Require Import SysF SemiU Reduction.
From Stdlib Require Import List Arith Bool Lia Recdef.
Import ListNotations.

Function erase_type (k : nat) (A : dtype) {measure size A} : term :=
  match view A with
  | sv x => atom x
  | sa B C => arr (erase_type k B) (erase_type k C)
  | sq f => erase_type k (f (Var k))
  end.
Proof.
  all: intros; pose proof (view_smaller A) as H; rewrite teq in H; simpl in H; firstorder.
Defined.

Lemma erase_type_var k x : erase_type k (Var x) = atom x.
Proof. now rewrite erase_type_equation, view_var. Qed.

Lemma erase_type_fun k A B :
  erase_type k (Funty A B) = arr (erase_type k A) (erase_type k B).
Proof. now rewrite erase_type_equation, view_fun. Qed.

Lemma erase_type_all k f :
  Body f -> erase_type k (All f) = erase_type k (f (Var k)).
Proof.
  intros B. destruct (view_all f B) as (g & E & H).
  now rewrite (erase_type_equation k (All f)), E, H.
Qed.

Definition term_replace x s : valuation :=
  fun y => if Nat.eqb x y then s else atom y.

Lemma erase_type_replace k x U A :
  x <> k ->
  erase_type k (replace x U A) =
    substitute (term_replace x (erase_type k U)) (erase_type k A).
Proof.
  intro D. pattern A. apply (well_founded_induction_type (well_founded_ltof _ size)).
  clear A. intros A IH.
  pose proof (pack_view A) as E. pose proof (view_smaller A) as H.
  destruct (view A) as [a|f|l r] eqn:V; simpl in E,H.
  - rewrite <- E, replace_var, erase_type_var. unfold term_replace; simpl.
    destruct (x =? a); auto using erase_type_var.
  - assert (B : Body f) by (eapply body_view; eassumption).
    destruct (replace_all x U f B) as (g & C & F & G).
    rewrite <- E, F, (erase_type_all k g C), (erase_type_all k f B).
    rewrite G; [apply IH; exact (H k) |]. now rewrite replace_var, (proj2 (Nat.eqb_neq x k) D).
  - rewrite <- E, replace_fun, !erase_type_fun. simpl.
    now rewrite (IH l (proj1 H)), (IH r (proj2 H)).
Qed.

Fixpoint term_occurs x (s : term) : bool :=
  match s with
  | atom y => Nat.eqb x y
  | arr l r => term_occurs x l || term_occurs x r
  end.

Lemma erase_type_occurs k x A :
  x <> k -> term_occurs x (erase_type k A) = free x A.
Proof.
  intro D. pattern A. apply (well_founded_induction_type (well_founded_ltof _ size)).
  clear A. intros A IH.
  pose proof (pack_view A) as E. pose proof (view_smaller A) as H.
  destruct (view A) as [a|f|l r] eqn:V; simpl in E,H.
  - now rewrite <- E, erase_type_var, free_var.
  - assert (B : Body f) by (eapply body_view; eassumption).
    rewrite <- E, (erase_type_all k f B), (free_all f x k B D).
    apply IH. exact (H k).
  - rewrite <- E, erase_type_fun, free_arr. simpl.
    now rewrite (IH l (proj1 H)), (IH r (proj2 H)).
Qed.

Fixpoint embed_term (s : term) : dtype :=
  match s with
  | atom x => Var x
  | arr l r => Funty (embed_term l) (embed_term r)
  end.

Lemma erase_embed k s : erase_type k (embed_term s) = s.
Proof.
  induction s; simpl; auto using erase_type_var.
  now rewrite erase_type_fun, IHs1, IHs2.
Qed.

Lemma replace_embed x u s :
  replace x (embed_term u) (embed_term s) =
    embed_term (substitute (term_replace x u) s).
Proof.
  induction s; simpl.
  - now rewrite replace_var; unfold term_replace; destruct (x =? n).
  - now rewrite replace_fun, IHs1, IHs2.
Qed.

Lemma term_replace_absent x u s :
  term_occurs x s = false -> substitute (term_replace x u) s = s.
Proof.
  induction s; simpl; intro H.
  - now unfold term_replace; rewrite H.
  - apply orb_false_iff in H as [H1 H2].
    now rewrite (IHs1 H1), (IHs2 H2).
Qed.

Lemma erase_type_replace_absent k x U A :
  x <> k -> free x A = false -> erase_type k (replace x U A) = erase_type k A.
Proof.
  intros D H. rewrite erase_type_replace by exact D.
  apply term_replace_absent. now rewrite erase_type_occurs.
Qed.

Lemma substitute_fresh_intermediate x z u s :
  term_occurs z s = false ->
  substitute (term_replace z u) (substitute (term_replace x (atom z)) s) =
    substitute (term_replace x u) s.
Proof.
  induction s; simpl; intro H.
  - unfold term_replace at 2 3. destruct (x =? n); simpl.
    + now unfold term_replace; rewrite Nat.eqb_refl.
    + now unfold term_replace; rewrite H.
  - apply orb_false_iff in H as [H1 H2].
    now rewrite (IHs1 H1), (IHs2 H2).
Qed.

Lemma erase_type_body f :
  Body f ->
  exists x A, forall k z U,
    x <> k -> z <> k -> fresh A <= z ->
    erase_type k (f U) =
      substitute (term_replace z (erase_type k U)) (erase_type k (f (Var z))).
Proof.
  intros B. apply body_template in B as (x & A & E).
  exists x, A. intros k z U Hx Hz Hfresh.
  rewrite !E, !erase_type_replace, erase_type_var by exact Hx.
  symmetry. apply substitute_fresh_intermediate.
  rewrite erase_type_occurs by exact Hz. now apply fresh_bound.
Qed.

Fixpoint quantify (xs : list nat) (A : dtype) : dtype :=
  match xs with
  | [] => A
  | x :: ys => All (fun u => replace x u (quantify ys A))
  end.

Fixpoint replace_list (xs : list (nat * term)) (A : dtype) : dtype :=
  match xs with
  | [] => A
  | (x, u) :: ys => replace x (embed_term u) (replace_list ys A)
  end.

Lemma replace_list_app xs ys A :
  replace_list (xs ++ ys) A = replace_list xs (replace_list ys A).
Proof. induction xs as [|[x u] xs IH]; simpl; congruence. Qed.

Lemma replace_list_quantifier xs f v :
  Body f ->
  Forall (fun xu => replace (fst xu) (embed_term (snd xu)) v = v) xs ->
  exists g, Body g /\ replace_list xs (All f) = All g /\
    g v = replace_list xs (f v).
Proof.
  intros B H. induction H as [|[x u] xs Hv H IH]; simpl.
  - now exists f.
  - destruct IH as (g & Bg & E & Eg).
    destruct (replace_all x (embed_term u) g Bg) as (h & Bh & F & Eh).
    exists h. split; [exact Bh |].
    split; [now rewrite E |]. rewrite Eh by exact Hv. now rewrite Eg.
Qed.

Lemma instantiate_quantify_aux xs ys A Gamma M :
  (forall x u y v, In (x, u) (xs ++ ys) -> In (y, v) ys ->
    term_occurs x v = false) ->
  type_assignment Gamma M (replace_list xs (quantify (map fst ys) A)) ->
  type_assignment Gamma M (replace_list (xs ++ ys) A).
Proof.
  revert xs. induction ys as [|[y v] ys IH]; intros xs H T.
  - now rewrite app_nil_r.
  - simpl in T.
    assert (F : Forall (fun xu => replace (fst xu) (embed_term (snd xu))
      (embed_term v) = embed_term v) xs).
    { apply Forall_forall. intros [x u] Hin. simpl. rewrite replace_embed.
      f_equal. apply term_replace_absent. apply (H x u y v).
      - apply in_or_app. now left.
      - now left. }
    destruct (replace_list_quantifier xs _ (embed_term v)
      (body_replace y (quantify (map fst ys) A)) F) as (g & B & E & Eg).
    rewrite E in T. specialize (type_assignment_inst B T : type_assignment Gamma M
      (g (embed_term v))) as Tg. rewrite Eg in Tg.
    change (type_assignment Gamma M (replace_list (xs ++ [(y, v)] ++ ys) A)).
    rewrite (app_assoc xs [(y, v)] ys).
    apply IH.
    + intros x u z w Hx Hz. apply (H x u z w); [|now right].
      now rewrite <- app_assoc in Hx.
    + now rewrite replace_list_app.
Qed.

Lemma instantiate_quantify xs A Gamma M :
  (forall x u y v, In (x, u) xs -> In (y, v) xs -> term_occurs x v = false) ->
  type_assignment Gamma M (quantify (map fst xs) A) ->
  type_assignment Gamma M (replace_list xs A).
Proof. exact (instantiate_quantify_aux [] xs A Gamma M). Qed.

Lemma free_replace_absent x y U A :
  free y U = false -> (y = x \/ free y A = false) ->
  free y (replace x U A) = false.
Proof.
  intro HU. pattern A. apply (well_founded_induction_type (well_founded_ltof _ size)).
  clear A. intros A IH H.
  pose proof (pack_view A) as E. pose proof (view_smaller A) as S.
  destruct (view A) as [i|f|l r] eqn:V; simpl in E,S; rewrite <- E in *.
  - rewrite replace_var. destruct (Nat.eqb_spec x i) as [->|D]; auto.
    destruct H as [->|H]; auto. now rewrite free_var, Nat.eqb_neq.
  - assert (B : Body f) by (eapply body_view; eassumption).
    destruct (replace_all x U f B) as (g & C & F & G).
    set (z := Datatypes.S (Nat.max x y)).
    assert (Hy : y <> z) by (unfold z; lia).
    assert (Hx : (x =? z) = false) by (apply Nat.eqb_neq; unfold z; lia).
    rewrite F, (free_all g y z C Hy), G by now rewrite replace_var, Hx.
    apply IH; [apply S|]. destruct H as [H|H]; [now left|].
    right. now rewrite <- (free_all f y z B Hy).
  - rewrite replace_fun, free_arr. destruct H as [H|H].
    + rewrite (IH l (proj1 S)), (IH r (proj2 S)); auto.
    + rewrite free_arr in H. apply orb_false_iff in H as [Hl Hr].
      rewrite (IH l (proj1 S)), (IH r (proj2 S)); auto.
Qed.

Lemma free_quantify xs A y :
  In y xs \/ free y A = false -> free y (quantify xs A) = false.
Proof.
  induction xs as [|x xs IH]; simpl.
  - tauto.
  - intro H. rewrite (free_all _ y (S y) (body_replace x (quantify xs A)))
      by lia.
    apply free_replace_absent.
    + now rewrite free_var, Nat.eqb_neq by lia.
    + destruct H as [[->|H]|H]; [now left|right; auto|right; auto].
Qed.

Fixpoint term_support (s : term) : list nat :=
  match s with
  | atom x => [x]
  | arr l r => term_support l ++ term_support r
  end.

Lemma term_occurs_true x s : term_occurs x s = true <-> In x (term_support s).
Proof.
  induction s; simpl.
  - rewrite Nat.eqb_eq. intuition congruence.
  - now rewrite orb_true_iff, IHs1, IHs2, in_app_iff.
Qed.

Lemma term_occurs_false x s : term_occurs x s = false <-> ~ In x (term_support s).
Proof.
  rewrite <- term_occurs_true. now destruct (term_occurs x s).
Qed.

Fixpoint substitute_list (xs : list (nat * term)) (s : term) : term :=
  match xs with
  | [] => s
  | (x, u) :: ys => substitute (term_replace x u) (substitute_list ys s)
  end.

Lemma replace_list_embed xs s :
  replace_list xs (embed_term s) = embed_term (substitute_list xs s).
Proof.
  induction xs as [|[x u] xs IH]; simpl; [reflexivity|].
  now rewrite IH, replace_embed.
Qed.

Lemma substitute_list_arrow xs l r :
  substitute_list xs (arr l r) = arr (substitute_list xs l) (substitute_list xs r).
Proof.
  induction xs as [|[x u] xs IH]; simpl; [reflexivity|now rewrite IH].
Qed.

Lemma substitute_list_absent xs x :
  ~ In x (map fst xs) -> substitute_list xs (atom x) = atom x.
Proof.
  induction xs as [|[y u] xs IH]; simpl; intros H; auto.
  rewrite IH by tauto. unfold term_replace; simpl.
  destruct (Nat.eqb_spec y x); [tauto|reflexivity].
Qed.

Lemma substitute_list_present xs x u :
  NoDup (map fst xs) ->
  (forall y v z w, In (y, v) xs -> In (z, w) xs -> term_occurs y w = false) ->
  In (x, u) xs -> substitute_list xs (atom x) = u.
Proof.
  induction xs as [|[y v] xs IH]; simpl; intros Hnd Hfree H; [contradiction|].
  inversion Hnd as [|? ? Hy Hxs]; subst.
  destruct H as [E|H].
  - inversion E; subst. rewrite substitute_list_absent by exact Hy.
    simpl. now unfold term_replace; rewrite Nat.eqb_refl.
  - rewrite (IH Hxs) by (try exact H; eauto).
    apply term_replace_absent. apply (Hfree y v x u); [now left|now right].
Qed.

Definition shifted_term offset s := substitute (fun x => atom (offset + x)) s.
Definition shifted_valuation offset (f : valuation) xs :=
  map (fun x => (offset + x, f x)) xs.

Lemma shifted_valuation_names offset f xs :
  map fst (shifted_valuation offset f xs) = map (Nat.add offset) xs.
Proof. unfold shifted_valuation. now rewrite map_map. Qed.

Lemma shifted_names_distinct offset xs :
  NoDup xs -> NoDup (map (Nat.add offset) xs).
Proof.
  induction 1 as [|x xs Hx Hxs IH]; simpl; constructor; auto.
  intros Hin. apply in_map_iff in Hin as (y & E & Hy).
  apply Hx. now replace x with y by lia.
Qed.

Lemma shifted_valuation_fresh offset f xs :
  (forall x y, In x xs -> In y (term_support (f x)) -> y < offset) ->
  forall x u y v, In (x, u) (shifted_valuation offset f xs) ->
    In (y, v) (shifted_valuation offset f xs) -> term_occurs x v = false.
Proof.
  intros H x u y v Hu Hv.
  apply in_map_iff in Hu as (a & Eu & Ha).
  apply in_map_iff in Hv as (b & Ev & Hb).
  inversion Eu; inversion Ev; subst. apply term_occurs_false.
  intros Hin. specialize (H b (offset + a) Hb Hin). lia.
Qed.

Lemma instantiate_shifted_valuation offset f xs s :
  NoDup xs ->
  (forall x y, In x xs -> In y (term_support (f x)) -> y < offset) ->
  (forall x, In x (term_support s) -> In x xs) ->
  substitute_list (shifted_valuation offset f xs) (shifted_term offset s) =
  substitute f s.
Proof.
  intros Hnd Hbound. unfold shifted_term. induction s; intros Hs; simpl.
  - apply substitute_list_present.
    + rewrite shifted_valuation_names. now apply shifted_names_distinct.
    + now apply shifted_valuation_fresh.
    + apply in_map_iff. exists n. split; [reflexivity|].
      apply Hs. now left.
  - rewrite substitute_list_arrow, IHs1, IHs2; auto;
      intros x Hin; apply Hs, in_app_iff; auto.
Qed.

Lemma shifted_support offset s :
  term_support (shifted_term offset s) = map (Nat.add offset) (term_support s).
Proof.
  unfold shifted_term. induction s; simpl; [reflexivity|].
  now rewrite map_app, IHs1, IHs2.
Qed.

Lemma free_embed y s : free y (embed_term s) = term_occurs y s.
Proof.
  rewrite <- (erase_type_occurs (S y) y (embed_term s)) by lia.
  now rewrite erase_embed.
Qed.

Lemma list_upper_bound xs : exists n, forall x, In x xs -> x < n.
Proof.
  induction xs as [|x xs (n & H)]; [exists 0; intros x H; contradiction|].
  exists (S (Nat.max x n)). intros y [->|Hy]; [lia|].
  specialize (H y Hy). lia.
Qed.

Lemma two_instances_of_term s (f g : valuation) :
  exists offset,
    let xs := nodup Nat.eq_dec (term_support s) in
    let A := quantify (map (Nat.add offset) xs) (embed_term (shifted_term offset s)) in
    (forall y, free y A = false) /\
    forall Gamma M, type_assignment Gamma M A ->
      type_assignment Gamma M (embed_term (substitute f s)) /\
      type_assignment Gamma M (embed_term (substitute g s)).
Proof.
  set (xs := nodup Nat.eq_dec (term_support s)).
  destruct (list_upper_bound
    (concat (map (fun x => term_support (f x) ++ term_support (g x)) xs)))
    as (offset & Hbound).
  exists offset. fold xs.
  assert (Hs : forall x, In x (term_support s) -> In x xs).
  { unfold xs. intros x Hx. now apply nodup_In. }
  split.
  - intro y. apply free_quantify. rewrite free_embed.
    destruct (term_occurs y (shifted_term offset s)) eqn:E; [left|now right].
    apply term_occurs_true in E. rewrite shifted_support in E.
    apply in_map_iff in E as (x & <- & Hx). apply in_map, Hs, Hx.
  - intros Gamma M T.
    assert (Both : forall h : valuation, (h = f \/ h = g) ->
      type_assignment Gamma M (embed_term (substitute h s))).
    { intros h Hh.
      assert (H : forall x y, In x xs -> In y (term_support (h x)) -> y < offset).
      { intros x y Hx Hy. apply Hbound, in_concat.
        exists (term_support (f x) ++ term_support (g x)).
        split; [apply in_map_iff; now exists x|].
        apply in_app_iff. destruct Hh as [->| ->]; auto. }
      pose proof (instantiate_quantify (shifted_valuation offset h xs)
        (embed_term (shifted_term offset s)) Gamma M
        (shifted_valuation_fresh offset h xs H)) as I.
      rewrite shifted_valuation_names in I. specialize (I T).
      rewrite replace_list_embed, instantiate_shifted_valuation in I; auto.
      apply NoDup_nodup. }
    split; apply Both; auto.
Qed.

Lemma solution_yields_scheme s t0 t1 :
  LU2SemiU (s, t0, t1) ->
  exists (phi : valuation) offset,
    let source := substitute phi s in
    let xs := nodup Nat.eq_dec (term_support source) in
    let A := quantify (map (Nat.add offset) xs)
      (embed_term (shifted_term offset source)) in
    (forall y, free y A = false) /\
    type_assignment [A] (pure_var 0) (embed_term (substitute phi t0)) /\
    type_assignment [A] (pure_var 0) (embed_term (substitute phi t1)).
Proof.
  intros (phi & psi0 & psi1 & E0 & E1).
  destruct (two_instances_of_term (substitute phi s) psi0 psi1) as (offset & C & I).
  exists phi, offset. split; [exact C|].
  rewrite <- E0, <- E1. apply I. apply type_assignment_var. reflexivity.
Qed.

(* Open only leading quantifiers with distinct names. Quantifiers inside an
   arrow are erased with a separate name. *)
Function open_type (k n : nat) (A : dtype) {measure size A} : term :=
  match view A with
  | sv x => atom x
  | sa B C => arr (erase_type (2 * k) B) (erase_type (2 * k) C)
  | sq f => open_type k (S n) (f (Var (2 * n + 1)))
  end.
Proof.
  intros. pose proof (view_smaller A) as H. rewrite teq in H. apply H.
Defined.

Lemma open_type_var k n x : open_type k n (Var x) = atom x.
Proof. now rewrite open_type_equation, view_var. Qed.

Lemma open_type_arrow k n A B :
  open_type k n (Funty A B) =
    arr (erase_type (2 * k) A) (erase_type (2 * k) B).
Proof. now rewrite open_type_equation, view_fun. Qed.

Lemma open_type_all k n f :
  Body f -> open_type k n (All f) = open_type k (S n) (f (Var (2 * n + 1))).
Proof.
  intros B. destruct (view_all f B) as (g & E & H).
  now rewrite (open_type_equation k n (All f)), E, H.
Qed.

Lemma open_type_occurs k n x A :
  x < 2 * n + 1 -> x <> 2 * k -> term_occurs x (open_type k n A) = free x A.
Proof.
  revert n. pattern A. apply (well_founded_induction_type (well_founded_ltof _ size)).
  clear A. intros A IH n Hn Hk.
  pose proof (pack_view A) as E. pose proof (view_smaller A) as H.
  destruct (view A) as [a|f|l r] eqn:V; simpl in E,H.
  - now rewrite <- E, open_type_var, free_var.
  - assert (B : Body f) by (eapply body_view; eassumption).
    rewrite <- E, (open_type_all k n f B), (free_all f x (2 * n + 1) B) by lia.
    apply IH; [apply H|lia|exact Hk].
  - rewrite <- E, open_type_arrow, free_arr. simpl.
    now rewrite !erase_type_occurs.
Qed.

Lemma open_type_replace k x U A n :
  x < 2 * n + 1 -> x <> 2 * k ->
  (open_type k n A <> atom x \/ exists y, U = Var y) ->
  open_type k n (replace x U A) =
    substitute (term_replace x (erase_type (2 * k) U)) (open_type k n A).
Proof.
  revert n. pattern A. apply (well_founded_induction_type (well_founded_ltof _ size)).
  clear A. intros A IH n Hn Hk D.
  pose proof (pack_view A) as E. pose proof (view_smaller A) as H.
  destruct (view A) as [a|f|l r] eqn:V; simpl in E,H.
  - rewrite <- E, open_type_var in D |- *.
    rewrite replace_var. simpl. unfold term_replace.
    destruct (Nat.eqb_spec x a) as [->|Dax].
    + destruct D as [D|[y ->]]; [congruence|].
      now rewrite open_type_var, erase_type_var.
    + apply open_type_var.
  - assert (B : Body f) by (eapply body_view; eassumption).
    destruct (replace_all x U f B) as (g & C & F & G).
    rewrite <- E, (open_type_all k n f B) in D.
    rewrite <- E, F, (open_type_all k n f B), (open_type_all k n g C).
    rewrite G.
    + apply IH; [apply H|lia|exact Hk|exact D].
    + rewrite replace_var. destruct (Nat.eqb_spec x (2 * n + 1)); [lia|reflexivity].
  - rewrite <- E, replace_fun, !open_type_arrow. simpl.
    now rewrite !erase_type_replace.
Qed.

Definition instance_of s t := exists f : valuation, substitute f s = t.

Lemma instance_substitute s t f :
  instance_of s t -> instance_of s (substitute f t).
Proof.
  intros [g <-]. exists (fun x => substitute f (g x)).
  induction s; simpl; congruence.
Qed.

Lemma instance_arrow l r t :
  instance_of (arr l r) t -> exists a b, t = arr a b.
Proof. intros [f <-]. do 2 eexists. reflexivity. Qed.

Definition generic_instance s A :=
  exists bound, forall k n, bound <= k -> bound <= n ->
    instance_of s (open_type k n A).

Lemma substitute_change_name x y z t :
  y <> z -> term_occurs y (substitute (term_replace x (atom z)) t) = false ->
  substitute (term_replace y (atom z)) (substitute (term_replace x (atom y)) t) =
  substitute (term_replace x (atom z)) t.
Proof.
  intro D. induction t; simpl; intro H.
  - unfold term_replace in *. destruct (Nat.eqb_spec x n).
    + simpl. now rewrite Nat.eqb_refl.
    + simpl in *. now rewrite H.
  - apply orb_false_iff in H as [Hl Hr].
    now rewrite (IHt1 Hl), (IHt2 Hr).
Qed.

Lemma generic_instance_gen s f x :
  Body f -> free x (All f) = false ->
  generic_instance s (f (Var x)) -> generic_instance s (All f).
Proof.
  intros B Hx [bound I].
  pose proof B as Bt. apply body_template in Bt as (y & A & E).
  exists (S (Nat.max bound (Nat.max x y))).
  intros k n Hk Hn. rewrite open_type_all by exact B.
  specialize (I k (S n) ltac:(lia) ltac:(lia)).
  assert (O : forall z,
    open_type k (S n) (f (Var z)) =
    substitute (term_replace y (atom z)) (open_type k (S n) A)).
  { intro z. rewrite E, open_type_replace, erase_type_var; [reflexivity|lia|lia|eauto]. }
  rewrite O in I |- *.
  assert (F : term_occurs x (substitute (term_replace y (atom (2 * n + 1)))
    (open_type k (S n) A)) = false).
  { rewrite <- O, open_type_occurs by lia.
    now rewrite <- (free_all f x (2 * n + 1) B) by lia. }
  rewrite <- (substitute_change_name y x (2 * n + 1) _ ltac:(lia) F).
  now apply instance_substitute.
Qed.

Lemma generic_instance_inst l r f U :
  Body f -> generic_instance (arr l r) (All f) ->
  generic_instance (arr l r) (f U).
Proof.
  intros B [bound I]. apply body_template in B as (y & A & E).
  exists (S (Nat.max bound (Nat.max y (fresh A)))).
  intros k [|n] Hk Hn; [lia|].
  specialize (I k n ltac:(lia) ltac:(lia)).
  assert (B : Body f) by (apply body_template; eauto).
  rewrite open_type_all in I by exact B.
  rewrite E, open_type_replace, erase_type_var in I
    by (try lia; right; eauto).
  assert (D : open_type k (S n) A <> atom y).
  { intro Eq. rewrite Eq in I. simpl in I.
    unfold term_replace in I. rewrite Nat.eqb_refl in I.
    destruct (instance_arrow l r _ I) as (a & b & Eq'). discriminate. }
  rewrite E, open_type_replace by (try lia; now left).
  rewrite <- (substitute_fresh_intermediate y (2 * n + 1) (erase_type (2 * k) U)).
  - now apply instance_substitute.
  - rewrite open_type_occurs by lia. apply fresh_bound. lia.
Qed.

Lemma variable_preserves_generic_instance l r Gamma x A T :
  nth_error Gamma x = Some A ->
  generic_instance (arr l r) A ->
  type_assignment Gamma (pure_var x) T ->
  generic_instance (arr l r) T.
Proof.
  intros G I D. remember (pure_var x) as M eqn:E.
  induction D; inversion E; subst.
  - change (@nth_error dtype Gamma x = @Some dtype t) in H.
    rewrite G in H. now injection H as <-.
  - eapply generic_instance_inst; eauto.
  - eapply generic_instance_gen; eauto.
Qed.

Lemma generic_instance_replace_same s x A :
  generic_instance s A -> generic_instance s (replace x (Var x) A).
Proof.
  intros [bound I]. exists (S (Nat.max bound x)).
  intros k n Hk Hn.
  rewrite open_type_replace, erase_type_var by (try lia; right; eauto).
  assert (E : forall t, substitute (term_replace x (atom x)) t = t).
  { induction t; simpl; [|congruence]. unfold term_replace.
    destruct (Nat.eqb_spec x n0); congruence. }
  rewrite E. apply I; lia.
Qed.

Lemma generic_instance_quantify s xs A :
  generic_instance s A -> generic_instance s (quantify xs A).
Proof.
  induction xs as [|x xs IH]; simpl; intro H; auto.
  apply (generic_instance_gen s _ x).
  - apply body_replace.
  - change (free x (quantify [x] (quantify xs A)) = false).
    apply free_quantify. now left; left.
  - apply generic_instance_replace_same, IH, H.
Qed.

Lemma open_type_embed k n s : open_type k n (embed_term s) = s.
Proof.
  destruct s; simpl; [apply open_type_var|].
  now rewrite open_type_arrow, !erase_embed.
Qed.

Lemma generic_instance_embed s t :
  instance_of s t <-> generic_instance s (embed_term t).
Proof.
  split.
  - intros I. exists 0. intros k n _ _. now rewrite open_type_embed.
  - intros [b I]. specialize (I b b (Nat.le_refl b) (Nat.le_refl b)).
    now rewrite open_type_embed in I.
Qed.

Definition source_scheme s offset :=
  quantify (map (Nat.add offset) (nodup Nat.eq_dec (term_support s)))
    (embed_term (shifted_term offset s)).

Lemma scheme_variable_instance s t offset :
  type_assignment [source_scheme s offset] (pure_var 0) (embed_term t) ->
  instance_of s t.
Proof.
  intros T. destruct s as [x|l r].
  - exists (fun _ => t). reflexivity.
  - apply generic_instance_embed.
    apply (variable_preserves_generic_instance l r
      [source_scheme (arr l r) offset] 0 (source_scheme (arr l r) offset));
      [reflexivity| |exact T].
    unfold source_scheme. apply generic_instance_quantify, generic_instance_embed.
    eexists. reflexivity.
Qed.

Lemma semi_unification_scheme_characterization s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists (phi : valuation) offset,
    let A := source_scheme (substitute phi s) offset in
    type_assignment [A] (pure_var 0) (embed_term (substitute phi t0)) /\
    type_assignment [A] (pure_var 0) (embed_term (substitute phi t1)).
Proof.
  split.
  - intros H. destruct (solution_yields_scheme s t0 t1 H)
      as (phi & offset & _ & T0 & T1).
    now exists phi, offset.
  - intros (phi & offset & T0 & T1).
    apply scheme_variable_instance in T0 as [psi0 E0].
    apply scheme_variable_instance in T1 as [psi1 E1].
    now exists phi, psi0, psi1.
Qed.

Lemma application_premises G M N T :
  type_assignment G (pure_app M N) T ->
  exists A B, type_assignment G M (Funty A B) /\ type_assignment G N A.
Proof.
  intro D. remember (pure_app M N) as P eqn:E.
  induction D; inversion E; subst; eauto.
Qed.

Lemma replacement_detects_occurrence x z s :
  term_occurs z (substitute (term_replace x (atom z)) s) = false ->
  term_occurs x s = false.
Proof.
  induction s as [a|l IHl r IHr]; cbn [substitute term_occurs].
  - unfold term_replace. destruct (x =? a); [|reflexivity].
    cbn [term_occurs]. rewrite Nat.eqb_refl. discriminate.
  - intros H. apply orb_false_iff in H as [L R]. now rewrite IHl, IHr.
Qed.

Lemma open_type_of_rigid_variable G x s T :
  nth_error G x = Some (embed_term s) ->
  type_assignment G (pure_var x) T ->
  exists b, forall k n, b <= k -> b <= n -> open_type k n T = s.
Proof.
  intros Lookup D. remember (pure_var x) as M eqn:E.
  induction D; inversion E; subst.
  - change (@nth_error dtype Gamma x = @Some dtype t) in H.
    rewrite Lookup in H. injection H as <-.
    exists 0. intros. apply open_type_embed.
  - destruct (IHD Lookup eq_refl) as [b Bound].
    pose proof H as Template. apply body_template in Template as (y & A & F).
    destruct (list_upper_bound (term_support s)) as [c Fresh].
    exists (S (Nat.max b (Nat.max y c))).
    intros k [|n] Hk Hn; [lia|].
    specialize (Bound k n ltac:(lia) ltac:(lia)).
    unfold poly_abs in Bound.
    rewrite open_type_all, F, open_type_replace, erase_type_var in Bound
      by (try lia; try exact H; right; eauto).
    assert (Absent : term_occurs (2 * n + 1) s = false).
    { apply term_occurs_false. intro InS. specialize (Fresh _ InS). lia. }
    assert (NotVar : open_type k (S n) A <> atom y).
    { intro Eq. rewrite Eq in Bound. simpl in Bound.
      unfold term_replace in Bound. rewrite Nat.eqb_refl in Bound.
      rewrite <- Bound in Absent. simpl in Absent. now rewrite Nat.eqb_refl in Absent. }
    rewrite F, open_type_replace by (try lia; now left).
    assert (Gone : term_occurs y (open_type k (S n) A) = false).
    { apply (replacement_detects_occurrence _ (2 * n + 1)).
      now rewrite Bound. }
    rewrite term_replace_absent in Bound by exact Gone.
    now rewrite term_replace_absent.
  - destruct (IHD Lookup eq_refl) as [b Bound].
    pose proof H as Template. apply body_template in Template as (y & A & F).
    exists (S (Nat.max b (Nat.max x0 y))).
    intros k n Hk Hn.
    specialize (Bound k (S n) ltac:(lia) ltac:(lia)).
    assert (Free : term_occurs x0 s = false).
    { rewrite <- free_embed. rewrite Forall_forall in H1.
      apply H1. eapply nth_error_In. exact Lookup. }
    unfold poly_abs, poly_var in *.
    rewrite open_type_all by exact H.
    rewrite F, open_type_replace, erase_type_var in * by (try lia; right; eauto).
    assert (Absent : term_occurs x0 (substitute (term_replace y (atom (2 * n + 1)))
      (open_type k (S n) A)) = false).
    { rewrite <- erase_type_var with (k := 2*k) (x := 2*n+1).
      rewrite <- open_type_replace by (try lia; right; eauto).
      rewrite <- F. rewrite open_type_occurs by lia.
      now rewrite <- (free_all f x0 (2 * n + 1) H) by lia. }
    rewrite <- (substitute_change_name y x0 (2 * n + 1) _ ltac:(lia) Absent).
    rewrite Bound. now apply term_replace_absent.
Qed.

Lemma first_order_instance_refl s : instance_of s s.
Proof. exists atom. induction s; simpl; congruence. Qed.

Lemma erasure_is_first_order_instance T n :
  (forall a, 2 * n + 1 <= a -> free a T = false) ->
  exists b, forall k, b <= k ->
    instance_of (open_type k n T) (erase_type (2 * k) T).
Proof.
  revert n. pattern T. apply (well_founded_induction_type (well_founded_ltof _ size)).
  clear T. intros T IH n Fresh.
  pose proof (pack_view T) as E. pose proof (view_smaller T) as Smaller.
  destruct (view T) as [a|f|l r] eqn:V; simpl in E, Smaller.
  - exists 0. intros k _. rewrite <- E, open_type_var, erase_type_var.
    apply first_order_instance_refl.
  - assert (B : Body f) by (eapply body_view; eassumption).
    set (z := 2 * n + 1).
    assert (F : forall a, 2 * S n + 1 <= a -> free a (f (Var z)) = false).
    { intros a Ha. rewrite <- (free_all f a z B) by (unfold z; lia).
      rewrite E. apply Fresh. lia. }
    destruct (IH (f (Var z)) (Smaller z) (S n) F) as [b I].
    apply body_template in B as (x & A & R).
    assert (B : Body f) by (apply body_template; eauto).
    exists (S (Nat.max b x)). intros k Hk.
    rewrite <- E, open_type_all, erase_type_all by exact B. fold z.
    assert (Names : forall a, erase_type (2 * k) (f (Var a)) =
      substitute (term_replace x (atom a)) (erase_type (2 * k) A)).
    { intro a. rewrite R, erase_type_replace, erase_type_var; [reflexivity|lia]. }
    assert (Absent : term_occurs z (erase_type (2 * k) (f (Var (2 * k)))) = false).
    { rewrite erase_type_occurs, <- (free_all f z (2 * k) B) by (unfold z; lia).
      rewrite E. apply Fresh. unfold z. lia. }
    rewrite Names in Absent.
    rewrite Names, <- (substitute_change_name x z (2 * k) _ ltac:(unfold z; lia) Absent).
    rewrite <- Names. apply instance_substitute, I. lia.
  - exists 0. intros k _. rewrite <- E, open_type_arrow, erase_type_fun.
    apply first_order_instance_refl.
Qed.

Lemma source_instance_by_erasure G x s offset T :
  nth_error G x = Some (source_scheme s offset) ->
  type_assignment G (pure_var x) T ->
  exists b, forall k, b <= k -> instance_of s (erase_type (2 * k) T).
Proof.
  intros Lookup D. destruct s as [a|l r].
  - exists 0. intros k _. exists (fun _ => erase_type (2 * k) T). reflexivity.
  - assert (I : generic_instance (arr l r) (source_scheme (arr l r) offset)).
    { unfold source_scheme. apply generic_instance_quantify, generic_instance_embed.
      eexists. reflexivity. }
    destruct (variable_preserves_generic_instance _ _ _ _ _ _ Lookup I D) as [b Bound].
    set (n := Nat.max b (fresh T)).
    destruct (erasure_is_first_order_instance T n
      ltac:(intros; apply fresh_bound; unfold n in *; lia)) as [c Erase].
    exists (Nat.max b c). intros k Hk.
    destruct (Erase k ltac:(lia)) as [g <-]. apply instance_substitute, Bound;
      unfold n; lia.
Qed.

Definition check_both_instances : pure_term :=
  pure_app
    (pure_app (pure_var 0) (pure_app (pure_var 1) (pure_var 3)))
    (pure_app (pure_var 2) (pure_var 3)).

Definition checking_environment s t0 t1 offset : environment :=
  [embed_term (arr (atom 0) (arr (atom 0) (atom 0)));
   embed_term (arr t0 (atom 0)); embed_term (arr t1 (atom 0)); source_scheme s offset].

Lemma observer_checks_source G i j s t offset T :
  nth_error G i = Some (embed_term (arr t (atom 0))) ->
  nth_error G j = Some (source_scheme s offset) ->
  type_assignment G (pure_app (pure_var i) (pure_var j)) T ->
  instance_of s t.
Proof.
  intros Observer Source D.
  destruct (application_premises _ _ _ _ D) as (U & V & W & Arg).
  destruct (open_type_of_rigid_variable _ _ _ _ Observer W) as [b Shape].
  destruct (source_instance_by_erasure _ _ _ _ _ Source Arg) as [c Instance].
  specialize (Shape (Nat.max b c) b ltac:(lia) (Nat.le_refl b)).
  rewrite open_type_arrow in Shape. injection Shape as L _.
  change (erase_type (2 * Nat.max b c) U = t) in L.
  specialize (Instance (Nat.max b c) ltac:(lia)).
  now rewrite L in Instance.
Qed.

Lemma semi_unification_single_judgment s t0 t1 :
  LU2SemiU (s, t0, t1) <->
  exists (phi : valuation) offset T,
    type_assignment
      (checking_environment (substitute phi s) (substitute phi t0)
        (substitute phi t1) offset) check_both_instances T.
Proof.
  split.
  - intros (phi & psi0 & psi1 & E0 & E1).
    destruct (two_instances_of_term (substitute phi s) psi0 psi1) as (offset & _ & I).
    set (G := checking_environment (substitute phi s)
      (substitute phi t0) (substitute phi t1) offset).
    specialize (I G (pure_var 3) ltac:(apply type_assignment_var; reflexivity)).
    destruct I as [T0 T1]. rewrite E0 in T0. rewrite E1 in T1.
    exists phi, offset, (Var 0). unfold check_both_instances.
    eapply (type_assignment_app (s := Var 0)).
    + eapply (type_assignment_app (s := Var 0)).
      * apply type_assignment_var. reflexivity.
      * eapply type_assignment_app; [apply type_assignment_var; reflexivity|exact T0].
    + eapply type_assignment_app; [apply type_assignment_var; reflexivity|exact T1].
  - intros (phi & offset & T & D). unfold check_both_instances in D.
    destruct (application_premises _ _ _ _ D) as (U & V & F & D1).
    destruct (application_premises _ _ _ _ F) as (W & X & _ & D0).
    set (G := checking_environment (substitute phi s)
      (substitute phi t0) (substitute phi t1) offset).
    destruct (observer_checks_source G 1 3 _ _ offset _ eq_refl eq_refl D0) as [psi0 E0].
    destruct (observer_checks_source G 2 3 _ _ offset _ eq_refl eq_refl D1) as [psi1 E1].
    now exists phi, psi0, psi1.
Qed.

Lemma substitute_on_support f g t :
  (forall a, In a (term_support t) -> f a = g a) ->
  substitute f t = substitute g t.
Proof.
  induction t as [a|l IHl r IHr]; simpl; intro Agree.
  - apply Agree. now left.
  - rewrite IHl, IHr; try reflexivity; intros a InT;
      apply Agree, in_app_iff; auto.
Qed.

Definition source_index s t0 t1 :=
  fold_right (fun a b => Nat.max (S a) b) 0
    (term_support s ++ term_support t0 ++ term_support t1).

Definition uniform_arrow_instance s t0 t1 : term * term * term :=
  let x := source_index s t0 t1 in
  let y := S x in
  (arr (atom x) (atom x),
   arr (arr t0 (atom x)) (arr t0 (arr s (atom y))),
   arr (arr t1 (atom x)) (arr t1 (atom x))).

Lemma source_index_fresh s t0 t1 a :
  In a (term_support s ++ term_support t0 ++ term_support t1) ->
  a < source_index s t0 t1.
Proof.
  unfold source_index.
  induction (term_support s ++ term_support t0 ++ term_support t1)
    as [|b bs IH]; [contradiction|].
  change (b = a \/ In a bs -> a <
    Nat.max (S b) (fold_right (fun v n => Nat.max (S v) n) 0 bs)).
  intros [<-|InBs]; [lia|specialize (IH InBs); lia].
Qed.

Lemma uniform_arrow_instance_correct s t0 t1 :
  LU2SemiU (s, t0, t1) <-> LU2SemiU (uniform_arrow_instance s t0 t1).
Proof.
  unfold uniform_arrow_instance. cbn zeta.
  set (x := source_index s t0 t1).
  split.
  - intros (f & g0 & g1 & E0 & E1).
    destruct (list_upper_bound (term_support (substitute f s))) as [z Fresh].
    set (X := arr (substitute f s) (atom z)).
    set (f' := fun a => if x =? a then X else if S x =? a then atom z else f a).
    set (extend := fun (g : valuation) a => if z =? a then X else g a).
    assert (F : forall t, incl (term_support t)
      (term_support s ++ term_support t0 ++ term_support t1) ->
      substitute f' t = substitute f t).
    { intros t Included. apply substitute_on_support. intros a InT.
      pose proof (source_index_fresh s t0 t1 a (Included _ InT)) as H.
      fold x in H. unfold f'.
      destruct (Nat.eqb_spec x a), (Nat.eqb_spec (S x) a); try lia; reflexivity. }
    assert (Fs : substitute f' s = substitute f s).
    { apply F. intros a InS. apply in_app_iff. now left. }
    assert (F0 : substitute f' t0 = substitute f t0).
    { apply F. intros a InT. apply in_app_iff. right. apply in_app_iff. now left. }
    assert (F1 : substitute f' t1 = substitute f t1).
    { apply F. intros a InT. apply in_app_iff. right. apply in_app_iff. now right. }
    assert (Fx : f' x = X) by (unfold f'; now rewrite Nat.eqb_refl).
    assert (Fy : f' (S x) = atom z).
    { unfold f'. destruct (Nat.eqb_spec x (S x)); [lia|now rewrite Nat.eqb_refl]. }
    assert (G : forall g, substitute (extend g) X = arr (substitute g (substitute f s)) X).
    { intro g. unfold X at 1. simpl. unfold extend at 2. rewrite Nat.eqb_refl.
      f_equal. apply substitute_on_support. intros a InA. specialize (Fresh a InA).
      unfold extend. destruct (Nat.eqb_spec z a); [lia|reflexivity]. }
    exists f', (extend g0), (extend g1). cbn [substitute].
    rewrite Fs, F0, F1, Fx, Fy, !G, E0, E1. now unfold X.
  - intros (f & g0 & g1 & E0 & E1). cbn [substitute] in E0, E1.
    injection E0 as E0a E0b.
    assert (F : f x = arr (substitute f s) (f (S x))) by congruence.
    injection E1 as E1a E1b.
    rewrite F in E0a, E1a. cbn [substitute] in E0a, E1a.
    exists f, g0, g1. split; congruence.
Qed.

Theorem reduction : LU2SemiU ⪯ SysF_TYP.
