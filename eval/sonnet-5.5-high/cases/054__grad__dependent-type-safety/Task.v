From Stdlib Require Import Lists.List.
From Stdlib Require Import Lia.

Require Import ssreflect.

Require Import Coq.Classes.EquivDec.

Require Import Metalib.Metatheory.

Require Import Coq.Structures.Orders.

Require Import Stdlib.Init.Sumbool.

Require Import Coq.Program.Equality.

Require Import Coq.Classes.RelationClasses.

Require Import dqtt_ott.

Require Export beta.

(* ===== LN ===== *)

(** Locally-nameless lemmas.  NOTE: [open_tm_wrt_tm_rec] decrements indices above k. *)


Fixpoint lnh_dg (n:nat) (t:tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_letunitB a b B => lnh_dg n a /\ lnh_dg n b /\ lnh_dg n B
  | a_Pi q A B => lnh_dg n A /\ lnh_dg (S n) B
  | a_Lam q A a => lnh_dg n A /\ lnh_dg (S n) a
  | a_App a b => lnh_dg n a /\ lnh_dg n b
  | a_Box q A => lnh_dg n A
  | a_LetBoxB a b B => lnh_dg n a /\ lnh_dg (S n) b /\ lnh_dg n B
  | a_Type => True
  | a_Var_b m => m < n
  | a_Var_f x => True
  | a_box q a => lnh_dg n a
  | a_Let a b => lnh_dg n a /\ lnh_dg (S n) b
  | a_Sum A1 A2 => lnh_dg n A1 /\ lnh_dg n A2
  | a_Inj1 a => lnh_dg n a
  | a_Inj2 a => lnh_dg n a
  | a_Case q a b1 b2 B => lnh_dg n a /\ lnh_dg n b1 /\ lnh_dg n b2 /\ lnh_dg n B
  | a_Sigma q A B => lnh_dg n A /\ lnh_dg (S n) B
  | a_Tensor a b => lnh_dg n a /\ lnh_dg n b
  | a_Spread a b B => lnh_dg n a /\ lnh_dg (S n) b /\ lnh_dg n B
  end.

Fixpoint lnh_size (t:tm) : nat :=
  match t with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_letunitB a b B => S (lnh_size a + lnh_size b + lnh_size B)
  | a_Pi q A B => S (lnh_size A + lnh_size B)
  | a_Lam q A a => S (lnh_size A + lnh_size a)
  | a_App a b => S (lnh_size a + lnh_size b)
  | a_Box q A => S (lnh_size A)
  | a_LetBoxB a b B => S (lnh_size a + lnh_size b + lnh_size B)
  | a_Type => 1
  | a_Var_b m => 1
  | a_Var_f x => 1
  | a_box q a => S (lnh_size a)
  | a_Let a b => S (lnh_size a + lnh_size b)
  | a_Sum A1 A2 => S (lnh_size A1 + lnh_size A2)
  | a_Inj1 a => S (lnh_size a)
  | a_Inj2 a => S (lnh_size a)
  | a_Case q a b1 b2 B => S (lnh_size a + lnh_size b1 + lnh_size b2 + lnh_size B)
  | a_Sigma q A B => S (lnh_size A + lnh_size B)
  | a_Tensor a b => S (lnh_size a + lnh_size b)
  | a_Spread a b B => S (lnh_size a + lnh_size b + lnh_size B)
  end.

Ltac lnh_destr := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac lnh_varcase :=
  match goal with
  | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  end.


Ltac lnh_eqvar :=
  match goal with
  | |- context [match ?c with left _ => _ | right _ => _ end] => destruct c
  end.

Arguments lt_eq_lt_dec : simpl never.
Arguments lt_ge_dec : simpl never.
Lemma lnh_dg_mono : forall t n m, n <= m -> lnh_dg n t -> lnh_dg m t.
Proof.
  intros t; induction t; intros dn dm Hnm H; simpl in *; lnh_destr; repeat split;
    first [exact I | lia | eauto using le_n_S].
Qed.

Lemma lnh_dg_open_inv : forall t j n u, j <= n -> lnh_dg n (open_tm_wrt_tm_rec j u t) -> lnh_dg (S n) t.
Proof.
  intros t; induction t; intros dj dn du Hj H; simpl in *; lnh_destr;
    try (repeat lnh_varcase; simpl in *; lia);
    repeat split; first [exact I | lia | eauto using le_n_S].
Qed.

Lemma lnh_dg_open : forall t j n u, j <= n -> lnh_dg (S n) t -> lnh_dg n u ->
  lnh_dg n (open_tm_wrt_tm_rec j u t).
Proof.
  intros t; induction t; intros dj dn du Hj H Hu; simpl in *; lnh_destr;
    try (repeat lnh_varcase; simpl in *; try lia; assumption);
    repeat split; first [exact I | lia | eauto using le_n_S, lnh_dg_mono].
Qed.

Lemma lnh_body_dg : forall B,
  (forall x, lnh_dg 0 (open_tm_wrt_tm B (a_Var_f x))) -> lnh_dg 1 B.
Proof.
  intros B H. destruct (atom_fresh empty) as [z _].
  eapply lnh_dg_open_inv with (j := 0) (u := a_Var_f z); [lia|]. apply H.
Qed.

Lemma lnh_lc_dg : forall t, lc_tm t -> lnh_dg 0 t.
Proof.
  intros t H; induction H; simpl; repeat split; auto using lnh_body_dg.
Qed.

Lemma lnh_size_open : forall t j x, lnh_size (open_tm_wrt_tm_rec j (a_Var_f x) t) = lnh_size t.
Proof.
  intros t; induction t; intros dj dx; simpl; try (repeat lnh_varcase; simpl; reflexivity);
    repeat match goal with H : forall j x, _ |- _ => rewrite H end; reflexivity.
Qed.

Lemma lnh_dg_lc_aux : forall s t, lnh_size t < s -> lnh_dg 0 t -> lc_tm t.
Proof.
  induction s as [|s IHs]; intros t Hs H; [lia|].
  destruct t; simpl in *; lnh_destr;
    try (constructor; fail);
    try (exfalso; lia);
    constructor;
    repeat match goal with
    | |- lc_tm ?r => apply (IHs r); [simpl in *; lia | assumption]
    | |- forall x, lc_tm (open_tm_wrt_tm ?r (a_Var_f x)) =>
        intros ?x; apply (IHs _);
        [ unfold open_tm_wrt_tm; rewrite lnh_size_open; simpl in *; lia
        | apply lnh_dg_open; [lia | assumption | exact I] ]
    end.
Qed.

Lemma lnh_dg_lc : forall t, lnh_dg 0 t -> lc_tm t.
Proof. intros t H. apply (lnh_dg_lc_aux (S (lnh_size t))); auto. Qed.

Lemma lnh_open_rec_dg : forall t u k j, lnh_dg k t -> k <= j -> open_tm_wrt_tm_rec j u t = t.
Proof.
  intros t u; induction t; intros dk dj H Hj; simpl in *; lnh_destr;
    try (repeat lnh_varcase; first [reflexivity | exfalso; lia]; fail);
    f_equal; eauto using le_n_S.
Qed.

Lemma lnh_open_rec_lc : forall u s k, lc_tm u -> open_tm_wrt_tm_rec k s u = u.
Proof.
  intros u s k H. apply lnh_lc_dg in H. eapply lnh_open_rec_dg; [exact H | lia].
Qed.

Lemma lnh_dg_subst : forall t n u x, lnh_dg n t -> lnh_dg n u -> lnh_dg n (subst_tm_tm u x t).
Proof.
  intros t; induction t; intros dn du dx H Hu; simpl in *; lnh_destr;
    try (lnh_eqvar; simpl; first [exact I | assumption]; fail);
    repeat split; first [exact I | eauto using lnh_dg_mono, le_n_S ].
Qed.

Lemma lnh_open_subst : forall B t u x k, lc_tm u ->
  subst_tm_tm u x (open_tm_wrt_tm_rec k t B) = open_tm_wrt_tm_rec k (subst_tm_tm u x t) (subst_tm_tm u x B).
Proof.
  intros B t u x; induction B; intros dk Hu; simpl;
    try (repeat lnh_varcase; simpl; reflexivity; fail);
    try (lnh_eqvar; [rewrite (lnh_open_rec_lc _ _ _ Hu); reflexivity | simpl; reflexivity]; fail);
    f_equal; eauto.
Qed.

Lemma lnh_subst_var_ne : forall u x y, y <> x -> subst_tm_tm u x (a_Var_f y) = a_Var_f y.
Proof. intros u x y H. simpl. destruct (eq_var y x); [congruence | reflexivity]. Qed.

Lemma lnh_subst_intro : forall B u x k, x `notin` fv_tm_tm B ->
  open_tm_wrt_tm_rec k u B = subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) B).
Proof.
  intros B u x; induction B; intros dk H; simpl in *; destruct_notin;
    try (repeat lnh_varcase; simpl; try reflexivity; try (lnh_eqvar; [reflexivity | congruence]); fail);
    try (lnh_eqvar; [exfalso; subst; fsetdec | reflexivity]; fail);
    f_equal; eauto.
Qed.

Lemma lnh_subst_fresh : forall t u x, x `notin` fv_tm_tm t -> subst_tm_tm u x t = t.
Proof.
  intros t u x; induction t; intros H; simpl in *; destruct_notin;
    try reflexivity;
    try (lnh_eqvar; [exfalso; subst; fsetdec | reflexivity]; fail);
    f_equal; eauto.
Qed.

Lemma lnh_close_fresh : forall t n y, lnh_dg n t -> y `notin` fv_tm_tm t -> close_tm_wrt_tm_rec n y t = t.
Proof.
  intros t; induction t; intros dn y Hd H; simpl in *; lnh_destr; destruct_notin;
    try reflexivity;
    try (lnh_eqvar; first [reflexivity | (exfalso; lia) | (exfalso; unfold equiv in *; subst; fsetdec)]; fail);
    f_equal; eauto using le_n_S.
Qed.

Lemma lnh_subst_close : forall t u xx y n, lc_tm u -> y `notin` fv_tm_tm u -> y <> xx ->
  subst_tm_tm u xx (close_tm_wrt_tm_rec n y t) = close_tm_wrt_tm_rec n y (subst_tm_tm u xx t).
Proof.
  intros t u xx y; induction t; intros dn Hlc Hy Hne; simpl;
    try (destruct (lt_ge_dec _ _); reflexivity);
    try (f_equal; eauto; fail);
    try reflexivity.
  destruct (eq_var x xx) as [e|ne].
  - rewrite e. rewrite (lnh_close_fresh u dn y (lnh_dg_mono u 0 dn (le_0_n dn) (lnh_lc_dg u Hlc)) Hy).
    repeat (lnh_eqvar; simpl);
    first [reflexivity | (unfold equiv, complement in *; congruence)].
  - repeat (lnh_eqvar; simpl);
    first [reflexivity | (unfold equiv, complement in *; congruence)].
Qed.

Lemma lnh_open_close : forall t n y u,
  open_tm_wrt_tm_rec n u (close_tm_wrt_tm_rec n y t) = subst_tm_tm u y t.
Proof.
  intros t; induction t; intros dn y u; simpl;
    try (f_equal; eauto; fail);
    try reflexivity.
  - destruct (lt_ge_dec n dn); simpl; repeat lnh_varcase; first [reflexivity | (f_equal; lia) | (exfalso; lia)].
  - destruct (y == x) as [e|ne]; simpl.
    + repeat lnh_varcase; try (exfalso; lia). destruct (eq_var x y); [reflexivity | unfold equiv in e; congruence].
    + destruct (eq_var x y); [unfold equiv in ne; congruence | reflexivity].
Qed.

Ltac lnh_fv_ih dk :=
  repeat match goal with
  | H : forall k : nat, _ |- _ =>
      let H1 := fresh "IHk" in let H2 := fresh "IHk" in
      pose proof (H dk) as H1; pose proof (H (S dk)) as H2; clear H
  end.

Lemma lnh_fv_open_upper : forall B u k, fv_tm_tm (open_tm_wrt_tm_rec k u B) [<=] fv_tm_tm B `union` fv_tm_tm u.
Proof.
  intros B u; induction B; intros dk; simpl; lnh_fv_ih dk;
    try (repeat lnh_varcase; simpl; fsetdec; fail);
    fsetdec.
Qed.

Lemma lnh_fv_open_lower : forall B u k, fv_tm_tm B [<=] fv_tm_tm (open_tm_wrt_tm_rec k u B).
Proof.
  intros B u; induction B; intros dk; simpl; lnh_fv_ih dk;
    try (repeat lnh_varcase; simpl; fsetdec; fail);
    fsetdec.
Qed.

Lemma lnh_fv_subst_upper : forall t u (xx:atom),
  fv_tm_tm (subst_tm_tm u xx t) [<=] fv_tm_tm u `union` AtomSetImpl.remove xx (fv_tm_tm t).
Proof.
  intros t u xx; induction t; simpl;
    try (lnh_eqvar; simpl; first [(unfold equiv in *; subst; fsetdec) | fsetdec]; fail);
    fsetdec.
Qed.

Lemma lnh_fv_close : forall t n (y:atom), fv_tm_tm (close_tm_wrt_tm_rec n y t) [<=] AtomSetImpl.remove y (fv_tm_tm t).
Proof.
  intros t; induction t; intros dn y; simpl;
    try (lnh_eqvar; simpl; first [(unfold equiv in *; subst; fsetdec) | fsetdec]; fail);
    repeat match goal with H : forall n y, _ |- _ => let H1 := fresh in let H2 := fresh in pose proof (H dn y) as H1; pose proof (H (S dn) y) as H2; clear H end;
    fsetdec.
Qed.
Lemma ln_lc_body_of_cofinite : forall (B:tm) (L:vars),
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros B L H y. destruct (atom_fresh L) as [x Hx].
  pose proof (lnh_dg_open_inv B 0 0 (a_Var_f x) (le_n 0) (lnh_lc_dg _ (H x Hx))) as H1.
  apply lnh_dg_lc. unfold open_tm_wrt_tm.
  apply lnh_dg_open; [lia | exact H1 | exact I].
Qed.

Lemma ln_lc_open : forall B u,
  (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof.
  intros B u H Hu.
  pose proof (lnh_body_dg B (fun y => lnh_lc_dg _ (H y))) as H1.
  apply lnh_dg_lc. unfold open_tm_wrt_tm.
  apply lnh_dg_open; [lia | exact H1 | apply lnh_lc_dg; exact Hu].
Qed.

Lemma ln_subst_lc : forall t u x, lc_tm t -> lc_tm u -> lc_tm (subst_tm_tm u x t).
Proof.
  intros t u x Ht Hu. apply lnh_dg_lc. apply lnh_dg_subst; apply lnh_lc_dg; assumption.
Qed.

Lemma ln_open_subst : forall B t u x, lc_tm u ->
  subst_tm_tm u x (open_tm_wrt_tm B t) = open_tm_wrt_tm (subst_tm_tm u x B) (subst_tm_tm u x t).
Proof.
  intros B t u x Hu. unfold open_tm_wrt_tm. apply lnh_open_subst. exact Hu.
Qed.

Lemma ln_open_subst_var : forall B u x y, lc_tm u -> y <> x ->
  subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y)) = open_tm_wrt_tm (subst_tm_tm u x B) (a_Var_f y).
Proof.
  intros B u x y Hu Hne.
  rewrite (ln_open_subst B (a_Var_f y) u x Hu). rewrite (lnh_subst_var_ne u x y Hne). reflexivity.
Qed.

Lemma ln_subst_intro : forall B u x, x `notin` fv_tm_tm B ->
  open_tm_wrt_tm B u = subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f x)).
Proof.
  intros B u x H. unfold open_tm_wrt_tm. apply lnh_subst_intro. exact H.
Qed.

Lemma ln_subst_fresh : forall t u x, x `notin` fv_tm_tm t -> subst_tm_tm u x t = t.
Proof. exact lnh_subst_fresh. Qed.

Lemma ln_subst_close : forall t u x y, lc_tm u -> y `notin` fv_tm_tm u -> y <> x ->
  subst_tm_tm u x (close_tm_wrt_tm y t) = close_tm_wrt_tm y (subst_tm_tm u x t).
Proof.
  intros t u x y Hu Hy Hne. unfold close_tm_wrt_tm. apply lnh_subst_close; assumption.
Qed.

Lemma ln_open_close : forall t u y, lc_tm t -> lc_tm u ->
  open_tm_wrt_tm (close_tm_wrt_tm y t) u = subst_tm_tm u y t.
Proof.
  intros t u y _ _. unfold open_tm_wrt_tm, close_tm_wrt_tm. apply lnh_open_close.
Qed.

Lemma ln_lc_close_body : forall t y, lc_tm t ->
  forall z, lc_tm (open_tm_wrt_tm (close_tm_wrt_tm y t) (a_Var_f z)).
Proof.
  intros t y Ht z. rewrite (ln_open_close t (a_Var_f z) y Ht (lc_a_Var_f z)).
  apply ln_subst_lc; [exact Ht | apply lc_a_Var_f].
Qed.

Lemma ln_fv_open_upper : forall B u, fv_tm_tm (open_tm_wrt_tm B u) [<=] fv_tm_tm B `union` fv_tm_tm u.
Proof. intros B u. unfold open_tm_wrt_tm. apply lnh_fv_open_upper. Qed.

Lemma ln_fv_open_lower : forall B u, fv_tm_tm B [<=] fv_tm_tm (open_tm_wrt_tm B u).
Proof. intros B u. unfold open_tm_wrt_tm. apply lnh_fv_open_lower. Qed.

Lemma ln_fv_subst_upper : forall t u x,
  fv_tm_tm (subst_tm_tm u x t) [<=] fv_tm_tm u `union` AtomSetImpl.remove x (fv_tm_tm t).
Proof. intros t u x. apply lnh_fv_subst_upper. Qed.

Lemma ln_fv_close : forall t y, fv_tm_tm (close_tm_wrt_tm y t) [<=] AtomSetImpl.remove y (fv_tm_tm t).
Proof. intros t y. unfold close_tm_wrt_tm. apply lnh_fv_close. Qed.

(* ===== Ctx ===== *)
Section CtxSection.
Implicit Types G H K Ga Gb Gc Ha Hb Gm : context.
Implicit Types E : D.

Definition strip (G : context) : D :=
  List.map (fun p : atom * (usage * sort) => (fst p, snd (snd p))) G.

Definition zeros (E : D) : context :=
  List.map (fun p : atom * sort => (fst p, (Irr, snd p))) E.

Definition subst_sort (b : tm) (x : atom) (s : sort) : sort :=
  match s with Tm A => Tm (subst_tm_tm b x A) end.

Definition substD (b : tm) (x : atom) (E : D) : D :=
  List.map (fun p : atom * sort => (fst p, subst_sort b x (snd p))) E.

Definition substG (b : tm) (x : atom) (G : context) : context :=
  List.map (fun p : atom * (usage * sort) => (fst p, (fst (snd p), subst_sort b x (snd (snd p))))) G.

(** [cF Gb q G] = G + q * Gb : the grade context after substituting a term of grade Gb for a variable of grade q *)
Definition cF (Gb : context) (q : usage) (G : context) : context :=
  ctx_plus G (ctx_mul q Gb).

(* ---- strip / structural ---- *)
Lemma strip_app : forall G1 G2, strip (G1 ++ G2) = strip G1 ++ strip G2.
Proof. intros. unfold strip. apply List.map_app. Qed.
Lemma strip_mul : forall q G, strip (ctx_mul q G) = strip G.
Proof. intros. unfold strip, ctx_mul. rewrite List.map_map. apply List.map_ext. intros [x [u s]]. reflexivity. Qed.
Lemma strip_plus : forall Ga Gb, strip Ga = strip Gb -> strip (ctx_plus Ga Gb) = strip Ga.
Proof.
  intros Ga. induction Ga as [|[x [u s]] Ga IH]; intros Gb H; destruct Gb as [|[y [v t]] Gb]; unfold strip in *; simpl in *; try reflexivity; try discriminate.
  inversion H; subst. f_equal. apply IH. assumption.
Qed.
Lemma strip_zeros : forall E, strip (zeros E) = E.
Proof.
  induction E as [|[x s] E IH]; unfold strip, zeros in *; simpl in *; [reflexivity|]. rewrite IH. reflexivity.
Qed.
Lemma strip_substG : forall b x G, strip (substG b x G) = substD b x (strip G).
Proof. intros. unfold strip, substG, substD. rewrite !List.map_map. apply List.map_ext. intros [x' [u s]]. reflexivity. Qed.
Lemma dom_substD : forall b x E, dom (substD b x E) = dom E.
Proof.
  intros b x E. induction E as [|[y s] E IH]; simpl; [reflexivity|]. unfold substD in *. simpl. rewrite IH. reflexivity.
Qed.
Lemma strip_cF : forall Gb q G, strip G = strip Gb -> strip (cF Gb q G) = strip G.
Proof.
  intros. unfold cF. apply strip_plus. rewrite strip_mul. assumption.
Qed.
Lemma strip_split : forall G E1 E2, strip G = E1 ++ E2 ->
  exists G1 G2, G = G1 ++ G2 /\ strip G1 = E1 /\ strip G2 = E2.
Proof.
  intros G. induction G as [|[x [u s]] G IH]; intros E1 E2 H.
  - destruct E1; unfold strip in H; simpl in H; [|discriminate]. subst.
    exists nil, nil. repeat split; reflexivity.
  - destruct E1 as [|e E1]; unfold strip in H; simpl in H.
    + exists nil, ((x,(u,s))::G). repeat split. unfold strip. simpl. rewrite H. reflexivity.
    + inversion H; subst. destruct (IH E1 E2 H2) as (G1 & G2 & EG & S1 & S2). subst G.
      exists ((x,(u,s))::G1), G2. split; [reflexivity|]. split; [|assumption]. unfold strip in *. simpl. rewrite S1. reflexivity.
Qed.
Lemma strip_mid : forall G E1 x s E2, strip G = E1 ++ (x ~ s) ++ E2 ->
  exists G1 u G3, G = G1 ++ (x ~ (u, s)) ++ G3 /\ strip G1 = E1 /\ strip G3 = E2.
Proof.
  intros G E1 x s E2 H. destruct (strip_split G E1 ((x ~ s) ++ E2) H) as (G1 & G2 & ? & ? & H2). subst.
  destruct G2 as [|[y [u t]] G3]; unfold strip in H2; simpl in H2; [discriminate|]. inversion H2; subst.
  exists G1, u, G3. repeat split; reflexivity.
Qed.
Lemma strip_nil : forall G, strip G = nil -> G = nil.
Proof. intros [|a G] H; [reflexivity | discriminate]. Qed.

(* ---- mul / plus on appended contexts ---- *)
Lemma mul_app : forall q G1 G2, ctx_mul q (G1 ++ G2) = ctx_mul q G1 ++ ctx_mul q G2.
Proof. intros. unfold ctx_mul. apply List.map_app. Qed.
Lemma mul_app_inv : forall q G G1 G2, ctx_mul q G = G1 ++ G2 ->
  exists H1 H2, G = H1 ++ H2 /\ G1 = ctx_mul q H1 /\ G2 = ctx_mul q H2.
Proof.
  intros q G. induction G as [|b G IH]; intros G1 G2 H.
  - simpl in H. symmetry in H. apply app_eq_nil in H as [? ?]. subst. exists nil, nil. repeat split; reflexivity.
  - destruct G1 as [|a G1].
    + simpl in H. exists nil, (b::G). repeat split; auto.
    + simpl in H. inversion H; subst. destruct (IH G1 G2 H2) as (H1 & H3 & ? & ? & ?). subst.
      exists (b::H1), H3. repeat split; simpl; auto.
Qed.
Lemma plus_app : forall Ga1 Ga2 Gb1 Gb2, strip Ga1 = strip Gb1 ->
  ctx_plus (Ga1 ++ Ga2) (Gb1 ++ Gb2) = ctx_plus Ga1 Gb1 ++ ctx_plus Ga2 Gb2.
Proof.
  intros Ga1. induction Ga1 as [|[x [u s]] Ga1 IH]; intros Ga2 Gb1 Gb2 H; destruct Gb1 as [|[y [v t]] Gb1]; unfold strip in *; simpl in *; try reflexivity; try discriminate.
  inversion H; subst. f_equal. apply IH. assumption.
Qed.
Lemma plus_app_inv : forall Ga Gb G1 G2, strip Ga = strip Gb -> ctx_plus Ga Gb = G1 ++ G2 ->
  exists Ga1 Ga2 Gb1 Gb2, Ga = Ga1 ++ Ga2 /\ Gb = Gb1 ++ Gb2 /\ strip Ga1 = strip Gb1 /\
    G1 = ctx_plus Ga1 Gb1 /\ G2 = ctx_plus Ga2 Gb2.
Proof.
  intros Ga. induction Ga as [|[x [u s]] Ga IH]; intros Gb G1 G2 H E.
  - assert (HG : strip Gb = nil) by (rewrite <- H; reflexivity). apply strip_nil in HG. subst Gb. simpl in E. symmetry in E. apply app_eq_nil in E as [? ?]. subst.
    exists nil, nil, nil, nil. repeat split; reflexivity.
  - destruct Gb as [|[y [v t]] Gb]; [discriminate|]. unfold strip in H. simpl in H. injection H as Hx Hs H3. subst y t.
    destruct G1 as [|c G1].
    + exists nil, ((x,(u,s))::Ga), nil, ((x,(v,s))::Gb). simpl in *. repeat split; auto.
    + simpl in E. injection E as Hc E'. subst c.
      destruct (IH Gb G1 G2 H3 E') as (Ga1 & Ga2 & Gb1 & Gb2 & ? & ? & ? & ? & ?). subst.
      exists ((x,(u,s))::Ga1), Ga2, ((x,(v,s))::Gb1), Gb2. repeat split; simpl; try reflexivity.
      * unfold strip in *. simpl. f_equal. assumption.
Qed.
Lemma ch_app_len : forall (A : Type) (l1 l2 l1' l2' : list A), length l1 = length l1' ->
  l1 ++ l2 = l1' ++ l2' -> l1 = l1' /\ l2 = l2'.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 l1' l2' L E; destruct l1' as [|b l1']; simpl in *; try discriminate.
  - auto.
  - injection L as L'. injection E as Ha E'. subst. destruct (IH l2 l1' l2' L' E') as [? ?]. subst. auto.
Qed.
Lemma plus_mid_inv : forall Ga Gb G1 x q s G3, strip Ga = strip Gb ->
  ctx_plus Ga Gb = G1 ++ (x ~ (q, s)) ++ G3 ->
  exists Ga1 qa Ga3 Gb1 qb Gb3, Ga = Ga1 ++ (x ~ (qa, s)) ++ Ga3 /\ Gb = Gb1 ++ (x ~ (qb, s)) ++ Gb3 /\
    strip Ga1 = strip Gb1 /\ strip Ga3 = strip Gb3 /\
    G1 = ctx_plus Ga1 Gb1 /\ q = qplus qa qb /\ G3 = ctx_plus Ga3 Gb3.
Proof.
  intros Ga Gb G1 x q s G3 H E.
  destruct (plus_app_inv Ga Gb G1 ((x ~ (q, s)) ++ G3) H E) as (Ga1 & Ga2 & Gb1 & Gb2 & ? & ? & S1 & ? & E2). subst.
  rewrite !strip_app in H. rewrite S1 in H. apply app_inv_head in H.
  destruct Ga2 as [|[y [u t]] Ga3]; destruct Gb2 as [|[y' [v t']] Gb3]; try (simpl in E2; discriminate E2); try (unfold strip in H; simpl in H; discriminate H).
  unfold strip in H. simpl in H. inversion H; subst. simpl in E2. inversion E2; subst.
  exists Ga1, u, Ga3, Gb1, v, Gb3. repeat split; auto.
Qed.
Lemma mul_mid_inv : forall r G G1 x q s G3, ctx_mul r G = G1 ++ (x ~ (q, s)) ++ G3 ->
  exists H1 u H3, G = H1 ++ (x ~ (u, s)) ++ H3 /\ G1 = ctx_mul r H1 /\ q = qmul r u /\ G3 = ctx_mul r H3.
Proof.
  intros r G G1 x q s G3 H.
  destruct (mul_app_inv r G G1 ((x ~ (q, s)) ++ G3) H) as (H1 & H2 & ? & ? & E2). subst.
  destruct H2 as [|[y [u t]] H3]; simpl in E2; [discriminate|]. inversion E2; subst.
  exists H1, u, H3. repeat split; auto.
Qed.

(* ---- algebra (all under equal-strip side conditions) ---- *)
Lemma ctx_plus_comm : forall Ga Gb, strip Ga = strip Gb -> ctx_plus Ga Gb = ctx_plus Gb Ga.
Proof.
  intros Ga. induction Ga as [|[x [u s]] Ga IH]; intros Gb H; destruct Gb as [|[y [v t]] Gb]; unfold strip in *; simpl in *; try reflexivity; try discriminate.
  inversion H; subst. rewrite (qplus_comm u v). f_equal. apply IH. assumption.
Qed.
Lemma ctx_plus_assoc : forall Ga Gb Gc, strip Ga = strip Gb -> strip Gb = strip Gc ->
  ctx_plus Ga (ctx_plus Gb Gc) = ctx_plus (ctx_plus Ga Gb) Gc.
Proof.
  intros Ga. induction Ga as [|[x [u s]] Ga IH]; intros Gb Gc H1 H2; destruct Gb as [|[y [v t]] Gb]; destruct Gc as [|[z [w r]] Gc]; unfold strip in *; simpl in *; try reflexivity; try discriminate.
  inversion H1; inversion H2; subst. rewrite qplus_assoc. f_equal. apply IH; assumption.
Qed.
Lemma ctx_mul_1 : forall G, ctx_mul Lin G = G.
Proof.
  induction G as [|[x [u s]] G IH]; simpl; [reflexivity|]. rewrite qmul_1_l. f_equal. exact IH.
Qed.
Lemma ctx_mul_mul : forall p q G, ctx_mul p (ctx_mul q G) = ctx_mul (qmul p q) G.
Proof.
  intros p q G. induction G as [|[x [u s]] G IH]; simpl; [reflexivity|]. rewrite qmul_assoc. f_equal. exact IH.
Qed.
Lemma ctx_mul_plus : forall q Ga Gb, strip Ga = strip Gb ->
  ctx_mul q (ctx_plus Ga Gb) = ctx_plus (ctx_mul q Ga) (ctx_mul q Gb).
Proof.
  intros q Ga. induction Ga as [|[x [u s]] Ga IH]; intros Gb H; destruct Gb as [|[y [v t]] Gb]; unfold strip in *; simpl in *; try reflexivity; try discriminate.
  inversion H; subst. rewrite distr_r. f_equal. apply IH. assumption.
Qed.
Lemma ctx_mul_plus_l : forall p q G, ctx_mul (qplus p q) G = ctx_plus (ctx_mul p G) (ctx_mul q G).
Proof.
  intros p q G. induction G as [|[x [u s]] G IH]; simpl; [reflexivity|]. rewrite distr_l. f_equal. exact IH.
Qed.
Lemma ctx_mul_0 : forall G, ctx_mul Irr G = zeros (strip G).
Proof.
  induction G as [|[x [u s]] G IH]; unfold strip, zeros in *; simpl in *; [reflexivity|]. rewrite qmul_0_l. f_equal. exact IH.
Qed.
Lemma ctx_plus_zeros_l : forall G, ctx_plus (zeros (strip G)) G = G.
Proof.
  induction G as [|[x [u s]] G IH]; unfold strip, zeros in *; simpl in *; [reflexivity|]. rewrite qplus_0_l. f_equal. exact IH.
Qed.
Lemma ctx_plus_zeros_r : forall G, ctx_plus G (zeros (strip G)) = G.
Proof.
  induction G as [|[x [u s]] G IH]; unfold strip, zeros in *; simpl in *; [reflexivity|]. rewrite qplus_comm qplus_0_l. f_equal. exact IH.
Qed.

Lemma cF_zero : forall Gb G, strip G = strip Gb -> cF Gb Irr G = G.
Proof.
  intros. unfold cF. rewrite ctx_mul_0 -H. apply ctx_plus_zeros_r.
Qed.
Lemma cF_var : forall Gb G, strip G = strip Gb -> cF Gb Lin (ctx_mul Irr G) = Gb.
Proof.
  intros. unfold cF. rewrite ctx_mul_1 ctx_mul_0 H. apply ctx_plus_zeros_l.
Qed.
Lemma ch_q4 : forall a b c d, qplus (qplus a b) (qplus c d) = qplus (qplus a c) (qplus b d).
Proof.
  intros. rewrite <- qplus_assoc. rewrite (qplus_assoc b c d). rewrite (qplus_comm b c).
  rewrite <- (qplus_assoc c b d). rewrite qplus_assoc. reflexivity.
Qed.
Lemma cF_plus : forall Gc qa qb Ga Gb, strip Ga = strip Gb -> strip Ga = strip Gc ->
  ctx_plus (cF Gc qa Ga) (cF Gc qb Gb) = cF Gc (qplus qa qb) (ctx_plus Ga Gb).
Proof.
  intros Gc qa qb Ga. unfold cF. revert Gc.
  induction Ga as [|[x [u s]] Ga IH]; intros Gc Gb H1 H2; destruct Gb as [|[y [v t]] Gb]; destruct Gc as [|[z [w r]] Gc]; unfold strip in *; simpl in *; try reflexivity; try discriminate.
  inversion H1; inversion H2; subst. f_equal.
  - f_equal. f_equal. rewrite distr_l. apply ch_q4.
  - apply IH; assumption.
Qed.
Lemma cF_mul : forall Gc r q G, strip G = strip Gc ->
  ctx_mul r (cF Gc q G) = cF Gc (qmul r q) (ctx_mul r G).
Proof.
  intros. unfold cF. rewrite ctx_mul_plus; [rewrite strip_mul; assumption|rewrite ctx_mul_mul; reflexivity].
Qed.

(* ---- ctx_sub ---- *)
Definition ch_R (p q : atom * (usage * sort)) : Prop := is_true (qleb (fst (snd p)) (fst (snd q))).

Lemma ch_sub_char : forall E G H, ctx_sub E G H <->
  uniq E /\ strip G = E /\ strip H = E /\ Forall2 ch_R G H.
Proof.
  intros E G H. split.
  - intros HS. induction HS as [|D x a G1 q1 G2 q2 Hq HS IH N].
    + repeat split; constructor.
    + destruct IH as (U & S1 & S2 & F). repeat split.
      * apply uniq_push; assumption.
      * unfold strip in *. simpl. f_equal. exact S1.
      * unfold strip in *. simpl. f_equal. exact S2.
      * constructor; [exact Hq | exact F].
  - intros (U & S1 & S2 & F). revert E H U S1 S2 F.
    induction G as [|[x [u s]] G IH]; intros E H U S1 S2 F.
    + inversion F; subst. unfold strip. simpl. constructor.
    + destruct H as [|[y [v t]] H]; [inversion F|]. inversion F as [|a b la lb R F' Ea Eb]. unfold strip in S1, S2. simpl in S1, S2. subst E.
      injection S2 as Hy Ht S2'. subst y t.
      inversion U as [|x' a' E' U' N' Ex].
      apply CS_ConsTm; [exact R | apply IH; auto | exact N'].
Qed.

Lemma ch_F2_plus : forall Ga Ha Gb Hb, Forall2 ch_R Ga Ha -> Forall2 ch_R Gb Hb ->
  Forall2 ch_R (ctx_plus Ga Gb) (ctx_plus Ha Hb).
Proof.
  intros Ga Ha Gb Hb F1. revert Gb Hb. induction F1 as [|[x [u s]] [y [v t]] Ga Ha R F1 IH]; intros Gb Hb F2.
  - destruct Gb; destruct Hb; simpl; constructor.
  - inversion F2 as [|[x' [u' s']] [y' [v' t']] Gb' Hb' R' F2' Ea Eb].
    + simpl. constructor.
    + simpl. constructor; [|apply IH; assumption].
      unfold ch_R in *. simpl in *.
      eapply qleb_trans; [apply po_semiring1; exact R|]. rewrite (qplus_comm v u') (qplus_comm v v'). apply po_semiring1. assumption.
Qed.

Lemma ch_uniq_substD : forall b x E, uniq E -> uniq (substD b x E).
Proof.
  intros b x E U. induction U as [|y a E U IH N]; unfold substD in *; simpl.
  - constructor.
  - apply uniq_push; [exact IH|]. fold (substD b x E). rewrite dom_substD. assumption.
Qed.

Lemma ctx_sub_strip : forall E G H, ctx_sub E G H -> strip G = E /\ strip H = E /\ uniq E.
Proof.
  intros E G H HS. apply ch_sub_char in HS as (? & ? & ? & ?). auto.
Qed.
Lemma ctx_sub_refl : forall E G, strip G = E -> uniq E -> ctx_sub E G G.
Proof.
  intros E G H U. apply ch_sub_char. repeat split; auto.
  clear. induction G as [|a G IH]; constructor; [apply qleb_refl | exact IH].
Qed.
Lemma ctx_sub_trans : forall E G H K, ctx_sub E G H -> ctx_sub E H K -> ctx_sub E G K.
Proof.
  intros E G H K H1 H2. apply ch_sub_char in H1 as (U & S1 & S2 & F1). apply ch_sub_char in H2 as (_ & _ & S3 & F2).
  apply ch_sub_char. repeat split; auto. clear S1 S2 S3 U . revert K F2. induction F1; intros K F2; inversion F2; subst; constructor.
  - unfold ch_R in *. eapply qleb_trans; eassumption.
  - eapply IHF1. assumption.
Qed.
Lemma ctx_sub_mul : forall E q G H, ctx_sub E G H -> ctx_sub E (ctx_mul q G) (ctx_mul q H).
Proof.
  intros E q G H HS. apply ch_sub_char in HS as (U & S1 & S2 & F). apply ch_sub_char.
  rewrite !strip_mul. repeat split; auto. clear S1 S2 U.
  induction F as [|[x [u s]] [y [v t]] G H R F IH]; simpl.
  - apply Forall2_nil.
  - apply Forall2_cons; [|exact IH].
  unfold ch_R in *. simpl in *. apply po_semiring3. assumption.
Qed.
Lemma ctx_sub_plus : forall E Ga Gb Ha Hb, ctx_sub E Ga Ha -> ctx_sub E Gb Hb ->
  ctx_sub E (ctx_plus Ga Gb) (ctx_plus Ha Hb).
Proof.
  intros E Ga Gb Ha Hb H1 H2.
  apply ch_sub_char in H1 as (U & S1 & S2 & F1). apply ch_sub_char in H2 as (_ & S3 & S4 & F2).
  apply ch_sub_char. repeat split; auto.
  - rewrite strip_plus; congruence.
  - rewrite strip_plus; congruence.
  - apply ch_F2_plus; assumption.
Qed.
Lemma ctx_sub_app : forall E1 E2 G1 G2 H, strip G1 = E1 -> ctx_sub (E1 ++ E2) (G1 ++ G2) H ->
  exists H1 H2, H = H1 ++ H2 /\ ctx_sub E1 G1 H1 /\ ctx_sub E2 G2 H2.
Proof.
  intros E1 E2 G1 G2 H S1 HS. apply ch_sub_char in HS as (U & S2 & S3 & F).
  destruct (Forall2_app_inv_l _ _ F) as (H1 & H2 & F1 & F2 & ?). subst H.
  rewrite strip_app in S3. rewrite strip_app in S2.
  assert (L : length (strip H1) = length E1).
  { rewrite <- S1. unfold strip. rewrite !length_map. symmetry. apply (Forall2_length F1). }
  destruct (ch_app_len _ _ _ _ _ L S3) as [? ?].
  rewrite S1 in S2. apply app_inv_head in S2.
  exists H1, H2. repeat split; auto.
  - apply ch_sub_char. repeat split; auto. eapply uniq_app_1; eassumption.
  - apply ch_sub_char. repeat split; auto. eapply uniq_app_2; eassumption.
Qed.
Lemma ctx_sub_app_intro : forall E1 E2 G1 G2 H1 H2, ctx_sub E1 G1 H1 -> ctx_sub E2 G2 H2 ->
  uniq (E1 ++ E2) -> ctx_sub (E1 ++ E2) (G1 ++ G2) (H1 ++ H2).
Proof.
  intros E1 E2 G1 G2 H1 H2 A B U. apply ch_sub_char in A as (_ & A1 & A2 & A3). apply ch_sub_char in B as (_ & B1 & B2 & B3).
  apply ch_sub_char. rewrite !strip_app. rewrite A1 A2 B1 B2. repeat split; auto. apply Forall2_app; assumption.
Qed.
Lemma ctx_sub_ins : forall E1 E2 G1 G2 H1 H2 z C,
  ctx_sub E1 G1 H1 -> ctx_sub E2 G2 H2 -> z `notin` dom (E1 ++ E2) -> uniq (E1 ++ E2) ->
  ctx_sub (E1 ++ (z ~ Tm C) ++ E2) (G1 ++ (z ~ (Irr, Tm C)) ++ G2) (H1 ++ (z ~ (Irr, Tm C)) ++ H2).
Proof.
  intros E1 E2 G1 G2 H1 H2 z C A B N U.
  apply ch_sub_char in A as (U1 & A1 & A2 & A3). apply ch_sub_char in B as (U2 & B1 & B2 & B3).
  apply ch_sub_char. rewrite !strip_app. rewrite A1 A2 B1 B2.
  rewrite dom_app in N.
  repeat split.
  - apply uniq_insert_mid; [assumption | fsetdec | fsetdec].
  - apply Forall2_app; [assumption|]. constructor; [|assumption]. unfold ch_R. simpl. apply qleb_refl.
Qed.
Lemma ctx_sub_mid : forall E1 x B E2 G H, strip G = E1 ++ (x ~ Tm B) ++ E2 ->
  ctx_sub (E1 ++ (x ~ Tm B) ++ E2) G H ->
  exists G1 q1 G3 H1 q2 H3, G = G1 ++ (x ~ (q1, Tm B)) ++ G3 /\ H = H1 ++ (x ~ (q2, Tm B)) ++ H3 /\
    ctx_sub E1 G1 H1 /\ is_true (qleb q1 q2) /\ ctx_sub E2 G3 H3.
Proof.
  intros E1 x B E2 G H S HS.
  destruct (strip_mid G E1 x (Tm B) E2 S) as (G1 & u & G3 & ? & T1 & T3). subst G.
  apply ch_sub_char in HS as (U & S2 & S3 & F).
  destruct (Forall2_app_inv_l _ _ F) as (H1 & H' & F1 & F2 & ?). subst H.
  inversion F2 as [|a b la lb R F3 Ea Eb]. subst H'.
  destruct b as [y [v t]]. rewrite strip_app in S3.
  change (strip ((y,(v,t))::lb)) with ((y,t)::strip lb) in S3.
  assert (L : length (strip H1) = length E1).
  { rewrite <- T1. unfold strip. rewrite !length_map. symmetry. apply (Forall2_length F1). }
  destruct (ch_app_len _ _ _ _ _ L S3) as [S4 S5].
  injection S5 as Hy Ht S6. subst y t.
  exists G1, u, G3, H1, v, lb. split; [reflexivity|]. split; [reflexivity|]. split; [|split; [exact R|]].
  - apply ch_sub_char. repeat split; auto. eapply uniq_app_1; eassumption.
  - apply ch_sub_char. repeat split; auto. eapply uniq_app_2; eapply uniq_app_2; eassumption.
Qed.
Lemma ctx_sub_substG : forall b x E G H, ctx_sub E G H -> ctx_sub (substD b x E) (substG b x G) (substG b x H).
Proof.
  intros b x E G H HS. apply ch_sub_char in HS as (U & S1 & S2 & F). apply ch_sub_char.
  rewrite !strip_substG S1 S2. repeat split; auto using ch_uniq_substD. clear S1 S2 U.
  induction F as [|[y [u s]] [y' [v t]] G H R F IH]; simpl; [constructor|constructor; [|exact IH]].
  unfold ch_R in *. simpl in *. assumption.
Qed.
Lemma ctx_sub_cF : forall E Gc q1 q2 G H, ctx_sub E G H -> is_true (qleb q1 q2) -> strip Gc = E ->
  ctx_sub E (cF Gc q1 G) (cF Gc q2 H).
Proof.
  intros E Gc q1 q2 G H HS Hq S. apply ch_sub_char in HS as (U & S1 & S2 & F). apply ch_sub_char.
  repeat split; auto.
  - rewrite strip_cF; congruence.
  - rewrite strip_cF; congruence.
  - unfold cF. apply ch_F2_plus; [assumption|]. clear S S1 S2 U F. induction Gc as [|[x [u s]] Gc IH]; simpl; [constructor|constructor; [|exact IH]].
    unfold ch_R. simpl. apply po_semiring2. assumption.
Qed.
Lemma ctx_sub_plus_comm_l : forall E Ga Gb, strip Ga = E -> strip Gb = E -> uniq E ->
  ctx_sub E (ctx_plus Ga Gb) (ctx_plus Gb Ga).
Proof.
  intros E Ga Gb S1 S2 U. assert (Hc : ctx_plus Gb Ga = ctx_plus Ga Gb) by (apply ctx_plus_comm; congruence). rewrite Hc. apply ctx_sub_refl; [|assumption].
  rewrite strip_plus; congruence.
Qed.
Lemma uniq_substD : forall b x E, uniq E -> uniq (substD b x E).
Proof. intros. apply ch_uniq_substD. assumption. Qed.
End CtxSection.

(* ===== Inv ===== *)


(** Basic invariants of typing *)

Lemma ih_strip_tail : forall x q A G E,
  strip ((x ~ (q, Tm A)) ++ G) = (x ~ Tm A) ++ E -> strip G = E.
Proof.
  intros x q A G E H. simpl in H. inversion H. reflexivity.
Qed.

Lemma typing_strip : forall E G a A, Typing E G a A -> strip G = E.
Proof.
  intros E G a A H.
  induction H as [ D G2 a A G1 H IH Hs |  | D x A G Fr H IH | D x A G1 a B G2 Fr H1 IH1 H2 IH2 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D G1 q A a B G2 H1 IH1 H2 IH2 | D G1 q G2 a b B A H1 IH1 H2 IH2 | D G1 a B A G2 H1 IH1 H2 IH2 Hb |  |  | L D G1 G2 a b r B B1 G3 H1 IH1 HB H2 IH2 H3 IH3 | D G q A H IH | D q G a A H IH | L D G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3 | D G1 G2 A1 A2 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | L D q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 HB1 HB2 H2 IH2 H3 IH3 H4 IH4 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3 | L D G1 G2 a b r A B q A1 A2 G3 HA H1 IH1 H2 IH2 H3 IH3 ] ; try reflexivity.
  - destruct (ctx_sub_strip _ _ _ Hs) as [? [? ?]]. assumption.
  - simpl. rewrite strip_mul. rewrite IH. reflexivity.
  - simpl. rewrite IH1. reflexivity.
  - destruct (atom_fresh L) as [x Fr].
    specialize (IH2 x Fr). apply ih_strip_tail in IH2.
    rewrite strip_plus; congruence.
  - destruct (atom_fresh L) as [x Fr].
    specialize (IH1 x Fr). apply ih_strip_tail in IH1. assumption.
  - rewrite strip_plus; rewrite ?strip_mul; congruence.
  - assumption.
  - rewrite strip_plus; congruence.
  - assumption.
  - rewrite strip_mul. assumption.
  - destruct (atom_fresh L) as [x Fr].
    specialize (IH2 x Fr). apply ih_strip_tail in IH2.
    rewrite strip_plus; congruence.
  - rewrite strip_plus; congruence.
  - assumption.
  - assumption.
  - rewrite strip_plus; rewrite ?strip_mul; congruence.
  - destruct (atom_fresh L) as [x Fr].
    specialize (IH2 x Fr). apply ih_strip_tail in IH2.
    rewrite strip_plus; congruence.
  - rewrite strip_plus; rewrite ?strip_mul; congruence.
  - destruct (atom_fresh L) as [x Fr].
    specialize (IH2 x Fr). destruct (atom_fresh (L \u {{x}})) as [y Fry].
    specialize (IH2 y Fry). apply ih_strip_tail in IH2.
    rewrite strip_plus; congruence.
Qed.

Lemma typing_uniq : forall E G a A, Typing E G a A -> uniq E.
Proof.
  intros E G a A H.
  induction H as [ D G2 a A G1 H IH Hs |  | D x A G Fr H IH | D x A G1 a B G2 Fr H1 IH1 H2 IH2 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D G1 q A a B G2 H1 IH1 H2 IH2 | D G1 q G2 a b B A H1 IH1 H2 IH2 | D G1 a B A G2 H1 IH1 H2 IH2 Hb |  |  | L D G1 G2 a b r B B1 G3 H1 IH1 HB H2 IH2 H3 IH3 | D G q A H IH | D q G a A H IH | L D G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3 | D G1 G2 A1 A2 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | L D q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 HB1 HB2 H2 IH2 H3 IH3 H4 IH4 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3 | L D G1 G2 a b r A B q A1 A2 G3 HA H1 IH1 H2 IH2 H3 IH3 ] ; try apply uniq_nil; try assumption.
  - apply uniq_push; assumption.
  - apply uniq_push; assumption.
Qed.

Lemma ih_fv_body : forall B D L (s : sort),
  (forall x, x `notin` L -> fv_tm_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] dom ((x ~ s) ++ D)) ->
  fv_tm_tm B [<=] dom D.
Proof.
  intros B D L s H.
  destruct (atom_fresh (L `union` fv_tm_tm B)) as [x Fr].
  assert (Fx : x `notin` L) by fsetdec.
  assert (Fb : x `notin` fv_tm_tm B) by fsetdec.
  specialize (H x Fx). simpl in H.
  pose proof (ln_fv_open_lower B (a_Var_f x)).
  fsetdec.
Qed.

Lemma typing_fv : forall E G a A, Typing E G a A ->
  fv_tm_tm a [<=] dom E /\ fv_tm_tm A [<=] dom E.
Proof.
  intros E G a A H.
  induction H as [ D G2 a A G1 H IH Hs |  | D x A G Fr H IH | D x A G1 a B G2 Fr H1 IH1 H2 IH2 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D G1 q A a B G2 H1 IH1 H2 IH2 | D G1 q G2 a b B A H1 IH1 H2 IH2 | D G1 a B A G2 H1 IH1 H2 IH2 Hb |  |  | L D G1 G2 a b r B B1 G3 H1 IH1 HB H2 IH2 H3 IH3 | D G q A H IH | D q G a A H IH | L D G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3 | D G1 G2 A1 A2 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | L D q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 HB1 HB2 H2 IH2 H3 IH3 H4 IH4 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3 | L D G1 G2 a b r A B q A1 A2 G3 HA H1 IH1 H2 IH2 H3 IH3 ] ; simpl in *.
  - assumption.
  - split; fsetdec.
  - destruct IH as [IHa IHb]. split; fsetdec.
  - destruct IH1 as [IHa IHb]. split; fsetdec.
  - (* pi *)
    pose proof (ih_fv_body B D L (Tm A) (fun x Fx => proj1 (IH2 x Fx))) as FB.
    destruct IH1 as [IHa _]. split; fsetdec.
  - (* lam *)
    pose proof (ih_fv_body a D L (Tm A) (fun x Fx => proj1 (IH1 x Fx))) as Fa.
    pose proof (ih_fv_body B D L (Tm A) (fun x Fx => proj2 (IH1 x Fx))) as FB.
    destruct IH2 as [IHa _]. split; fsetdec.
  - (* app *)
    pose proof (ln_fv_open_upper B b).
    destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - (* conv *)
    destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - split; fsetdec.
  - split; fsetdec.
  - (* UnitE *)
    pose proof (ih_fv_body B D L (Tm a_TyUnit) (fun x Fx => proj1 (IH3 x Fx))) as FB.
    pose proof (ln_fv_open_upper B a).
    destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - destruct IH as [? ?]. split; fsetdec.
  - destruct IH as [? ?]. split; fsetdec.
  - (* letbox *)
    pose proof (ih_fv_body b D L (Tm A) (fun x Fx => proj1 (IH2 x Fx))) as Fb.
    pose proof (ih_fv_body B D L (Tm (a_Box q A)) (fun x Fx => proj1 (IH3 x Fx))) as FB.
    pose proof (ln_fv_open_upper B a).
    destruct IH1 as [? ?]. split; fsetdec.
  - destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - (* case *)
    pose proof (ih_fv_body B D L (Tm (a_Sum A1 A2)) (fun x Fx => proj1 (IH4 x Fx))) as FB.
    pose proof (ln_fv_open_upper B a).
    destruct IH1 as [? ?]. destruct IH2 as [? ?]. destruct IH3 as [? ?].
    split; fsetdec.
  - (* Sigma *)
    pose proof (ih_fv_body B D L (Tm A) (fun x Fx => proj1 (IH2 x Fx))) as FB.
    destruct IH1 as [IHa _]. split; fsetdec.
  - (* Tensor *)
    pose proof (ih_fv_body B D L (Tm A) (fun x Fx => proj1 (IH3 x Fx))) as FB.
    destruct IH1 as [? ?]. destruct IH2 as [? ?]. split; fsetdec.
  - (* Spread *)
    assert (Fb : fv_tm_tm b [<=] dom D).
    { apply (ih_fv_body b D L (Tm A1)). intros x Fx.
      destruct (atom_fresh (L `union` {{x}})) as [y Fy].
      exact (proj1 (IH2 x Fx y Fy)). }
    pose proof (ih_fv_body B D L (Tm A) (fun x Fx => proj1 (IH3 x Fx))) as FB.
    pose proof (ln_fv_open_upper B a).
    destruct IH1 as [? ?]. split; fsetdec.
Qed.

Lemma ih_lc_pi : forall q A B, lc_tm (a_Pi q A B) -> forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; auto. Qed.

Lemma ih_lc_pi_A : forall q A B, lc_tm (a_Pi q A B) -> lc_tm A.
Proof. intros. inversion H; auto. Qed.

Lemma typing_lc : forall E G a A, Typing E G a A -> lc_tm a /\ lc_tm A.
Proof.
  intros E G a A H.
  induction H as [ D G2 a A G1 H IH Hs |  | D x A G Fr H IH | D x A G1 a B G2 Fr H1 IH1 H2 IH2 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D G1 q A a B G2 H1 IH1 H2 IH2 | D G1 q G2 a b B A H1 IH1 H2 IH2 | D G1 a B A G2 H1 IH1 H2 IH2 Hb |  |  | L D G1 G2 a b r B B1 G3 H1 IH1 HB H2 IH2 H3 IH3 | D G q A H IH | D q G a A H IH | L D G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3 | D G1 G2 A1 A2 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | L D q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 HB1 HB2 H2 IH2 H3 IH3 H4 IH4 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3 | L D G1 G2 a b r A B q A1 A2 G3 HA H1 IH1 H2 IH2 H3 IH3 ] .
  - assumption.
  - split; constructor.
  - split; [apply lc_a_Var_f | exact (proj1 IH)].
  - exact IH1.
  - (* pi *)
    split; [|constructor].
    constructor; [exact (proj1 IH1) | exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH2 x Fx)))].
  - (* lam *)
    split; constructor; try exact (proj1 IH2);
    [exact (ln_lc_body_of_cofinite a L (fun x Fx => proj1 (IH1 x Fx)))
    | exact (ln_lc_body_of_cofinite B L (fun x Fx => proj2 (IH1 x Fx)))].
  - (* app *)
    split.
    + constructor; [exact (proj1 IH1) | exact (proj1 IH2)].
    + apply ln_lc_open; [exact (ih_lc_pi _ _ _ (proj2 IH1)) | exact (proj1 IH2)].
  - split; [exact (proj1 IH1) | exact (proj1 IH2)].
  - split; constructor.
  - split; constructor.
  - (* UnitE *)
    assert (BB : forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))).
    { exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH3 x Fx))). }
    split.
    + constructor; [exact (proj1 IH1) | exact (proj1 IH2) | ].
      constructor; [constructor | exact BB].
    + apply ln_lc_open; [exact BB | exact (proj1 IH1)].
  - split; [constructor; exact (proj1 IH) | constructor].
  - split; constructor; [exact (proj1 IH) | exact (proj2 IH)].
  - (* letbox *)
    assert (BB : forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))).
    { exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH3 x Fx))). }
    split.
    + constructor; [exact (proj1 IH1)
        | exact (ln_lc_body_of_cofinite b L (fun x Fx => proj1 (IH2 x Fx)))
        | ].
      constructor; [exact (proj2 IH1) | exact BB].
    + apply ln_lc_open; [exact BB | exact (proj1 IH1)].
  - split; [constructor; [exact (proj1 IH1) | exact (proj1 IH2)] | constructor].
  - split; [constructor; exact (proj1 IH1) | constructor; [exact (proj2 IH1) | exact (proj1 IH2)]].
  - split; [constructor; exact (proj1 IH1) | constructor; [exact (proj1 IH2) | exact (proj2 IH1)]].
  - (* case *)
    assert (BB : forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))).
    { exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH4 x Fx))). }
    split.
    + constructor; [exact (proj1 IH1) | exact (proj1 IH2) | exact (proj1 IH3) | ].
      constructor; [exact (proj2 IH1) | exact BB].
    + apply ln_lc_open; [exact BB | exact (proj1 IH1)].
  - (* Sigma *)
    split; [|constructor].
    constructor; [exact (proj1 IH1) | exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH2 x Fx)))].
  - (* Tensor *)
    split.
    + constructor; [exact (proj1 IH1) | exact (proj1 IH2)].
    + constructor; [exact (proj2 IH1) | exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH3 x Fx)))].
  - (* Spread *)
    assert (BB : forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))).
    { exact (ln_lc_body_of_cofinite B L (fun x Fx => proj1 (IH3 x Fx))). }
    split.
    + constructor; [exact (proj1 IH1) | | ].
      * apply (ln_lc_body_of_cofinite b L). intros x Fx.
        destruct (atom_fresh (L `union` {{x}})) as [y Fy].
        exact (proj1 (IH2 x Fx y Fy)).
      * constructor; [exact (proj2 IH1) | exact BB].
    + apply ln_lc_open; [exact BB | exact (proj1 IH1)].
Qed.

(** Weakening in the middle of the context *)

Lemma ih_app_inj : forall (X : Type) (l1 l2 l3 l4 : list X),
  l1 ++ l2 = l3 ++ l4 -> length l1 = length l3 -> l1 = l3 /\ l2 = l4.
Proof.
  induction l1 as [|a l1 IHl]; intros l2 l3 l4 H Hl.
  - destruct l3; [ simpl in H; auto | simpl in Hl; discriminate ].
  - destruct l3 as [|b l3]; [ simpl in Hl; discriminate | ].
    simpl in H, Hl. inversion H; subst.
    destruct (IHl l2 l3 l4 H2 (Nat.succ_inj _ _ Hl)) as [? ?]. subst. auto.
Qed.

Lemma ih_len : forall K H E, strip K = E -> strip H = E -> length K = length H.
Proof.
  intros K H E H1 H2.
  assert (length (strip K) = length (strip H)) by congruence.
  unfold strip in H0. rewrite !length_map in H0. assumption.
Qed.

Lemma ih_split_of_strip : forall Gp E1 E2, strip Gp = E1 ++ E2 ->
  exists Ga Gb, Gp = Ga ++ Gb /\ strip Ga = E1.
Proof.
  intros. destruct (strip_split _ _ _ H) as [Ga [Gb [? [? ?]]]]. exists Ga, Gb. auto.
Qed.

Lemma ih_free : forall DD Gp t T E1 E2, Typing DD Gp t T -> DD = E1 ++ E2 ->
  exists Ga Gb, Gp = Ga ++ Gb /\ strip Ga = E1.
Proof.
  intros DD Gp t T E1 E2 H HD.
  apply typing_strip in H. rewrite HD in H.
  apply ih_split_of_strip in H. assumption.
Qed.

Definition ih_WK (DD : D) (G : context) (a A : tm) : Prop :=
  forall E1 E2 K1 K2 z C Gc, DD = E1 ++ E2 -> G = K1 ++ K2 -> strip K1 = E1 ->
    Typing E2 Gc C a_Type -> z `notin` dom DD ->
    Typing (E1 ++ (z ~ Tm C) ++ E2) (K1 ++ (z ~ (Irr, Tm C)) ++ K2) a A.

Lemma ih_bnd : forall x (r : usage) B DD (G : context) a A,
  ih_WK ((x ~ Tm B) ++ DD) ((x ~ (r, Tm B)) ++ G) a A ->
  forall E1 E2 K1 K2 z C Gc, DD = E1 ++ E2 -> G = K1 ++ K2 -> strip K1 = E1 ->
    Typing E2 Gc C a_Type -> z <> x -> z `notin` dom DD ->
    Typing ((x ~ Tm B) ++ E1 ++ (z ~ Tm C) ++ E2)
           ((x ~ (r, Tm B)) ++ K1 ++ (z ~ (Irr, Tm C)) ++ K2) a A.
Proof.
  intros x r B DD G a A H E1 E2 K1 K2 z C Gc HD HG Hs HC Hne Hz.
  subst DD G.
  apply (H ((x ~ Tm B) ++ E1) E2 ((x ~ (r, Tm B)) ++ K1) K2 z C Gc); try reflexivity; try assumption.
  - simpl. rewrite Hs. reflexivity.
  - simpl. fsetdec.
Qed.

Lemma ih_Lz : forall x z L, x `notin` L `union` {{z}} -> x `notin` L /\ z <> x.
Proof. intros. split; fsetdec. Qed.

Lemma ih_Fy : forall y x z L, y `notin` (L `union` {{z}}) `union` {{x}} -> y `notin` L `union` {{x}}.
Proof. intros. fsetdec. Qed.

Lemma ih_cast : forall E (G G' : context) a A, G = G' -> Typing E G a A -> Typing E G' a A.
Proof. intros. subst. assumption. Qed.

Lemma ih_nil : forall E1 E2 (K1 K2 : context) z C Gc a A,
  nil = E1 ++ E2 -> nil = K1 ++ K2 -> Typing E2 Gc C a_Type -> Typing nil nil a A ->
  Typing (E1 ++ (z ~ Tm C) ++ E2) (K1 ++ (z ~ (Irr, Tm C)) ++ K2) a A.
Proof.
  intros E1 E2 K1 K2 z C Gc a A H1 H2 HC HT.
  symmetry in H1, H2. apply app_eq_nil in H1. apply app_eq_nil in H2.
  destruct H1 as [? ?]. destruct H2 as [? ?]. subst.
  eapply T_weak; [ simpl; fsetdec | exact HT | exact HC ].
Qed.

Lemma ih_front : forall E2 (K2 : context) a A z C Gc,
  Typing E2 K2 a A -> Typing E2 Gc C a_Type -> z `notin` dom E2 ->
  Typing ((z ~ Tm C) ++ E2) ((z ~ (Irr, Tm C)) ++ K2) a A.
Proof. intros. eapply T_weak; eassumption. Qed.

Lemma ih_head : forall x (q : usage) A (DD : D) (GG : context) E1 E2 (K1 K2 : context),
  (x ~ Tm A) ++ DD = E1 ++ E2 -> (x ~ (q, Tm A)) ++ GG = K1 ++ K2 -> strip K1 = E1 ->
  (E1 = nil /\ K1 = nil) \/
  exists E1' K1', E1 = (x ~ Tm A) ++ E1' /\ K1 = (x ~ (q, Tm A)) ++ K1' /\
    DD = E1' ++ E2 /\ GG = K1' ++ K2 /\ strip K1' = E1'.
Proof.
  intros x q A DD GG E1 E2 K1 K2 H1 H2 H3.
  destruct E1 as [|e E1'].
  - left. split; [reflexivity|]. destruct K1; [reflexivity | simpl in H3; discriminate].
  - right. destruct K1 as [|k K1']; [simpl in H3; discriminate|].
    simpl in H1, H2, H3. destruct e as [ex es]. destruct k as [ky [ku ks]].
    destruct es as [eA]. destruct ks as [kA].
    inversion H3; subst. inversion H1; subst. inversion H2; subst.
    eexists. exists K1'. repeat split; auto.
Qed.

Lemma ih_notin_mid : forall x z C E1 E2,
  x `notin` dom (E1 ++ E2) -> z <> x -> x `notin` dom (E1 ++ (z ~ Tm C) ++ E2).
Proof.
  intros x z C E1 E2 H Hne. rewrite dom_app in H. rewrite !dom_app. simpl. fsetdec.
Qed.

Lemma ih_notin_head : forall x z s (DD : D),
  z `notin` dom ((x ~ s) ++ DD) -> z <> x /\ z `notin` dom DD.
Proof. intros. simpl in H. split; fsetdec. Qed.

Lemma ih_split_plus : forall Ga Gb K1 K2 E1, strip Ga = strip Gb ->
  ctx_plus Ga Gb = K1 ++ K2 -> strip K1 = E1 ->
  exists Ga1 Ga2 Gb1 Gb2, Ga = Ga1 ++ Ga2 /\ Gb = Gb1 ++ Gb2 /\
    strip Ga1 = E1 /\ strip Gb1 = E1 /\
    K1 = ctx_plus Ga1 Gb1 /\ K2 = ctx_plus Ga2 Gb2.
Proof.
  intros Ga Gb K1 K2 E1 S H HK.
  destruct (plus_app_inv _ _ _ _ S H) as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [s [k1 k2]]]]]]]].
  assert (sa : strip Ga1 = E1) by (rewrite <- HK, k1, strip_plus; auto).
  exists Ga1, Ga2, Gb1, Gb2. repeat split; auto. rewrite <- s. assumption.
Qed.

Lemma ih_split_mul : forall q G K1 K2 E1, ctx_mul q G = K1 ++ K2 -> strip K1 = E1 ->
  exists H1 H2, G = H1 ++ H2 /\ strip H1 = E1 /\ K1 = ctx_mul q H1 /\ K2 = ctx_mul q H2.
Proof.
  intros q G K1 K2 E1 H HK.
  destruct (mul_app_inv _ _ _ _ H) as [H1 [H2 [e [k1 k2]]]].
  exists H1, H2. repeat split; auto. rewrite <- HK, k1, strip_mul. reflexivity.
Qed.

Lemma ih_split_pm : forall q Ga Gb K1 K2 E1, strip Ga = strip Gb ->
  ctx_plus Ga (ctx_mul q Gb) = K1 ++ K2 -> strip K1 = E1 ->
  exists Ga1 Ga2 Gb1 Gb2, Ga = Ga1 ++ Ga2 /\ Gb = Gb1 ++ Gb2 /\
    strip Ga1 = E1 /\ strip Gb1 = E1 /\
    K1 = ctx_plus Ga1 (ctx_mul q Gb1) /\ K2 = ctx_plus Ga2 (ctx_mul q Gb2).
Proof.
  intros q Ga Gb K1 K2 E1 S H HK.
  rewrite <- (strip_mul q Gb) in S.
  destruct (ih_split_plus _ _ _ _ _ S H HK) as [Ga1 [Ga2 [Gc1 [Gc2 [e1 [e2 [s1 [s2 [k1 k2]]]]]]]]].
  destruct (ih_split_mul _ _ _ _ _ e2 s2) as [H1 [H2 [e [s [c1 c2]]]]].
  subst. exists Ga1, Ga2, H1, H2. repeat split; auto.
Qed.

Lemma ih_split_mp : forall q Ga Gb K1 K2 E1, strip Ga = strip Gb ->
  ctx_plus (ctx_mul q Ga) Gb = K1 ++ K2 -> strip K1 = E1 ->
  exists Ga1 Ga2 Gb1 Gb2, Ga = Ga1 ++ Ga2 /\ Gb = Gb1 ++ Gb2 /\
    strip Ga1 = E1 /\ strip Gb1 = E1 /\
    K1 = ctx_plus (ctx_mul q Ga1) Gb1 /\ K2 = ctx_plus (ctx_mul q Ga2) Gb2.
Proof.
  intros q Ga Gb K1 K2 E1 S H HK.
  rewrite <- (strip_mul q Ga) in S.
  destruct (ih_split_plus _ _ _ _ _ S H HK) as [Gc1 [Gc2 [Gb1 [Gb2 [e1 [e2 [s1 [s2 [k1 k2]]]]]]]]].
  destruct (ih_split_mul _ _ _ _ _ e1 s1) as [H1 [H2 [e [s [c1 c2]]]]].
  subst. exists H1, H2, Gb1, Gb2. repeat split; auto.
Qed.

Lemma ih_mul_mid : forall (q : usage) (K1 K2 : context) z C,
  ctx_mul q (K1 ++ (z ~ (Irr, Tm C)) ++ K2) =
  ctx_mul q K1 ++ (z ~ (Irr, Tm C)) ++ ctx_mul q K2.
Proof. intros. rewrite !mul_app. simpl. rewrite qmul_0_r. reflexivity. Qed.

Lemma ih_plus_mid : forall (Ga1 Ga2 Gb1 Gb2 : context) z C, strip Ga1 = strip Gb1 ->
  ctx_plus (Ga1 ++ (z ~ (Irr, Tm C)) ++ Ga2) (Gb1 ++ (z ~ (Irr, Tm C)) ++ Gb2) =
  ctx_plus Ga1 Gb1 ++ (z ~ (Irr, Tm C)) ++ ctx_plus Ga2 Gb2.
Proof. intros. rewrite (plus_app _ _ _ _ H). simpl. rewrite qplus_0_l. reflexivity. Qed.

Lemma ih_pm_mid : forall (q : usage) (Ga1 Ga2 H1 H2 : context) z C, strip Ga1 = strip H1 ->
  ctx_plus (Ga1 ++ (z ~ (Irr, Tm C)) ++ Ga2) (ctx_mul q (H1 ++ (z ~ (Irr, Tm C)) ++ H2)) =
  ctx_plus Ga1 (ctx_mul q H1) ++ (z ~ (Irr, Tm C)) ++ ctx_plus Ga2 (ctx_mul q H2).
Proof. intros. rewrite ih_mul_mid. apply ih_plus_mid. rewrite strip_mul. assumption. Qed.

Lemma ih_mp_mid : forall (q : usage) (Ga1 Ga2 H1 H2 : context) z C, strip Ga1 = strip H1 ->
  ctx_plus (ctx_mul q (Ga1 ++ (z ~ (Irr, Tm C)) ++ Ga2)) (H1 ++ (z ~ (Irr, Tm C)) ++ H2) =
  ctx_plus (ctx_mul q Ga1) H1 ++ (z ~ (Irr, Tm C)) ++ ctx_plus (ctx_mul q Ga2) H2.
Proof. intros. rewrite ih_mul_mid. apply ih_plus_mid. rewrite strip_mul. assumption. Qed.

Lemma weakening_mid : forall E G a A, Typing E G a A ->
  forall E1 E2 G1 G2 z C Gc,
    E = E1 ++ E2 -> G = G1 ++ G2 -> strip G1 = E1 ->
    Typing E2 Gc C a_Type -> z `notin` dom E ->
    Typing (E1 ++ (z ~ Tm C) ++ E2) (G1 ++ (z ~ (Irr, Tm C)) ++ G2) a A.
Proof.
  intros E G a A H.
  induction H as [ D G2 a A G1 H IH Hs |  | D x A G Fr H IH | D x A G1 a B G2 Fr H1 IH1 H2 IH2 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D G1 q A a B G2 H1 IH1 H2 IH2 | D G1 q G2 a b B A H1 IH1 H2 IH2 | D G1 a B A G2 H1 IH1 H2 IH2 Hb |  |  | L D G1 G2 a b r B B1 G3 H1 IH1 HB H2 IH2 H3 IH3 | D G q A H IH | D q G a A H IH | L D G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3 | D G1 G2 A1 A2 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | D G a A1 A2 G1 H1 IH1 H2 IH2 | L D q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 HB1 HB2 H2 IH2 H3 IH3 H4 IH4 | L D G1 G2 q A B r H1 IH1 H2 IH2 | L D q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3 | L D G1 G2 a b r A B q A1 A2 G3 HA H1 IH1 H2 IH2 H3 IH3 ] ; intros E1 E2 K1 K2 z C Gc HE HG HK HC Hz.
  - (* T_sub *)
    subst D G2.
    pose proof (typing_strip _ _ _ _ H) as S.
    destruct (ih_split_of_strip _ _ _ S) as [Ga [Gb [e sa]]]. subst G1.
    assert (sb : strip Gb = E2).
    { rewrite strip_app in S. rewrite sa in S. apply app_inv_head in S. assumption. }
    destruct (ctx_sub_app _ _ _ _ _ sa Hs) as [H1 [H2 [e2 [c1 c2]]]].
    destruct (ctx_sub_strip _ _ _ c1) as [_ [sH1 _]].
    destruct (ih_app_inj _ _ _ _ _ e2 (ih_len _ _ _ HK sH1)) as [e3 e4]. subst H1 H2.
    eapply T_sub.
    + exact (IH E1 E2 Ga Gb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + exact (ctx_sub_ins _ _ _ _ _ _ _ _ c1 c2 Hz (typing_uniq _ _ _ _ H)).
  - exact (ih_nil _ _ _ _ _ _ _ _ _ HE HG HC T_type).
  - (* T_var *)
    destruct (ih_head x Lin A D (ctx_mul 0 G) E1 E2 K1 K2 HE HG HK)
      as [[e1 k1] | [E1' [K1' [e1 [k1 [d [g sK]]]]]]].
    + subst E1 K1. simpl in HE, HG. subst E2 K2.
      exact (ih_front _ _ _ _ z C Gc (T_var D x A G Fr H) HC Hz).
    + clear HK HE HG. subst E1 K1 D.
      destruct (mul_app_inv _ _ _ _ g) as [Ha [Hb [eg [k1 k2]]]]. subst G K1' K2.
      rewrite strip_mul in sK.
      destruct (ih_notin_head _ _ _ _ Hz) as [Hzx Hz'].
      pose proof (IH E1' E2 Ha Hb z C Gc Logic.eq_refl Logic.eq_refl sK HC Hz') as T.
      pose proof (T_var (E1' ++ (z ~ Tm C) ++ E2) x A (Ha ++ (z ~ (Irr, Tm C)) ++ Hb)
                   (ih_notin_mid _ _ _ _ _ Fr Hzx) T) as T2.
      rewrite ih_mul_mid in T2. exact T2.
  - (* T_weak *)
    destruct (ih_head x Irr A D G1 E1 E2 K1 K2 HE HG HK)
      as [[e1 k1] | [E1' [K1' [e1 [k1 [d [g sK]]]]]]].
    + subst E1 K1. simpl in HE, HG. subst E2 K2.
      exact (ih_front _ _ _ _ z C Gc (T_weak D x A G1 a B G2 Fr H1 H2) HC Hz).
    + clear HK HE HG. subst E1 K1 D G1.
      destruct (ih_free _ _ _ _ E1' E2 H2 Logic.eq_refl) as [Ga [Gb [eg sa]]]. subst G2.
      destruct (ih_notin_head _ _ _ _ Hz) as [Hzx Hz'].
      pose proof (IH1 E1' E2 K1' K2 z C Gc Logic.eq_refl Logic.eq_refl sK HC Hz') as T1.
      pose proof (IH2 E1' E2 Ga Gb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz') as T2.
      exact (T_weak _ x A _ a B _ (ih_notin_mid _ _ _ _ _ Fr Hzx) T1 T2).
  - (* T_pi *)
    subst D.
    assert (S2 : strip G2 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H2 x Fx))). }
    pose proof (typing_strip _ _ _ _ H1) as S1.
    destruct (ih_split_plus _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_plus_mid Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_pi with (L := L `union` {{z}}).
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH2 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
  - (* T_lam *)
    subst D G1.
    destruct (ih_free _ _ _ _ E1 E2 H2 Logic.eq_refl) as [Ga [Gb [eg sa]]]. subst G2.
    eapply T_lam with (L := L `union` {{z}}).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH1 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 K1 K2 z C Gc Logic.eq_refl Logic.eq_refl HK HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
    + exact (IH2 E1 E2 Ga Gb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
  - (* T_app *)
    subst D.
    pose proof (typing_strip _ _ _ _ H1) as S1. pose proof (typing_strip _ _ _ _ H2) as S2.
    destruct (ih_split_pm _ _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_pm_mid q Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_app.
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + exact (IH2 E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC Hz).
  - (* T_conv *)
    subst D G1.
    destruct (ih_free _ _ _ _ E1 E2 H2 Logic.eq_refl) as [Ga [Gb [eg sa]]]. subst G2.
    eapply T_conv.
    + exact (IH1 E1 E2 K1 K2 z C Gc Logic.eq_refl Logic.eq_refl HK HC Hz).
    + exact (IH2 E1 E2 Ga Gb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + exact Hb.
  - exact (ih_nil _ _ _ _ _ _ _ _ _ HE HG HC T_unit).
  - exact (ih_nil _ _ _ _ _ _ _ _ _ HE HG HC T_Unit).
  - (* T_UnitE *)
    subst D.
    assert (S3 : strip G3 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H3 x Fx))). }
    destruct (ih_split_of_strip _ _ _ S3) as [Gc1 [Gc2 [e3 s3]]]. subst G3.
    pose proof (typing_strip _ _ _ _ H1) as S1. pose proof (typing_strip _ _ _ _ H2) as S2.
    destruct (ih_split_plus _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_plus_mid Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_UnitE with (L := L `union` {{z}}) (B1 := B1).
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + exact HB.
    + exact (IH2 E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH3 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gc1 Gc2 z C Gc Logic.eq_refl Logic.eq_refl s3 HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
  - (* T_Box *)
    subst D G.
    apply T_Box. exact (IH E1 E2 K1 K2 z C Gc Logic.eq_refl Logic.eq_refl HK HC Hz).
  - (* T_box *)
    subst D.
    destruct (ih_split_mul _ _ _ _ _ HG HK) as [Ha [Hb [e [sa [k1 k2]]]]].
    subst G K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_mul_mid _ _ _ _ _) _).
    apply T_box. exact (IH E1 E2 Ha Hb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
  - (* T_letbox *)
    subst D.
    assert (S2 : strip G2 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H2 x Fx))). }
    assert (S3 : strip G3 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H3 x Fx))). }
    destruct (ih_split_of_strip _ _ _ S3) as [Gc1 [Gc2 [e3 s3]]]. subst G3.
    pose proof (typing_strip _ _ _ _ H1) as S1.
    destruct (ih_split_plus _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_plus_mid Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_letbox with (L := L `union` {{z}}).
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH2 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH3 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gc1 Gc2 z C Gc Logic.eq_refl Logic.eq_refl s3 HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
  - (* T_sum *)
    subst D.
    pose proof (typing_strip _ _ _ _ H1) as S1. pose proof (typing_strip _ _ _ _ H2) as S2.
    destruct (ih_split_plus _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_plus_mid Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    apply T_sum.
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + exact (IH2 E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC Hz).
  - (* T_inj1 *)
    subst D G.
    destruct (ih_free _ _ _ _ E1 E2 H2 Logic.eq_refl) as [Ga [Gb [eg sa]]]. subst G1.
    eapply T_inj1.
    + exact (IH1 E1 E2 K1 K2 z C Gc Logic.eq_refl Logic.eq_refl HK HC Hz).
    + exact (IH2 E1 E2 Ga Gb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
  - (* T_inj2 *)
    subst D G.
    destruct (ih_free _ _ _ _ E1 E2 H2 Logic.eq_refl) as [Ga [Gb [eg sa]]]. subst G1.
    eapply T_inj2.
    + exact (IH1 E1 E2 K1 K2 z C Gc Logic.eq_refl Logic.eq_refl HK HC Hz).
    + exact (IH2 E1 E2 Ga Gb z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
  - (* T_case *)
    subst D.
    assert (S3 : strip G3 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H4 x Fx))). }
    destruct (ih_split_of_strip _ _ _ S3) as [Gc1 [Gc2 [e3 s3]]]. subst G3.
    pose proof (typing_strip _ _ _ _ H1) as S1. pose proof (typing_strip _ _ _ _ H2) as S2.
    destruct (ih_split_mp _ _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_mp_mid q Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_case with (L := L `union` {{z}}) (B1 := B1) (B2 := B2).
    + exact Hq.
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + intros x Fx. exact (HB1 x (proj1 (ih_Lz _ _ _ Fx))).
    + intros x Fx. exact (HB2 x (proj1 (ih_Lz _ _ _ Fx))).
    + exact (IH2 E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC Hz).
    + exact (IH3 E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH4 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gc1 Gc2 z C Gc Logic.eq_refl Logic.eq_refl s3 HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
  - (* T_Sigma *)
    subst D.
    assert (S2 : strip G2 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H2 x Fx))). }
    pose proof (typing_strip _ _ _ _ H1) as S1.
    destruct (ih_split_plus _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_plus_mid Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_Sigma with (L := L `union` {{z}}).
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH2 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
  - (* T_Tensor *)
    subst D.
    assert (S3 : strip G3 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H3 x Fx))). }
    destruct (ih_split_of_strip _ _ _ S3) as [Gc1 [Gc2 [e3 s3]]]. subst G3.
    pose proof (typing_strip _ _ _ _ H1) as S1. pose proof (typing_strip _ _ _ _ H2) as S2.
    destruct (ih_split_mp _ _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_mp_mid q Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_Tensor with (L := L `union` {{z}}).
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + exact (IH2 E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH3 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gc1 Gc2 z C Gc Logic.eq_refl Logic.eq_refl s3 HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
  - (* T_Spread *)
    subst D.
    assert (S2 : strip G2 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      destruct (atom_fresh (L `union` {{x}})) as [y Fy].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H2 x Fx y Fy))). }
    assert (S3 : strip G3 = E1 ++ E2).
    { destruct (atom_fresh L) as [x Fx].
      exact (ih_strip_tail _ _ _ _ _ (typing_strip _ _ _ _ (H3 x Fx))). }
    destruct (ih_split_of_strip _ _ _ S3) as [Gc1 [Gc2 [e3 s3]]]. subst G3.
    pose proof (typing_strip _ _ _ _ H1) as S1.
    destruct (ih_split_plus _ _ _ _ _ (Logic.eq_trans S1 (Logic.eq_sym S2)) HG HK)
      as [Ga1 [Ga2 [Gb1 [Gb2 [e1 [e2 [sa [sb [k1 k2]]]]]]]]].
    subst G1 G2 K1 K2.
    refine (ih_cast _ _ _ _ _ (ih_plus_mid Ga1 Ga2 Gb1 Gb2 z C (Logic.eq_trans sa (Logic.eq_sym sb))) _).
    eapply T_Spread with (L := L `union` {{z}}).
    + exact HA.
    + exact (IH1 E1 E2 Ga1 Ga2 z C Gc Logic.eq_refl Logic.eq_refl sa HC Hz).
    + intros x Fx y Fy.
      exact (ih_bnd _ _ _ _ _ _ _ (IH2 x (proj1 (ih_Lz _ _ _ Fx)) y (ih_Fy _ _ _ _ Fy))
        E1 E2 Gb1 Gb2 z C Gc Logic.eq_refl Logic.eq_refl sb HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
    + intros x Fx. exact (ih_bnd _ _ _ _ _ _ _ (IH3 x (proj1 (ih_Lz _ _ _ Fx)))
        E1 E2 Gc1 Gc2 z C Gc Logic.eq_refl Logic.eq_refl s3 HC (proj2 (ih_Lz _ _ _ Fx)) Hz).
Qed.


(* ===== Subst ===== *)
Section SubstSection.


(** Private helpers *)
Local Open Scope usage_scope.

Lemma sh_subst_var : forall b x y, y <> x -> subst_tm_tm b x (a_Var_f y) = a_Var_f y.
Proof. intros; simpl; destruct (eq_var y x); [congruence|reflexivity]. Qed.

Lemma sh_substG_app : forall b x G1 G2, substG b x (G1 ++ G2) = substG b x G1 ++ substG b x G2.
Proof. intros; unfold substG; apply List.map_app. Qed.

Lemma sh_substD_app : forall b x G1 G2, substD b x (G1 ++ G2) = substD b x G1 ++ substD b x G2.
Proof. intros; unfold substD; apply List.map_app. Qed.

Lemma sh_substG_mul : forall b x r G, substG b x (ctx_mul r G) = ctx_mul r (substG b x G).
Proof.
  intros b x r G; induction G as [|[y [u s]] G IH]; [reflexivity|].
  unfold substG, ctx_mul in *; simpl in *. f_equal. exact IH.
Qed.

Lemma sh_substG_plus : forall b x Ga Gb,
  substG b x (ctx_plus Ga Gb) = ctx_plus (substG b x Ga) (substG b x Gb).
Proof.
  induction Ga as [|[y [u s]] Ga IH]; intros [|[z [v t]] Gb]; simpl; auto.
  rewrite IH. reflexivity.
Qed.

Lemma sh_app_len : forall (X:Type) (l1 l2 m1 m2 : list X), length l1 = length l2 ->
  l1 ++ m1 = l2 ++ m2 -> l1 = l2 /\ m1 = m2.
Proof.
  induction l1 as [|a l1 IH]; intros [|c l2] m1 m2 Hl He; simpl in *; try discriminate; auto.
  injection Hl as Hl. injection He as Hac He. subst c.
  destruct (IH l2 m1 m2 Hl He) as [-> ->]. auto.
Qed.

Lemma sh_len_strip : forall G, length (strip G) = length G.
Proof. intros; unfold strip; apply length_map. Qed.

Lemma sh_mid_eq : forall G1 H1 x q q' s G3 H3, strip G1 = strip H1 ->
  G1 ++ (x ~ (q,s)) ++ G3 = H1 ++ (x ~ (q',s)) ++ H3 -> G1 = H1 /\ q = q' /\ G3 = H3.
Proof.
  intros G1 H1 x q q' s G3 H3 Hs He.
  assert (length G1 = length H1) by (rewrite <- sh_len_strip, Hs, sh_len_strip; reflexivity).
  destruct (sh_app_len _ _ _ _ _ H He) as [-> He2].
  simpl in He2. injection He2 as Hq He2. auto.
Qed.

Lemma sh_strip_G3 : forall G1 x q s G3 E1 E2, strip (G1 ++ (x ~ (q,s)) ++ G3) = E1 ++ (x ~ s) ++ E2 ->
  strip G1 = E1 -> strip G3 = E2.
Proof.
  intros G1 x q s G3 E1 E2 H H1.
  rewrite strip_app in H. rewrite H1 in H.
  apply app_inv_head in H. simpl in H. injection H as H. exact H.
Qed.

Lemma sh_uniq_sub : forall b x E1 E2, uniq (E1 ++ E2) -> uniq (substD b x E1 ++ E2).
Proof.
  intros b x E1 E2 H. apply uniq_app_iff in H as [H1 [H2 H3]].
  apply uniq_app_iff. split; [apply uniq_substD; auto|]. split; auto.
  unfold disjoint in *. rewrite dom_substD. auto.
Qed.

Lemma sh_notin_sub : forall b x E1 E2 y, y `notin` dom (E1 ++ E2) -> y `notin` dom (substD b x E1 ++ E2).
Proof.
  intros b x E1 E2 y H. rewrite dom_app in H. rewrite dom_app. rewrite dom_substD. auto.
Qed.

Lemma sh_comb_plus : forall b x Gc Ga1 Gb1 Ga3 Gb3 qa qb,
  strip Ga1 = strip Gb1 -> strip Ga3 = strip Gb3 -> strip Ga3 = strip Gc ->
  substG b x (ctx_plus Ga1 Gb1) ++ cF Gc (qa + qb) (ctx_plus Ga3 Gb3)
  = ctx_plus (substG b x Ga1 ++ cF Gc qa Ga3) (substG b x Gb1 ++ cF Gc qb Gb3).
Proof.
  intros b x Gc Ga1 Gb1 Ga3 Gb3 qa qb H1 H2 H3.
  rewrite plus_app.
  - rewrite !strip_substG. rewrite H1. reflexivity.
  - rewrite sh_substG_plus. rewrite cF_plus; auto.
Qed.

Lemma sh_comb_mul : forall b x Gc r G1 q G3,
  strip G3 = strip Gc ->
  substG b x (ctx_mul r G1) ++ cF Gc (r * q) (ctx_mul r G3)
  = ctx_mul r (substG b x G1 ++ cF Gc q G3).
Proof.
  intros. rewrite mul_app. rewrite sh_substG_mul. rewrite cF_mul; auto.
Qed.

Lemma sh_dec : forall D5 Gp t T, Typing D5 Gp t T -> forall E1 x B E2, D5 = E1 ++ (x ~ Tm B) ++ E2 ->
  exists H1 u H3, Gp = H1 ++ (x ~ (u, Tm B)) ++ H3 /\ strip H1 = E1 /\ strip H3 = E2.
Proof.
  intros D5 Gp t T H E1 x B E2 He. apply typing_strip in H. rewrite He in H.
  apply strip_mid in H. exact H.
Qed.

Lemma sh_plus_case : forall Ga Gc G1 x q s G3 E1 E2 b Gb,
  strip Ga = strip Gc -> ctx_plus Ga Gc = G1 ++ (x ~ (q,s)) ++ G3 ->
  strip G1 = E1 -> strip G3 = E2 -> strip Gb = E2 ->
  exists Ga1 qa Ga3 Gc1 qc Gc3, Ga = Ga1 ++ (x ~ (qa,s)) ++ Ga3 /\ Gc = Gc1 ++ (x ~ (qc,s)) ++ Gc3 /\
    strip Ga1 = E1 /\ strip Gc1 = E1 /\ strip Ga3 = E2 /\ strip Gc3 = E2 /\
    substG b x G1 ++ cF Gb q G3 = ctx_plus (substG b x Ga1 ++ cF Gb qa Ga3) (substG b x Gc1 ++ cF Gb qc Gc3).
Proof.
  intros Ga Gc G1 x q s G3 E1 E2 b Gb Hs He H1 H3 Hb.
  destruct (plus_mid_inv _ _ _ _ _ _ _ Hs He) as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & Ea & Ec & S1 & S3 & E1' & Eq & E3').
  subst G1 G3 q.
  rewrite (strip_plus _ _ S1) in H1. rewrite (strip_plus _ _ S3) in H3.
  exists Ga1, qa, Ga3, Gc1, qc, Gc3. repeat split; auto.
  - rewrite <- S1; auto.
  - rewrite <- S3; auto.
  - apply sh_comb_plus; congruence.
Qed.

Lemma sh_mul_case : forall r G G1 x q s G3 E1 E2 b Gb,
  ctx_mul r G = G1 ++ (x ~ (q,s)) ++ G3 -> strip G1 = E1 -> strip G3 = E2 -> strip Gb = E2 ->
  exists H1 u H3, G = H1 ++ (x ~ (u,s)) ++ H3 /\ strip H1 = E1 /\ strip H3 = E2 /\
    substG b x G1 ++ cF Gb q G3 = ctx_mul r (substG b x H1 ++ cF Gb u H3).
Proof.
  intros r G G1 x q s G3 E1 E2 b Gb He H1 H3 Hb.
  destruct (mul_mid_inv _ _ _ _ _ _ _ He) as (K1 & u & K3 & EG & E1' & Eq & E3').
  subst G1 G3 q. rewrite strip_mul in H1. rewrite strip_mul in H3.
  exists K1, u, K3. repeat split; auto.
  apply sh_comb_mul. congruence.
Qed.

Lemma sh_strip_bind : forall L (E:D) A r G (t T : atom -> tm),
  (forall y, y `notin` L -> Typing (y ~ Tm A ++ E) (y ~ (r, Tm A) ++ G) (t y) (T y)) -> strip G = E.
Proof.
  intros L E A r G t T H. destruct (atom_fresh L) as [y Hy].
  pose proof (typing_strip _ _ _ _ (H y Hy)) as H0. simpl in H0. injection H0 as H0. exact H0.
Qed.

Lemma sh_strip_bind2 : forall L (E:D) A q G (t : atom -> tm) (T : atom -> atom -> tm),
  (forall x, x `notin` L -> forall y, y `notin` L `union` {{x}} ->
    Typing (x ~ Tm A ++ E) (x ~ (q, Tm A) ++ G) (t x) (T x y)) -> strip G = E.
Proof.
  intros L E A q G t T H. destruct (atom_fresh L) as [x Hx].
  destruct (atom_fresh (L `union` {{x}})) as [y Hy].
  pose proof (typing_strip _ _ _ _ (H x Hx y Hy)) as H0. simpl in H0. injection H0 as H0. exact H0.
Qed.

Lemma sh_uniq_mid : forall (E1 E2 : D) x B, uniq (E1 ++ (x ~ Tm B) ++ E2) ->
  uniq (E1 ++ E2) /\ x `notin` dom E1 /\ x `notin` dom E2.
Proof.
  intros E1 E2 x B H. repeat split.
  - eapply uniq_remove_mid; eauto.
  - eapply fresh_mid_head; eauto.
  - eapply fresh_mid_tail; eauto.
Qed.

Lemma sh_substG_cons : forall b x y r A G,
  substG b x ((y, (r, Tm A)) :: G) = (y, (r, Tm (subst_tm_tm b x A))) :: substG b x G.
Proof. reflexivity. Qed.

Lemma sh_substD_cons : forall b x y A E,
  substD b x ((y, Tm A) :: E) = (y, Tm (subst_tm_tm b x A)) :: substD b x E.
Proof. reflexivity. Qed.

Lemma sh_notin_mid : forall (E1 E2 : D) x s y, y `notin` dom (E1 ++ (x ~ s) ++ E2) ->
  y `notin` dom (E1 ++ E2) /\ y <> x.
Proof.
  intros E1 E2 x s y H. rewrite dom_app in H. rewrite dom_app in H. simpl in H.
  rewrite dom_app. split; fsetdec.
Qed.

Lemma sh_subst_self : forall (b : tm) (x : tmvar), subst_tm_tm b x (a_Var_f x) = b.
Proof. intros. simpl. destruct (x == x) as [_|N]; [reflexivity | exfalso; apply N; reflexivity]. Qed.

Lemma sh_subst_box : forall b x y q, y <> x ->
  subst_tm_tm b x (a_box q (a_Var_f y)) = a_box q (a_Var_f y).
Proof. intros. transitivity (a_box q (subst_tm_tm b x (a_Var_f y))); [reflexivity | rewrite sh_subst_var; auto]. Qed.

Lemma sh_subst_inj1 : forall b x y, y <> x ->
  subst_tm_tm b x (a_Inj1 (a_Var_f y)) = a_Inj1 (a_Var_f y).
Proof. intros. transitivity (a_Inj1 (subst_tm_tm b x (a_Var_f y))); [reflexivity | rewrite sh_subst_var; auto]. Qed.

Lemma sh_subst_inj2 : forall b x y, y <> x ->
  subst_tm_tm b x (a_Inj2 (a_Var_f y)) = a_Inj2 (a_Var_f y).
Proof. intros. transitivity (a_Inj2 (subst_tm_tm b x (a_Var_f y))); [reflexivity | rewrite sh_subst_var; auto]. Qed.

Lemma sh_subst_tensor : forall b x y z, y <> x -> z <> x ->
  subst_tm_tm b x (a_Tensor (a_Var_f y) (a_Var_f z)) = a_Tensor (a_Var_f y) (a_Var_f z).
Proof. intros. transitivity (a_Tensor (subst_tm_tm b x (a_Var_f y)) (subst_tm_tm b x (a_Var_f z))); [reflexivity | rewrite sh_subst_var; auto; rewrite sh_subst_var; auto]. Qed.

Lemma sh_subst_pi : forall b x q A B,
  subst_tm_tm b x (a_Pi q A B) = a_Pi q (subst_tm_tm b x A) (subst_tm_tm b x B).
Proof. reflexivity. Qed.

Ltac sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2 :=
  pose proof (sh_strip_G3 _ _ _ _ _ _ _ HsG Hs) as Hs3;
  pose proof (typing_strip _ _ _ _ Hb) as HsGb;
  destruct (typing_lc _ _ _ _ Hb) as [Hlcb _];
  destruct (sh_uniq_mid _ _ _ _ Hu) as (Hu12 & Hx1 & Hx2).

(** Substitution lemma *)
Lemma subst_typing : forall E G a A, Typing E G a A ->
  forall E1 x B E2 G1 q G3 b Gb,
    E = E1 ++ (x ~ Tm B) ++ E2 ->
    G = G1 ++ (x ~ (q, Tm B)) ++ G3 ->
    strip G1 = E1 ->
    Typing E2 Gb b B ->
    Typing (substD b x E1 ++ E2) (substG b x G1 ++ cF Gb q G3)
           (subst_tm_tm b x a) (subst_tm_tm b x A).
Proof.
  intros E G a A H.
  assert (HsG : strip G = E) by (apply typing_strip in H; exact H).
  assert (Hu : uniq E) by (eapply typing_uniq; eauto).
  revert HsG Hu.
  induction H as
    [ D5 Gs a A G1' Hty IH Hsub
    | 
    | D5 y A G Hy Hty IH
    | D5 z A G1' a B' G2' Hz Hty1 IH1 Hty2 IH2
    | L D5 G1' G2' q A B r Hty1 IH1 Hty2 IH2
    | L D5 G1' q A a B G2' Hty1 IH1 Hty2 IH2
    | D5 G1' q G2' a b B A Hty1 IH1 Hty2 IH2
    | D5 G1' a B A G2' Hty1 IH1 Hty2 IH2 Hbeta
    | 
    | 
    | L D5 G1' G2' a b r B B1 G3' Hty1 IH1 HB1 Hty2 IH2 Hty3 IH3
    | D5 G q A Hty IH
    | D5 q G a A Hty IH
    | L D5 G1' G2' a b r q A B G3' Hty1 IH1 Hty2 IH2 Hty3 IH3
    | D5 G1' G2' A1 A2 Hty1 IH1 Hty2 IH2
    | D5 G a A1 A2 G1' Hty1 IH1 Hty2 IH2
    | D5 G a A1 A2 G1' Hty1 IH1 Hty2 IH2
    | L D5 q G1' G2' a b1 b2 r A1 A2 B B1 B2 G3' Hq Hty1 IH1 HB1 HB2 Hty2 IH2 Hty3 IH3 Hty4 IH4
    | L D5 G1' G2' q A B r Hty1 IH1 Hty2 IH2
    | L D5 q G1' G2' a b A B G3' r Hty1 IH1 Hty2 IH2 Hty3 IH3
    | L D5 G1' G2' a b r A B q A1 A2 G3' HA Hty1 IH1 Hty2 IH2 Hty3 IH3 ];
  intros HsG Hu E1 x B0 E2 G1 q0 G3 b0 Gb HE HG Hs Hb.
  - (* T_sub *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. subst Gs. sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty) as Hs'.
    destruct (ctx_sub_mid _ _ _ _ _ _ Hs' Hsub) as (K1 & q1 & K3 & H1 & q2 & H3 & EK & EH & S1 & Hq & S3).
    destruct (ctx_sub_strip _ _ _ S1) as (SK1 & SH1 & Uq1).
    destruct (sh_mid_eq G1 H1 x q0 q2 (Tm B0) G3 H3 ltac:(rewrite Hs; rewrite SH1; reflexivity) EH) as (-> & -> & ->).
    eapply T_sub.
    + eapply IH; [exact Hs' | exact Hu | reflexivity | exact EK | exact SK1 | exact Hb].
    + apply ctx_sub_app_intro.
      * apply ctx_sub_substG. exact S1.
      * apply ctx_sub_cF; auto.
      * apply sh_uniq_sub. auto.
  - (* T_type *) destruct E1; discriminate HE.
  - (* T_var *)
    pose proof (typing_strip _ _ _ _ Hty) as HsA.
    pose proof (typing_uniq _ _ _ _ Hty) as HuA.
    destruct (typing_lc _ _ _ _ Hb) as [Hlcb _].
    pose proof (typing_strip _ _ _ _ Hb) as HsGb.
    destruct E1 as [|[y' s'] E1'].
    + simpl in HE. injection HE as Hyx HA HD.
      subst y. subst A. subst D5.
      apply strip_nil in Hs. subst G1.
      simpl in HG. injection HG as Hq HG3. subst q0. subst G3.
      assert (Hv : subst_tm_tm b0 x (a_Var_f x) = b0) by apply sh_subst_self.
      assert (Hfr : x `notin` fv_tm_tm B0).
      { intro Hin. apply Hy. apply (proj1 (typing_fv _ _ _ _ Hty)). exact Hin. }
      rewrite Hv. rewrite (ln_subst_fresh _ _ _ Hfr). simpl.
      rewrite (cF_var Gb G ltac:(rewrite HsA; rewrite HsGb; reflexivity)). exact Hb.
    + simpl in HE. injection HE as Hy' Hs' HD. subst y'. subst s'.
      destruct G1 as [|[y2 [u2 s2]] G1']; [simpl in Hs; discriminate|].
      simpl in Hs. injection Hs as Hy2 Hs2' Hs2. subst y2. subst s2.
      simpl in HG. injection HG as Hu2 HG3. subst u2.
      destruct (mul_mid_inv _ _ _ _ _ _ _ HG3) as (K1 & u & K3 & EG & EG1 & Equ & EG3).
      subst D5. subst G1'. subst q0. subst G3.
      rewrite strip_mul in Hs2.
      assert (Hs3 : strip K3 = E2).
      { rewrite EG in HsA. exact (sh_strip_G3 _ _ _ _ _ _ _ HsA Hs2). }
      destruct (sh_notin_mid _ _ _ _ _ Hy) as [Hy1 Hyx].
      pose proof (IH HsA HuA E1' x B0 E2 K1 u K3 b0 Gb Logic.eq_refl EG Hs2 Hb) as IHr.
      rewrite (sh_subst_var _ _ _ Hyx).
      rewrite sh_substG_cons. rewrite sh_substD_cons. cbn [app].
      replace (substG b0 x (ctx_mul 0 K1) ++ cF Gb (0 * u) (ctx_mul 0 K3))
        with (ctx_mul 0 (substG b0 x K1 ++ cF Gb u K3))
        by (symmetry; apply sh_comb_mul; rewrite Hs3; auto).
      apply T_var; [apply sh_notin_sub; exact Hy1 | exact IHr].
  - (* T_weak *)
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (typing_strip _ _ _ _ Hty2) as HsA2.
    pose proof (typing_uniq _ _ _ _ Hty2) as HuA2.
    destruct (typing_lc _ _ _ _ Hb) as [Hlcb _].
    pose proof (typing_strip _ _ _ _ Hb) as HsGb.
    destruct E1 as [|[y' s'] E1'].
    + simpl in HE. injection HE as Hyx HA HD.
      subst z. subst A. subst D5.
      apply strip_nil in Hs. subst G1.
      simpl in HG. injection HG as Hq HG3. subst q0. subst G3.
      destruct (typing_fv _ _ _ _ Hty1) as [Hf1 Hf2].
      assert (Hfa : x `notin` fv_tm_tm a) by (intro Hin; apply Hz; apply Hf1; exact Hin).
      assert (Hfb : x `notin` fv_tm_tm B') by (intro Hin; apply Hz; apply Hf2; exact Hin).
      rewrite (ln_subst_fresh _ _ _ Hfa). rewrite (ln_subst_fresh _ _ _ Hfb). simpl.
      rewrite (cF_zero Gb G1' ltac:(rewrite HsA1; rewrite HsGb; reflexivity)). exact Hty1.
    + simpl in HE. injection HE as Hy' Hs' HD. subst y'. subst s'.
      destruct G1 as [|[y2 [u2 s2]] G1b]; [simpl in Hs; discriminate|].
      simpl in Hs. injection Hs as Hy2 Hs2' Hs2. subst y2. subst s2.
      simpl in HG. injection HG as Hu2 HG3. subst u2.
      subst D5.
      destruct (sh_dec _ _ _ _ Hty2 E1' x B0 E2 Logic.eq_refl) as (K1 & u & K3 & EK & SK1 & SK3).
      destruct (sh_notin_mid _ _ _ _ _ Hz) as [Hz1 Hzx].
      pose proof (IH1 HsA1 HuA1 E1' x B0 E2 G1b q0 G3 b0 Gb Logic.eq_refl HG3 Hs2 Hb) as IHr1.
      pose proof (IH2 HsA2 HuA2 E1' x B0 E2 K1 u K3 b0 Gb Logic.eq_refl EK SK1 Hb) as IHr2.
      rewrite sh_substG_cons. rewrite sh_substD_cons. cbn [app].
      eapply T_weak; [apply sh_notin_sub; exact Hz1 | exact IHr1 | exact IHr2].
  - (* T_pi *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty2) as HsA2.
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb (Logic.eq_trans HsA1 (Logic.eq_sym HsA2)) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    rewrite Eq.
    eapply T_pi with (L := L `union` {{x}}).
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH2 y Hy1 (typing_strip _ _ _ _ (Hty2 y Hy1)) (typing_uniq _ _ _ _ (Hty2 y Hy1))
        (y ~ Tm A ++ E1) x B0 E2 (y ~ (r, Tm A) ++ Gc1) qc Gc3 b0 Gb Logic.eq_refl
        ltac:(rewrite EGc; reflexivity) ltac:(simpl; rewrite Sc1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
  - (* T_lam *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. subst G1'.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    destruct (sh_dec _ _ _ _ Hty2 E1 x B0 E2 Logic.eq_refl) as (K1 & u & K3 & EK & SK1 & SK3).
    eapply T_lam with (L := L `union` {{x}}) (G2 := substG b0 x K1 ++ cF Gb u K3).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH1 y Hy1 (typing_strip _ _ _ _ (Hty1 y Hy1)) (typing_uniq _ _ _ _ (Hty1 y Hy1))
        (y ~ Tm A ++ E1) x B0 E2 (y ~ (q, Tm A) ++ G1) q0 G3 b0 Gb Logic.eq_refl
        Logic.eq_refl ltac:(simpl; rewrite Hs; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
    + exact (IH2 (typing_strip _ _ _ _ Hty2) (typing_uniq _ _ _ _ Hty2) E1 x B0 E2 K1 u K3 b0 Gb Logic.eq_refl EK SK1 Hb).
  - (* T_app *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (typing_strip _ _ _ _ Hty2) as HsA2.
    pose proof (typing_uniq _ _ _ _ Hty2) as HuA2.
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb
      (Logic.eq_trans HsA1 (Logic.eq_sym (Logic.eq_trans (strip_mul _ _) HsA2))) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    destruct (sh_mul_case _ _ _ _ _ _ _ _ _ b0 Gb EGc Sc1 Sc3 HsGb)
      as (H1 & u & H3 & EH & SH1 & SH3 & Eq2).
    rewrite Eq. rewrite Eq2. rewrite (ln_open_subst _ _ _ _ Hlcb).
    eapply T_app.
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + exact (IH2 HsA2 HuA2 E1 x B0 E2 H1 u H3 b0 Gb Logic.eq_refl EH SH1 Hb).
  - (* T_conv *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. subst G1'.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    destruct (sh_dec _ _ _ _ Hty2 E1 x B0 E2 Logic.eq_refl) as (K1 & u & K3 & EK & SK1 & SK3).
    eapply T_conv.
    + exact (IH1 (typing_strip _ _ _ _ Hty1) (typing_uniq _ _ _ _ Hty1) E1 x B0 E2 G1 q0 G3 b0 Gb Logic.eq_refl Logic.eq_refl Hs Hb).
    + exact (IH2 (typing_strip _ _ _ _ Hty2) (typing_uniq _ _ _ _ Hty2) E1 x B0 E2 K1 u K3 b0 Gb Logic.eq_refl EK SK1 Hb).
    + apply subst_Beta1; [exact Hlcb | exact Hbeta].
  - (* T_unit *) destruct E1; discriminate HE.
  - (* T_Unit *) destruct E1; discriminate HE.
  - (* T_UnitE *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    subst B1.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (typing_strip _ _ _ _ Hty2) as HsA2.
    pose proof (typing_uniq _ _ _ _ Hty2) as HuA2.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty3) as HsA3.
    destruct (strip_mid _ _ _ _ _ HsA3) as (K1 & u & K3 & EK & SK1 & SK3).
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb (Logic.eq_trans HsA1 (Logic.eq_sym HsA2)) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    rewrite Eq. rewrite (ln_open_subst _ _ _ _ Hlcb).
    eapply T_UnitE with (L := L `union` {{x}}) (G3 := substG b0 x K1 ++ cF Gb u K3)
      (B1 := subst_tm_tm b0 x (open_tm_wrt_tm B a_TmUnit)).
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + rewrite (ln_open_subst _ _ _ _ Hlcb). reflexivity.
    + exact (IH2 HsA2 HuA2 E1 x B0 E2 Gc1 qc Gc3 b0 Gb Logic.eq_refl EGc Sc1 Hb).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH3 y Hy1 (typing_strip _ _ _ _ (Hty3 y Hy1)) (typing_uniq _ _ _ _ (Hty3 y Hy1))
        (y ~ Tm a_TyUnit ++ E1) x B0 E2 (y ~ (r, Tm a_TyUnit) ++ K1) u K3 b0 Gb Logic.eq_refl
        ltac:(rewrite EK; reflexivity) ltac:(simpl; rewrite SK1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
  - (* T_Box *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. subst G.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    apply T_Box.
    exact (IH (typing_strip _ _ _ _ Hty) (typing_uniq _ _ _ _ Hty) E1 x B0 E2 G1 q0 G3 b0 Gb Logic.eq_refl Logic.eq_refl Hs Hb).
  - (* T_box *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    destruct (sh_mul_case _ _ _ _ _ _ _ _ _ b0 Gb HG Hs Hs3 HsGb) as (H1 & u & H3 & EH & SH1 & SH3 & Eq).
    rewrite Eq. apply T_box.
    exact (IH (typing_strip _ _ _ _ Hty) (typing_uniq _ _ _ _ Hty) E1 x B0 E2 H1 u H3 b0 Gb Logic.eq_refl EH SH1 Hb).
  - (* T_letbox *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty2) as HsA2.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty3) as HsA3.
    destruct (strip_mid _ _ _ _ _ HsA3) as (K1 & u & K3 & EK & SK1 & SK3).
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb (Logic.eq_trans HsA1 (Logic.eq_sym HsA2)) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    rewrite Eq. rewrite (ln_open_subst _ _ _ _ Hlcb).
    eapply T_letbox with (L := L `union` {{x}}) (G3 := substG b0 x K1 ++ cF Gb u K3).
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH2 y Hy1 (typing_strip _ _ _ _ (Hty2 y Hy1)) (typing_uniq _ _ _ _ (Hty2 y Hy1))
        (y ~ Tm A ++ E1) x B0 E2 (y ~ (q, Tm A) ++ Gc1) qc Gc3 b0 Gb Logic.eq_refl
        ltac:(rewrite EGc; reflexivity) ltac:(simpl; rewrite Sc1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      rewrite (ln_open_subst _ _ _ _ Hlcb) in IHr.
      rewrite (sh_subst_box _ _ _ _ Hyx) in IHr.
      exact IHr.
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH3 y Hy1 (typing_strip _ _ _ _ (Hty3 y Hy1)) (typing_uniq _ _ _ _ (Hty3 y Hy1))
        (y ~ Tm (a_Box q A) ++ E1) x B0 E2 (y ~ (r, Tm (a_Box q A)) ++ K1) u K3 b0 Gb Logic.eq_refl
        ltac:(rewrite EK; reflexivity) ltac:(simpl; rewrite SK1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
  - (* T_sum *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (typing_strip _ _ _ _ Hty2) as HsA2.
    pose proof (typing_uniq _ _ _ _ Hty2) as HuA2.
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb (Logic.eq_trans HsA1 (Logic.eq_sym HsA2)) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    rewrite Eq.
    eapply T_sum.
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + exact (IH2 HsA2 HuA2 E1 x B0 E2 Gc1 qc Gc3 b0 Gb Logic.eq_refl EGc Sc1 Hb).
  - (* T_inj1 *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. subst G.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    destruct (sh_dec _ _ _ _ Hty2 E1 x B0 E2 Logic.eq_refl) as (K1 & u & K3 & EK & SK1 & SK3).
    eapply T_inj1.
    + exact (IH1 (typing_strip _ _ _ _ Hty1) (typing_uniq _ _ _ _ Hty1) E1 x B0 E2 G1 q0 G3 b0 Gb Logic.eq_refl Logic.eq_refl Hs Hb).
    + exact (IH2 (typing_strip _ _ _ _ Hty2) (typing_uniq _ _ _ _ Hty2) E1 x B0 E2 K1 u K3 b0 Gb Logic.eq_refl EK SK1 Hb).
  - (* T_inj2 *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. subst G.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    destruct (sh_dec _ _ _ _ Hty2 E1 x B0 E2 Logic.eq_refl) as (K1 & u & K3 & EK & SK1 & SK3).
    eapply T_inj2.
    + exact (IH1 (typing_strip _ _ _ _ Hty1) (typing_uniq _ _ _ _ Hty1) E1 x B0 E2 G1 q0 G3 b0 Gb Logic.eq_refl Logic.eq_refl Hs Hb).
    + exact (IH2 (typing_strip _ _ _ _ Hty2) (typing_uniq _ _ _ _ Hty2) E1 x B0 E2 K1 u K3 b0 Gb Logic.eq_refl EK SK1 Hb).
  - (* T_case *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (typing_strip _ _ _ _ Hty2) as HsA2.
    pose proof (typing_uniq _ _ _ _ Hty2) as HuA2.
    pose proof (typing_strip _ _ _ _ Hty3) as HsA3.
    pose proof (typing_uniq _ _ _ _ Hty3) as HuA3.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty4) as HsA4.
    destruct (strip_mid _ _ _ _ _ HsA4) as (K1 & u & K3 & EK & SK1 & SK3).
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb
      (Logic.eq_trans (strip_mul _ _) (Logic.eq_trans HsA1 (Logic.eq_sym HsA2))) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    destruct (sh_mul_case _ _ _ _ _ _ _ _ _ b0 Gb EGa Sa1 Sa3 HsGb)
      as (H1 & u1 & H3 & EH & SH1 & SH3 & Eq2).
    rewrite Eq. rewrite Eq2. rewrite (ln_open_subst _ _ _ _ Hlcb).
    eapply T_case with (L := L `union` {{x}}) (G3 := substG b0 x K1 ++ cF Gb u K3)
      (B1 := subst_tm_tm b0 x B1) (B2 := subst_tm_tm b0 x B2).
    + exact Hq.
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 H1 u1 H3 b0 Gb Logic.eq_refl EH SH1 Hb).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (f_equal (subst_tm_tm b0 x) (HB1 y Hy1)) as E.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in E.
      rewrite (ln_open_subst _ _ _ _ Hlcb) in E.
      rewrite (sh_subst_inj1 _ _ _ Hyx) in E.
      exact E.
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (f_equal (subst_tm_tm b0 x) (HB2 y Hy1)) as E.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in E.
      rewrite (ln_open_subst _ _ _ _ Hlcb) in E.
      rewrite (sh_subst_inj2 _ _ _ Hyx) in E.
      exact E.
    + exact (IH2 HsA2 HuA2 E1 x B0 E2 Gc1 qc Gc3 b0 Gb Logic.eq_refl EGc Sc1 Hb).
    + exact (IH3 HsA3 HuA3 E1 x B0 E2 Gc1 qc Gc3 b0 Gb Logic.eq_refl EGc Sc1 Hb).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH4 y Hy1 (typing_strip _ _ _ _ (Hty4 y Hy1)) (typing_uniq _ _ _ _ (Hty4 y Hy1))
        (y ~ Tm (a_Sum A1 A2) ++ E1) x B0 E2 (y ~ (r, Tm (a_Sum A1 A2)) ++ K1) u K3 b0 Gb Logic.eq_refl
        ltac:(rewrite EK; reflexivity) ltac:(simpl; rewrite SK1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
  - (* T_Sigma *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty2) as HsA2.
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb (Logic.eq_trans HsA1 (Logic.eq_sym HsA2)) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    rewrite Eq.
    eapply T_Sigma with (L := L `union` {{x}}).
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH2 y Hy1 (typing_strip _ _ _ _ (Hty2 y Hy1)) (typing_uniq _ _ _ _ (Hty2 y Hy1))
        (y ~ Tm A ++ E1) x B0 E2 (y ~ (r, Tm A) ++ Gc1) qc Gc3 b0 Gb Logic.eq_refl
        ltac:(rewrite EGc; reflexivity) ltac:(simpl; rewrite Sc1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
  - (* T_Tensor *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (typing_strip _ _ _ _ Hty2) as HsA2.
    pose proof (typing_uniq _ _ _ _ Hty2) as HuA2.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty3) as HsA3.
    destruct (strip_mid _ _ _ _ _ HsA3) as (K1 & u & K3 & EK & SK1 & SK3).
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb
      (Logic.eq_trans (strip_mul _ _) (Logic.eq_trans HsA1 (Logic.eq_sym HsA2))) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    destruct (sh_mul_case _ _ _ _ _ _ _ _ _ b0 Gb EGa Sa1 Sa3 HsGb)
      as (H1 & u1 & H3 & EH & SH1 & SH3 & Eq2).
    rewrite Eq. rewrite Eq2.
    eapply T_Tensor with (L := L `union` {{x}}) (G3 := substG b0 x K1 ++ cF Gb u K3).
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 H1 u1 H3 b0 Gb Logic.eq_refl EH SH1 Hb).
    + pose proof (IH2 HsA2 HuA2 E1 x B0 E2 Gc1 qc Gc3 b0 Gb Logic.eq_refl EGc Sc1 Hb) as IHr.
      rewrite (ln_open_subst _ _ _ _ Hlcb) in IHr.
      exact IHr.
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH3 y Hy1 (typing_strip _ _ _ _ (Hty3 y Hy1)) (typing_uniq _ _ _ _ (Hty3 y Hy1))
        (y ~ Tm A ++ E1) x B0 E2 (y ~ (r, Tm A) ++ K1) u K3 b0 Gb Logic.eq_refl
        ltac:(rewrite EK; reflexivity) ltac:(simpl; rewrite SK1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
  - (* T_Spread *)
    rewrite HE in HsG; rewrite HE in Hu; subst D5. rewrite HG in HsG.
    sh_pre2 HsG Hs Hb Hu Hs3 HsGb Hlcb Hu12 Hx1 Hx2.
    subst A.
    pose proof (typing_strip _ _ _ _ Hty1) as HsA1.
    pose proof (typing_uniq _ _ _ _ Hty1) as HuA1.
    pose proof (sh_strip_bind2 _ _ _ _ _ _ _ Hty2) as HsA2.
    pose proof (sh_strip_bind _ _ _ _ _ _ _ Hty3) as HsA3.
    destruct (strip_mid _ _ _ _ _ HsA3) as (K1 & u & K3 & EK & SK1 & SK3).
    destruct (sh_plus_case _ _ _ _ _ _ _ _ _ b0 Gb (Logic.eq_trans HsA1 (Logic.eq_sym HsA2)) HG Hs Hs3 HsGb)
      as (Ga1 & qa & Ga3 & Gc1 & qc & Gc3 & EGa & EGc & Sa1 & Sc1 & Sa3 & Sc3 & Eq).
    rewrite Eq. rewrite (ln_open_subst _ _ _ _ Hlcb).
    eapply T_Spread with (L := L `union` {{x}} `union` fv_tm_tm b0) (G3 := substG b0 x K1 ++ cF Gb u K3)
      (q := q) (A1 := subst_tm_tm b0 x A1) (A2 := subst_tm_tm b0 x A2).
    + reflexivity.
    + exact (IH1 HsA1 HuA1 E1 x B0 E2 Ga1 qa Ga3 b0 Gb Logic.eq_refl EGa Sa1 Hb).
    + intros x' Hx' y' Hy'.
      assert (Hx'1 : x' `notin` L) by fsetdec. assert (Hx'x : x' <> x) by fsetdec.
      assert (Hy'1 : y' `notin` L `union` {{x'}}) by fsetdec.
      assert (Hy'x : y' <> x) by fsetdec. assert (Hy'fv : y' `notin` fv_tm_tm b0) by fsetdec.
      assert (Hy'x' : y' <> x') by fsetdec.
      pose proof (IH2 x' Hx'1 y' Hy'1 (typing_strip _ _ _ _ (Hty2 x' Hx'1 y' Hy'1)) (typing_uniq _ _ _ _ (Hty2 x' Hx'1 y' Hy'1))
        (x' ~ Tm A1 ++ E1) x B0 E2 (x' ~ (q, Tm A1) ++ Gc1) qc Gc3 b0 Gb Logic.eq_refl
        ltac:(rewrite EGc; reflexivity) ltac:(simpl; rewrite Sc1; reflexivity) Hb) as IHr.
      rewrite sh_subst_pi in IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hx'x) in IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hx'x) in IHr.
      rewrite (ln_subst_close _ _ _ _ Hlcb Hy'fv Hy'x) in IHr.
      rewrite (ln_open_subst _ _ _ _ Hlcb) in IHr.
      rewrite (sh_subst_tensor _ _ _ _ Hx'x Hy'x) in IHr.
      exact IHr.
    + intros y Hy.
      assert (Hy1 : y `notin` L) by fsetdec. assert (Hyx : y <> x) by fsetdec.
      pose proof (IH3 y Hy1 (typing_strip _ _ _ _ (Hty3 y Hy1)) (typing_uniq _ _ _ _ (Hty3 y Hy1))
        (y ~ Tm (a_Sigma q A1 A2) ++ E1) x B0 E2 (y ~ (r, Tm (a_Sigma q A1 A2)) ++ K1) u K3 b0 Gb Logic.eq_refl
        ltac:(rewrite EK; reflexivity) ltac:(simpl; rewrite SK1; reflexivity) Hb) as IHr.
      rewrite (ln_open_subst_var _ _ _ _ Hlcb Hyx) in IHr.
      exact IHr.
Qed.
End SubstSection.

(* ===== Main ===== *)

(** ---------- generic helpers ---------- *)

Lemma ma_ctx_sub_refl_typing : forall E G a A, Typing E G a A -> ctx_sub E G G.
Proof.
  intros. apply ctx_sub_refl. eapply typing_strip; eauto. eapply typing_uniq; eauto.
Qed.

Lemma ma_strip_cons : forall x q A G E, strip ((x ~ (q, Tm A)) ++ G) = (x ~ Tm A) ++ E -> strip G = E.
Proof.
  intros. unfold strip in H. simpl in H. injection H as H. exact H.
Qed.

Lemma ma_strip_cons_inv : forall G x A E, strip G = (x ~ Tm A) ++ E ->
  exists q G', G = (x ~ (q, Tm A)) ++ G' /\ strip G' = E.
Proof.
  intros G x A E H. destruct G as [|[y [q s]] G']; simpl in H; [discriminate|].
  injection H as H1 H2 H3. subst. exists q, G'. split; reflexivity.
Qed.

(** closed typings are available in every context *)
Lemma ma_closed_in_ctx : forall t T0, Typing nil nil t T0 ->
  forall E G a A, Typing E G a A -> exists G', Typing E G' t T0.
Proof.
  intros t T0 Ht E G a A H.
  induction H; try (exists nil; exact Ht; fail);
  match goal with
  | IH : exists G', Typing _ G' t T0 |- _ =>
      destruct IH as [G' IH]; first [ eexists; eassumption | eexists; eapply T_weak; eauto ]
  end.
Qed.

Lemma ma_type_typed : forall E G a A, Typing E G a A -> exists G', Typing E G' a_Type a_Type.
Proof. intros. eapply ma_closed_in_ctx; [apply T_type|eauto]. Qed.

Lemma ma_unit_typed : forall E G a A, Typing E G a A -> exists G', Typing E G' a_TyUnit a_Type.
Proof. intros. eapply ma_closed_in_ctx; [apply T_Unit|eauto]. Qed.

(** ---------- inversion for type formers ---------- *)

Lemma ma_Pi_inv : forall E G P T, Typing E G P T -> forall q A B, P = a_Pi q A B ->
  (exists G1, Typing E G1 A a_Type) /\
  exists (L:vars) r G2, forall x, x `notin` L ->
    Typing ((x ~ Tm A) ++ E) ((x ~ (r, Tm A)) ++ G2) (open_tm_wrt_tm B (a_Var_f x)) a_Type.
Proof.
  intros E G P T H. induction H; intros q' A' B' Heq; try discriminate Heq.
  - eapply IHTyping; eauto.
  - destruct (IHTyping1 _ _ _ Heq) as [[G1' HA] [L [r [G2' HB]]]].
    split.
    + exists (x ~ (Irr, Tm A) ++ G1'). eapply T_weak; eauto.
    + exists (L `union` {{x}}), r, (x ~ (Irr, Tm A) ++ G2'). intros y Hy.
      eapply (weakening_mid _ _ _ _ (HB y ltac:(fsetdec)) (y ~ Tm A') D5 (y ~ (r, Tm A')) G2' x A G2);
        try reflexivity; try eassumption.
      simpl. fsetdec.
  - inversion Heq; subst. split; [eauto|]. eauto.
  - eapply IHTyping1; eauto.
Qed.

Lemma ma_Sigma_inv : forall E G P T, Typing E G P T -> forall q A B, P = a_Sigma q A B ->
  (exists G1, Typing E G1 A a_Type) /\
  exists (L:vars) r G2, forall x, x `notin` L ->
    Typing ((x ~ Tm A) ++ E) ((x ~ (r, Tm A)) ++ G2) (open_tm_wrt_tm B (a_Var_f x)) a_Type.
Proof.
  intros E G P T H. induction H; intros q' A' B' Heq; try discriminate Heq.
  - eapply IHTyping; eauto.
  - destruct (IHTyping1 _ _ _ Heq) as [[G1' HA] [L [r [G2' HB]]]].
    split.
    + exists (x ~ (Irr, Tm A) ++ G1'). eapply T_weak; eauto.
    + exists (L `union` {{x}}), r, (x ~ (Irr, Tm A) ++ G2'). intros y Hy.
      eapply (weakening_mid _ _ _ _ (HB y ltac:(fsetdec)) (y ~ Tm A') D5 (y ~ (r, Tm A')) G2' x A G2);
        try reflexivity; try eassumption.
      simpl. fsetdec.
  - eapply IHTyping1; eauto.
  - inversion Heq; subst. split; [eauto|]. eauto.
Qed.

Lemma ma_Box_inv : forall E G P T, Typing E G P T -> forall q A, P = a_Box q A ->
  exists G1, Typing E G1 A a_Type.
Proof.
  intros E G P T H. induction H; intros q' A' Heq; try discriminate Heq.
  - eapply IHTyping; eauto.
  - destruct (IHTyping1 _ _ Heq) as [G1' HA].
    exists (x ~ (Irr, Tm A) ++ G1'). eapply T_weak; eauto.
  - eapply IHTyping1; eauto.
  - inversion Heq; subst. eauto.
Qed.

Lemma ma_Sum_inv : forall E G P T, Typing E G P T -> forall A1 A2, P = a_Sum A1 A2 ->
  (exists G1, Typing E G1 A1 a_Type) /\ (exists G2, Typing E G2 A2 a_Type).
Proof.
  intros E G P T H. induction H; intros A1' A2' Heq; try discriminate Heq.
  - eapply IHTyping; eauto.
  - destruct (IHTyping1 _ _ Heq) as [[G1' HA] [G2' HB]].
    split; [exists (x ~ (Irr, Tm A) ++ G1') | exists (x ~ (Irr, Tm A) ++ G2')]; eapply T_weak; eauto.
  - eapply IHTyping1; eauto.
  - inversion Heq; subst. split; eauto.
Qed.

(** ---------- inversion for introduction forms ---------- *)

Lemma ma_Lam_inv : forall E G t T, Typing E G t T -> forall q A a, t = a_Lam q A a ->
  exists B G' G2 (L:vars),
    (forall x, x `notin` L -> Typing ((x ~ Tm A) ++ E) ((x ~ (q, Tm A)) ++ G') (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    Typing E G2 A a_Type /\ ctx_sub E G' G /\ Beta (a_Pi q A B) T.
Proof.
  intros E G t T H. induction H; intros q' A' a' Heq; try discriminate Heq.
  - destruct (IHTyping _ _ _ Heq) as [B [G' [G3 [L [K1 [K2 [K3 K4]]]]]]].
    exists B, G', G3, L. repeat split; auto. eapply ctx_sub_trans; eauto.
  - destruct (IHTyping1 _ _ _ Heq) as [B' [G' [G3 [L [K1 [K2 [K3 K4]]]]]]].
    exists B', (x ~ (Irr, Tm A) ++ G'), (x ~ (Irr, Tm A) ++ G3), (L `union` {{x}}).
    repeat split; auto.
    + intros y Hy.
      eapply (weakening_mid _ _ _ _ (K1 y ltac:(fsetdec)) (y ~ Tm A') D5 (y ~ (q', Tm A')) G' x A G2);
        try reflexivity; try eassumption.
      simpl. fsetdec.
    + eapply T_weak; eauto.
    + eapply CS_ConsTm; eauto using qleb_refl.
  - inversion Heq; subst.
    pose proof (T_lam _ _ _ _ _ _ _ _ H H1) as Hd.
    exists B, G1, G2, L. repeat split; auto.
    + eapply ma_ctx_sub_refl_typing; eauto.
    + apply B_Refl. destruct (typing_lc _ _ _ _ Hd) as [_ ?]. auto.
  - destruct (IHTyping1 _ _ _ Heq) as [B' [G' [G3 [L [K1 [K2 [K3 K4]]]]]]].
    exists B', G', G3, L. repeat split; auto. eapply B_Trans; eauto.
Qed.

Lemma ma_box_inv : forall E G t T, Typing E G t T -> forall q a, t = a_box q a ->
  exists G0 A', Typing E G0 a A' /\ ctx_sub E (ctx_mul q G0) G /\ Beta (a_Box q A') T.
Proof.
  intros E G t T H. induction H; intros q' a' Heq; try discriminate Heq.
  - destruct (IHTyping _ _ Heq) as [G0 [A' [K1 [K2 K3]]]]. exists G0, A'. repeat split; auto.
    eapply ctx_sub_trans; eauto.
  - destruct (IHTyping1 _ _ Heq) as [G0 [A' [K1 [K2 K3]]]].
    exists (x ~ (Irr, Tm A) ++ G0), A'. repeat split; auto.
    + eapply T_weak; eauto.
    + unfold ctx_mul in *. simpl. rewrite qmul_0_r.
      eapply CS_ConsTm; eauto using qleb_refl.
  - destruct (IHTyping1 _ _ Heq) as [G0 [A' [K1 [K2 K3]]]].
    exists G0, A'. repeat split; auto. eapply B_Trans; eauto.
  - inversion Heq; subst.
    pose proof (T_box _ q' _ _ _ H) as Hd.
    exists G, A. repeat split; auto.
    + apply ctx_sub_refl.
      * rewrite strip_mul. eapply typing_strip; eauto.
      * eapply typing_uniq; eauto.
    + apply B_Refl. destruct (typing_lc _ _ _ _ Hd) as [_ ?]. auto.
Qed.

Lemma ma_inj1_inv : forall E G t T, Typing E G t T -> forall a, t = a_Inj1 a ->
  exists A1 A2 G0 G', Typing E G0 a A1 /\ Typing E G' A2 a_Type /\ ctx_sub E G0 G /\ Beta (a_Sum A1 A2) T.
Proof.
  intros E G t T H. induction H; intros a' Heq; try discriminate Heq.
  - destruct (IHTyping _ Heq) as [A1 [A2 [G0 [G' [K1 [K2 [K3 K4]]]]]]].
    exists A1, A2, G0, G'. repeat split; auto. eapply ctx_sub_trans; eauto.
  - destruct (IHTyping1 _ Heq) as [A1 [A2 [G0 [G' [K1 [K2 [K3 K4]]]]]]].
    exists A1, A2, (x ~ (Irr, Tm A) ++ G0), (x ~ (Irr, Tm A) ++ G'). repeat split; auto.
    + eapply T_weak; eauto.
    + eapply T_weak; eauto.
    + eapply CS_ConsTm; eauto using qleb_refl.
  - destruct (IHTyping1 _ Heq) as [A1 [A2 [G0 [G' [K1 [K2 [K3 K4]]]]]]].
    exists A1, A2, G0, G'. repeat split; auto. eapply B_Trans; eauto.
  - inversion Heq; subst.
    pose proof (T_inj1 _ _ _ _ _ _ H H0) as Hd.
    exists A1, A2, G, G1. repeat split; auto.
    + eapply ma_ctx_sub_refl_typing; eauto.
    + apply B_Refl. destruct (typing_lc _ _ _ _ Hd) as [_ ?]. auto.
Qed.

Lemma ma_inj2_inv : forall E G t T, Typing E G t T -> forall a, t = a_Inj2 a ->
  exists A1 A2 G0 G', Typing E G0 a A2 /\ Typing E G' A1 a_Type /\ ctx_sub E G0 G /\ Beta (a_Sum A1 A2) T.
Proof.
  intros E G t T H. induction H; intros a' Heq; try discriminate Heq.
  - destruct (IHTyping _ Heq) as [A1 [A2 [G0 [G' [K1 [K2 [K3 K4]]]]]]].
    exists A1, A2, G0, G'. repeat split; auto. eapply ctx_sub_trans; eauto.
  - destruct (IHTyping1 _ Heq) as [A1 [A2 [G0 [G' [K1 [K2 [K3 K4]]]]]]].
    exists A1, A2, (x ~ (Irr, Tm A) ++ G0), (x ~ (Irr, Tm A) ++ G'). repeat split; auto.
    + eapply T_weak; eauto.
    + eapply T_weak; eauto.
    + eapply CS_ConsTm; eauto using qleb_refl.
  - destruct (IHTyping1 _ Heq) as [A1 [A2 [G0 [G' [K1 [K2 [K3 K4]]]]]]].
    exists A1, A2, G0, G'. repeat split; auto. eapply B_Trans; eauto.
  - inversion Heq; subst.
    pose proof (T_inj2 _ _ _ _ _ _ H H0) as Hd.
    exists A1, A2, G, G1. repeat split; auto.
    + eapply ma_ctx_sub_refl_typing; eauto.
    + apply B_Refl. destruct (typing_lc _ _ _ _ Hd) as [_ ?]. auto.
Qed.

Lemma ma_Tensor_inv : forall E G t T, Typing E G t T -> forall a b, t = a_Tensor a b ->
  exists q A B G1 G2 (L:vars) G3 r,
    Typing E G1 a A /\ Typing E G2 b (open_tm_wrt_tm B a) /\
    (forall x, x `notin` L -> Typing ((x ~ Tm A) ++ E) ((x ~ (r, Tm A)) ++ G3) (open_tm_wrt_tm B (a_Var_f x)) a_Type) /\
    ctx_sub E (ctx_plus (ctx_mul q G1) G2) G /\ Beta (a_Sigma q A B) T.
Proof.
  intros E G t T H. induction H; intros a' b' Heq; try discriminate Heq.
  - destruct (IHTyping _ _ Heq) as [q [A0 [B0 [G1' [G2' [L [G3 [r [K1 [K2 [K3 [K4 K5]]]]]]]]]]]].
    exists q, A0, B0, G1', G2', L, G3, r. repeat split; auto. eapply ctx_sub_trans; eauto.
  - destruct (IHTyping1 _ _ Heq) as [q [A' [B0 [G1' [G2' [L [G3 [r [K1 [K2 [K3 [K4 K5]]]]]]]]]]]].
    exists q, A', B0, (x ~ (Irr, Tm A) ++ G1'), (x ~ (Irr, Tm A) ++ G2'), (L `union` {{x}}),
      (x ~ (Irr, Tm A) ++ G3), r. repeat split; auto.
    + eapply T_weak; eauto.
    + eapply T_weak; eauto.
    + intros y Hy.
      eapply (weakening_mid _ _ _ _ (K3 y ltac:(fsetdec)) (y ~ Tm A') D5 (y ~ (r, Tm A')) G3 x A G2);
        try reflexivity; try eassumption.
      simpl. fsetdec.
    + unfold ctx_mul, ctx_plus in *. simpl. rewrite qmul_0_r qplus_0_l.
      eapply CS_ConsTm; eauto using qleb_refl.
  - destruct (IHTyping1 _ _ Heq) as [q [A' [B0 [G1' [G2' [L [G3 [r [K1 [K2 [K3 [K4 K5]]]]]]]]]]]].
    exists q, A', B0, G1', G2', L, G3, r. repeat split; auto. eapply B_Trans; eauto.
  - inversion Heq; subst.
    pose proof (T_Tensor _ _ q _ _ _ _ _ _ _ _ H H0 H1) as Hd.
    exists q, A, B, G1, G2, L, G3, r. repeat split; auto.
    + apply ctx_sub_refl.
      * eapply typing_strip; eauto.
      * eapply typing_uniq; eauto.
    + apply B_Refl. destruct (typing_lc _ _ _ _ Hd) as [_ ?]. auto.
Qed.

Lemma ma_TmUnit_inv : forall E G t T, Typing E G t T -> t = a_TmUnit ->
  ctx_sub E (zeros E) G /\ Beta a_TyUnit T.
Proof.
  intros E G t T H. induction H; intros Heq; try discriminate Heq.
  - destruct (IHTyping Heq) as [K1 K2]. split; auto. eapply ctx_sub_trans; eauto.
  - destruct (IHTyping1 Heq) as [K1 K2]. split; auto.
    simpl. eapply CS_ConsTm; eauto using qleb_refl.
  - destruct (IHTyping1 Heq) as [K1 K2]. split; auto. eapply B_Trans; eauto.
  - split.
    + simpl. constructor.
    + apply B_Refl. constructor.
Qed.

(** ---------- substitution helpers ---------- *)

Lemma ma_subst0 : forall E y C r G t T b Gb,
  Typing ((y ~ Tm C) ++ E) ((y ~ (r, Tm C)) ++ G) t T ->
  Typing E Gb b C ->
  Typing E (ctx_plus G (ctx_mul r Gb)) (subst_tm_tm b y t) (subst_tm_tm b y T).
Proof.
  intros E y C r G t T b Gb H H0.
  pose proof (subst_typing _ _ _ _ H nil y C E nil r G b Gb Logic.eq_refl Logic.eq_refl Logic.eq_refl H0) as H1.
  simpl in H1. unfold cF in H1. exact H1.
Qed.

Lemma ma_body_subst : forall E C r G t T (L:vars) b Gb,
  (forall y, y `notin` L -> Typing ((y ~ Tm C) ++ E) ((y ~ (r, Tm C)) ++ G)
        (open_tm_wrt_tm t (a_Var_f y)) (open_tm_wrt_tm T (a_Var_f y))) ->
  Typing E Gb b C ->
  Typing E (ctx_plus G (ctx_mul r Gb)) (open_tm_wrt_tm t b) (open_tm_wrt_tm T b).
Proof.
  intros E C r G t T L b Gb H H0.
  destruct (atom_fresh (L `union` fv_tm_tm t `union` fv_tm_tm T)) as [y Hy].
  pose proof (ma_subst0 _ _ _ _ _ _ _ _ _ (H y ltac:(fsetdec)) H0) as H1.
  rewrite <- (ln_subst_intro t b y) in H1; [|fsetdec].
  rewrite <- (ln_subst_intro T b y) in H1; [|fsetdec].
  exact H1.
Qed.

Lemma ma_beta_open_arg : forall B a a', (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) ->
  Beta a a' -> Beta (open_tm_wrt_tm B a) (open_tm_wrt_tm B a').
Proof.
  intros B a a' Hlc Hb.
  destruct (atom_fresh (fv_tm_tm B)) as [x Hx].
  rewrite (ln_subst_intro B a x Hx) (ln_subst_intro B a' x Hx).
  apply subst_Beta; [assumption|]. apply B_Refl. apply Hlc.
Qed.

Lemma ma_beta_Pi_open : forall q A B q' A' B' b, lc_tm b ->
  Beta (a_Pi q A B) (a_Pi q' A' B') -> Beta (open_tm_wrt_tm B b) (open_tm_wrt_tm B' b).
Proof.
  intros q A B q' A' B' b Hb Hbeta.
  destruct (atom_fresh (fv_tm_tm B `union` fv_tm_tm B')) as [x Hx].
  rewrite (ln_subst_intro B b x ltac:(fsetdec)).
  rewrite (ln_subst_intro B' b x ltac:(fsetdec)).
  apply subst_Beta1; [assumption|].
  eapply invert_Beta_a_Pi2; eauto.
Qed.

Lemma ma_rename : forall E G A r x0 x t T Gc,
  Typing ((x0 ~ Tm A) ++ E) ((x0 ~ (r, Tm A)) ++ G) t T ->
  Typing E Gc A a_Type -> x `notin` dom E -> x <> x0 ->
  Typing ((x ~ Tm A) ++ E) ((x ~ (r, Tm A)) ++ G)
    (subst_tm_tm (a_Var_f x) x0 t) (subst_tm_tm (a_Var_f x) x0 T).
Proof.
  intros E G A r x0 x t T Gc H HA Hx Hne.
  assert (Hxd : x `notin` dom ((x0 ~ Tm A) ++ E)) by (rewrite dom_app dom_one; fsetdec).
  pose proof (weakening_mid _ _ _ _ H (x0 ~ Tm A) E (x0 ~ (r, Tm A)) G x A Gc Logic.eq_refl Logic.eq_refl Logic.eq_refl HA Hxd) as Hw.
  pose proof (T_var _ _ _ _ Hx HA) as Hv.
  pose proof (ma_subst0 _ _ _ _ _ _ _ _ _ Hw Hv) as H2.
  assert (HsG : strip G = E).
  { pose proof (typing_strip _ _ _ _ H) as S. eapply ma_strip_cons; eauto. }
  assert (HsGc : strip Gc = E) by (eapply typing_strip; eauto).
  assert (Hgr : ctx_plus (x ~ (Irr, Tm A) ++ G) (ctx_mul r (x ~ (Lin, Tm A) ++ ctx_mul Irr Gc))
                = (x ~ (r, Tm A)) ++ G).
  { unfold ctx_mul at 1. simpl. fold (ctx_mul r (ctx_mul Irr Gc)).
    rewrite ctx_mul_mul qmul_0_r ctx_mul_0 HsGc.
    rewrite -HsG ctx_plus_zeros_r qmul_1_r. rewrite (qplus_0_l r). reflexivity. }
  rewrite Hgr in H2. exact H2.
Qed.

(** ---------- regularity ---------- *)

Lemma ma_regularity : forall E G a A, Typing E G a A -> exists G', Typing E G' A a_Type.
Proof.
  intros E G a A H.
  induction H as [
    D5 G2 a A G1 H IH Hs
  |
  | D5 x A G Hx H IH
  | D5 x A G1 a B G2 Hx H IH H' IH'
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 G1 q A a B G2 H1 IH1 H2 IH2
  | D5 G1 q G2 a b B A H1 IH1 H2 IH2
  | D5 G1 a B A G2 H1 IH1 H2 IH2 Hb
  |
  |
  | L D5 G1 G2 a b r B B1 G3 H1 IH1 Heq H2 IH2 H3 IH3
  | D5 G q A H IH
  | D5 q G a A H IH
  | L D5 G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3
  | D5 G1 G2 A1 A2 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 E1 E2 H2 IH2 H3 IH3 H4 IH4
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3
  | L D5 G1 G2 a b r A B q A1 A2 G3 Heq H1 IH1 H2 IH2 H3 IH3 ].
  - exact IH.
  - exists nil. apply T_type.
  - exists (x ~ (Irr, Tm A) ++ G). eapply T_weak; eauto.
  - destruct IH as [G' IH]. exists (x ~ (Irr, Tm A) ++ G'). eapply T_weak; eauto.
  - eapply ma_type_typed; eauto.
  - (* lam *)
    destruct (atom_fresh (L `union` fv_tm_tm B `union` dom D5)) as [x0 Hx0].
    destruct (IH1 x0 ltac:(fsetdec)) as [G' IH].
    pose proof (typing_strip _ _ _ _ IH) as Hs.
    destruct (ma_strip_cons_inv _ _ _ _ Hs) as [r [G'' [-> Hs']]].
    exists (ctx_plus G2 G'').
    eapply (T_pi (dom D5 `union` {{x0}}) D5 G2 G'' q A B r H2).
    intros x Hx.
    pose proof (ma_rename _ _ _ _ _ x _ _ _ IH H2 ltac:(fsetdec) ltac:(fsetdec)) as Hr.
    simpl in Hr.
    rewrite -(ln_subst_intro B (a_Var_f x) x0 ltac:(fsetdec)) in Hr. exact Hr.
  - (* app *)
    destruct IH1 as [G' IH].
    destruct (ma_Pi_inv _ _ _ _ IH _ _ _ Logic.eq_refl) as [_ [L' [r [G2' HB]]]].
    exists (ctx_plus G2' (ctx_mul r G2)).
    eapply ma_body_subst with (T := a_Type); eauto.
  - exists G2. exact H2.
  - exists nil. apply T_Unit.
  - exists nil. apply T_type.
  - exists (ctx_plus G3 (ctx_mul r G1)).
    eapply ma_body_subst with (T := a_Type); eauto.
  - eapply ma_type_typed; eauto.
  - destruct IH as [G' IH]. exists G'. apply T_Box. exact IH.
  - exists (ctx_plus G3 (ctx_mul r G1)).
    eapply ma_body_subst with (T := a_Type); eauto.
  - eapply ma_type_typed; eauto.
  - destruct IH1 as [G' IH]. exists (ctx_plus G' G1). eapply T_sum; eauto.
  - destruct IH1 as [G' IH]. exists (ctx_plus G1 G'). eapply T_sum; eauto.
  - exists (ctx_plus G3 (ctx_mul r G1)).
    eapply ma_body_subst with (T := a_Type); eauto.
  - eapply ma_type_typed; eauto.
  - destruct IH1 as [G' IH]. exists (ctx_plus G' G3). eapply T_Sigma; eauto.
  - exists (ctx_plus G3 (ctx_mul r G1)).
    eapply ma_body_subst with (T := a_Type); eauto.
Qed.

(** ---------- preservation: beta cases ---------- *)

Lemma ma_conv_step : forall E G t B a a' Gt,
  Typing E G t (open_tm_wrt_tm B a') -> Typing E Gt (open_tm_wrt_tm B a) a_Type ->
  (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) -> Step a a' ->
  Typing E G t (open_tm_wrt_tm B a).
Proof.
  intros E G t B a a' Gt H1 H2 H3 Hs.
  eapply T_conv; [exact H1 | exact H2 |].
  apply ma_beta_open_arg; [exact H3|]. apply B_Sym. apply B_Step. exact Hs.
Qed.

Lemma ma_pres_app : forall D5 G1 G2 q0 A0 a0 q A B b,
  Typing D5 G1 (a_Lam q0 A0 a0) (a_Pi q A B) -> Typing D5 G2 b A ->
  Typing D5 (ctx_plus G1 (ctx_mul q G2)) (open_tm_wrt_tm a0 b) (open_tm_wrt_tm B b).
Proof.
  intros D5 G1 G2 q0 A0 a0 q A B b H1 H2.
  destruct (typing_lc _ _ _ _ H2) as [Hlcb _].
  destruct (ma_Lam_inv _ _ _ _ H1 q0 A0 a0 Logic.eq_refl) as [B' [G' [G2' [L' [K1 [K2 [K3 K4]]]]]]].
  pose proof (invert_Beta_a_Pi0 K4) as Hq. subst q0.
  pose proof (invert_Beta_a_Pi1 K4) as Hbeta.
  assert (Hb' : Typing D5 G2 b A0) by (eapply T_conv; [exact H2 | exact K2 | apply B_Sym; exact Hbeta]).
  pose proof (ma_body_subst _ _ _ _ _ _ _ _ _ K1 Hb') as Hmain.
  destruct (ma_regularity _ _ _ _ H1) as [Gp Hp].
  destruct (ma_Pi_inv _ _ _ _ Hp _ _ _ Logic.eq_refl) as [_ [L2 [r [G2'' HB]]]].
  pose proof (ma_body_subst _ _ _ _ _ (a_Type) _ _ _ HB H2) as Htype.
  assert (Hbb : Beta (open_tm_wrt_tm B' b) (open_tm_wrt_tm B b)) by (eapply ma_beta_Pi_open; eauto).
  assert (Hc : Typing D5 (ctx_plus G' (ctx_mul q G2)) (open_tm_wrt_tm a0 b) (open_tm_wrt_tm B b))
    by (eapply T_conv; [exact Hmain | exact Htype | exact Hbb]).
  eapply T_sub; [exact Hc|].
  apply ctx_sub_plus; [exact K3|].
  apply ctx_sub_refl; [rewrite strip_mul; eapply typing_strip; eauto | eapply typing_uniq; eauto].
Qed.

Lemma ma_pres_unit : forall D5 G1 G2 a T b C,
  Typing D5 G1 a T -> a = a_TmUnit -> Typing D5 G2 b C -> Typing D5 (ctx_plus G1 G2) b C.
Proof.
  intros D5 G1 G2 a T b C H1 Ha H2. subst a.
  destruct (ma_TmUnit_inv _ _ _ _ H1 Logic.eq_refl) as [K1 _].
  pose proof (typing_strip _ _ _ _ H2) as S2.
  eapply T_sub; [exact H2|].
  pose proof (ctx_plus_zeros_l G2) as Hz. rewrite S2 in Hz.
  pose proof (ctx_sub_plus _ _ _ _ _ K1 (ctx_sub_refl _ G2 S2 ltac:(eapply typing_uniq; eauto))) as Hs.
  rewrite Hz in Hs. exact Hs.
Qed.

Lemma ma_subst_var_eq : forall u x, subst_tm_tm u x (a_Var_f x) = u.
Proof. intros. simpl. destruct (x == x); [reflexivity | congruence]. Qed.

Lemma ma_subst_var_ne : forall u x y, y <> x -> subst_tm_tm u x (a_Var_f y) = a_Var_f y.
Proof. intros. simpl. destruct (y == x); [congruence | reflexivity]. Qed.

Lemma ma_pres_box : forall D5 G1 G2 q0 a0 q A B b (L:vars),
  Typing D5 G1 (a_box q0 a0) (a_Box q A) ->
  (forall x, x `notin` L -> Typing ((x ~ Tm A) ++ D5) ((x ~ (q, Tm A)) ++ G2)
      (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_box q (a_Var_f x)))) ->
  Typing D5 (ctx_plus G1 G2) (open_tm_wrt_tm b a0) (open_tm_wrt_tm B (a_box q0 a0)).
Proof.
  intros D5 G1 G2 q0 a0 q A B b L H1 H2.
  destruct (typing_lc _ _ _ _ H1) as [Hlc _].
  assert (Hlca0 : lc_tm a0) by (inversion Hlc; auto).
  destruct (ma_box_inv _ _ _ _ H1 q0 a0 Logic.eq_refl) as [G0 [A' [K1 [K2 K3]]]].
  pose proof (invert_Beta_Box2 K3) as Hq. subst q0.
  pose proof (invert_Beta_Box1 K3) as Hbeta.
  destruct (ma_regularity _ _ _ _ H1) as [Gp Hp].
  destruct (ma_Box_inv _ _ _ _ Hp _ _ Logic.eq_refl) as [GA HA].
  assert (Ha0 : Typing D5 G0 a0 A) by (eapply T_conv; [exact K1 | exact HA | exact Hbeta]).
  destruct (atom_fresh (L `union` fv_tm_tm b `union` fv_tm_tm B)) as [x Hx].
  pose proof (ma_subst0 _ _ _ _ _ _ _ _ _ (H2 x ltac:(fsetdec)) Ha0) as H3.
  rewrite -(ln_subst_intro b a0 x ltac:(fsetdec)) in H3.
  rewrite (ln_open_subst B _ a0 x Hlca0) (ln_subst_fresh B a0 x ltac:(fsetdec)) in H3.
  assert (Esub : subst_tm_tm a0 x (a_box q (a_Var_f x)) = a_box q a0)
    by (change (a_box q (subst_tm_tm a0 x (a_Var_f x)) = a_box q a0); rewrite ma_subst_var_eq; reflexivity).
  rewrite Esub in H3.
  eapply T_sub; [exact H3|].
  assert (Hs2 : strip G2 = D5).
  { pose proof (typing_strip _ _ _ _ (H2 x ltac:(fsetdec))) as S. eapply ma_strip_cons; eauto. }
  assert (Hs1 : strip G1 = D5) by (eapply typing_strip; eauto).
  rewrite (ctx_plus_comm G1 G2 ltac:(congruence)).
  apply ctx_sub_plus; [|exact K2].
  apply ctx_sub_refl; [exact Hs2 | eapply typing_uniq; eauto].
Qed.

Lemma ma_beta_Sigma_open : forall q A B q' A' B' b, lc_tm b ->
  Beta (a_Sigma q A B) (a_Sigma q' A' B') -> Beta (open_tm_wrt_tm B b) (open_tm_wrt_tm B' b).
Proof.
  intros q A B q' A' B' b Hb Hbeta.
  destruct (atom_fresh (fv_tm_tm B `union` fv_tm_tm B')) as [x Hx].
  rewrite (ln_subst_intro B b x ltac:(fsetdec)).
  rewrite (ln_subst_intro B' b x ltac:(fsetdec)).
  apply subst_Beta1; [assumption|].
  eapply invert_Beta_a_Sigma2; eauto.
Qed.

Lemma ma_pres_case1 : forall D5 q G1 G2 a0 b1 A1 A2 B B1 (L:vars),
  Typing D5 G1 (a_Inj1 a0) (a_Sum A1 A2) ->
  (forall x, x `notin` L -> open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B (a_Inj1 (a_Var_f x))) ->
  Typing D5 G2 b1 (a_Pi q A1 B1) ->
  Typing D5 (ctx_plus (ctx_mul q G1) G2) (a_App b1 a0) (open_tm_wrt_tm B (a_Inj1 a0)).
Proof.
  intros D5 q G1 G2 a0 b1 A1 A2 B B1 L H1 H2 H3.
  destruct (typing_lc _ _ _ _ H1) as [Hlc _].
  assert (Hlca0 : lc_tm a0) by (inversion Hlc; auto).
  destruct (ma_inj1_inv _ _ _ _ H1 a0 Logic.eq_refl) as [A1' [A2' [G0 [G' [K1 [K2 [K3 K4]]]]]]].
  pose proof (invert_Beta_Sum1 K4) as Hbeta.
  destruct (ma_regularity _ _ _ _ H1) as [Gp Hp].
  destruct (ma_Sum_inv _ _ _ _ Hp _ _ Logic.eq_refl) as [[GA1 HA1] _].
  assert (Ha0 : Typing D5 G0 a0 A1) by (eapply T_conv; [exact K1 | exact HA1 | exact Hbeta]).
  pose proof (T_app D5 G2 q G0 b1 a0 B1 A1 H3 Ha0) as Happ.
  destruct (atom_fresh (L `union` fv_tm_tm B1 `union` fv_tm_tm B)) as [x Hx].
  assert (Et : open_tm_wrt_tm B1 a0 = open_tm_wrt_tm B (a_Inj1 a0)).
  { rewrite (ln_subst_intro B1 a0 x ltac:(fsetdec)) (H2 x ltac:(fsetdec)).
    rewrite (ln_open_subst B _ a0 x Hlca0) (ln_subst_fresh B a0 x ltac:(fsetdec)).
    change (subst_tm_tm a0 x (a_Inj1 (a_Var_f x))) with (a_Inj1 (subst_tm_tm a0 x (a_Var_f x))).
    rewrite ma_subst_var_eq. reflexivity. }
  rewrite Et in Happ.
  eapply T_sub; [exact Happ|].
  pose proof (typing_strip _ _ _ _ H3) as Hs2.
  pose proof (typing_strip _ _ _ _ H1) as Hs1.
  rewrite (ctx_plus_comm (ctx_mul q G1) G2 ltac:(rewrite strip_mul; congruence)).
  apply ctx_sub_plus; [apply ctx_sub_refl; [exact Hs2 | eapply typing_uniq; eauto]|].
  apply ctx_sub_mul. exact K3.
Qed.

Lemma ma_pres_case2 : forall D5 q G1 G2 a0 b2 A1 A2 B B2 (L:vars),
  Typing D5 G1 (a_Inj2 a0) (a_Sum A1 A2) ->
  (forall x, x `notin` L -> open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm B (a_Inj2 (a_Var_f x))) ->
  Typing D5 G2 b2 (a_Pi q A2 B2) ->
  Typing D5 (ctx_plus (ctx_mul q G1) G2) (a_App b2 a0) (open_tm_wrt_tm B (a_Inj2 a0)).
Proof.
  intros D5 q G1 G2 a0 b2 A1 A2 B B2 L H1 H2 H3.
  destruct (typing_lc _ _ _ _ H1) as [Hlc _].
  assert (Hlca0 : lc_tm a0) by (inversion Hlc; auto).
  destruct (ma_inj2_inv _ _ _ _ H1 a0 Logic.eq_refl) as [A1' [A2' [G0 [G' [K1 [K2 [K3 K4]]]]]]].
  pose proof (invert_Beta_Sum2 K4) as Hbeta.
  destruct (ma_regularity _ _ _ _ H1) as [Gp Hp].
  destruct (ma_Sum_inv _ _ _ _ Hp _ _ Logic.eq_refl) as [_ [GA2 HA2]].
  assert (Ha0 : Typing D5 G0 a0 A2) by (eapply T_conv; [exact K1 | exact HA2 | exact Hbeta]).
  pose proof (T_app D5 G2 q G0 b2 a0 B2 A2 H3 Ha0) as Happ.
  destruct (atom_fresh (L `union` fv_tm_tm B2 `union` fv_tm_tm B)) as [x Hx].
  assert (Et : open_tm_wrt_tm B2 a0 = open_tm_wrt_tm B (a_Inj2 a0)).
  { rewrite (ln_subst_intro B2 a0 x ltac:(fsetdec)) (H2 x ltac:(fsetdec)).
    rewrite (ln_open_subst B _ a0 x Hlca0) (ln_subst_fresh B a0 x ltac:(fsetdec)).
    change (subst_tm_tm a0 x (a_Inj2 (a_Var_f x))) with (a_Inj2 (subst_tm_tm a0 x (a_Var_f x))).
    rewrite ma_subst_var_eq. reflexivity. }
  rewrite Et in Happ.
  eapply T_sub; [exact Happ|].
  pose proof (typing_strip _ _ _ _ H3) as Hs2.
  pose proof (typing_strip _ _ _ _ H1) as Hs1.
  rewrite (ctx_plus_comm (ctx_mul q G1) G2 ltac:(rewrite strip_mul; congruence)).
  apply ctx_sub_plus; [apply ctx_sub_refl; [exact Hs2 | eapply typing_uniq; eauto]|].
  apply ctx_sub_mul. exact K3.
Qed.

Lemma ma_pres_spread : forall D5 G1 G2 a0 a1 b B q A1 A2 (L:vars),
  Typing D5 G1 (a_Tensor a0 a1) (a_Sigma q A1 A2) ->
  (forall x, x `notin` L -> forall y, y `notin` L `union` {{x}} ->
     Typing ((x ~ Tm A1) ++ D5) ((x ~ (q, Tm A1)) ++ G2) (open_tm_wrt_tm b (a_Var_f x))
       (a_Pi Lin (open_tm_wrt_tm A2 (a_Var_f x))
             (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y)))))) ->
  (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) ->
  Typing D5 (ctx_plus G1 G2) (a_App (open_tm_wrt_tm b a0) a1) (open_tm_wrt_tm B (a_Tensor a0 a1)).
Proof.
  intros D5 G1 G2 a0 a1 b B q A1 A2 L H1 H2 HlcB.
  destruct (typing_lc _ _ _ _ H1) as [Hlc _].
  assert (Hlca0 : lc_tm a0) by (inversion Hlc; auto).
  assert (Hlca1 : lc_tm a1) by (inversion Hlc; auto).
  destruct (ma_Tensor_inv _ _ _ _ H1 a0 a1 Logic.eq_refl)
    as [q' [A' [B' [G10 [G20 [L' [G3' [r' [K1 [K2 [K3 [K4 K5]]]]]]]]]]]].
  pose proof (invert_Beta_a_Sigma0 K5) as Hq. subst q'.
  pose proof (invert_Beta_a_Sigma1 K5) as Hbeta.
  destruct (ma_regularity _ _ _ _ H1) as [Gp Hp].
  destruct (ma_Sigma_inv _ _ _ _ Hp _ _ _ Logic.eq_refl) as [[GA1 HA1] [Ls [rs [Gs HBs]]]].
  assert (Ha0 : Typing D5 G10 a0 A1) by (eapply T_conv; [exact K1 | exact HA1 | exact Hbeta]).
  pose proof (ma_body_subst _ _ _ _ _ a_Type _ _ _ HBs Ha0) as TA2.
  simpl in TA2.
  pose proof (ma_beta_Sigma_open _ _ _ _ _ _ a0 Hlca0 K5) as Hb2.
  assert (Ha1 : Typing D5 G20 a1 (open_tm_wrt_tm A2 a0))
    by (eapply T_conv; [exact K2 | exact TA2 | exact Hb2]).
  destruct (atom_fresh (L `union` fv_tm_tm b `union` fv_tm_tm A2 `union` fv_tm_tm B
                         `union` fv_tm_tm a0 `union` fv_tm_tm a1)) as [x Hx].
  destruct (atom_fresh (L `union` {{x}} `union` fv_tm_tm b `union` fv_tm_tm A2 `union` fv_tm_tm B
                         `union` fv_tm_tm a0 `union` fv_tm_tm a1)) as [y Hy].
  pose proof (H2 x ltac:(fsetdec) y ltac:(fsetdec)) as Hsp.
  pose proof (ma_subst0 _ _ _ _ _ _ _ _ _ Hsp Ha0) as Hsub.
  rewrite -(ln_subst_intro b a0 x ltac:(fsetdec)) in Hsub.
  assert (E1 : subst_tm_tm a0 x (open_tm_wrt_tm A2 (a_Var_f x)) = open_tm_wrt_tm A2 a0)
    by (symmetry; apply ln_subst_intro; fsetdec).
  assert (E3 : subst_tm_tm a0 x (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y)))
               = open_tm_wrt_tm B (a_Tensor a0 (a_Var_f y))).
  { rewrite (ln_open_subst B _ a0 x Hlca0) (ln_subst_fresh B a0 x ltac:(fsetdec)).
    change (subst_tm_tm a0 x (a_Tensor (a_Var_f x) (a_Var_f y)))
      with (a_Tensor (subst_tm_tm a0 x (a_Var_f x)) (subst_tm_tm a0 x (a_Var_f y))).
    rewrite ma_subst_var_eq (ma_subst_var_ne a0 x y ltac:(fsetdec)). reflexivity. }
  assert (E2 : subst_tm_tm a0 x (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y))))
               = close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor a0 (a_Var_f y)))).
  { rewrite (ln_subst_close _ a0 x y Hlca0 ltac:(fsetdec) ltac:(fsetdec)). rewrite E3. reflexivity. }
  change (subst_tm_tm a0 x (a_Pi Lin (open_tm_wrt_tm A2 (a_Var_f x))
             (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y))))))
    with (a_Pi Lin (subst_tm_tm a0 x (open_tm_wrt_tm A2 (a_Var_f x)))
             (subst_tm_tm a0 x (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y)))))) in Hsub.
  rewrite E1 E2 in Hsub.
  pose proof (T_app D5 _ Lin G20 _ a1 _ _ Hsub Ha1) as Happ.
  assert (Hlc2 : lc_tm (open_tm_wrt_tm B (a_Tensor a0 (a_Var_f y)))).
  { apply ln_lc_open; [exact HlcB|]. constructor; [exact Hlca0 | constructor]. }
  rewrite (ln_open_close _ a1 y Hlc2 Hlca1) in Happ.
  rewrite (ln_open_subst B _ a1 y Hlca1) (ln_subst_fresh B a1 y ltac:(fsetdec)) in Happ.
  change (subst_tm_tm a1 y (a_Tensor a0 (a_Var_f y)))
    with (a_Tensor (subst_tm_tm a1 y a0) (subst_tm_tm a1 y (a_Var_f y))) in Happ.
  rewrite ma_subst_var_eq (ln_subst_fresh a0 a1 y ltac:(fsetdec)) in Happ.
  eapply T_sub; [exact Happ|].
  rewrite ctx_mul_1.
  pose proof (typing_strip _ _ _ _ Hsp) as S2.
  assert (Hs2 : strip G2 = D5) by (eapply ma_strip_cons; eauto).
  pose proof (typing_strip _ _ _ _ H1) as Hs1.
  pose proof (typing_strip _ _ _ _ K1) as Hs10.
  pose proof (typing_strip _ _ _ _ K2) as Hs20.
  rewrite -(ctx_plus_assoc G2 (ctx_mul q G10) G20 ltac:(rewrite strip_mul; congruence) ltac:(rewrite strip_mul; congruence)).
  rewrite (ctx_plus_comm G1 G2 ltac:(congruence)).
  apply ctx_sub_plus; [apply ctx_sub_refl; [exact Hs2 | eapply typing_uniq; eauto]|].
  exact K4.
Qed.

(** ---------- preservation ---------- *)

Theorem preservation: forall D G a A, Typing D G a A -> forall a', Step a a' -> Typing D G a' A.
Proof.
  intros D G a A H.
  induction H as [
    D5 G2 a A G1 H IH Hsub
  |
  | D5 x A G Hx H IH
  | D5 x A G1 a B G2 Hx H IH H' IH'
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 G1 q A a B G2 H1 IH1 H2 IH2
  | D5 G1 q G2 a b B A H1 IH1 H2 IH2
  | D5 G1 a B A G2 H1 IH1 H2 IH2 Hb
  |
  |
  | L D5 G1 G2 a b r B B1 G3 H1 IH1 Heq H2 IH2 H3 IH3
  | D5 G q A H IH
  | D5 q G a A H IH
  | L D5 G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3
  | D5 G1 G2 A1 A2 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 E1 E2 H2 IH2 H3 IH3 H4 IH4
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3
  | L D5 G1 G2 a b r A B q A1 A2 G3 Heq H1 IH1 H2 IH2 H3 IH3 ];
  intros a' Hs; try (inversion Hs; fail).
  - eapply T_sub; [eapply IH; exact Hs | exact Hsub].
  - eapply T_weak; [exact Hx | eapply IH; exact Hs | exact H'].
  - inversion Hs; subst.
    + eapply T_app; [eapply IH1; eassumption | exact H2].
    + eapply ma_pres_app; eassumption.
  - eapply T_conv; [eapply IH1; exact Hs | exact H2 | exact Hb].
  - inversion Hs; subst.
    + pose proof (T_UnitE L D5 G1 G2 a'0 b r B (open_tm_wrt_tm B a_TmUnit) G3 (IH1 _ ltac:(eassumption)) Logic.eq_refl H2 H3) as Hnew.
      pose proof (ma_body_subst D5 a_TyUnit r G3 B a_Type L a G1 (fun y Hy => H3 y Hy) H1) as Htype.
      eapply ma_conv_step; [exact Hnew | exact Htype | | eassumption].
      eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj1 (typing_lc _ _ _ _ (H3 x Hx))).
    + eapply ma_pres_unit; [exact H1 | reflexivity | exact H2].
  - inversion Hs; subst.
    + pose proof (T_letbox L D5 G1 G2 a'0 b r q A B G3 (IH1 _ ltac:(eassumption)) H2 H3) as Hnew.
      pose proof (ma_body_subst D5 (a_Box q A) r G3 B a_Type L a G1 (fun y Hy => H3 y Hy) H1) as Htype.
      eapply ma_conv_step; [exact Hnew | exact Htype | | eassumption].
      eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj1 (typing_lc _ _ _ _ (H3 x Hx))).
    + eapply ma_pres_box; eassumption.
  - inversion Hs; subst.
    + pose proof (T_case L D5 q G1 G2 a'0 b1 b2 r A1 A2 B B1 B2 G3 Hq (IH1 _ ltac:(eassumption)) E1 E2 H2 H3 H4) as Hnew.
      pose proof (ma_body_subst D5 (a_Sum A1 A2) r G3 B a_Type L a G1 (fun y Hy => H4 y Hy) H1) as Htype.
      eapply ma_conv_step; [exact Hnew | exact Htype | | eassumption].
      eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj1 (typing_lc _ _ _ _ (H4 x Hx))).
    + eapply ma_pres_case1; eassumption.
    + eapply ma_pres_case2; eassumption.
  - inversion Hs; subst.
    + pose proof (T_Spread L D5 G1 G2 a'0 b r (a_Sigma q A1 A2) B q A1 A2 G3 Logic.eq_refl (IH1 _ ltac:(eassumption)) H2 H3) as Hnew.
      pose proof (ma_body_subst D5 (a_Sigma q A1 A2) r G3 B a_Type L a G1 (fun y Hy => H3 y Hy) H1) as Htype.
      eapply ma_conv_step; [exact Hnew | exact Htype | | eassumption].
      eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj1 (typing_lc _ _ _ _ (H3 x Hx))).
    + eapply ma_pres_spread; [eassumption | eassumption |].
      eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj1 (typing_lc _ _ _ _ (H3 x Hx))).
Qed.

(** ---------- progress ---------- *)

Inductive ma_vtyp : tm -> tm -> Prop :=
 | vt_ty : forall t, ty t -> ma_vtyp t a_Type
 | vt_unit : ma_vtyp a_TmUnit a_TyUnit
 | vt_lam : forall q A a q' A' B', ma_vtyp (a_Lam q A a) (a_Pi q' A' B')
 | vt_box : forall q a q' A', ma_vtyp (a_box q a) (a_Box q' A')
 | vt_inj1 : forall a A B, ma_vtyp (a_Inj1 a) (a_Sum A B)
 | vt_inj2 : forall a A B, ma_vtyp (a_Inj2 a) (a_Sum A B)
 | vt_tensor : forall a b q A B, ma_vtyp (a_Tensor a b) (a_Sigma q A B).

Lemma ma_vtyp_value : forall a V, ma_vtyp a V -> value V.
Proof. intros a V H. destruct H; apply val_ty; constructor. Qed.

Lemma ma_val_type : forall E G a T, Typing E G a T -> value a ->
  exists V, ma_vtyp a V /\ Beta T V.
Proof.
  intros E G a T H.
  induction H as [
    D5 G2 a A G1 H IH Hsub
  |
  | D5 x A G Hx H IH
  | D5 x A G1 a B G2 Hx H IH H' IH'
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 G1 q A a B G2 H1 IH1 H2 IH2
  | D5 G1 q G2 a b B A H1 IH1 H2 IH2
  | D5 G1 a B A G2 H1 IH1 H2 IH2 Hb
  |
  |
  | L D5 G1 G2 a b r B B1 G3 H1 IH1 Heq H2 IH2 H3 IH3
  | D5 G q A H IH
  | D5 q G a A H IH
  | L D5 G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3
  | D5 G1 G2 A1 A2 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 E1 E2 H2 IH2 H3 IH3 H4 IH4
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3
  | L D5 G1 G2 a b r A B q A1 A2 G3 Heq H1 IH1 H2 IH2 H3 IH3 ];
  intros Hv; try (inversion Hv; subst; try (match goal with Ht : ty _ |- _ => inversion Ht end); fail).
  - apply IH; exact Hv.
  - exists a_Type. split; [apply vt_ty; constructor | apply B_Refl; constructor].
  - apply IH; exact Hv.
  - exists a_Type. split; [apply vt_ty; constructor | apply B_Refl; constructor].
  - exists (a_Pi q A B). split; [apply vt_lam |].
    apply B_Refl. constructor.
    + exact (proj1 (typing_lc _ _ _ _ H2)).
    + eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj2 (typing_lc _ _ _ _ (H1 x Hx))).
  - destruct (IH1 Hv) as [V [K1 K2]]. exists V. split; [exact K1|].
    eapply B_Trans; [|exact K2]. apply B_Sym. exact Hb.
  - exists a_TyUnit. split; [apply vt_unit | apply B_Refl; constructor].
  - exists a_Type. split; [apply vt_ty; constructor | apply B_Refl; constructor].
  - exists a_Type. split; [apply vt_ty; constructor | apply B_Refl; constructor].
  - exists (a_Box q A). split; [apply vt_box |].
    apply B_Refl. constructor. exact (proj2 (typing_lc _ _ _ _ H)).
  - exists a_Type. split; [apply vt_ty; constructor | apply B_Refl; constructor].
  - exists (a_Sum A1 A2). split; [apply vt_inj1 |].
    apply B_Refl. constructor.
    + exact (proj2 (typing_lc _ _ _ _ H1)).
    + exact (proj1 (typing_lc _ _ _ _ H2)).
  - exists (a_Sum A1 A2). split; [apply vt_inj2 |].
    apply B_Refl. constructor.
    + exact (proj1 (typing_lc _ _ _ _ H2)).
    + exact (proj2 (typing_lc _ _ _ _ H1)).
  - exists a_Type. split; [apply vt_ty; constructor | apply B_Refl; constructor].
  - exists (a_Sigma q A B). split; [apply vt_tensor |].
    apply B_Refl. constructor.
    + exact (proj2 (typing_lc _ _ _ _ H1)).
    + eapply ln_lc_body_of_cofinite. intros x Hx. exact (proj1 (typing_lc _ _ _ _ (H3 x Hx))).
Qed.

Lemma ma_cf_Pi : forall E G a q A B, Typing E G a (a_Pi q A B) -> value a ->
  exists q' A' a', a = a_Lam q' A' a'.
Proof.
  intros E G a q A B H Hv.
  destruct (ma_val_type _ _ _ _ H Hv) as [V [K1 K2]].
  pose proof (Beta_consistent _ _ K2 (val_ty _ (ty_Pi q A B)) (ma_vtyp_value _ _ K1)) as Hc.
  inversion K1; subst; try (inversion Hc; fail).
  eauto.
Qed.

Lemma ma_cf_Unit : forall E G a, Typing E G a a_TyUnit -> value a -> a = a_TmUnit.
Proof.
  intros E G a H Hv.
  destruct (ma_val_type _ _ _ _ H Hv) as [V [K1 K2]].
  pose proof (Beta_consistent _ _ K2 (val_ty _ ty_Unit) (ma_vtyp_value _ _ K1)) as Hc.
  inversion K1; subst; try (inversion Hc; fail).
  reflexivity.
Qed.

Lemma ma_cf_Box : forall E G a q A, Typing E G a (a_Box q A) -> value a ->
  exists q' a', a = a_box q' a'.
Proof.
  intros E G a q A H Hv.
  destruct (ma_val_type _ _ _ _ H Hv) as [V [K1 K2]].
  pose proof (Beta_consistent _ _ K2 (val_ty _ (ty_Box q A)) (ma_vtyp_value _ _ K1)) as Hc.
  inversion K1; subst; try (inversion Hc; fail).
  eauto.
Qed.

Lemma ma_cf_Sum : forall E G a A B, Typing E G a (a_Sum A B) -> value a ->
  (exists a', a = a_Inj1 a') \/ (exists a', a = a_Inj2 a').
Proof.
  intros E G a A B H Hv.
  destruct (ma_val_type _ _ _ _ H Hv) as [V [K1 K2]].
  pose proof (Beta_consistent _ _ K2 (val_ty _ (ty_Sum A B)) (ma_vtyp_value _ _ K1)) as Hc.
  inversion K1; subst; try (inversion Hc; fail); eauto.
Qed.

Lemma ma_cf_Sigma : forall E G a q A B, Typing E G a (a_Sigma q A B) -> value a ->
  exists a0 a1, a = a_Tensor a0 a1.
Proof.
  intros E G a q A B H Hv.
  destruct (ma_val_type _ _ _ _ H Hv) as [V [K1 K2]].
  pose proof (Beta_consistent _ _ K2 (val_ty _ (ty_Sigma q A B)) (ma_vtyp_value _ _ K1)) as Hc.
  inversion K1; subst; try (inversion Hc; fail).
  eauto.
Qed.

Lemma ma_strip_nil : forall E G a A, Typing E G a A -> E = nil -> G = nil.
Proof.
  intros E G a A H HE. apply strip_nil. rewrite (typing_strip _ _ _ _ H). exact HE.
Qed.

Lemma lcinv_letunit : forall a b B, lc_tm (a_letunitB a b B) -> lc_tm a /\ lc_tm b /\ lc_tm B.
Proof. intros a b B H. inversion H; auto. Qed.
Lemma lcinv_letbox : forall a b B, lc_tm (a_LetBoxB a b B) -> lc_tm a /\ lc_tm B.
Proof. intros a b B H. inversion H; auto. Qed.
Lemma lcinv_case : forall q a b1 b2 B, lc_tm (a_Case q a b1 b2 B) -> lc_tm a /\ lc_tm b1 /\ lc_tm b2 /\ lc_tm B.
Proof. intros q a b1 b2 B H. inversion H; auto. Qed.
Lemma lcinv_spread : forall a b B, lc_tm (a_Spread a b B) -> lc_tm a /\ lc_tm B.
Proof. intros a b B H. inversion H; auto. Qed.
Lemma lcinv_lam : forall q A a, lc_tm (a_Lam q A a) -> lc_tm A.
Proof. intros q A a H. inversion H; auto. Qed.
Lemma lcinv_box : forall q a, lc_tm (a_box q a) -> lc_tm a.
Proof. intros q a H. inversion H; auto. Qed.
Lemma lcinv_inj1 : forall a, lc_tm (a_Inj1 a) -> lc_tm a.
Proof. intros a H. inversion H; auto. Qed.
Lemma lcinv_inj2 : forall a, lc_tm (a_Inj2 a) -> lc_tm a.
Proof. intros a H. inversion H; auto. Qed.
Lemma lcinv_tensor : forall a b, lc_tm (a_Tensor a b) -> lc_tm a /\ lc_tm b.
Proof. intros a b H. inversion H; auto. Qed.

Theorem progress : forall a A,
  Typing nil nil a A -> value a \/ exists a', Step a a'.
Proof.
  intros a A H.
  remember (@nil (atom * sort)) as E eqn:HE.
  remember (@nil (atom * (usage * sort))) as G eqn:HG.
  revert HE HG.
  induction H as [
    D5 G2 a A G1 H IH Hsub
  |
  | D5 x A G Hx H IH
  | D5 x A G1 a B G2 Hx H IH H' IH'
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 G1 q A a B G2 H1 IH1 H2 IH2
  | D5 G1 q G2 a b B A H1 IH1 H2 IH2
  | D5 G1 a B A G2 H1 IH1 H2 IH2 Hb
  |
  |
  | L D5 G1 G2 a b r B B1 G3 H1 IH1 Heq H2 IH2 H3 IH3
  | D5 G q A H IH
  | D5 q G a A H IH
  | L D5 G1 G2 a b r q A B G3 H1 IH1 H2 IH2 H3 IH3
  | D5 G1 G2 A1 A2 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | D5 G a A1 A2 G1 H1 IH1 H2 IH2
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 IH1 E1 E2 H2 IH2 H3 IH3 H4 IH4
  | L D5 G1 G2 q A B r H1 IH1 H2 IH2
  | L D5 q G1 G2 a b A B G3 r H1 IH1 H2 IH2 H3 IH3
  | L D5 G1 G2 a b r A B q A1 A2 G3 Heq H1 IH1 H2 IH2 H3 IH3 ];
  intros HE HG.
  - (* sub *)
    subst. destruct (ctx_sub_strip _ _ _ Hsub) as [S1 _]. 
    apply IH; [reflexivity | apply strip_nil; exact S1].
  - left. apply val_ty. constructor.
  - discriminate HE.
  - discriminate HE.
  - left. apply val_ty. constructor.
  - left. apply val_lam.
  - (* app *)
    subst D5. pose proof (ma_strip_nil _ _ _ _ H1 Logic.eq_refl) as HG1.
    destruct (typing_lc _ _ _ _ H2) as [Hlcb _].
    destruct (IH1 Logic.eq_refl HG1) as [Hv | [a' Hst]].
    + right. destruct (ma_cf_Pi _ _ _ _ _ _ H1 Hv) as [q' [A' [a0 ->]]].
      destruct (typing_lc _ _ _ _ H1) as [Hlca _].
      exists (open_tm_wrt_tm a0 b). apply S_Beta; auto. eapply lcinv_lam; eauto.
    + right. exists (a_App a' b). apply S_AppCong; auto.
  - (* conv *)
    subst D5. apply IH1; [reflexivity|]. exact (ma_strip_nil _ _ _ _ H1 Logic.eq_refl).
  - left. apply val_unit.
  - left. apply val_ty. constructor.
  - (* UnitE *)
    subst D5. pose proof (ma_strip_nil _ _ _ _ H1 Logic.eq_refl) as HG1.
    pose proof (typing_lc _ _ _ _ (T_UnitE L nil G1 G2 a b r B B1 G3 H1 Heq H2 H3)) as [Hlc _].
    destruct (lcinv_letunit _ _ _ Hlc) as [Hla [Hlb HlB]].
    destruct (IH1 Logic.eq_refl HG1) as [Hv | [a' Hst]].
    + right. rewrite (ma_cf_Unit _ _ _ H1 Hv). exists b. apply S_UnitBeta; auto.
    + right. exists (a_letunitB a' b (a_Lam r a_TyUnit B)). apply S_UnitCong; auto.
  - left. apply val_ty. constructor.
  - left. apply val_box.
  - (* letbox *)
    subst D5. pose proof (ma_strip_nil _ _ _ _ H1 Logic.eq_refl) as HG1.
    pose proof (typing_lc _ _ _ _ (T_letbox L nil G1 G2 a b r q A B G3 H1 H2 H3)) as [Hlc _].
    destruct (lcinv_letbox _ _ _ Hlc) as [Hla HlB].
    destruct (IH1 Logic.eq_refl HG1) as [Hv | [a' Hst]].
    + right. destruct (ma_cf_Box _ _ _ _ _ H1 Hv) as [q' [a0 Ha]]. subst a.
      exists (open_tm_wrt_tm b a0).
      apply S_BoxBeta; auto. eapply lcinv_box; eauto.
    + right. exists (a_LetBoxB a' b (a_Lam r (a_Box q A) B)). 
      apply S_BoxCong; auto.
  - left. apply val_ty. constructor.
  - left. apply val_inj1.
  - left. apply val_inj2.
  - (* case *)
    subst D5. pose proof (ma_strip_nil _ _ _ _ H1 Logic.eq_refl) as HG1.
    pose proof (typing_lc _ _ _ _ (T_case L nil q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq H1 E1 E2 H2 H3 H4)) as [Hlc _].
    destruct (lcinv_case _ _ _ _ _ Hlc) as [Hla [Hlb1 [Hlb2 HlB]]].
    destruct (IH1 Logic.eq_refl HG1) as [Hv | [a' Hst]].
    + right. destruct (ma_cf_Sum _ _ _ _ _ H1 Hv) as [[a0 Ha] | [a0 Ha]]; subst a.
      * exists (a_App b1 a0). apply S_Case1Beta; auto. eapply lcinv_inj1; eauto.
      * exists (a_App b2 a0). apply S_Case2Beta; auto. eapply lcinv_inj2; eauto.
    + right. exists (a_Case q a' b1 b2 (a_Lam r (a_Sum A1 A2) B)).
      apply S_CaseCong; auto.
  - left. apply val_ty. constructor.
  - left. apply val_tensor.
  - (* spread *)
    subst D5. pose proof (ma_strip_nil _ _ _ _ H1 Logic.eq_refl) as HG1.
    pose proof (typing_lc _ _ _ _ (T_Spread L nil G1 G2 a b r A B q A1 A2 G3 Heq H1 H2 H3)) as [Hlc _].
    destruct (lcinv_spread _ _ _ Hlc) as [Hla HlB].
    destruct (IH1 Logic.eq_refl HG1) as [Hv | [a' Hst]].
    + right. subst A. destruct (ma_cf_Sigma _ _ _ _ _ _ H1 Hv) as [a0 [a1 Ha]]. subst a.
      destruct (lcinv_tensor _ _ Hla) as [Hl0 Hl1].
      exists (a_App (open_tm_wrt_tm b a0) a1).
      apply S_SpreadBeta; auto.
    + right. exists (a_Spread a' b (a_Lam r A B)).
      apply S_SpreadCong; auto.
Qed.
