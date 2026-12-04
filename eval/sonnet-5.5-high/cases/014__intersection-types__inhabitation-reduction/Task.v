Require Import SSTS CD Reduction.

(* ===== Defs ===== *)
From Stdlib Require Import List Lia Arith Relations.
Import ListNotations.
Require L.

(* ---------- atoms ---------- *)
Definition Sy (k : nat) : sty := atom (4 * k).
Definition TL (k : nat) : sty := atom (4 * k + 1).
Definition TR (k : nat) : sty := atom (4 * k + 2).
Definition CST (k : nat) : sty := atom (4 * k + 3).

Definition any : sty := CST 0.
Definition tagSkip : sty := CST 1.
Definition Pi : sty := CST 2.
Definition P0 : sty := CST 3.
Definition Pp : sty := CST 4.
Definition Rn : sty := CST 5.
Definition Far : sty := CST 6.

(* ---------- entries ---------- *)
Definition ent (l : list sty) : ty :=
  match l with t :: l' => (t, l') | [] => (any, []) end.

Definition skip (g a : sty) : sty := arr g [] (arr a [] a).
Definition skipA (a : sty) : sty := skip any a.
Definition skipT (a : sty) : sty := skip tagSkip a.

Definition rule := ((nat * nat) * (nat * nat))%type.

Definition Lrole (r : nat) (ru : rule) : sty :=
  match ru with ((a, b), (c, d)) => arr (TL r) [] (arr (Sy c) [] (Sy a)) end.
Definition Rrole (r : nat) (ru : rule) : sty :=
  match ru with ((a, b), (c, d)) => arr (TR r) [] (arr (Sy d) [] (Sy b)) end.

Definition rules (ssts : Ssts) : list (nat * rule) := combine (seq 0 (length ssts)) ssts.

Definition syms (ssts : Ssts) : list nat :=
  0 :: 1 :: flat_map (fun ru : rule => match ru with ((a, b), (c, d)) => [a; b; c; d] end) ssts.

Definition farL (ssts : Ssts) : list sty := skipA Pi :: map (fun s => skipA (Sy s)) (syms ssts).
Definition wallL (ssts : Ssts) : list sty := skipT Pi :: map (fun s => skipT (Sy s)) (syms ssts).
Definition ownL (ssts : Ssts) : list sty :=
  map (fun p : nat * rule => Rrole (fst p) (snd p)) (rules ssts) ++ map (fun s => skipT (Sy s)) (syms ssts).
Definition rnL (ssts : Ssts) : list sty :=
  map (fun p : nat * rule => Lrole (fst p) (snd p)) (rules ssts) ++ map (fun s => skipT (Sy s)) (syms ssts).

Definition FarE ssts := ent (farL ssts).
Definition WallE ssts := ent (wallL ssts).
Definition OwnE ssts := ent (ownL ssts).
Definition RnE ssts := ent (rnL ssts).

Definition arrE (e : ty) (q : sty) : sty := arr (fst e) (snd e) q.

Definition uP0 ssts := arr (arrE (WallE ssts) Pp) [arrE (OwnE ssts) Rn] P0.
Definition uP ssts := arr (arrE (FarE ssts) Pp) [arrE (OwnE ssts) Rn] Pp.
Definition uRn ssts := arr (arrE (RnE ssts) Far) [] Rn.
Definition uFar ssts := arr (arrE (FarE ssts) Far) [] Far.

Definition base (ssts : Ssts) : list ty :=
  [ ent [uP0 ssts; uP ssts; uRn ssts; uFar ssts]
  ; ent [arr Pi [] Pp; arr (Sy 0) [] Rn; arr (Sy 0) [] Far]
  ; ent [Sy 1; Pi]
  ; ent [any; tagSkip] ]
  ++ map (fun p : nat * rule => ent [any; TL (fst p); TR (fst p)]) (rules ssts).

(* ---------- layer contexts ---------- *)
Definition pushE (ssts : Ssts) (k i : nat) : ty :=
  if i =? 0 then (if k =? 0 then WallE ssts else FarE ssts)
  else if i =? S k then OwnE ssts
  else if i =? k then RnE ssts
  else FarE ssts.

Fixpoint ctx (ssts : Ssts) (k i : nat) : list ty :=
  match k with
  | 0 => base ssts
  | S k' => pushE ssts k' i :: ctx ssts k' (if i =? S k' then 0 else i)
  end.

(* goal of layer i in phase 1 with k columns *)
Definition st1 (k i : nat) : sty :=
  if k =? 0 then P0 else if i =? 0 then Pp else if i =? k then Rn else Far.

(* goal of layer i in phase 2 for cell contents w *)
Definition st2 (w : list nat) (i : nat) : sty :=
  if i =? 0 then Pi else Sy (nth (i - 1) w 0).

Definition red (ssts : Ssts) : (list ty) * sty := (base ssts, P0).

(* ===== Ctx ===== *)
Definition colE (ssts : Ssts) (i q : nat) : ty :=
  if i =? 0 then (if q =? 1 then WallE ssts else FarE ssts)
  else if q <? i then (if q =? 1 then WallE ssts else FarE ssts)
  else if q =? i then OwnE ssts
  else if q =? S i then RnE ssts
  else FarE ssts.

Lemma ctx_length ssts k i : length (ctx ssts k i) = k + length (base ssts).
Proof. revert i; induction k; intros i; simpl; auto. Qed.


Ltac caseb :=
  repeat match goal with
  | |- context [?a =? ?b] => destruct (Nat.eqb_spec a b)
  | |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
  end.

Lemma pushE_colE ssts k i : i <= S k -> pushE ssts k i = colE ssts i (S k).
Proof. intros Hi. unfold pushE, colE. caseb; try (exfalso; lia); reflexivity. Qed.

Lemma colE_inherit ssts k q : q <= k -> colE ssts (S k) q = colE ssts 0 q.
Proof. intros Hq. unfold colE. caseb; try (exfalso; lia); reflexivity. Qed.

Lemma ctx_col ssts k i q : i <= k -> 1 <= q -> q <= k ->
  nth_error (ctx ssts k i) (k - q) = Some (colE ssts i q).
Proof.
  revert i q. induction k as [|k IH]; intros i q Hi Hq1 Hq2; [lia|].
  simpl ctx.
  destruct (Nat.eq_dec q (S k)) as [->|Hne].
  - replace (S k - S k) with 0 by lia. simpl. rewrite pushE_colE by lia. reflexivity.
  - replace (S k - q) with (S (k - q)) by lia. simpl.
    destruct (Nat.eqb_spec i (S k)).
    + subst. rewrite IH by lia. rewrite colE_inherit by lia. reflexivity.
    + rewrite IH by lia. reflexivity.
Qed.
Lemma ctx_base ssts k i j : nth_error (ctx ssts k i) (k + j) = nth_error (base ssts) j.
Proof. revert i; induction k; intros i; simpl; auto. Qed.

(* ===== Nf ===== *)

(* beta-normal forms *)
Inductive neu : L.term -> Prop :=
  | neu_var x : neu (L.var x)
  | neu_app M N : neu M -> nf N -> neu (L.app M N)
with nf : L.term -> Prop :=
  | nf_lam M : nf M -> nf (L.lam M)
  | nf_neu M : neu M -> nf M.

(* ---- inversion lemmas ---- *)
Lemma inv_var Gamma x t : type_assignment Gamma (L.var x) t ->
  exists s phi, nth_error Gamma x = Some (s, phi) /\ In t (s :: phi).
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma inv_app Gamma M N t : type_assignment Gamma (L.app M N) t ->
  exists s phi, type_assignment Gamma M (arr s phi t) /\ type_assignment Gamma N s /\
                Forall (type_assignment Gamma N) phi.
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma inv_lam Gamma M t : type_assignment Gamma (L.lam M) t ->
  exists s phi t', t = arr s phi t' /\ type_assignment ((s, phi) :: Gamma) M t'.
Proof. intros H. inversion H; subst. eauto. Qed.

(* suffix: t is obtained from u by consuming some arguments *)
Inductive suffix : sty -> sty -> Prop :=
  | suf_refl t : suffix t t
  | suf_arr t s phi u : suffix t u -> suffix t (arr s phi u).

Lemma suffix_arr_inv s phi t u : suffix (arr s phi t) u -> suffix t u.
Proof. intros H. remember (arr s phi t) as a eqn:Ha. induction H; subst.
  - constructor. constructor.
  - constructor. apply IHsuffix. reflexivity.
Qed.

(* a neutral term's type is a suffix of a type of its head variable *)
Lemma neu_head M : neu M -> forall Gamma t, type_assignment Gamma M t ->
  exists x s phi u, nth_error Gamma x = Some (s, phi) /\ In u (s :: phi) /\ suffix t u.
Proof.
  induction 1 as [x | M N HM IH HN _]; intros Gamma t Ht.
  - apply inv_var in Ht as (s & phi & H1 & H2). exists x, s, phi, t. split; [|split]; auto. constructor.
  - apply inv_app in Ht as (s & phi & H1 & _ & _).
    destruct (IH _ _ H1) as (x & s0 & phi0 & u & A & B & C).
    exists x, s0, phi0, u. split; [|split]; auto.
    eapply suffix_arr_inv; eauto.
Qed.

(* ===== Norm ===== *)

(* ---------- renaming and parallel substitution ---------- *)
Definition nrm_upr (f : nat -> nat) (x : nat) : nat :=
  match x with 0 => 0 | S y => S (f y) end.

Fixpoint nrm_ren (f : nat -> nat) (M : L.term) : L.term :=
  match M with
  | L.var x => L.var (f x)
  | L.app M N => L.app (nrm_ren f M) (nrm_ren f N)
  | L.lam M => L.lam (nrm_ren (nrm_upr f) M)
  end.

Definition nrm_ups (sigma : nat -> L.term) (x : nat) : L.term :=
  match x with 0 => L.var 0 | S y => nrm_ren S (sigma y) end.

Fixpoint nrm_subst (sigma : nat -> L.term) (M : L.term) : L.term :=
  match M with
  | L.var x => sigma x
  | L.app M N => L.app (nrm_subst sigma M) (nrm_subst sigma N)
  | L.lam M => L.lam (nrm_subst (nrm_ups sigma) M)
  end.

Definition nrm_cons (N : L.term) (sigma : nat -> L.term) (x : nat) : L.term :=
  match x with 0 => N | S y => sigma y end.

Definition nrm_sub1 (M N : L.term) : L.term := nrm_subst (nrm_cons N L.var) M.

Lemma nrm_ren_ext M : forall f g, (forall x, f x = g x) -> nrm_ren f M = nrm_ren g M.
Proof.
  induction M; intros f g H; simpl; f_equal; auto.
  apply IHM. intros [|x]; simpl; auto.
Qed.

Lemma nrm_subst_ext M : forall s t, (forall x, s x = t x) -> nrm_subst s M = nrm_subst t M.
Proof.
  induction M; intros f g H; simpl; auto; f_equal; auto.
  apply IHM. intros [|x]; simpl; auto. rewrite H. reflexivity.
Qed.

Lemma nrm_ren_ren M : forall f g, nrm_ren g (nrm_ren f M) = nrm_ren (fun x => g (f x)) M.
Proof.
  induction M; intros f g; simpl; f_equal; auto.
  rewrite IHM. apply nrm_ren_ext. intros [|x]; reflexivity.
Qed.

Lemma nrm_ren_subst M : forall f s, nrm_ren f (nrm_subst s M) = nrm_subst (fun x => nrm_ren f (s x)) M.
Proof.
  induction M; intros f s; simpl; auto; f_equal; auto.
  rewrite IHM. apply nrm_subst_ext. intros [|x]; simpl; [reflexivity|].
  rewrite !nrm_ren_ren. apply nrm_ren_ext. reflexivity.
Qed.

Lemma nrm_subst_ren M : forall f s, nrm_subst s (nrm_ren f M) = nrm_subst (fun x => s (f x)) M.
Proof.
  induction M; intros f s; simpl; auto; f_equal; auto.
  rewrite IHM. apply nrm_subst_ext. intros [|x]; reflexivity.
Qed.

Lemma nrm_subst_subst M : forall s t,
  nrm_subst t (nrm_subst s M) = nrm_subst (fun x => nrm_subst t (s x)) M.
Proof.
  induction M; intros s t; simpl; auto; f_equal; auto.
  rewrite IHM. apply nrm_subst_ext. intros [|x]; simpl; [reflexivity|].
  rewrite nrm_subst_ren, nrm_ren_subst. apply nrm_subst_ext. reflexivity.
Qed.

Lemma nrm_subst_var M : nrm_subst L.var M = M.
Proof.
  induction M; simpl; auto; f_equal; auto.
  rewrite <- IHM at 2. apply nrm_subst_ext. intros [|x]; reflexivity.
Qed.

Lemma nrm_sub1_subst M N s :
  nrm_subst s (nrm_sub1 M N) = nrm_sub1 (nrm_subst (nrm_ups s) M) (nrm_subst s N).
Proof.
  unfold nrm_sub1. rewrite !nrm_subst_subst. apply nrm_subst_ext.
  intros [|x]; simpl; [reflexivity|].
  rewrite nrm_subst_ren. simpl. symmetry. etransitivity.
  - apply nrm_subst_ext with (t := L.var). intros y. reflexivity.
  - apply nrm_subst_var.
Qed.

Lemma nrm_sub1_ren M N f :
  nrm_ren f (nrm_sub1 M N) = nrm_sub1 (nrm_ren (nrm_upr f) M) (nrm_ren f N).
Proof.
  unfold nrm_sub1. rewrite nrm_ren_subst, nrm_subst_ren. apply nrm_subst_ext.
  intros [|x]; reflexivity.
Qed.

Lemma nrm_sub1_cons M N s :
  nrm_sub1 (nrm_subst (nrm_ups s) M) N = nrm_subst (nrm_cons N s) M.
Proof.
  unfold nrm_sub1. rewrite nrm_subst_subst. apply nrm_subst_ext.
  intros [|x]; simpl; [reflexivity|].
  rewrite nrm_subst_ren. simpl. etransitivity.
  - apply nrm_subst_ext with (t := L.var). intros y. reflexivity.
  - apply nrm_subst_var.
Qed.

(* ---------- reduction ---------- *)
Inductive nrm_step : L.term -> L.term -> Prop :=
  | nrm_beta M N : nrm_step (L.app (L.lam M) N) (nrm_sub1 M N)
  | nrm_appl M M' N : nrm_step M M' -> nrm_step (L.app M N) (L.app M' N)
  | nrm_appr M N N' : nrm_step N N' -> nrm_step (L.app M N) (L.app M N')
  | nrm_lamc M M' : nrm_step M M' -> nrm_step (L.lam M) (L.lam M').

Definition nrm_multi := clos_refl_trans L.term nrm_step.

Lemma nrm_step_ren M M' : nrm_step M M' -> forall f, nrm_step (nrm_ren f M) (nrm_ren f M').
Proof.
  induction 1; intros f; simpl.
  - rewrite nrm_sub1_ren. constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma nrm_step_subst M M' : nrm_step M M' -> forall s, nrm_step (nrm_subst s M) (nrm_subst s M').
Proof.
  induction 1; intros f; simpl.
  - rewrite nrm_sub1_subst. constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma nrm_multi_appl M M' N : nrm_multi M M' -> nrm_multi (L.app M N) (L.app M' N).
Proof. induction 1; [apply rt_step; constructor; auto | apply rt_refl | eapply rt_trans; eauto]. Qed.
Lemma nrm_multi_appr M N N' : nrm_multi N N' -> nrm_multi (L.app M N) (L.app M N').
Proof. induction 1; [apply rt_step; constructor; auto | apply rt_refl | eapply rt_trans; eauto]. Qed.
Lemma nrm_multi_lam M M' : nrm_multi M M' -> nrm_multi (L.lam M) (L.lam M').
Proof. induction 1; [apply rt_step; constructor; auto | apply rt_refl | eapply rt_trans; eauto]. Qed.

Lemma nrm_multi_subst M : forall s t,
  (forall x, s x = t x \/ nrm_step (s x) (t x)) -> nrm_multi (nrm_subst s M) (nrm_subst t M).
Proof.
  induction M; intros s t H; simpl.
  - destruct (H n) as [E|E]; [rewrite E; apply rt_refl | apply rt_step; auto].
  - eapply rt_trans; [apply nrm_multi_appl; apply IHM1; exact H | apply nrm_multi_appr; apply IHM2; exact H].
  - apply nrm_multi_lam. apply IHM. intros [|x]; simpl.
    + left. reflexivity.
    + destruct (H x) as [E|E]; [left; rewrite E; reflexivity | right; apply nrm_step_ren; auto].
Qed.

(* ---------- strong normalisation ---------- *)
Inductive nrm_SN (M : L.term) : Prop :=
  | nrm_SN_intro : (forall M', nrm_step M M' -> nrm_SN M') -> nrm_SN M.

Lemma nrm_SN_subst M s : nrm_SN (nrm_subst s M) -> nrm_SN M.
Proof.
  intros H. remember (nrm_subst s M) as X eqn:E. revert M E.
  induction H as [X _ IH]; intros M ->. constructor. intros M' Hs.
  eapply IH; [apply nrm_step_subst; exact Hs | reflexivity].
Qed.

Lemma nrm_SN_appl M N : nrm_SN (L.app M N) -> nrm_SN M.
Proof.
  intros H. remember (L.app M N) as X eqn:E. revert M E.
  induction H as [X _ IH]; intros M ->. constructor. intros M' Hs.
  eapply IH; [constructor; exact Hs | reflexivity].
Qed.

Definition nrm_neutral (M : L.term) : Prop := match M with L.lam _ => False | _ => True end.

(* ---------- reducibility ---------- *)
Fixpoint nrm_red (t : sty) (M : L.term) {struct t} : Prop :=
  match t with
  | atom _ => nrm_SN M
  | arr s phi u => forall N, nrm_red s N ->
      (fix go (l : list sty) : Prop :=
         match l with nil => True | p :: l' => nrm_red p N /\ go l' end) phi ->
      nrm_red u (L.app M N)
  end.

Lemma nrm_go_iff (N : L.term) (l : list sty) :
  (fix go (l : list sty) : Prop :=
         match l with nil => True | p :: l' => nrm_red p N /\ go l' end) l
  <-> Forall (fun p => nrm_red p N) l.
Proof.
  induction l as [|p l IH]; simpl.
  - split; auto.
  - split.
    + intros [H1 H2]. constructor; [exact H1 | apply IH; exact H2].
    + intros H. inversion H; subst. split; [assumption | apply IH; assumption].
Qed.

Lemma nrm_red_arr s phi u M : nrm_red (arr s phi u) M <->
  forall N, nrm_red s N -> Forall (fun p => nrm_red p N) phi -> nrm_red u (L.app M N).
Proof.
  simpl. split; intros H N H1 H2; apply H; auto; apply nrm_go_iff; auto.
Qed.

Lemma nrm_red_atom n M : nrm_red (atom n) M <-> nrm_SN M.
Proof. simpl. tauto. Qed.

Fixpoint nrm_sty_ind (P : sty -> Prop)
  (Ha : forall n, P (atom n))
  (Hr : forall s phi t, P s -> Forall P phi -> P t -> P (arr s phi t))
  (t : sty) : P t :=
  match t with
  | atom n => Ha n
  | arr s phi u => Hr s phi u (nrm_sty_ind P Ha Hr s)
      ((fix F (l : list sty) : Forall P l :=
          match l with
          | nil => Forall_nil _
          | q :: l' => Forall_cons q (nrm_sty_ind P Ha Hr q) (F l')
          end) phi)
      (nrm_sty_ind P Ha Hr u)
  end.

Definition nrm_CR (t : sty) : Prop :=
  (forall M, nrm_red t M -> nrm_SN M) /\
  (forall M M', nrm_red t M -> nrm_step M M' -> nrm_red t M') /\
  (forall M, nrm_neutral M -> (forall M', nrm_step M M' -> nrm_red t M') -> nrm_red t M).

Lemma nrm_forall_step N N' phi :
  Forall nrm_CR phi -> Forall (fun p => nrm_red p N) phi -> nrm_step N N' ->
  Forall (fun p => nrm_red p N') phi.
Proof.
  intros H. induction H as [|p l Hp Hl IH]; intros H1 H2; constructor.
  - inversion H1; subst. destruct Hp as (_ & Hp & _). eauto.
  - apply IH; auto. inversion H1; auto.
Qed.

Lemma nrm_forall_var phi x : Forall nrm_CR phi -> Forall (fun p => nrm_red p (L.var x)) phi.
Proof.
  intros H. induction H as [|p l Hp Hl IH]; constructor; auto.
  destruct Hp as (_ & _ & Hp). apply Hp; [exact I | intros M' H'; inversion H'].
Qed.

Lemma nrm_CR_all t : nrm_CR t.
Proof.
  induction t as [n | s phi u IHs IHphi IHu] using nrm_sty_ind.
  - split; [|split].
    + intros M H. apply (nrm_red_atom n) in H. exact H.
    + intros M M' H Hs. apply (nrm_red_atom n) in H. apply (nrm_red_atom n). destruct H as [H]. apply H. exact Hs.
    + intros M _ H. apply (nrm_red_atom n). constructor. intros M' Hs. apply (nrm_red_atom n). apply H. exact Hs.
  - split; [|split].
    + intros M H. pose proof (proj1 (nrm_red_arr s phi u M) H) as H0; clear H; rename H0 into H.
      destruct IHs as (_ & _ & Hs3). destruct IHu as (Hu1 & _).
      apply nrm_SN_appl with (N := L.var 0). apply Hu1. apply H.
      * apply Hs3; [exact I | intros M' H'; inversion H'].
      * apply nrm_forall_var. exact IHphi.
    + intros M M' H Hs. pose proof (proj1 (nrm_red_arr s phi u M) H) as H0; clear H; rename H0 into H. apply (proj2 (nrm_red_arr s phi u M')).
      intros N H1 H2. destruct IHu as (_ & Hu2 & _). apply (Hu2 (L.app M N)); [apply H; auto | constructor; exact Hs].
    + intros M Hn H. apply (proj2 (nrm_red_arr s phi u M)). intros N H1 H2.
      destruct IHs as (Hs1 & Hs2 & _). destruct IHu as (_ & _ & Hu3).
      pose proof (Hs1 _ H1) as HN. revert H1 H2.
      induction HN as [N _ IHN]; intros H1 H2.
      apply Hu3; [exact I|]. intros P HP. inversion HP as [|M0 M0' N0 Hst|M0 N0 N0' Hst|]; subst.
      * simpl in Hn. contradiction.
      * apply (proj1 (nrm_red_arr _ _ _ _) (H M0' Hst) N H1 H2).
      * apply IHN; [exact Hst | eapply Hs2; eauto | eapply nrm_forall_step; eauto].
Qed.

Lemma nrm_red_var t x : nrm_red t (L.var x).
Proof.
  destruct (nrm_CR_all t) as (_ & _ & H). apply H; [exact I | intros M' H'; inversion H'].
Qed.

Lemma nrm_red_SN t M : nrm_red t M -> nrm_SN M.
Proof. destruct (nrm_CR_all t) as (H & _). apply H. Qed.

Lemma nrm_red_multi t M M' : nrm_red t M -> nrm_multi M M' -> nrm_red t M'.
Proof.
  intros H Hm. induction Hm; auto.
  destruct (nrm_CR_all t) as (_ & H2 & _). eapply H2; eauto.
Qed.

Lemma nrm_beta_red t : forall C, nrm_SN C -> forall N, nrm_SN N ->
  nrm_red t (nrm_sub1 C N) -> nrm_red t (L.app (L.lam C) N).
Proof.
  intros C HC. induction HC as [C HCs IHC]. intros N HN. induction HN as [N HNs IHN]. intros HR.
  destruct (nrm_CR_all t) as (_ & CR2 & CR3).
  apply CR3; [exact I|]. intros P HP.
  inversion HP as [|M0 M0' N0 Hst|M0 N0 N0' Hst|]; subst.
  - exact HR.
  - inversion Hst; subst. apply IHC; auto.
    + exact (nrm_SN_intro _ HNs).
    + eapply CR2; [exact HR|]. apply nrm_step_subst. assumption.
  - apply IHN; auto. eapply nrm_red_multi; [exact HR|].
    apply nrm_multi_subst. intros [|x]; simpl; auto.
Qed.

(* ---------- fundamental lemma ---------- *)
Lemma nrm_fund M : forall Gamma t, type_assignment Gamma M t -> forall sigma,
  (forall x s phi p, nth_error Gamma x = Some (s, phi) -> In p (s :: phi) -> nrm_red p (sigma x)) ->
  nrm_red t (nrm_subst sigma M).
Proof.
  induction M as [x | M1 IH1 M2 IH2 | B IHB]; intros Gamma t Ht sigma Hs; simpl.
  - apply inv_var in Ht as (s & phi & H1 & H2). eapply Hs; eauto.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    pose proof (IH1 _ _ H1 sigma Hs) as R1.
    pose proof (proj1 (nrm_red_arr _ _ _ _) R1) as R2.
    apply R2.
    + eapply IH2; eauto.
    + apply Forall_forall. intros p Hp. eapply IH2; [|exact Hs].
      eapply Forall_forall in H3; eauto.
  - apply inv_lam in Ht as (s & phi & t' & -> & Hb).
    apply (proj2 (nrm_red_arr _ _ _ _)). intros N HN HP.
    rewrite Forall_forall in HP.
    assert (R : nrm_red t' (nrm_sub1 (nrm_subst (nrm_ups sigma) B) N)).
    { rewrite nrm_sub1_cons. eapply IHB; [exact Hb|].
      intros [|x] s0 phi0 p Hx Hp; simpl in *.
      - injection Hx as <- <-. destruct Hp as [<-|Hp]; auto.
      - eapply Hs; eauto. }
    apply nrm_beta_red; auto.
    + eapply nrm_SN_subst. eapply nrm_red_SN; exact R.
    + eapply nrm_red_SN; exact HN.
Qed.

Lemma nrm_typable_SN Gamma M t : type_assignment Gamma M t -> nrm_SN M.
Proof.
  intros H. eapply nrm_red_SN.
  pose proof (nrm_fund M Gamma t H L.var (fun x s phi p _ _ => nrm_red_var p x)) as R.
  rewrite nrm_subst_var in R. exact R.
Qed.

(* ---------- typing: weakening, substitution, subject reduction ---------- *)
Lemma nrm_ren_typ M : forall Gamma Delta f t,
  (forall x e, nth_error Gamma x = Some e -> nth_error Delta (f x) = Some e) ->
  type_assignment Gamma M t -> type_assignment Delta (nrm_ren f M) t.
Proof.
  induction M as [x | M1 IH1 M2 IH2 | B IHB]; intros Gamma Delta f t Hf Ht; simpl.
  - apply inv_var in Ht as (s & phi & H1 & H2). eapply type_assignment_var; eauto.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    eapply type_assignment_app; [eapply IH1; eauto | eapply IH2; eauto |].
    apply Forall_forall. intros p Hp. eapply IH2; [exact Hf|].
    eapply Forall_forall in H3; eauto.
  - apply inv_lam in Ht as (s & phi & t' & -> & Hb).
    constructor. eapply IHB; [|exact Hb].
    intros [|x] e Hx; simpl in *; auto.
Qed.

Lemma nrm_subst_typ M : forall Gamma Delta sigma t,
  (forall x s phi p, nth_error Gamma x = Some (s, phi) -> In p (s :: phi) ->
     type_assignment Delta (sigma x) p) ->
  type_assignment Gamma M t -> type_assignment Delta (nrm_subst sigma M) t.
Proof.
  induction M as [x | M1 IH1 M2 IH2 | B IHB]; intros Gamma Delta sigma t Hs Ht; simpl.
  - apply inv_var in Ht as (s & phi & H1 & H2). eapply Hs; eauto.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    eapply type_assignment_app; [eapply IH1; eauto | eapply IH2; eauto |].
    apply Forall_forall. intros p Hp. eapply IH2; [exact Hs|].
    eapply Forall_forall in H3; eauto.
  - apply inv_lam in Ht as (s & phi & t' & -> & Hb).
    constructor. eapply IHB; [|exact Hb].
    intros [|x] s0 phi0 p Hx Hp; simpl in *.
    + injection Hx as <- <-. eapply type_assignment_var; [reflexivity | exact Hp].
    + eapply nrm_ren_typ; [|eapply Hs; eauto].
      intros y e Hy. simpl. exact Hy.
Qed.

Lemma nrm_subject_step M M' : nrm_step M M' -> forall Gamma t,
  type_assignment Gamma M t -> type_assignment Gamma M' t.
Proof.
  induction 1; intros Gamma t Ht.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    apply inv_lam in H1 as (s0 & phi0 & t' & E & Hb).
    injection E as <- <- <-.
    eapply nrm_subst_typ; [|exact Hb].
    intros [|x] s1 phi1 p Hx Hp; simpl in *.
    + injection Hx as <- <-. destruct Hp as [<-|Hp]; auto.
      eapply Forall_forall in H3; eauto.
    + eapply type_assignment_var; eauto.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    eapply type_assignment_app; eauto.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    eapply type_assignment_app; [exact H1 | auto |].
    apply Forall_forall. intros p Hp. apply IHnrm_step. eapply Forall_forall in H3; eauto.
  - apply inv_lam in Ht as (s & phi & t' & -> & Hb).
    constructor. auto.
Qed.

Lemma nrm_subject_multi M M' : nrm_multi M M' -> forall Gamma t,
  type_assignment Gamma M t -> type_assignment Gamma M' t.
Proof.
  induction 1; intros Gamma t Ht; auto. eapply nrm_subject_step; eauto.
Qed.

(* ---------- progress and normal forms ---------- *)
Lemma nrm_progress M : nf M \/ exists M', nrm_step M M'.
Proof.
  induction M as [x | M1 IH1 M2 IH2 | B IHB].
  - left. apply nf_neu. constructor.
  - destruct IH1 as [H1|(M' & H1)]; [|right; exists (L.app M' M2); constructor; auto].
    destruct IH2 as [H2|(M' & H2)]; [|right; exists (L.app M1 M'); constructor; auto].
    destruct M1 as [y | A1 A2 | A].
    + left. apply nf_neu. constructor; [constructor | exact H2].
    + inversion H1 as [|? Hn]; subst.
      left. apply nf_neu. constructor; assumption.
    + right. eexists. constructor.
  - destruct IHB as [H|(M' & H)].
    + left. apply nf_lam. exact H.
    + right. exists (L.lam M'). constructor. exact H.
Qed.

Lemma nrm_SN_nf M : nrm_SN M -> exists N, nrm_multi M N /\ nf N.
Proof.
  intros H. induction H as [M _ IH].
  destruct (nrm_progress M) as [Hn|(M' & Hs)].
  - exists M. split; [apply rt_refl | exact Hn].
  - destruct (IH _ Hs) as (N & H1 & H2). exists N. split; [|exact H2].
    eapply rt_trans; [apply rt_step; exact Hs | exact H1].
Qed.

Theorem normalization : forall Gamma M t, type_assignment Gamma M t ->
  exists N, nf N /\ forall Delta s, type_assignment Delta M s -> type_assignment Delta N s.
Proof.
  intros Gamma M t H.
  destruct (nrm_SN_nf M (nrm_typable_SN _ _ _ H)) as (N & H1 & H2).
  exists N. split; [exact H2|]. intros Delta s. apply nrm_subject_multi. exact H1.
Qed.


(* ===== Comp ===== *)

(* ---------- generic typing helpers ---------- *)
Lemma cmp_lam Gamma e M q :
  type_assignment (e :: Gamma) M q -> type_assignment Gamma (L.lam M) (arrE e q).
Proof. destruct e as [s phi]. intros H. apply type_assignment_arr. exact H. Qed.

Lemma cmp_app1 Gamma x s0 phi0 s phi t A :
  nth_error Gamma x = Some (s0, phi0) -> In (arr s phi t) (s0 :: phi0) ->
  type_assignment Gamma A s -> Forall (type_assignment Gamma A) phi ->
  type_assignment Gamma (L.app (L.var x) A) t.
Proof.
  intros H1 H2 H3 H4. eapply type_assignment_app; [|exact H3|exact H4].
  eapply type_assignment_var; eauto.
Qed.

Lemma cmp_app2 Gamma x e g a t T N :
  nth_error Gamma x = Some e -> In (arr g [] (arr a [] t)) (fst e :: snd e) ->
  type_assignment Gamma T g -> type_assignment Gamma N a ->
  type_assignment Gamma (L.app (L.app (L.var x) T) N) t.
Proof.
  intros H1 H2 H3 H4.
  eapply type_assignment_app; [|exact H4|constructor].
  eapply type_assignment_app; [|exact H3|constructor].
  destruct e as [s0 phi0]. eapply type_assignment_var; [exact H1|exact H2].
Qed.

Lemma cmp_ent_in l t : In t l -> let e := ent l in In t (fst e :: snd e).
Proof. destruct l; simpl; auto. Qed.

(* ---------- phase 1 ---------- *)
Lemma cmp_ctx_succ ssts k i : ctx ssts (S k) i = pushE ssts k i :: ctx ssts k (if i =? S k then 0 else i).
Proof. reflexivity. Qed.

Lemma cmp_spawn_nth ssts k i :
  nth_error (ctx ssts k i) k = Some (ent [uP0 ssts; uP ssts; uRn ssts; uFar ssts]).
Proof. pose proof (ctx_base ssts k i 0) as H. rewrite Nat.add_0_r in H. rewrite H. reflexivity. Qed.

Lemma cmp_spawn ssts k M :
  (forall i, i <= S k -> type_assignment (ctx ssts (S k) i) M (st1 (S k) i)) ->
  forall i, i <= k -> type_assignment (ctx ssts k i) (L.app (L.var k) (L.lam M)) (st1 k i).
Proof.
  intros H i Hi.
  assert (Hr : type_assignment (OwnE ssts :: ctx ssts k 0) M Rn).
  { pose proof (H (S k) (le_n _)) as H1. rewrite cmp_ctx_succ in H1.
    replace (pushE ssts k (S k)) with (OwnE ssts) in H1.
    2:{ unfold pushE. caseb; try (exfalso; lia); reflexivity. }
    rewrite Nat.eqb_refl in H1.
    replace (st1 (S k) (S k)) with Rn in H1.
    2:{ unfold st1. caseb; try (exfalso; lia); reflexivity. }
    exact H1. }
  pose proof (H i (le_S _ _ Hi)) as Hi1. rewrite cmp_ctx_succ in Hi1.
  assert (Hne : (i =? S k) = false) by (apply Nat.eqb_neq; lia).
  rewrite Hne in Hi1.
  destruct k as [|k'].
  - (* k = 0 *)
    assert (i = 0) by lia. subst i.
    replace (st1 0 0) with P0 by reflexivity.
    eapply cmp_app1.
    + apply cmp_spawn_nth.
    + simpl. left. reflexivity.
    + apply cmp_lam. exact Hi1.
    + constructor; [|constructor]. apply cmp_lam. exact Hr.
  - set (k := S k') in *.
    assert (Hk : k <> 0) by (subst k; lia).
    destruct (Nat.eq_dec i 0) as [->|Hi0].
    + replace (st1 k 0) with Pp by (unfold st1; caseb; try (exfalso; lia); reflexivity).
      replace (pushE ssts k 0) with (FarE ssts) in Hi1 by (unfold pushE; caseb; try (exfalso; lia); reflexivity).
      replace (st1 (S k) 0) with Pp in Hi1 by (unfold st1; caseb; try (exfalso; lia); reflexivity).
      eapply cmp_app1.
      * apply cmp_spawn_nth.
      * simpl. right. left. reflexivity.
      * apply cmp_lam. exact Hi1.
      * constructor; [|constructor]. apply cmp_lam. exact Hr.
    + destruct (Nat.eq_dec i k) as [->|Hik].
      * replace (st1 k k) with Rn by (unfold st1; caseb; try (exfalso; lia); reflexivity).
        replace (pushE ssts k k) with (RnE ssts) in Hi1 by (unfold pushE; caseb; try (exfalso; lia); reflexivity).
        replace (st1 (S k) k) with Far in Hi1 by (unfold st1; caseb; try (exfalso; lia); reflexivity).
        eapply cmp_app1.
        -- apply cmp_spawn_nth.
        -- simpl. right. right. left. reflexivity.
        -- apply cmp_lam. exact Hi1.
        -- constructor.
      * replace (st1 k i) with Far by (unfold st1; caseb; try (exfalso; lia); reflexivity).
        replace (pushE ssts k i) with (FarE ssts) in Hi1 by (unfold pushE; caseb; try (exfalso; lia); reflexivity).
        replace (st1 (S k) i) with Far in Hi1 by (unfold st1; caseb; try (exfalso; lia); reflexivity).
        eapply cmp_app1.
        -- apply cmp_spawn_nth.
        -- simpl. right. right. right. left. reflexivity.
        -- apply cmp_lam. exact Hi1.
        -- constructor.
Qed.

Definition cmp_Q ssts k := exists M, forall i, i <= k -> type_assignment (ctx ssts k i) M (st1 k i).

Lemma cmp_down ssts d : forall k, cmp_Q ssts (k + d) -> cmp_Q ssts k.
Proof.
  induction d as [|d IH]; intros k Hq.
  - rewrite Nat.add_0_r in Hq. exact Hq.
  - apply IH. replace (k + d) with (k+d) by lia. 
    destruct Hq as [M HM].
    exists (L.app (L.var (k+d)) (L.lam M)).
    apply cmp_spawn. replace (S (k+d)) with (k + S d) by lia. exact HM.
Qed.

(* ---------- go ---------- *)
Definition cmp_P ssts m w := exists M, forall i, i <= m -> type_assignment (ctx ssts m i) M (st2 w i).

Lemma cmp_nth_repeat (x : nat) j m : j < m -> nth j (repeat x m) 0 = x.
Proof. revert m. induction j; intros [|m] Hj; simpl; try lia; auto. apply IHj. lia. Qed.

Lemma cmp_go ssts m : 1 <= m -> cmp_P ssts m (repeat 0 m) -> cmp_Q ssts m.
Proof.
  intros Hm [M HM]. exists (L.app (L.var (m+1)) M). intros i Hi.
  pose proof (HM i Hi) as H1.
  assert (Hn : nth_error (ctx ssts m i) (m+1) = Some (ent [arr Pi [] Pp; arr (Sy 0) [] Rn; arr (Sy 0) [] Far])).
  { rewrite ctx_base. reflexivity. }
  assert (Hs : i <> 0 -> st2 (repeat 0 m) i = Sy 0).
  { intros H0. unfold st2. caseb; try (exfalso; lia).
    f_equal. apply cmp_nth_repeat. lia. }
  unfold st1. caseb; try (exfalso; lia).
  - apply (cmp_app1 _ _ _ _ Pi [] Pp _ Hn); [simpl; auto| |constructor].
    subst i. exact H1.
  - assert (H2 := Hs ltac:(lia)). rewrite H2 in H1.
    apply (cmp_app1 _ _ _ _ (Sy 0) [] Rn _ Hn); [simpl; auto|exact H1|constructor].
  - assert (H2 := Hs ltac:(lia)). rewrite H2 in H1.
    apply (cmp_app1 _ _ _ _ (Sy 0) [] Far _ Hn); [simpl; auto|exact H1|constructor].
Qed.

(* ---------- phase 2 ---------- *)
Lemma cmp_fin ssts m w : length w = m -> w = repeat 1 m -> cmp_P ssts m w.
Proof.
  intros Hl ->. exists (L.var (m+2)). intros i Hi.
  assert (Hn : nth_error (ctx ssts m i) (m+2) = Some (ent [Sy 1; Pi])).
  { rewrite ctx_base. reflexivity. }
  unfold st2. destruct (Nat.eqb_spec i 0).
  - eapply type_assignment_var; [exact Hn|simpl; auto].
  - rewrite cmp_nth_repeat by lia. eapply type_assignment_var; [exact Hn|simpl; auto].
Qed.

Lemma cmp_rules_nth (l : list ((nat * nat) * (nat * nat))) s r ru : nth_error l r = Some ru ->
  nth_error (combine (seq s (length l)) l) r = Some (s + r, ru).
Proof.
  revert s r. induction l as [|x l IH]; intros s r H; [destruct r; discriminate|].
  simpl. destruct r.
  - simpl in *. injection H as <-. f_equal. f_equal. lia.
  - simpl in *. rewrite (IH (S s) r H). f_equal. f_equal. lia.
Qed.

Lemma cmp_z_nth ssts m i r ru : nth_error ssts r = Some ru ->
  nth_error (ctx ssts m i) (m + 4 + r) = Some (ent [any; TL r; TR r]).
Proof.
  intros H. rewrite <- Nat.add_assoc. rewrite ctx_base. unfold base.
  rewrite nth_error_app2 by (simpl; lia). simpl.
  replace (4 + r - 4) with r by lia.
  assert (E : nth_error (rules ssts) r = Some (r, ru)) by exact (cmp_rules_nth ssts 0 r ru H).
  rewrite nth_error_map, Nat.sub_0_r, E. reflexivity.
Qed.

Lemma cmp_nth_mid1 (u v : list nat) x y : nth (length u) (u ++ x :: y :: v) 0 = x.
Proof. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma cmp_nth_mid2 (u v : list nat) x y : nth (length u + 1) (u ++ x :: y :: v) 0 = y.
Proof. rewrite app_nth2 by lia. replace (length u + 1 - length u) with 1 by lia. reflexivity. Qed.
Lemma cmp_nth_other (u v : list nat) x y x' y' j :
  j <> length u -> j <> length u + 1 -> nth j (u ++ x :: y :: v) 0 = nth j (u ++ x' :: y' :: v) 0.
Proof.
  intros H1 H2. destruct (Nat.lt_ge_cases j (length u)).
  - rewrite !app_nth1 by lia. reflexivity.
  - rewrite !app_nth2 by lia. destruct (j - length u) as [|[|j']] eqn:E; try lia. reflexivity.
Qed.

Lemma cmp_nth_syms ssts w j : incl w (syms ssts) -> In (nth j w 0) (syms ssts).
Proof.
  intros H. destruct (nth_in_or_default j w 0) as [H1|H1].
  - apply H, H1.
  - rewrite H1. simpl. auto.
Qed.

Lemma cmp_rule_syms ssts a b c d : In ((a, b), (c, d)) ssts ->
  In a (syms ssts) /\ In b (syms ssts) /\ In c (syms ssts) /\ In d (syms ssts).
Proof.
  intros H. unfold syms. 
  repeat split; right; right; apply in_flat_map; exists ((a,b),(c,d)); split; auto; simpl; tauto.
Qed.

Lemma cmp_step ssts m w w' : length w = m -> incl w (syms ssts) -> step ssts w w' ->
  cmp_P ssts m w' -> cmp_P ssts m w.
Proof.
  intros Hl Hinc Hs [N HN]. destruct Hs as [u v a b c d Hin].
  destruct (In_nth_error _ _ Hin) as [r Hr].
  pose (q := length u + 2).
  assert (Hm : m = length u + 2 + length v) by (rewrite <- Hl; rewrite length_app; simpl; lia).
  exists (L.app (L.app (L.var (m - q)) (L.var (m + 4 + r))) N).
  intros i Hi.
  pose proof (HN i Hi) as H1.
  assert (Hcol : nth_error (ctx ssts m i) (m - q) = Some (colE ssts i q)).
  { apply ctx_col; lia. }
  assert (Hz := cmp_z_nth ssts m i r _ Hr).
  assert (Hr' : In (r, ((a,b),(c,d))) (rules ssts)).
  { pose proof (cmp_rules_nth ssts 0 r _ Hr) as H. simpl in H. unfold rules.
    eapply nth_error_In; exact H. }
  destruct (cmp_rule_syms _ _ _ _ _ Hin) as (Ha & Hb & Hc & Hd).
  assert (Hsl : forall s, In s (syms ssts) -> In (skipA (Sy s)) (farL ssts)).
  { intros s Hs. right. apply in_map_iff. exists s. auto. }
  assert (Hz1 : In any (fst (ent [any; TL r; TR r]) :: snd (ent [any; TL r; TR r]))) by (simpl; auto).
  assert (Hz2 : In (TL r) (fst (ent [any; TL r; TR r]) :: snd (ent [any; TL r; TR r]))) by (simpl; auto).
  assert (Hz3 : In (TR r) (fst (ent [any; TL r; TR r]) :: snd (ent [any; TL r; TR r]))) by (simpl; auto).
  assert (HT : forall t, In t [any; TL r; TR r] -> type_assignment (ctx ssts m i) (L.var (m + 4 + r)) t).
  { intros t Ht. eapply type_assignment_var; [exact Hz|simpl; simpl in Ht; tauto]. }
  assert (Hmem : forall l t, In t l -> In t (fst (ent l) :: snd (ent l))) by (intros; apply cmp_ent_in; auto).
  destruct (Nat.eq_dec i (length u + 1)) as [->|Hn1].
  - (* left neighbour *)
    assert (Hc1 : colE ssts (length u + 1) q = RnE ssts).
    { unfold colE, q. caseb; try (exfalso; lia); reflexivity. }
    rewrite Hc1 in Hcol.
    unfold st2 in H1 |- *. caseb; try (exfalso; lia).
    replace (length u + 1 - 1) with (length u) in H1 |- * by lia.
    rewrite cmp_nth_mid1; rewrite cmp_nth_mid1 in H1.
    eapply (cmp_app2 _ _ _ (TL r) (Sy c) (Sy a)); [exact Hcol| |apply HT; simpl; auto|exact H1].
    apply Hmem. unfold rnL. apply in_or_app. left. apply in_map_iff.
    exists (r, ((a,b),(c,d))). split; [reflexivity|exact Hr'].
  - destruct (Nat.eq_dec i (length u + 2)) as [->|Hn2].
    + assert (Hc1 : colE ssts (length u + 2) q = OwnE ssts).
      { unfold colE, q. caseb; try (exfalso; lia); reflexivity. }
      rewrite Hc1 in Hcol.
      unfold st2 in H1 |- *. caseb; try (exfalso; lia).
      replace (length u + 2 - 1) with (length u + 1) in H1 |- * by lia.
      rewrite cmp_nth_mid2; rewrite cmp_nth_mid2 in H1.
      eapply (cmp_app2 _ _ _ (TR r) (Sy d) (Sy b)); [exact Hcol| |apply HT; simpl; auto|exact H1].
      apply Hmem. unfold ownL. apply in_or_app. left. apply in_map_iff.
      exists (r, ((a,b),(c,d))). split; [reflexivity|exact Hr'].
    + assert (Hc1 : colE ssts i q = FarE ssts).
      { unfold colE, q. caseb; try (exfalso; lia); reflexivity. }
      rewrite Hc1 in Hcol.
      unfold st2 in H1 |- *. destruct (Nat.eqb_spec i 0).
      * eapply (cmp_app2 _ _ _ any Pi Pi); [exact Hcol| |apply HT; simpl; auto|exact H1].
        apply Hmem. left. reflexivity.
      * rewrite (cmp_nth_other u v c d a b) in H1 by lia.
        eapply (cmp_app2 _ _ _ any _ _); [exact Hcol| |apply HT; simpl; auto|exact H1].
        apply Hmem. apply Hsl. apply cmp_nth_syms.
        exact Hinc.
Qed.

Lemma cmp_phase2 ssts m w w' : length w = m -> incl w (syms ssts) ->
  clos_refl_trans_1n (list nat) (step ssts) w w' -> w' = repeat 1 m -> cmp_P ssts m w.
Proof.
  intros Hl Hinc H. induction H as [w|w w1 w2 Hs _ IH]; intros ->.
  - apply cmp_fin; auto.
  - assert (Hl1 : length w1 = m).
    { destruct Hs as [u v a b c d Hin]. rewrite <- Hl. rewrite !length_app. simpl. reflexivity. }
    assert (Hinc1 : incl w1 (syms ssts)).
    { destruct Hs as [u v a b c d Hin].
      destruct (cmp_rule_syms _ _ _ _ _ Hin) as (_ & _ & Hc & Hd).
      intros x Hx. apply in_app_or in Hx as [Hx|[<-|[<-|Hx]]].
      - apply Hinc, in_or_app. auto.
      - exact Hc.
      - exact Hd.
      - apply Hinc, in_or_app. right. right. right. exact Hx. }
    eapply cmp_step; eauto.
Qed.

Lemma complete ssts n : multi_step ssts (repeat 0 (1+n)) (repeat 1 (1+n)) ->
  exists M, type_assignment (base ssts) M P0.
Proof.
  intros H. unfold multi_step in H. apply clos_rt_rt1n in H.
  assert (HP : cmp_P ssts (S n) (repeat 0 (S n))).
  { eapply cmp_phase2; [apply repeat_length| |exact H|reflexivity].
    intros x Hx. apply repeat_spec in Hx. subst. simpl. auto. }
  pose proof (cmp_go ssts (S n) ltac:(lia) HP) as HQ.
  assert (HQ0 : cmp_Q ssts 0).
  { apply (cmp_down ssts (S n) 0). simpl. exact HQ. }
  destruct HQ0 as [M HM]. exists M.
  exact (HM 0 (le_n _)).
Qed.


(* ===== Sound2 ===== *)

(* ---------- arity / result of a strict type, spine of a neutral term ---------- *)
Fixpoint s2_ar (t : sty) : nat :=
  match t with atom _ => 0 | arr _ _ t' => S (s2_ar t') end.
Fixpoint s2_res (t : sty) : nat :=
  match t with atom n => n | arr _ _ t' => s2_res t' end.
Fixpoint s2_nargs (M : L.term) : nat :=
  match M with L.app M' _ => S (s2_nargs M') | _ => 0 end.
Fixpoint s2_hd (M : L.term) : nat :=
  match M with L.var x => x | L.app M' _ => s2_hd M' | L.lam _ => 0 end.

Lemma s2_neu_head M : neu M -> forall Gamma t, type_assignment Gamma M t ->
  exists s phi u, nth_error Gamma (s2_hd M) = Some (s, phi) /\ In u (s :: phi) /\
    s2_ar t + s2_nargs M = s2_ar u /\ s2_res t = s2_res u.
Proof.
  induction 1 as [x | M N HM IH HN _]; intros Gamma t Ht.
  - apply inv_var in Ht as (s & phi & H1 & H2). exists s, phi, t. simpl. auto.
  - apply inv_app in Ht as (s & phi & H1 & _ & _).
    destruct (IH _ _ H1) as (s0 & phi0 & u & A & B & C & D).
    exists s0, phi0, u. simpl in *. repeat split; auto. lia.
Qed.

Lemma s2_nargs0 M : neu M -> s2_nargs M = 0 -> exists y, M = L.var y.
Proof. intros H. inversion H; subst; simpl; intros; try discriminate. eauto. Qed.

Lemma s2_nargs2 M : neu M -> s2_nargs M = 2 -> exists y T N', M = L.app (L.app (L.var y) T) N'.
Proof.
  intros H. inversion H as [|M1 N1 H1 H2]; subst; simpl; intros; try discriminate.
  inversion H1 as [|M2 N2 H3 H4]; subst; simpl in *; try discriminate.
  assert (s2_nargs M2 = 0) by lia.
  destruct (s2_nargs0 _ H3 ltac:(assumption)) as (y & ->). eauto.
Qed.

Lemma s2_nf_neu_atom T Gamma n : nf T -> type_assignment Gamma T (atom n) -> neu T.
Proof.
  intros H1 H2. inversion H1; subst; auto.
  apply inv_lam in H2 as (s & phi & t' & Hd & _). discriminate.
Qed.

(* ---------- numeric facts on atoms ---------- *)
Lemma s2_res_Sy a : s2_res (Sy a) = 4 * a. Proof. reflexivity. Qed.
Lemma s2_res_TL a : s2_res (TL a) = 4 * a + 1. Proof. reflexivity. Qed.
Lemma s2_res_TR a : s2_res (TR a) = 4 * a + 2. Proof. reflexivity. Qed.
Lemma s2_res_any : s2_res any = 3. Proof. reflexivity. Qed.
Lemma s2_res_tagSkip : s2_res tagSkip = 7. Proof. reflexivity. Qed.
Lemma s2_res_Pi : s2_res Pi = 11. Proof. reflexivity. Qed.
Lemma s2_ar_atom n : s2_ar (atom n) = 0. Proof. reflexivity. Qed.

Lemma s2_Sy_inj a b : Sy a = Sy b -> a = b.
Proof. unfold Sy. intros H. injection H. lia. Qed.
Lemma s2_Sy_Pi a : Sy a <> Pi.
Proof. unfold Sy, Pi, CST. intros H. injection H. lia. Qed.
Lemma s2_Sy_any a : Sy a <> any.
Proof. unfold Sy, any, CST. intros H. injection H. lia. Qed.
Lemma s2_Sy_tagSkip a : Sy a <> tagSkip.
Proof. unfold Sy, tagSkip, CST. intros H. injection H. lia. Qed.
Lemma s2_any_tagSkip : any <> tagSkip.
Proof. unfold any, tagSkip, CST. intros H. injection H. lia. Qed.
Lemma s2_TL_any a : TL a <> any.
Proof. unfold TL, any, CST. intros H. injection H. lia. Qed.
Lemma s2_TL_tagSkip a : TL a <> tagSkip.
Proof. unfold TL, tagSkip, CST. intros H. injection H. lia. Qed.
Lemma s2_TR_any a : TR a <> any.
Proof. unfold TR, any, CST. intros H. injection H. lia. Qed.
Lemma s2_TR_tagSkip a : TR a <> tagSkip.
Proof. unfold TR, tagSkip, CST. intros H. injection H. lia. Qed.
Lemma s2_TL_inj a b : TL a = TL b -> a = b.
Proof. unfold TL. intros H. injection H. lia. Qed.
Lemma s2_TR_inj a b : TR a = TR b -> a = b.
Proof. unfold TR. intros H. injection H. lia. Qed.
Lemma s2_TL_TR a b : TL a <> TR b.
Proof. unfold TL, TR. intros H. injection H. lia. Qed.
Lemma s2_TR_TL a b : TR a <> TL b.
Proof. unfold TL, TR. intros H. injection H. lia. Qed.

(* ---------- rules ---------- *)
Lemma s2_rules_nth' ssts : forall k (p : nat * rule) s, nth_error (combine (seq s (length ssts)) ssts) k = Some p ->
  fst p = s + k /\ nth_error ssts k = Some (snd p).
Proof.
  induction ssts as [|r l IH]; intros k p s H; simpl in H.
  - destruct k; discriminate.
  - destruct k as [|k]; simpl in H.
    + injection H as H. subst p. simpl. split; [lia|reflexivity].
    + destruct (IH k p (S s) H) as [A B]. simpl. split; [lia|auto].
Qed.
Lemma s2_rules_nth ssts k p : nth_error (rules ssts) k = Some p ->
  fst p = k /\ nth_error ssts k = Some (snd p).
Proof. unfold rules. intros H. apply s2_rules_nth' in H. simpl in H. auto. Qed.
Lemma s2_rules_in ssts r ru : In (r, ru) (rules ssts) -> nth_error ssts r = Some ru.
Proof.
  intros H. apply In_nth_error in H as (k & Hk).
  destruct (s2_rules_nth _ _ _ Hk) as [A B]. simpl in *. subst. auto.
Qed.
Lemma s2_rules_step ssts r a b c d : In (r, ((a, b), (c, d))) (rules ssts) -> In ((a, b), (c, d)) ssts.
Proof. intros H. apply s2_rules_in in H. eapply nth_error_In; eauto. Qed.

(* ---------- entries of columns ---------- *)
Lemma s2_far_in ssts u : In u (fst (FarE ssts) :: snd (FarE ssts)) ->
  exists s, (s = Pi \/ exists a, s = Sy a) /\ u = skipA s.
Proof.
  unfold FarE, farL, ent. cbn [fst snd]. intros [H|H].
  - exists Pi. auto.
  - apply in_map_iff in H as (a & <- & _). exists (Sy a). eauto.
Qed.
Lemma s2_wall_in ssts u : In u (fst (WallE ssts) :: snd (WallE ssts)) ->
  exists s, (s = Pi \/ exists a, s = Sy a) /\ u = skipT s.
Proof.
  unfold WallE, wallL, ent. cbn [fst snd]. intros [H|H].
  - exists Pi. auto.
  - apply in_map_iff in H as (a & <- & _). exists (Sy a). eauto.
Qed.
Lemma s2_own_in ssts u : In u (fst (OwnE ssts) :: snd (OwnE ssts)) ->
  (exists r a b c d, In (r, ((a, b), (c, d))) (rules ssts) /\ u = Rrole r ((a, b), (c, d))) \/
  (exists a, u = skipT (Sy a)).
Proof.
  unfold OwnE, ownL. 
  assert (Hne : map (fun p : nat * rule => Rrole (fst p) (snd p)) (rules ssts) ++ map (fun s => skipT (Sy s)) (syms ssts) <> []).
  { intros H. apply app_eq_nil in H as [_ H]. unfold syms in H. simpl in H. discriminate. }
  destruct (map (fun p : nat * rule => Rrole (fst p) (snd p)) (rules ssts) ++ map (fun s => skipT (Sy s)) (syms ssts)) as [|t l] eqn:E;
    [contradiction|]. cbn [ent fst snd]. rewrite <- E. intros H.
  apply in_app_iff in H as [H|H].
  - apply in_map_iff in H as ([r [[a b] [c d]]] & <- & Hin). left. exists r, a, b, c, d. simpl in *. auto.
  - apply in_map_iff in H as (a & <- & _). right. eauto.
Qed.
Lemma s2_rn_in ssts u : In u (fst (RnE ssts) :: snd (RnE ssts)) ->
  (exists r a b c d, In (r, ((a, b), (c, d))) (rules ssts) /\ u = Lrole r ((a, b), (c, d))) \/
  (exists a, u = skipT (Sy a)).
Proof.
  unfold RnE, rnL. 
  assert (Hne : map (fun p : nat * rule => Lrole (fst p) (snd p)) (rules ssts) ++ map (fun s => skipT (Sy s)) (syms ssts) <> []).
  { intros H. apply app_eq_nil in H as [_ H]. unfold syms in H. simpl in H. discriminate. }
  destruct (map (fun p : nat * rule => Lrole (fst p) (snd p)) (rules ssts) ++ map (fun s => skipT (Sy s)) (syms ssts)) as [|t l] eqn:E;
    [contradiction|]. cbn [ent fst snd]. rewrite <- E. intros H.
  apply in_app_iff in H as [H|H].
  - apply in_map_iff in H as ([r [[a b] [c d]]] & <- & Hin). left. exists r, a, b, c, d. simpl in *. auto.
  - apply in_map_iff in H as (a & <- & _). right. eauto.
Qed.

Lemma s2_colE_cases ssts i q :
  colE ssts i q = FarE ssts \/ colE ssts i q = WallE ssts \/ colE ssts i q = OwnE ssts \/ colE ssts i q = RnE ssts.
Proof. unfold colE. caseb; auto. Qed.

Ltac s2_colfin := unfold skipA, skipT, skip, Rrole, Lrole, Sy, Pi, CST; cbn [s2_ar s2_res]; (split; [reflexivity | first [left; reflexivity | right; eexists; reflexivity]]).

Lemma s2_col_in ssts i q u : In u (fst (colE ssts i q) :: snd (colE ssts i q)) ->
  s2_ar u = 2 /\ (s2_res u = 11 \/ exists k, s2_res u = 4 * k).
Proof.
  destruct (s2_colE_cases ssts i q) as [E|[E|[E|E]]]; rewrite E; intros H.
  - destruct (s2_far_in _ _ H) as (s & [->|(a & ->)] & ->); s2_colfin.
  - destruct (s2_wall_in _ _ H) as (s & [->|(a & ->)] & ->); s2_colfin.
  - destruct (s2_own_in _ _ H) as [(r & a & b & c & d & _ & ->)|(a & ->)]; s2_colfin.
  - destruct (s2_rn_in _ _ H) as [(r & a & b & c & d & _ & ->)|(a & ->)]; s2_colfin.
Qed.

(* ---------- entries of the base ---------- *)
Lemma s2_base_z ssts k e : nth_error (base ssts) (4 + k) = Some e ->
  e = ent [any; TL k; TR k].
Proof.
  unfold base. change (4 + k) with (S (S (S (S k)))). cbn [app nth_error]. rewrite nth_error_map.
  destruct (nth_error (rules ssts) k) as [p|] eqn:E; cbn [option_map]; [|discriminate].
  intros H. injection H as <-. apply s2_rules_nth in E as [-> _]. reflexivity.
Qed.

Lemma s2_base_cls ssts j s phi u : nth_error (base ssts) j = Some (s, phi) -> In u (s :: phi) ->
  (j <= 1 /\ s2_ar u = 1 /\ 15 <= s2_res u /\ exists k, s2_res u = 4 * k + 3) \/
  (j = 2 /\ (u = Sy 1 \/ u = Pi)) \/
  (j = 3 /\ (u = any \/ u = tagSkip)) \/
  (exists k, j = 4 + k /\ (u = any \/ u = TL k \/ u = TR k)).
Proof.
  intros H Hu.
  destruct j as [|[|[|[|k]]]].
  - unfold base in H. cbn [app nth_error] in H. cbn [ent] in H; injection H as Hs Hphi; subst.
    left. repeat split; [lia|..].
    all: destruct Hu as [<-|[<-|[<-|[<-|[]]]]]; unfold uP0, uP, uRn, uFar, arrE, P0, Pp, Rn, Far, CST; cbn [s2_ar s2_res]; first [reflexivity | lia | eexists; reflexivity].
  - unfold base in H. cbn [app nth_error] in H. cbn [ent] in H; injection H as Hs Hphi; subst.
    left. repeat split; [lia|..].
    all: destruct Hu as [<-|[<-|[<-|[]]]]; unfold Pi, Pp, Rn, Far, CST; cbn [s2_ar s2_res]; first [reflexivity | lia | eexists; reflexivity].
  - unfold base in H. cbn [app nth_error] in H. cbn [ent] in H; injection H as Hs Hphi; subst.
    right; left. split; [reflexivity|]. destruct Hu as [<-|[<-|[]]]; auto.
  - unfold base in H. cbn [app nth_error] in H. cbn [ent] in H; injection H as Hs Hphi; subst.
    right; right; left. split; [reflexivity|]. destruct Hu as [<-|[<-|[]]]; auto.
  - right; right; right. exists k. split; [reflexivity|].
    assert (H' : nth_error (base ssts) (4 + k) = Some (s, phi)) by exact H.
    apply s2_base_z in H'. cbn [ent] in H'. injection H' as Hs Hphi. subst.
    destruct Hu as [<-|[<-|[<-|[]]]]; auto.
Qed.

(* ---------- heads in a layer context ---------- *)
Lemma s2_ctx_cls ssts m i x s phi u : i <= m -> nth_error (ctx ssts m i) x = Some (s, phi) -> In u (s :: phi) ->
  (x < m /\ s2_ar u = 2 /\ (s2_res u = 11 \/ exists k, s2_res u = 4 * k)) \/
  (exists j, x = m + j /\ nth_error (base ssts) j = Some (s, phi)).
Proof.
  intros Him H Hu. destruct (Nat.lt_ge_cases x m) as [Hx|Hx].
  - left. split; [auto|].
    pose proof (ctx_col ssts m i (m - x) Him ltac:(lia) ltac:(lia)) as Hc.
    replace (m - (m - x)) with x in Hc by lia. rewrite H in Hc. injection Hc as Hc.
    apply (s2_col_in ssts i (m - x) u). rewrite <- Hc. exact Hu.
  - right. exists (x - m). split; [lia|].
    rewrite <- (ctx_base ssts m i (x - m)). replace (m + (x - m)) with x by lia. exact H.
Qed.

Lemma s2_top0 ssts m N : neu N -> type_assignment (ctx ssts m 0) N Pi ->
  N = L.var (m + 2) \/ exists x T N', x < m /\ N = L.app (L.app (L.var x) T) N'.
Proof.
  intros Hn Ht.
  destruct (s2_neu_head _ Hn _ _ Ht) as (s & phi & u & H1 & H2 & H3 & H4).
  rewrite s2_res_Pi in H4. replace (s2_ar Pi) with 0 in H3 by reflexivity.
  destruct (s2_ctx_cls _ _ _ _ _ _ _ (Nat.le_0_l m) H1 H2) as [(Hx & Ha & _)|(j & Hj & Hb)].
  - right. assert (s2_nargs N = 2) by lia.
    destruct (s2_nargs2 _ Hn H) as (y & T & N' & ->). simpl in Hx. eauto.
  - destruct (s2_base_cls _ _ _ _ _ Hb H2) as [(_ & _ & Hge & k & Hk)|[(Hj2 & [Hu|Hu])|[(Hj3 & [Hu|Hu])|(k & Hj4 & [Hu|[Hu|Hu]])]]]; try subst j; try subst u.
    + lia.
    + rewrite s2_res_Sy in H4. lia.
    + left. assert (s2_nargs N = 0) by (change (s2_ar Pi) with 0 in H3; lia).
      destruct (s2_nargs0 _ Hn H) as (y & ->). simpl in Hj. subst. reflexivity.
    + rewrite s2_res_any in H4. lia.
    + rewrite s2_res_tagSkip in H4. lia.
    + rewrite s2_res_any in H4. lia.
    + rewrite s2_res_TL in H4. lia.
    + rewrite s2_res_TR in H4. lia.
Qed.

Lemma s2_Tshape ssts m i T X : i <= m -> nf T -> (X = any \/ X = tagSkip) ->
  type_assignment (ctx ssts m i) T X ->
  T = L.var (m + 3) \/ exists k, T = L.var (m + 4 + k).
Proof.
  intros Him Hnf HX Ht.
  assert (Hr : s2_res X = 3 \/ s2_res X = 7) by (destruct HX as [->| ->]; [left|right]; reflexivity).
  assert (Ha : s2_ar X = 0) by (destruct HX as [->| ->]; reflexivity).
  assert (Hn : neu T).
  { destruct HX as [->| ->]; [apply (s2_nf_neu_atom _ _ 3 Hnf Ht)|apply (s2_nf_neu_atom _ _ 7 Hnf Ht)]. }
  destruct (s2_neu_head _ Hn _ _ Ht) as (s & phi & u & H1 & H2 & H3 & H4).
  destruct (s2_ctx_cls _ _ _ _ _ _ _ Him H1 H2) as [(Hx & Ha2 & Hc)|(j & Hj & Hb)].
  - destruct Hc as [Hc|(k & Hc)]; lia.
  - destruct (s2_base_cls _ _ _ _ _ Hb H2) as [(_ & _ & Hge & k & Hk)|[(Hj2 & [Hu|Hu])|[(Hj3 & [Hu|Hu])|(k & Hj4 & [Hu|[Hu|Hu]])]]]; try subst j; try subst u.
    + lia.
    + rewrite s2_res_Sy in H4. lia.
    + rewrite s2_res_Pi in H4. lia.
    + left. assert (s2_nargs T = 0) by (rewrite Ha in H3; simpl in H3; lia).
      destruct (s2_nargs0 _ Hn H) as (y & ->). simpl in Hj. subst. reflexivity.
    + left. assert (s2_nargs T = 0) by (rewrite Ha in H3; simpl in H3; lia).
      destruct (s2_nargs0 _ Hn H) as (y & ->). simpl in Hj. subst. reflexivity.
    + right. exists k. assert (s2_nargs T = 0) by (rewrite Ha in H3; simpl in H3; lia).
      destruct (s2_nargs0 _ Hn H) as (y & ->). simpl in Hj. subst. f_equal. lia.
    + rewrite s2_res_TL in H4. lia.
    + rewrite s2_res_TR in H4. lia.
Qed.

Lemma s2_Tvar3 ssts m i X : type_assignment (ctx ssts m i) (L.var (m + 3)) X -> X = any \/ X = tagSkip.
Proof.
  intros H. apply inv_var in H as (s & phi & H1 & H2).
  rewrite ctx_base in H1. unfold base in H1. cbn [app nth_error] in H1. cbn [ent] in H1.
  injection H1 as Hs Hphi. subst. cbn in H2. destruct H2 as [->|[->|[]]]; auto.
Qed.

Lemma s2_Tvar4 ssts m i k X : type_assignment (ctx ssts m i) (L.var (m + 4 + k)) X ->
  X = any \/ X = TL k \/ X = TR k.
Proof.
  intros H. apply inv_var in H as (s & phi & H1 & H2).
  replace (m + 4 + k) with (m + (4 + k)) in H1 by lia.
  rewrite ctx_base in H1. apply s2_base_z in H1. cbn [ent] in H1.
  injection H1 as Hs Hphi. subst. cbn in H2. destruct H2 as [->|[->|[->|[]]]]; auto.
Qed.

(* ---------- one layer, head is a column ---------- *)
Lemma s2_two_args Gamma x T N' g :
  type_assignment Gamma (L.app (L.app (L.var x) T) N') g ->
  exists e s1 phi1 s2 phi2, nth_error Gamma x = Some e /\
    In (arr s1 phi1 (arr s2 phi2 g)) (fst e :: snd e) /\
    type_assignment Gamma T s1 /\ type_assignment Gamma N' s2.
Proof.
  intros H.
  apply inv_app in H as (s2 & phi2 & H1 & H2 & _).
  apply inv_app in H1 as (s1 & phi1 & H3 & H4 & _).
  apply inv_var in H3 as (s0 & phi0 & H5 & H6).
  exists (s0, phi0), s1, phi1, s2, phi2. simpl. auto.
Qed.

Lemma s2_far ssts Gamma x T N' g :
  nth_error Gamma x = Some (FarE ssts) ->
  type_assignment Gamma (L.app (L.app (L.var x) T) N') g ->
  type_assignment Gamma T any /\ type_assignment Gamma N' g.
Proof.
  intros Hx H. destruct (s2_two_args _ _ _ _ _ H) as (e & s1 & phi1 & s2 & phi2 & H1 & H2 & H3 & H4).
  rewrite Hx in H1. injection H1 as <-.
  destruct (s2_far_in _ _ H2) as (s & _ & E). unfold skipA, skip in E.
  injection E as <- <- <- <- <-. auto.
Qed.

Lemma s2_wall ssts Gamma x T N' g :
  nth_error Gamma x = Some (WallE ssts) ->
  type_assignment Gamma (L.app (L.app (L.var x) T) N') g ->
  type_assignment Gamma T tagSkip /\ type_assignment Gamma N' g.
Proof.
  intros Hx H. destruct (s2_two_args _ _ _ _ _ H) as (e & s1 & phi1 & s2 & phi2 & H1 & H2 & H3 & H4).
  rewrite Hx in H1. injection H1 as <-.
  destruct (s2_wall_in _ _ H2) as (s & _ & E). unfold skipT, skip in E.
  injection E as <- <- <- <- <-. auto.
Qed.

Lemma s2_own ssts Gamma x T N' g :
  nth_error Gamma x = Some (OwnE ssts) ->
  type_assignment Gamma (L.app (L.app (L.var x) T) N') g ->
  (type_assignment Gamma T tagSkip /\ type_assignment Gamma N' g) \/
  (exists r a b c d, In (r, ((a, b), (c, d))) (rules ssts) /\
     type_assignment Gamma T (TR r) /\ g = Sy b /\ type_assignment Gamma N' (Sy d)).
Proof.
  intros Hx H. destruct (s2_two_args _ _ _ _ _ H) as (e & s1 & phi1 & s2 & phi2 & H1 & H2 & H3 & H4).
  rewrite Hx in H1. injection H1 as <-.
  destruct (s2_own_in _ _ H2) as [(r & a & b & c & d & Hin & E)|(a & E)].
  - right. unfold Rrole in E. injection E as E1 E2 E3 E4 E5; subst. exists r, a, b, c, d. auto.
  - left. unfold skipT, skip in E. injection E as <- <- <- <- <-. auto.
Qed.

Lemma s2_rn ssts Gamma x T N' g :
  nth_error Gamma x = Some (RnE ssts) ->
  type_assignment Gamma (L.app (L.app (L.var x) T) N') g ->
  (type_assignment Gamma T tagSkip /\ type_assignment Gamma N' g) \/
  (exists r a b c d, In (r, ((a, b), (c, d))) (rules ssts) /\
     type_assignment Gamma T (TL r) /\ g = Sy a /\ type_assignment Gamma N' (Sy c)).
Proof.
  intros Hx H. destruct (s2_two_args _ _ _ _ _ H) as (e & s1 & phi1 & s2 & phi2 & H1 & H2 & H3 & H4).
  rewrite Hx in H1. injection H1 as <-.
  destruct (s2_rn_in _ _ H2) as [(r & a & b & c & d & Hin & E)|(a & E)].
  - right. unfold Lrole in E. injection E as E1 E2 E3 E4 E5; subst. exists r, a, b, c, d. auto.
  - left. unfold skipT, skip in E. injection E as <- <- <- <- <-. auto.
Qed.

(* ---------- updating two adjacent cells ---------- *)
Definition s2_upd (n c d : nat) (w : list nat) : list nat :=
  firstn n w ++ c :: d :: skipn (S (S n)) w.

Lemma s2_split n : forall w, S n < length w ->
  w = firstn n w ++ nth n w 0 :: nth (S n) w 0 :: skipn (S (S n)) w.
Proof.
  induction n as [|n IH]; intros w Hl; destruct w as [|x w]; simpl in Hl; try lia.
  - destruct w as [|y w]; simpl in Hl; [lia|]. reflexivity.
  - simpl. f_equal. apply IH. lia.
Qed.

Lemma s2_upd_nth n c d : forall w, S n < length w -> forall k,
  nth k (s2_upd n c d w) 0 = if k =? n then c else if k =? S n then d else nth k w 0.
Proof.
  induction n as [|n IH]; intros w Hl k; destruct w as [|x w]; simpl in Hl; try lia.
  - destruct w as [|y w]; simpl in Hl; [lia|].
    destruct k as [|[|k]]; reflexivity.
  - unfold s2_upd in *. simpl. destruct k as [|k]; [reflexivity|].
    simpl. apply IH. lia.
Qed.

Lemma s2_upd_len n c d : forall w, S n < length w -> length (s2_upd n c d w) = length w.
Proof.
  intros w Hl. unfold s2_upd. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn.
  lia.
Qed.

Lemma s2_upd_step ssts n a b c d w : S n < length w -> nth n w 0 = a -> nth (S n) w 0 = b ->
  In ((a, b), (c, d)) ssts -> step ssts w (s2_upd n c d w).
Proof.
  intros Hl Ha Hb Hin. pose proof (s2_split n w Hl) as E. rewrite Ha, Hb in E.
  unfold s2_upd. rewrite E at 1. 
  apply step_intro. exact Hin.
Qed.

Lemma s2_st2_pos w i : i <> 0 -> st2 w i = Sy (nth (i - 1) w 0).
Proof. intros H. unfold st2. destruct (Nat.eqb_spec i 0); [lia|reflexivity]. Qed.

Lemma s2_st2_upd q c d w i : 2 <= q -> S (q - 2) < length w -> i <> q - 1 -> i <> q ->
  st2 (s2_upd (q - 2) c d w) i = st2 w i.
Proof.
  intros Hq Hl H1 H2. destruct (Nat.eq_dec i 0) as [->|H0]; [reflexivity|].
  rewrite !s2_st2_pos by auto. f_equal. rewrite s2_upd_nth by assumption.
  destruct (Nat.eqb_spec (i - 1) (q - 2)); [lia|].
  destruct (Nat.eqb_spec (i - 1) (S (q - 2))); [lia|]. reflexivity.
Qed.

Lemma s2_colE_far ssts i q : 2 <= q -> i <> q - 1 -> i <> q -> colE ssts i q = FarE ssts.
Proof. intros. unfold colE. caseb; first [reflexivity | exfalso; lia]. Qed.
Lemma s2_colE_rn ssts q : 2 <= q -> colE ssts (q - 1) q = RnE ssts.
Proof. intros. unfold colE. caseb; first [reflexivity | exfalso; lia]. Qed.
Lemma s2_colE_own ssts q : 1 <= q -> colE ssts q q = OwnE ssts.
Proof. intros. unfold colE. caseb; first [reflexivity | exfalso; lia]. Qed.
Lemma s2_colE_wall ssts i : i <> 1 -> colE ssts i 1 = WallE ssts.
Proof. intros. unfold colE. caseb; first [reflexivity | exfalso; lia]. Qed.

(* ---------- one rewriting event ---------- *)
Lemma s2_step ssts m w q T N' : length w = m -> 1 <= q -> q <= m -> nf T ->
  (forall i, i <= m -> type_assignment (ctx ssts m i) (L.app (L.app (L.var (m - q)) T) N') (st2 w i)) ->
  exists w', (w' = w \/ step ssts w w') /\ length w' = m /\
    forall i, i <= m -> type_assignment (ctx ssts m i) N' (st2 w' i).
Proof.
  intros Hlen Hq1 Hqm HnfT H.
  assert (Hcol : forall i, i <= m -> nth_error (ctx ssts m i) (m - q) = Some (colE ssts i q))
    by (intros i Hi; apply ctx_col; auto).
  pose proof (H 0 (Nat.le_0_l m)) as H0. pose proof (Hcol 0 (Nat.le_0_l m)) as Hc0.
  destruct (Nat.eq_dec q 1) as [->|Hq].
  - (* q = 1 *)
    replace (colE ssts 0 1) with (WallE ssts) in Hc0 by reflexivity.
    destruct (s2_wall _ _ _ _ _ _ Hc0 H0) as [HT0 HN0].
    destruct (s2_Tshape _ _ _ _ _ (Nat.le_0_l m) HnfT (or_intror eq_refl) HT0) as [hT|(k & hT)].
    + subst T. exists w. split; [left; reflexivity|]. split; [exact Hlen|]. intros i Hi.
      destruct (Nat.eq_dec i 0) as [->|Hi0]; [exact HN0|].
      pose proof (Hcol i Hi) as Hci. destruct (Nat.eq_dec i 1) as [->|Hi1].
      * rewrite s2_colE_own in Hci by lia.
        destruct (s2_own _ _ _ _ _ _ Hci (H 1 Hi)) as [[_ HN]|(r & a & b & c & d & _ & HT & _ & _)]; [exact HN|].
        apply s2_Tvar3 in HT as [E|E]; [elim (s2_TR_any _ E)|elim (s2_TR_tagSkip _ E)].
      * rewrite s2_colE_wall in Hci by lia.
        destruct (s2_wall _ _ _ _ _ _ Hci (H i Hi)) as [_ HN]. exact HN.
    + subst T. apply s2_Tvar4 in HT0 as [E|[E|E]]; [elim (s2_any_tagSkip (eq_sym E))|elim (s2_TL_tagSkip _ (eq_sym E))|elim (s2_TR_tagSkip _ (eq_sym E))].
  - (* q >= 2 *)
    assert (Hq2 : 2 <= q) by lia.
    assert (Hother : forall i, i <= m -> i <> q - 1 -> i <> q ->
              type_assignment (ctx ssts m i) N' (st2 w i)).
    { intros i Hi H1 H2. pose proof (Hcol i Hi) as Hci. rewrite s2_colE_far in Hci by auto.
      destruct (s2_far _ _ _ _ _ _ Hci (H i Hi)) as [_ HN]. exact HN. }
    pose proof (Hother 0 (Nat.le_0_l m) ltac:(lia) ltac:(lia)) as HN0.
    rewrite s2_colE_far in Hc0 by lia.
    destruct (s2_far _ _ _ _ _ _ Hc0 H0) as [HT0 _].
    assert (Hrn : nth_error (ctx ssts m (q - 1)) (m - q) = Some (RnE ssts)).
    { rewrite <- (s2_colE_rn ssts q Hq2). apply Hcol. lia. }
    assert (Hown : nth_error (ctx ssts m q) (m - q) = Some (OwnE ssts)).
    { rewrite <- (s2_colE_own ssts q Hq1). apply Hcol. lia. }
    pose proof (H (q - 1) ltac:(lia)) as Hrn'. pose proof (H q Hqm) as Hown'.
    destruct (s2_Tshape _ _ _ _ _ (Nat.le_0_l m) HnfT (or_introl eq_refl) HT0) as [hT|(k & hT)].
    + subst T. exists w. split; [left; reflexivity|]. split; [exact Hlen|]. intros i Hi.
      destruct (Nat.eq_dec i (q - 1)) as [->|Hi1].
      * destruct (s2_rn _ _ _ _ _ _ Hrn Hrn') as [[_ HN]|(r & a & b & c & d & _ & HT & _ & _)]; [exact HN|].
        apply s2_Tvar3 in HT as [E|E]; [elim (s2_TL_any _ E)|elim (s2_TL_tagSkip _ E)].
      * destruct (Nat.eq_dec i q) as [->|Hi2].
        -- destruct (s2_own _ _ _ _ _ _ Hown Hown') as [[_ HN]|(r & a & b & c & d & _ & HT & _ & _)]; [exact HN|].
           apply s2_Tvar3 in HT as [E|E]; [elim (s2_TR_any _ E)|elim (s2_TR_tagSkip _ E)].
        -- apply Hother; auto.
    + subst T.
      destruct (s2_rn _ _ _ _ _ _ Hrn Hrn') as [[HT _]|(r1 & a & b & c & d & Hin1 & HT1 & Hg1 & HN1)].
      { apply s2_Tvar4 in HT as [E|[E|E]]; [elim (s2_any_tagSkip (eq_sym E))|elim (s2_TL_tagSkip _ (eq_sym E))|elim (s2_TR_tagSkip _ (eq_sym E))]. }
      destruct (s2_own _ _ _ _ _ _ Hown Hown') as [[HT _]|(r2 & a2 & b2 & c2 & d2 & Hin2 & HT2 & Hg2 & HN2)].
      { apply s2_Tvar4 in HT as [E|[E|E]]; [elim (s2_any_tagSkip (eq_sym E))|elim (s2_TL_tagSkip _ (eq_sym E))|elim (s2_TR_tagSkip _ (eq_sym E))]. }
      apply s2_Tvar4 in HT1 as [E|[E|E]]; [elim (s2_TL_any _ E)| |elim (s2_TL_TR _ _ E)].
      apply s2_TL_inj in E. subst r1.
      apply s2_Tvar4 in HT2 as [E|[E|E]]; [elim (s2_TR_any _ E)|elim (s2_TR_TL _ _ E)|].
      apply s2_TR_inj in E. subst r2.
      apply s2_rules_in in Hin1. apply s2_rules_in in Hin2.
      rewrite Hin1 in Hin2. injection Hin2 as E1 E2 E3 E4. subst a2 b2 c2 d2.
      rewrite s2_st2_pos in Hg1 by lia. rewrite s2_st2_pos in Hg2 by lia.
      apply s2_Sy_inj in Hg1. apply s2_Sy_inj in Hg2.
      replace (q - 1 - 1) with (q - 2) in Hg1 by lia.
      assert (Hl : S (q - 2) < length w) by lia.
      exists (s2_upd (q - 2) c d w). split; [|split].
      * right. apply (s2_upd_step ssts (q - 2) a b c d w Hl Hg1).
        -- replace (S (q - 2)) with (q - 1) by lia. exact Hg2.
        -- eapply nth_error_In. exact Hin1.
      * rewrite s2_upd_len by exact Hl. exact Hlen.
      * intros i Hi.
        destruct (Nat.eq_dec i (q - 1)) as [->|Hi1].
        -- rewrite s2_st2_pos by lia. replace (q - 1 - 1) with (q - 2) by lia.
           rewrite s2_upd_nth by exact Hl. rewrite Nat.eqb_refl. exact HN1.
        -- destruct (Nat.eq_dec i q) as [->|Hi2].
           ++ rewrite s2_st2_pos by lia. rewrite s2_upd_nth by exact Hl.
              destruct (Nat.eqb_spec (q - 1) (q - 2)); [lia|].
              destruct (Nat.eqb_spec (q - 1) (S (q - 2))); [|lia]. exact HN2.
           ++ rewrite s2_st2_upd by auto. apply Hother; auto.
Qed.

Lemma s2_fin ssts m w : length w = m ->
  (forall i, i <= m -> type_assignment (ctx ssts m i) (L.var (m + 2)) (st2 w i)) -> w = repeat 1 m.
Proof.
  intros Hlen H. apply (nth_ext w (repeat 1 m) 0 1).
  - rewrite repeat_length. exact Hlen.
  - intros n Hn. rewrite nth_repeat.
    pose proof (H (S n) ltac:(lia)) as Hi. rewrite s2_st2_pos in Hi by lia.
    apply inv_var in Hi as (s & phi & H1 & H2).
    rewrite ctx_base in H1. unfold base in H1. cbn [app nth_error] in H1. cbn [ent] in H1.
    injection H1 as Hs Hphi. subst. simpl in H2. replace (S n - 1) with n in H2 by lia.
    destruct H2 as [E|[E|[]]].
    + apply s2_Sy_inj in E. rewrite Nat.sub_0_r in E. lia.
    + elim (s2_Sy_Pi _ (eq_sym E)).
Qed.

Lemma s2_neu_app M N : neu (L.app M N) -> neu M /\ nf N.
Proof. intros H. inversion H; subst. auto. Qed.

Theorem sound2 : forall ssts N, nf N -> forall m w, length w = m ->
  (forall i, i <= m -> type_assignment (ctx ssts m i) N (st2 w i)) ->
  clos_refl_trans (list nat) (step ssts) w (repeat 1 m).
Proof.
  intros ssts N. induction N as [x|M IHM N0 IHN|B IHB]; intros Hnf m w Hlen H.
  all: pose proof (H 0 (Nat.le_0_l m)) as H0.
  all: change (st2 w 0) with Pi in H0.
  - assert (Hn : neu (L.var x)) by constructor.
    destruct (s2_top0 _ _ _ Hn H0) as [E|(y & T & N' & _ & E)]; [|discriminate].
    injection E as E. subst x. rewrite (s2_fin ssts m w Hlen H). apply rt_refl.
  - assert (Hn : neu (L.app M N0)) by (apply (s2_nf_neu_atom _ _ 11 Hnf H0)).
    destruct (s2_top0 _ _ _ Hn H0) as [E|(x & T & N' & Hx & E)]; [discriminate|].
    injection E as E1 E2. subst M N0.
    destruct (s2_neu_app _ _ Hn) as [Hn1 Hnf1].
    destruct (s2_neu_app _ _ Hn1) as [Hn2 HnfT].
    assert (Hs : forall i, i <= m -> type_assignment (ctx ssts m i)
              (L.app (L.app (L.var (m - (m - x))) T) N') (st2 w i)).
    { intros i Hi. replace (m - (m - x)) with x by lia. apply H, Hi. }
    destruct (s2_step ssts m w (m - x) T N' Hlen ltac:(lia) ltac:(lia) HnfT Hs)
      as (w' & Hw' & Hlen' & Hty).
    specialize (IHN Hnf1 m w' Hlen' Hty).
    destruct Hw' as [->|Hst]; [exact IHN|].
    eapply rt_trans; [apply rt_step; exact Hst|exact IHN].
  - apply inv_lam in H0 as (s & phi & t' & E & _). discriminate.
Qed.


(* ===== Sound1 ===== *)

Fixpoint s1_res (t : sty) : nat := match t with atom c => c | arr _ _ t' => s1_res t' end.

Fixpoint s1_size (N : L.term) : nat :=
  match N with L.var _ => 1 | L.app a b => S (s1_size a + s1_size b) | L.lam a => S (s1_size a) end.

Lemma s1_suffix_res t u : suffix t u -> s1_res t = s1_res u.
Proof. induction 1; simpl; auto. Qed.

Lemma s1_CST_inj a b : CST a = CST b -> a = b.
Proof. unfold CST. intros E. injection E. lia. Qed.

Lemma s1_far_in ssts u : In u (fst (FarE ssts) :: snd (FarE ssts)) ->
  exists a, (a = Pi \/ exists t, a = Sy t) /\ u = skipA a.
Proof.
  unfold FarE, farL. cbn [ent fst snd]. intros [<-|H].
  - exists Pi. split; [left|]; reflexivity.
  - apply in_map_iff in H as (t & <- & _). exists (Sy t). split; [right; eauto|reflexivity].
Qed.

Lemma s1_wall_in ssts u : In u (fst (WallE ssts) :: snd (WallE ssts)) ->
  exists a, (a = Pi \/ exists t, a = Sy t) /\ u = skipT a.
Proof.
  unfold WallE, wallL. cbn [ent fst snd]. intros [<-|H].
  - exists Pi. split; [left|]; reflexivity.
  - apply in_map_iff in H as (t & <- & _). exists (Sy t). split; [right; eauto|reflexivity].
Qed.

Lemma s1_res_skip a : s1_res (skipA a) = s1_res a /\ s1_res (skipT a) = s1_res a.
Proof. split; reflexivity. Qed.

Lemma s1_entry0 ssts k x s phi u : nth_error (ctx ssts k 0) x = Some (s, phi) -> In u (s :: phi) ->
  (s1_res u = 15 \/ s1_res u = 19) ->
  (x = k /\ (u = uP0 ssts \/ u = uP ssts)) \/ (x = S k /\ u = arr Pi [] Pp).
Proof.
  intros H HI Hr.
  destruct (Nat.lt_ge_cases x k) as [Hlt|Hge].
  - exfalso.
    pose proof (ctx_col ssts k 0 (k - x) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
    replace (k - (k - x)) with x in Hc by lia.
    rewrite H in Hc.
    assert (Hc' : (s, phi) = WallE ssts \/ (s, phi) = FarE ssts).
    { unfold colE in Hc. simpl in Hc. destruct (k - x =? 1); [left|right]; congruence. }
    destruct Hc' as [E|E].
    + change (In u (fst (s, phi) :: snd (s, phi))) in HI. rewrite E in HI.
      apply s1_wall_in in HI as (a & [->|(t & ->)] & ->); unfold skipT, skip, Pi, Sy, CST in Hr; simpl in Hr; lia.
    + change (In u (fst (s, phi) :: snd (s, phi))) in HI. rewrite E in HI.
      apply s1_far_in in HI as (a & [->|(t & ->)] & ->); unfold skipA, skip, Pi, Sy, CST in Hr; simpl in Hr; lia.
  - assert (Hx : exists j, x = k + j) by (exists (x - k); lia). destruct Hx as [j ->].
    rewrite ctx_base in H.
    unfold base in H.
    destruct j as [|[|[|[|r]]]]; cbn [nth_error app] in H.
    + inversion H; subst. cbn [fst snd] in HI.
      destruct HI as [<-|[<-|[<-|[<-|[]]]]]; try (left; split; [lia|auto]);
        unfold uRn, uFar, Rn, Far, CST in Hr; simpl in Hr; lia.
    + inversion H; subst. cbn [fst snd] in HI.
      destruct HI as [<-|[<-|[<-|[]]]]; try (right; split; [lia|reflexivity]);
        unfold Rn, Far, CST in Hr; simpl in Hr; lia.
    + inversion H; subst. cbn [fst snd] in HI.
      destruct HI as [<-|[<-|[]]]; unfold Pi, Sy, CST in Hr; simpl in Hr; lia.
    + inversion H; subst. cbn [fst snd] in HI.
      destruct HI as [<-|[<-|[]]]; unfold any, tagSkip, CST in Hr; simpl in Hr; lia.
    + rewrite nth_error_map in H.
      destruct (nth_error (rules ssts) r) as [p|]; cbn [option_map] in H; [|discriminate].
      inversion H; subst. cbn [fst snd] in HI.
      destruct HI as [<-|[<-|[<-|[]]]]; unfold any, TL, TR, CST in Hr; simpl in Hr; lia.
Qed.

Lemma s1_arg0 ssts k A X : (X = WallE ssts \/ X = FarE ssts) -> nf A ->
  type_assignment (ctx ssts k 0) A (arrE X Pp) ->
  exists B, A = L.lam B /\ nf B /\ type_assignment (X :: ctx ssts k 0) B Pp.
Proof.
  intros HX Hnf Ht. inversion Hnf as [B HB|M HM]; subst.
  - apply inv_lam in Ht as (s & phi & t' & E & HB'). unfold arrE in E.
    injection E as <- <- <-.
    exists B. split; [reflexivity|split; [exact HB|]]. destruct X; exact HB'.
  - exfalso.
    destruct (neu_head _ HM _ _ Ht) as (x & s & phi & u & H1 & H2 & H3).
    pose proof (s1_suffix_res _ _ H3) as Hr.
    assert (Hr' : s1_res u = 15 \/ s1_res u = 19).
    { right. rewrite <- Hr. reflexivity. }
    destruct (s1_entry0 _ _ _ _ _ _ H1 H2 Hr') as [[_ [E|E]]|[_ E]]; subst u.
    + unfold uP0, Rn in Hr. simpl in Hr. unfold arrE in Hr. simpl in Hr. discriminate.
    + unfold uP in H3. inversion H3; subst.
      * destruct HX as [-> | ->]; unfold arrE in *; simpl in *; discriminate.
      * match goal with H : suffix _ _ |- _ => inversion H end.
    + inversion H3; subst.
      * destruct HX as [-> | ->]; unfold arrE in *; simpl in *; discriminate.
      * match goal with H : suffix _ _ |- _ => inversion H end.
Qed.

Lemma s1_lam_arr Gamma B X q : type_assignment Gamma (L.lam B) (arrE X q) ->
  type_assignment (X :: Gamma) B q.
Proof.
  intros H. apply inv_lam in H as (s & phi & t' & E & HB). unfold arrE in E.
  injection E as <- <- <-. destruct X; exact HB.
Qed.

Lemma s1_st10 k : exists c, st1 k 0 = atom c /\ (c = 15 \/ c = 19).
Proof. destruct k; [exists 15|exists 19]; split; auto; reflexivity. Qed.

Lemma s1_layer0 ssts k N : neu N -> type_assignment (ctx ssts k 0) N (st1 k 0) ->
  (exists B, N = L.app (L.var k) (L.lam B) /\ nf B /\
     type_assignment (pushE ssts k 0 :: ctx ssts k 0) B (st1 (S k) 0) /\
     type_assignment (OwnE ssts :: ctx ssts k 0) B Rn) \/
  (exists A, 1 <= k /\ N = L.app (L.var (S k)) A /\ nf A /\ type_assignment (ctx ssts k 0) A Pi).
Proof.
  intros HN Ht. destruct (s1_st10 k) as (c & Hc & Hc').
  inversion HN as [x|M A HM HA]; subst.
  - exfalso. apply inv_var in Ht as (s & phi & H1 & H2).
    destruct (s1_entry0 _ _ _ _ _ _ H1 H2) as [[_ [E|E]]|[_ E]].
    + rewrite Hc. simpl. auto.
    + rewrite Hc in E. unfold uP0 in E. discriminate.
    + rewrite Hc in E. unfold uP in E. discriminate.
    + rewrite Hc in E. discriminate.
  - apply inv_app in Ht as (s & phi & H1 & H2 & H3).
    rewrite Hc in H1.
    inversion HM as [x'|M2 A2 HM2 HA2]; subst.
    + apply inv_var in H1 as (s1 & phi1 & H4 & H5).
      destruct (s1_entry0 _ _ _ _ _ _ H4 H5) as [[-> [E|E]]|[-> E]].
      * simpl. auto.
      * unfold uP0 in E. injection E as E1 E2 E3.
        destruct k as [|k'].
        -- subst s phi. inversion H3 as [|? ? H3a _]; subst.
           destruct (s1_arg0 ssts 0 A (WallE ssts) (or_introl eq_refl) HA H2) as (B & -> & HB & HB1).
           left. exists B. split; [reflexivity|split; [exact HB|split; [exact HB1|]]].
           exact (s1_lam_arr _ _ _ _ H3a).
        -- exfalso. simpl in Hc. unfold Pp, P0, CST in *. injection Hc as Hc. lia.
      * unfold uP in E. injection E as E1 E2 E3.
        destruct k as [|k'].
        -- exfalso. simpl in Hc. unfold Pp, P0, CST in *. injection Hc as Hc. lia.
        -- subst s phi. inversion H3 as [|? ? H3a _]; subst.
           destruct (s1_arg0 ssts (S k') A (FarE ssts) (or_intror eq_refl) HA H2) as (B & -> & HB & HB1).
           left. exists B. split; [reflexivity|split; [exact HB|split; [exact HB1|]]].
           exact (s1_lam_arr _ _ _ _ H3a).
      * injection E as E1 E2 E3. 
        destruct k as [|k'].
        -- exfalso. simpl in Hc. unfold Pp, P0, CST in *. injection Hc as Hc. lia.
        -- subst s phi. right. exists A. repeat split; auto. lia.
    + exfalso. apply inv_app in H1 as (s2 & phi2 & H4 & _ & _).
      destruct (neu_head _ HM2 _ _ H4) as (x & s3 & phi3 & u & H5 & H6 & H7).
      pose proof (s1_suffix_res _ _ H7) as Hr. simpl in Hr.
      assert (Hu : s1_res u = 15 \/ s1_res u = 19) by lia.
      destruct (s1_entry0 _ _ _ _ _ _ H5 H6 Hu) as [[_ [-> | ->]]|[_ ->]];
        inversion H7; subst; try discriminate;
        match goal with H : suffix _ _ |- _ => inversion H end; subst; try discriminate;
        match goal with H : suffix _ _ |- _ => inversion H end.
Qed.

Lemma s1_ctx_S0 ssts k : ctx ssts (S k) 0 = pushE ssts k 0 :: ctx ssts k 0.
Proof. reflexivity. Qed.

Lemma s1_ctx_Si ssts k i : i <= k -> ctx ssts (S k) i = pushE ssts k i :: ctx ssts k i.
Proof. intros H. simpl. destruct (Nat.eqb_spec i (S k)); [lia|reflexivity]. Qed.

Lemma s1_ctx_new ssts k : ctx ssts (S k) (S k) = OwnE ssts :: ctx ssts k 0.
Proof. simpl. rewrite Nat.eqb_refl. unfold pushE. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma s1_st1_new k : st1 (S k) (S k) = Rn.
Proof. unfold st1. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma s1_st1_k k : 1 <= k -> st1 k k = Rn.
Proof. intros H. unfold st1. caseb; try lia; reflexivity. Qed.

Lemma s1_st1_far k i : 1 <= i -> i < k -> st1 k i = Far.
Proof. intros H1 H2. unfold st1. caseb; try lia; reflexivity. Qed.


Lemma s1_st1_far'' k i : 1 <= i -> i <= k -> st1 (S k) i = Far.
Proof. intros H1 H2. unfold st1. caseb; try lia; reflexivity. Qed.

Lemma s1_spawn_layer ssts k i B : 1 <= i -> i <= k ->
  type_assignment (ctx ssts k i) (L.app (L.var k) (L.lam B)) (st1 k i) ->
  type_assignment (pushE ssts k i :: ctx ssts k i) B (st1 (S k) i).
Proof.
  intros Hi1 Hik Ht. apply inv_app in Ht as (s & phi & H1 & H2 & H3).
  apply inv_var in H1 as (s0 & phi0 & H4 & H5).
  pose proof (ctx_base ssts k i 0) as Hb. rewrite Nat.add_0_r in Hb. rewrite Hb in H4.
  unfold base in H4. cbn [nth_error app] in H4. inversion H4; subst. cbn [fst snd] in H5.
  rewrite (s1_st1_far'' k i) by lia.
  destruct (Nat.eq_dec i k) as [->|Hne].
  - rewrite s1_st1_k in H5 by lia.
    assert (E : pushE ssts k k = RnE ssts) by (unfold pushE; caseb; try lia; reflexivity).
    rewrite E.
    destruct H5 as [E1|[E1|[E1|[E1|[]]]]];
      unfold uP0, uP, uRn, uFar in E1; inversion E1; subst;
    exact (s1_lam_arr _ _ _ _ H2).
  - assert (E : pushE ssts k i = FarE ssts) by (unfold pushE; caseb; try lia; reflexivity).
    rewrite E. rewrite s1_st1_far in H5 by lia.
    destruct H5 as [E1|[E1|[E1|[E1|[]]]]];
      unfold uP0, uP, uRn, uFar in E1; inversion E1; subst;
    exact (s1_lam_arr _ _ _ _ H2).
Qed.

Lemma s1_go_layer ssts k i A : 1 <= i -> i <= k ->
  type_assignment (ctx ssts k i) (L.app (L.var (S k)) A) (st1 k i) ->
  type_assignment (ctx ssts k i) A (Sy 0).
Proof.
  intros Hi1 Hik Ht. apply inv_app in Ht as (s & phi & H1 & H2 & H3).
  apply inv_var in H1 as (s0 & phi0 & H4 & H5).
  pose proof (ctx_base ssts k i 1) as Hb. replace (k + 1) with (S k) in Hb by lia. rewrite Hb in H4.
  unfold base in H4. cbn [nth_error app] in H4. inversion H4; subst. cbn [fst snd] in H5.
  assert (Hg : st1 k i = Rn \/ st1 k i = Far).
  { destruct (Nat.eq_dec i k) as [->|Hne]; [left; apply s1_st1_k; lia|right; apply s1_st1_far; lia]. }
  destruct H5 as [E1|[E1|[E1|[]]]]; destruct Hg as [Hg|Hg]; rewrite Hg in E1; inversion E1; subst; exact H2.
Qed.

Lemma s1_nth_repeat n k : nth n (repeat 0 k) 0 = 0.
Proof. revert n; induction k; intros [|n]; simpl; auto. Qed.

Lemma s1_main ssts : forall n N, s1_size N <= n -> nf N -> forall k,
  (forall i, i <= k -> type_assignment (ctx ssts k i) N (st1 k i)) ->
  exists n, multi_step ssts (repeat 0 (1+n)) (repeat 1 (1+n)).
Proof.
  induction n as [|n IH]; intros N Hs Hnf k Hty.
  - destruct N; simpl in Hs; lia.
  - inversion Hnf as [B HB|M HM]; subst.
    + exfalso. pose proof (Hty 0 ltac:(lia)) as H0.
      apply inv_lam in H0 as (s & phi & t' & E & _).
      destruct k; discriminate E.
    + destruct (s1_layer0 ssts k N HM (Hty 0 ltac:(lia))) as
        [(B & -> & HB & H0 & H0') | (A & Hk & -> & HA & HAty)].
      * eapply (IH B); [simpl in Hs; lia|exact HB|].
        intros i Hi.
        destruct (Nat.eq_dec i (S k)) as [->|Hne].
        -- rewrite s1_ctx_new, s1_st1_new. exact H0'.
        -- destruct (Nat.eq_dec i 0) as [->|Hi0].
           ++ rewrite s1_ctx_S0. exact H0.
           ++ rewrite s1_ctx_Si by lia.
              apply s1_spawn_layer; [lia|lia|]. apply Hty. lia.
      * destruct k as [|n']; [lia|].
        exists n'.
        apply (sound2 ssts A HA (S n') (repeat 0 (S n'))).
        -- apply repeat_length.
        -- intros i Hi. unfold st2. destruct (Nat.eqb_spec i 0).
           ++ subst. exact HAty.
           ++ rewrite s1_nth_repeat. eapply s1_go_layer; [lia|exact Hi|]. apply Hty. exact Hi.
Qed.

Lemma sound1 ssts : forall N, nf N -> forall k,
  (forall i, i <= k -> type_assignment (ctx ssts k i) N (st1 k i)) ->
  exists n, multi_step ssts (repeat 0 (1+n)) (repeat 1 (1+n)).
Proof. intros N Hnf k Hty. eapply s1_main; [apply Nat.le_refl|exact Hnf|exact Hty]. Qed.

Theorem reduction : SSTS01 ⪯ CD_INH.
Proof.
  exists red. intros ssts. unfold Reduction.reduction. split.
  - intros [n H]. exact (complete ssts n H).
  - intros [M HM]. change (type_assignment (base ssts) M P0) in HM.
    destruct (normalization _ _ _ HM) as (N & Hn & Hs).
    apply (sound1 ssts N Hn 0).
    intros i Hi. assert (i = 0) by lia. subst. simpl. apply Hs. exact HM.
Qed.
