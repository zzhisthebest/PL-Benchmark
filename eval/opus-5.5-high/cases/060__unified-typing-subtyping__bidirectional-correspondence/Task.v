Set Implicit Arguments.

From TLC Require Import LibLN.

Require Import Main_ott Main_Infra.

Implicit Types x : var.

Implicit Types G : env.

Fixpoint remove_anno (e : trm) {struct e} : trm :=
  match e with
  | trm_var_b i        => trm_var_b i
  | trm_var_f x        => trm_var_f x
  | trm_star          => trm_star
  | trm_top           => trm_top
  | trm_app t1 t2     => trm_app (remove_anno t1) (remove_anno t2)
  | trm_abs t0 t1 t2  => trm_abs (remove_anno t0) (remove_anno t1) (remove_anno t2)
  | trm_prod t0 t1 t2 => trm_prod (remove_anno t0) (remove_anno t1) (remove_anno t2)
  | trm_castup t1 t2  => trm_castup (remove_anno t1) (remove_anno t2)
  | trm_castdn t1     => trm_castdn (remove_anno t1)
  | trm_anno t1 t2    => remove_anno t1
  end.

Notation "[# e #]" := (remove_anno e) (at level 2).

Definition rem_anno_env (p:binding) :=
  match p with
  | bind_sub e A => bind_sub (remove_anno e) (remove_anno A)
  end.

Notation "{# E #}" := (map rem_anno_env E) (at level 2).

Inductive dsub : env -> trm -> trm -> Prop :=
  | dsub_star : forall G, ok G -> dsub G trm_star trm_star
  | dsub_var_refl : forall G x e A,
      ok G -> binds x (bind_sub e A) G -> dsub G (trm_var_f x) (trm_var_f x)
  | dsub_var_trans : forall e1 A G x e2,
      binds x (bind_sub e1 A) G -> dsub G e1 e2 ->
      dsub G (trm_var_f x) e2
  | dsub_top : forall G e,
      ok G -> lc_trm e -> dsub G e trm_top
  | dsub_lam : forall L G e1 e2 e3 A,
      ok G ->
      (forall x, x \notin L -> dsub (G & x ~ bind_sub [#e3#] [#A#]) (e1 ^ x) (e2 ^ x)) ->
      dsub G (trm_abs e3 A e1) (trm_abs e3 A e2)
  | dsub_app : forall G e1 e2 A,
      lc_trm A ->
      dsub G e1 e2 -> dsub G (trm_app e1 A) (trm_app e2 A)
  | dsub_pi : forall L G e A B C D,
      dsub G C A ->
      (forall x, x \notin L -> dsub (G & x ~ bind_sub [#e#] [#C#]) (B ^ x) (D ^ x)) ->
      dsub G (trm_prod e A B) (trm_prod e C D)
  | dsub_castup : forall G A e1 e2,
      lc_trm A -> dsub G e1 e2 -> dsub G (trm_castup A e1) (trm_castup A e2)
  | dsub_castdn : forall G e1 e2,
      dsub G e1 e2 -> dsub G (trm_castdn e1) (trm_castdn e2).

Inductive dir := inf | chk.

Inductive dtyping : dir -> env -> trm -> trm -> Prop :=
  | dtyping_star : forall G,
      dwf G -> dtyping inf G trm_star trm_star
  | dtyping_var : forall e G x A,
      dwf G -> binds x (bind_sub e A) G -> dtyping inf G (trm_var_f x) A
  | dtyping_top : forall G A,
      dtyping chk G A trm_star -> dtyping chk G trm_top A
  | dtyping_lam : forall L G e1 e2 A B,
      dtyping chk G e1 [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, x \notin L ->
                 dtyping inf (G & x ~ bind_sub [#e1#] [#A#]) (e2 ^ x) (B ^ x)) ->
      dtyping inf G (trm_abs e1 A e2) (trm_prod [#e1#] [#A#] B)
  | dtyping_app : forall e3 G e A B C,
      dtyping chk G A B ->
      dsub G [#A#] e3 ->
      dtyping inf G e (trm_prod e3 B C) ->
      dtyping inf G (trm_app e A) (C ^^ [#A#])
  | dtyping_pi : forall L G e A B,
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, x \notin L ->
        dtyping chk (G & x ~ bind_sub [#e#] [#A#]) (B ^ x) trm_star) ->
      dtyping inf G (trm_prod e A B) trm_star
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

with dwf : env -> Prop :=
  | dwf_nil : dwf empty
  | dwf_cons : forall G x e A,
      x # G ->
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      dwf (G & x ~ bind_sub [#e#] [#A#]).

From Stdlib Require Import Lia.

(* ---- A1 ---- *)

Fixpoint fv (e : trm) {struct e} : vars :=
  match e with
  | trm_var_b i => \{}
  | trm_var_f x => \{x}
  | trm_star => \{}
  | trm_top => \{}
  | trm_app t1 t2 => fv t1 \u fv t2
  | trm_abs t0 t1 t2 => fv t0 \u fv t1 \u fv t2
  | trm_prod t0 t1 t2 => fv t0 \u fv t1 \u fv t2
  | trm_castup t1 t2 => fv t1 \u fv t2
  | trm_castdn t1 => fv t1
  | trm_anno t1 t2 => fv t1 \u fv t2
  end.

Fixpoint subst (z : var) (u : trm) (e : trm) {struct e} : trm :=
  match e with
  | trm_var_b i => trm_var_b i
  | trm_var_f x => If x = z then u else trm_var_f x
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_app t1 t2 => trm_app (subst z u t1) (subst z u t2)
  | trm_abs t0 t1 t2 => trm_abs (subst z u t0) (subst z u t1) (subst z u t2)
  | trm_prod t0 t1 t2 => trm_prod (subst z u t0) (subst z u t1) (subst z u t2)
  | trm_castup t1 t2 => trm_castup (subst z u t1) (subst z u t2)
  | trm_castdn t1 => trm_castdn (subst z u t1)
  | trm_anno t1 t2 => trm_anno (subst z u t1) (subst z u t2)
  end.

Fixpoint close_rec (k : nat) (z : var) (e : trm) {struct e} : trm :=
  match e with
  | trm_var_b i => trm_var_b i
  | trm_var_f x => If x = z then trm_var_b k else trm_var_f x
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_app t1 t2 => trm_app (close_rec k z t1) (close_rec k z t2)
  | trm_abs t0 t1 t2 => trm_abs (close_rec k z t0) (close_rec k z t1) (close_rec (S k) z t2)
  | trm_prod t0 t1 t2 => trm_prod (close_rec k z t0) (close_rec k z t1) (close_rec (S k) z t2)
  | trm_castup t1 t2 => trm_castup (close_rec k z t1) (close_rec k z t2)
  | trm_castdn t1 => trm_castdn (close_rec k z t1)
  | trm_anno t1 t2 => trm_anno (close_rec k z t1) (close_rec k z t2)
  end.

Definition fv_bind (b : binding) : vars :=
  match b with bind_sub e A => fv e \u fv A end.

Definition subst_bind z u (b : binding) : binding :=
  match b with bind_sub e A => bind_sub (subst z u e) (subst z u A) end.


Ltac gather_vars :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{x}) in
  let C := gather_vars_with (fun x : env => dom x) in
  let D := gather_vars_with (fun x : trm => fv x) in
  constr:(A \u B \u C \u D).

Ltac pick_fresh X :=
  let L := gather_vars in (pick_fresh_gen L X).

Tactic Notation "apply_fresh" constr(T) "as" ident(x) :=
  apply_fresh_base T gather_vars x.
Tactic Notation "apply_fresh" "*" constr(T) "as" ident(x) :=
  apply_fresh T as x; autos*.

Hint Constructors lc_trm reduct dsub dir dtyping dwf : core.

(* ---------- basic opening lemmas ---------- *)

Lemma open_rec_lc_core : forall e j v i u, i <> j ->
  open_trm_wrt_trm_rec j v e = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v e) ->
  e = open_trm_wrt_trm_rec i u e.
Proof.
  induction e; introv Neq H; simpl in *; inverts H; f_equal*.
  case_nat*. case_nat*.
Qed.

Lemma open_rec_lc : forall k u e, lc_trm e -> e = open_trm_wrt_trm_rec k u e.
Proof.
  introv H. gen k. induction H; intros; simpl; f_equal*;
  pick_fresh x; apply (@open_rec_lc_core _ 0 (trm_var_f x)); auto;
  unfold open_trm_wrt_trm in *; auto.
Qed.

Lemma subst_fresh : forall x e u, x \notin fv e -> subst x u e = e.
Proof.
  intros. induction e; simpl in *; f_equal*.
  case_var*.
Qed.

Lemma subst_open : forall x u e v, lc_trm u ->
  subst x u (e ^^ v) = (subst x u e) ^^ (subst x u v).
Proof.
  intros. unfold open_trm_wrt_trm. generalize 0.
  induction e; intros; simpl; f_equal*.
  case_nat*. case_var*. apply* open_rec_lc.
Qed.

Lemma subst_open_var : forall x y u e, y <> x -> lc_trm u ->
  (subst x u e) ^ y = subst x u (e ^ y).
Proof.
  introv Neq Wu. rewrite* subst_open. simpl. case_var*.
Qed.

Lemma subst_intro : forall x u e, x \notin fv e -> lc_trm u ->
  e ^^ u = subst x u (e ^ x).
Proof.
  introv Fr Wu. rewrite* subst_open. rewrite* subst_fresh. simpl. case_var*.
Qed.

Lemma subst_lc : forall z u e, lc_trm u -> lc_trm e -> lc_trm (subst z u e).
Proof.
  introv Wu We. induction We; simpl; auto.
  case_var*.
  apply_fresh* lc_trm_abs as y. rewrite* subst_open_var.
  apply_fresh* lc_trm_prod as y. rewrite* subst_open_var.
Qed.

(* ---- A2 ---- *)

(* ---------- erasure ---------- *)

Lemma remove_open_rec : forall e u k,
  remove_anno (open_trm_wrt_trm_rec k u e) = open_trm_wrt_trm_rec k (remove_anno u) (remove_anno e).
Proof.
  induction e; intros; simpl; f_equal*. case_nat*.
Qed.

Lemma remove_open : forall e u, [# e ^^ u #] = [#e#] ^^ [#u#].
Proof. intros. apply remove_open_rec. Qed.

Lemma remove_open_var : forall e x, [# e ^ x #] = [#e#] ^ x.
Proof. intros. rewrite remove_open. auto. Qed.

Lemma remove_idem : forall e, [# [#e#] #] = [#e#].
Proof. induction e; simpl; congruence. Qed.

Lemma remove_subst : forall z u e, [# subst z u e #] = subst z [#u#] [#e#].
Proof. induction e; simpl; f_equal*. case_var*. Qed.

Lemma remove_lc : forall e, lc_trm e -> lc_trm [#e#].
Proof.
  introv H. induction H; simpl; auto.
  apply_fresh lc_trm_abs as x; auto. rewrite* <- remove_open_var.
  apply_fresh lc_trm_prod as x; auto. rewrite* <- remove_open_var.
Qed.

Lemma notin_fv_remove : forall x e, x \notin fv e -> x \notin fv [#e#].
Proof. induction e; simpl; intros; auto. Qed.

Lemma notin_fv_open_rec : forall x e u k,
  x \notin fv e -> x \notin fv u -> x \notin fv (open_trm_wrt_trm_rec k u e).
Proof. induction e; simpl; intros; auto. case_nat*. Qed.

Lemma notin_fv_open : forall x e u,
  x \notin fv e -> x \notin fv u -> x \notin fv (e ^^ u).
Proof. intros. apply* notin_fv_open_rec. Qed.

Lemma notin_fv_open_inv_rec : forall x e u k,
  x \notin fv (open_trm_wrt_trm_rec k u e) -> x \notin fv e.
Proof.
  induction e; simpl; intros; auto;
  repeat rewrite notin_union in *; intuition eauto.
Qed.

Lemma notin_fv_open_inv : forall x e u, x \notin fv (e ^^ u) -> x \notin fv e.
Proof. intros. apply* notin_fv_open_inv_rec. Qed.

Lemma notin_fv_subst : forall x z u e,
  x \notin fv e -> x \notin fv u -> x \notin fv (subst z u e).
Proof. induction e; simpl; intros; auto. case_var*. Qed.

Lemma subst_var_notin : forall x z y e, x <> y ->
  x \notin fv e -> x \notin fv (subst z (trm_var_f y) e).
Proof. intros. apply* notin_fv_subst. simpl. auto. Qed.

Lemma open_var_inj_rec : forall x e1 e2 k, x \notin fv e1 -> x \notin fv e2 ->
  open_trm_wrt_trm_rec k (trm_var_f x) e1 = open_trm_wrt_trm_rec k (trm_var_f x) e2 -> e1 = e2.
Proof.
  induction e1; destruct e2; simpl; intros k F1 F2 H;
  repeat rewrite notin_union in *; repeat (case_if in H);
  inversion H; subst; try reflexivity; try congruence;
  try solve [f_equal; intuition eauto];
  simpl in *; try notin_false.
Qed.

Lemma open_var_inj : forall x e1 e2, x \notin fv e1 -> x \notin fv e2 ->
  e1 ^ x = e2 ^ x -> e1 = e2.
Proof. intros. apply* open_var_inj_rec. Qed.

(* ---------- closing ---------- *)

Definition close_trm x e := close_rec 0 x e.

Lemma close_fresh_rec : forall x e k, x \notin fv (close_rec k x e).
Proof. induction e; simpl; intros; auto. case_var; simpl; auto. Qed.

Lemma close_rec_open : forall x y z e i j,
  i <> j -> y <> x -> y \notin fv e ->
  open_trm_wrt_trm_rec i (trm_var_f y) (open_trm_wrt_trm_rec j (trm_var_f z) (close_rec j x e))
  = open_trm_wrt_trm_rec j (trm_var_f z) (close_rec j x (open_trm_wrt_trm_rec i (trm_var_f y) e)).
Proof.
  induction e; simpl; intros; repeat rewrite notin_union in *;
  try solve [f_equal; intuition eauto].
  - do 2 (case_nat; simpl); try case_nat; try case_var; auto; try congruence.
  - case_var; simpl. case_nat~. auto.
Qed.

Lemma notin_fv_close_rec : forall y x e k, y \notin fv e -> y \notin fv (close_rec k x e).
Proof. induction e; simpl; intros; auto. case_var; simpl; auto. Qed.

Lemma close_open : forall x e, lc_trm e -> (close_trm x e) ^ x = e.
Proof.
  introv W. unfold close_trm, open_trm_wrt_trm. generalize 0.
  induction W; intros k; simpl; f_equal; auto.
  - case_var; simpl. case_nat~. auto.
  - let L := gather_vars in
    destruct (var_fresh (L \u fv e2)) as [y Fr].
    apply (@open_var_inj y); auto.
    apply notin_fv_open_rec; simpl; auto. apply~ notin_fv_close_rec.
    unfold open_trm_wrt_trm. rewrite~ close_rec_open. apply~ H0.
  - let L := gather_vars in
    destruct (var_fresh (L \u fv B)) as [y Fr].
    apply (@open_var_inj y); auto.
    apply notin_fv_open_rec; simpl; auto. apply~ notin_fv_close_rec.
    unfold open_trm_wrt_trm. rewrite~ close_rec_open. apply~ H0.
Qed.

Lemma close_fresh : forall x e, x \notin fv (close_trm x e).
Proof. intros. apply close_fresh_rec. Qed.

Lemma subst_open_close : forall x y e, lc_trm e ->
  (close_trm x e) ^ y = subst x (trm_var_f y) e.
Proof.
  intros. rewrite (@subst_intro x); auto using close_fresh.
  rewrite* close_open.
Qed.

(* ---- A3 ---- *)

Scheme dtyping_mut := Induction for dtyping Sort Prop
  with dwf_mut := Induction for dwf Sort Prop.
Combined Scheme dtyping_dwf_mut from dtyping_mut, dwf_mut.

Lemma not_fresh_binds : forall (G:env) y, ~ (y # G) -> exists b, binds y b G.
Proof.
  intros. unfold binds. destruct (get y G) eqn:E. eauto.
  false H. apply~ get_none_inv.
Qed.

Lemma dtyping_dwf : forall d G e A, dtyping d G e A -> dwf G.
Proof. introv H. induction H; auto. Qed.

Lemma dwf_ok_mut :
  (forall d G e A, dtyping d G e A -> ok G) /\ (forall G, dwf G -> ok G).
Proof.
  apply (dtyping_dwf_mut (fun d G e A _ => ok G) (fun G _ => ok G)); intros; auto.
Qed.

Lemma dwf_ok : forall G, dwf G -> ok G.
Proof. apply dwf_ok_mut. Qed.

Lemma dtyping_ok : forall d G e A, dtyping d G e A -> ok G.
Proof. intros. apply dwf_ok. apply* dtyping_dwf. Qed.

Hint Resolve dwf_ok dtyping_dwf dtyping_ok : core.

Lemma lc_open_body : forall L e u,
  (forall x, x \notin L -> lc_trm (e ^ x)) -> lc_trm u -> lc_trm (e ^^ u).
Proof.
  intros. pick_fresh x. rewrite (@subst_intro x); auto. apply~ subst_lc.
Qed.

Lemma lc_prod_open : forall e B C u, lc_trm (trm_prod e B C) -> lc_trm u -> lc_trm (C ^^ u).
Proof. introv H Hu. inverts H. apply* lc_open_body. Qed.

Definition envlc (G:env) := forall x e A, binds x (bind_sub e A) G -> lc_trm e /\ lc_trm A.

Lemma dtyping_lc_mut :
  (forall d G e A, dtyping d G e A -> lc_trm e /\ lc_trm A /\ envlc G) /\
  (forall G, dwf G -> envlc G).
Proof.
  apply (dtyping_dwf_mut
    (fun d G e A _ => lc_trm e /\ lc_trm A /\ envlc G)
    (fun G _ => envlc G)); unfold envlc in *;
  intros; try solve [intuition eauto]; try solve [splits; auto; eapply proj2; eauto].
  - (* lam *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    splits~. apply_fresh lc_trm_abs as z; auto. apply* H1.
    apply_fresh lc_trm_prod as z; auto using remove_lc. apply* H1.
  - (* app *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. splits*. apply* lc_prod_open. apply~ remove_lc.
  - (* pi *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. splits*. apply_fresh lc_trm_prod as z; auto. apply* H1.
  - intuition auto using remove_lc.
  - intuition auto using remove_lc.
  - false. apply* binds_empty_inv.
  - destruct (binds_push_inv H1) as [[? ?]|[? ?]]. inverts H3.
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. split; apply~ remove_lc.
    destruct H as [? [? ?]]. eauto.
Qed.

Lemma dtyping_lc : forall d G e A, dtyping d G e A -> lc_trm e.
Proof. introv H. destruct (proj1 dtyping_lc_mut _ _ _ _ H) as [? [? ?]]; auto. Qed.

Lemma dtyping_lc_ty : forall d G e A, dtyping d G e A -> lc_trm A.
Proof. introv H. destruct (proj1 dtyping_lc_mut _ _ _ _ H) as [? [? ?]]; auto. Qed.

Lemma dwf_binds_lc : forall G x e A, dwf G -> binds x (bind_sub e A) G -> lc_trm e /\ lc_trm A.
Proof. introv H1 H2. exact (proj2 dtyping_lc_mut G H1 x e A H2). Qed.

(* ---- A4 ---- *)

Definition envfv (G:env) := forall x e A y,
  binds x (bind_sub e A) G -> y # G -> y \notin fv e /\ y \notin fv A.

Lemma fresh_push_inv : forall (G:env) x b y, y # (G & x ~ b) -> y # G /\ y <> x.
Proof. intros. simpl_dom. auto. Qed.

Lemma dtyping_fv_mut :
  (forall d G e A, dtyping d G e A ->
     (forall y, y # G -> y \notin fv e /\ y \notin fv A) /\ envfv G) /\
  (forall G, dwf G -> envfv G).
Proof.
  apply (dtyping_dwf_mut
    (fun d G e A _ => (forall y, y # G -> y \notin fv e /\ y \notin fv A) /\ envfv G)
    (fun G _ => envfv G)); unfold envfv in *; intros.
  all: try solve [
    destruct H as [Ha Hb]; try destruct H0 as [Hc Hd]; split; intros;
    [ forwards [? ?]: Ha y; [auto|]; try (forwards [? ?]: Hc y; [auto|]);
      simpl; repeat rewrite notin_union; repeat split; auto; apply~ notin_fv_remove
    | eapply Hb; eassumption ] ].
  - split; intros; simpl. auto. eapply H; eassumption.
  - split; intros. 2: eapply H; eassumption. simpl. split.
    rewrite notin_singleton. intro; subst. applys binds_fresh_inv b H0.
    eapply H; eassumption.
  - destruct H as [Ha Hb]. destruct H0 as [Hc Hd]. split; intros. 2: eapply Hb; eassumption.
    pick_fresh z. forwards [He Hf]: H1 z. auto. forwards [Hg Hh]: He y. auto.
    forwards [? ?]: Ha y. auto. forwards [? ?]: Hc y. auto.
    apply notin_fv_open_inv in Hg. apply notin_fv_open_inv in Hh.
    simpl. split; repeat rewrite notin_union; repeat split; auto; apply~ notin_fv_remove.
  - (* app *) destruct H as [Ha Hb]. destruct H0 as [He Hf].
    split; intros. 2: eapply Hb; eassumption.
    forwards [? ?]: Ha y. auto. forwards [? Hx]: He y. auto. simpl in *.
    repeat rewrite notin_union in *. destruct Hx as [? [? ?]].
    splits; auto. apply~ notin_fv_open. apply~ notin_fv_remove.
  - (* pi *) destruct H as [Ha Hb]. destruct H0 as [Hc Hd]. split; intros. 2: eapply Hb; eassumption.
    pick_fresh z. forwards [He Hf]: H1 z. auto. forwards [Hg Hh]: He y. auto.
    forwards [? ?]: Ha y. auto. forwards [? ?]: Hc y. auto.
    apply notin_fv_open_inv in Hg.
    simpl. split; repeat rewrite notin_union; repeat split; auto.
  - false. apply* binds_empty_inv.
  - destruct H as [Ha Hb]. destruct H0 as [Hc Hd].
    destruct (fresh_push_inv H2).
    destruct (binds_push_inv H1) as [[? ?]|[? ?]].
    + inverts H4. forwards [? ?]: Ha y. auto. forwards [? ?]: Hc y. auto.
      split. apply~ notin_fv_remove. apply~ notin_fv_remove.
    + eapply Hb; eassumption.
Qed.

Lemma dtyping_fv : forall d G e A y, dtyping d G e A -> y # G -> y \notin fv e /\ y \notin fv A.
Proof. introv H. apply (proj1 (proj1 dtyping_fv_mut _ _ _ _ H)). Qed.

Lemma dwf_fv : forall G x e A y, dwf G ->
  binds x (bind_sub e A) G -> y # G -> y \notin fv e /\ y \notin fv A.
Proof. introv H. apply (proj2 dtyping_fv_mut _ H). Qed.

(* ---- A5 ---- *)

Lemma dsub_ok : forall G e1 e2, dsub G e1 e2 -> ok G.
Proof. introv H. induction H; auto. Qed.

Hint Resolve dsub_ok : core.

Lemma dsub_weaken : forall G1 G2 G3 e1 e2,
  dsub (G1 & G3) e1 e2 -> ok (G1 & G2 & G3) -> dsub (G1 & G2 & G3) e1 e2.
Proof.
  introv H. gen_eq G: (G1 & G3). gen G3. induction H; intros; subst; eauto.
  - apply* dsub_var_refl. apply* binds_weaken.
  - apply* dsub_var_trans. apply* binds_weaken.
  - apply_fresh dsub_lam as x; auto. rewrite <- concat_assoc.
    apply~ H1. rewrite~ concat_assoc. rewrite concat_assoc. apply~ ok_push.
  - apply_fresh dsub_pi as x; auto. rewrite <- concat_assoc.
    apply~ H1. rewrite~ concat_assoc. rewrite concat_assoc. apply~ ok_push.
Qed.

Lemma dsub_weaken_push : forall G x b e1 e2,
  dsub G e1 e2 -> x # G -> dsub (G & x ~ b) e1 e2.
Proof.
  intros. rewrite <- (concat_empty_r (G & x ~ b)).
  apply dsub_weaken. rewrite~ concat_empty_r. rewrite~ concat_empty_r. apply~ ok_push. eauto.
Qed.

Lemma binds_change_neq : forall A (G1 G2 : LibEnv.env A) x v v' y b,
  binds y b (G1 & x ~ v & G2) -> y <> x -> ok (G1 & x ~ v' & G2) ->
  binds y b (G1 & x ~ v' & G2).
Proof. intros. apply~ binds_weaken. apply* binds_subst. Qed.

Lemma binds_change_eq : forall A (G1 G2 : LibEnv.env A) x v v' b,
  binds x b (G1 & x ~ v & G2) -> ok (G1 & x ~ v & G2) ->
  b = v /\ binds x v' (G1 & x ~ v' & G2).
Proof.
  intros. split. apply (binds_middle_eq_inv H H0). apply binds_middle_eq. apply (ok_middle_inv_r H0).
Qed.

Lemma dsub_change : forall G1 G2 x e A A' e1 e2,
  dsub (G1 & x ~ bind_sub e A & G2) e1 e2 -> dsub (G1 & x ~ bind_sub e A' & G2) e1 e2.
Proof.
  introv H. gen_eq G: (G1 & x ~ bind_sub e A & G2). gen G2.
  induction H; intros; subst; eauto.
  - apply dsub_star. apply* ok_middle_change.
  - tests: (x0 = x).
    + destruct (binds_change_eq (bind_sub e A') H0 H) as [Eq B]. inverts Eq.
      apply* dsub_var_refl. apply* ok_middle_change.
    + apply* dsub_var_refl. apply* ok_middle_change. apply* binds_change_neq. apply* ok_middle_change.
  - forwards~ Ok: dsub_ok H0. tests: (x0 = x).
    + destruct (binds_change_eq (bind_sub e A') H Ok) as [Eq B]. inverts Eq.
      apply* dsub_var_trans.
    + apply* dsub_var_trans. apply* binds_change_neq.
  - apply* dsub_top. apply* ok_middle_change.
  - apply_fresh dsub_lam as y. apply* ok_middle_change. rewrite <- concat_assoc.
    apply~ H1. rewrite~ concat_assoc.
  - apply_fresh dsub_pi as y; auto. rewrite <- concat_assoc.
    apply~ H1. rewrite~ concat_assoc.
Qed.

(* ---- A6 ---- *)

Lemma dsub_refl_gen : forall e, lc_trm e -> forall G, ok G ->
  (forall y, y # G -> y \notin fv e) -> dsub G [#e#] [#e#].
Proof.
  introv H. induction H; intros G Ok Fv; simpl in *; auto.
  - tests: (x5 # G).
    + false. apply (Fv x5 C). apply in_singleton_self.
    + destruct (not_fresh_binds C) as [[e A] B]. apply* dsub_var_refl.
  - apply~ dsub_app. apply~ remove_lc. apply~ IHlc_trm1. intros y Fy. forwards Hy: Fv y Fy. repeat rewrite notin_union in Hy. intuition.
  - apply_fresh dsub_lam as x; auto. rewrite <- remove_open_var.
    repeat rewrite remove_idem. apply H2. auto. apply~ ok_push.
    intros y Fy. destruct (fresh_push_inv Fy). apply~ notin_fv_open. forwards Hy: Fv y. auto. repeat rewrite notin_union in Hy. intuition.
    simpl. auto.
  - apply_fresh dsub_pi as x; auto. apply~ IHlc_trm2. intros y Fy. forwards Hy: Fv y Fy. repeat rewrite notin_union in Hy. intuition.
    rewrite <- remove_open_var.
    apply H2. auto. apply~ ok_push.
    intros y Fy. destruct (fresh_push_inv Fy). apply~ notin_fv_open. forwards Hy: Fv y. auto. repeat rewrite notin_union in Hy. intuition.
    simpl. auto.
  - apply~ dsub_castup. apply~ remove_lc. apply~ IHlc_trm2. intros y Fy. forwards Hy: Fv y Fy. repeat rewrite notin_union in Hy. intuition.
  - apply~ IHlc_trm1. intros y Fy. forwards Hy: Fv y Fy. repeat rewrite notin_union in Hy. intuition.
Qed.

Lemma dsub_refl : forall G e, ok G -> lc_trm e ->
  (forall y, y # G -> y \notin fv e) -> dsub G [#e#] [#e#].
Proof. intros. apply* dsub_refl_gen. Qed.

Fixpoint trm_size (e : trm) : nat :=
  match e with
  | trm_app t1 t2 => S (trm_size t1 + trm_size t2)
  | trm_abs t0 t1 t2 => S (trm_size t0 + trm_size t1 + trm_size t2)
  | trm_prod t0 t1 t2 => S (trm_size t0 + trm_size t1 + trm_size t2)
  | trm_castup t1 t2 => S (trm_size t1 + trm_size t2)
  | trm_castdn t1 => S (trm_size t1)
  | trm_anno t1 t2 => S (trm_size t1 + trm_size t2)
  | _ => 1
  end.

Lemma size_open_var_rec : forall e x k,
  trm_size (open_trm_wrt_trm_rec k (trm_var_f x) e) = trm_size e.
Proof. induction e; intros; simpl; auto. case_nat~. Qed.

Lemma size_open_var : forall e x, trm_size (e ^ x) = trm_size e.
Proof. intros. apply size_open_var_rec. Qed.

Lemma dsub_change_push : forall G x e A A' e1 e2,
  dsub (G & x ~ bind_sub e A) e1 e2 -> dsub (G & x ~ bind_sub e A') e1 e2.
Proof.
  intros. rewrite <- (concat_empty_r (G & x ~ bind_sub e A')).
  apply dsub_change with (A := A). rewrite~ concat_empty_r.
Qed.

Lemma envlc_push : forall G x e A, envlc G -> lc_trm e -> lc_trm A ->
  envlc (G & x ~ bind_sub e A).
Proof.
  unfold envlc. intros. destruct (binds_push_inv H2) as [[? E]|[? ?]].
  inverts~ E. eauto.
Qed.

Lemma dsub_trans_gen : forall n e2, trm_size e2 < n -> forall G e1 e3,
  envlc G -> lc_trm e1 -> lc_trm e3 -> dsub G e1 e2 -> dsub G e2 e3 -> dsub G e1 e3.
Proof.
  induction n; intros e2 Sz G e1 e3 EL L1 L3 H1 H2. inverts Sz.
  gen e3. induction H1; intros; simpl in Sz.
  - inverts H2; auto.
  - auto.
  - apply* dsub_var_trans. apply IHdsub; auto. eapply proj1. apply* EL.
  - inverts H2. auto.
  - inverts H2; auto.
    inverts L1. inverts L3.
    apply_fresh dsub_lam as x; auto.
    apply (IHn (e2 ^ x)); try apply envlc_push; auto using remove_lc. rewrite size_open_var. lia.
  - inverts H2; auto. inverts L1. inverts L3. apply~ dsub_app. apply (IHn e2); auto. lia.
  - inverts H2; auto. inverts L1. inverts L3.
    apply_fresh dsub_pi as x; auto.
    apply (IHn C); auto. lia.
    apply (IHn (D ^ x)); try apply envlc_push; auto using remove_lc. rewrite size_open_var. lia.
    apply dsub_change_push with (A := [#C#]). apply~ H.
  - inverts H2; auto. inverts L1. inverts L3. apply~ dsub_castup. apply (IHn e2); auto. lia.
  - inverts H2; auto. inverts L1. inverts L3. apply~ dsub_castdn. apply (IHn e2); auto. lia.
Qed.

Lemma dsub_trans : forall G e1 e2 e3,
  envlc G -> lc_trm e1 -> lc_trm e3 -> dsub G e1 e2 -> dsub G e2 e3 -> dsub G e1 e3.
Proof. intros. apply* (@dsub_trans_gen (S (trm_size e2)) e2). Qed.

(* ---- A7 ---- *)

Lemma dsub_lc_iff : forall G e1 e2, dsub G e1 e2 -> envlc G ->
  (lc_trm e1 -> lc_trm e2) /\ (lc_trm e2 -> lc_trm e1).
Proof.
  introv H. induction H; intros EL; split; intros Hl; auto.
  - apply IHdsub; auto. eapply proj1. apply* EL.
  - inverts Hl. apply_fresh lc_trm_abs as x; auto. apply* H1. apply~ envlc_push; apply~ remove_lc.
  - inverts Hl. apply_fresh lc_trm_abs as x; auto. apply* H1. apply~ envlc_push; apply~ remove_lc.
  - inverts Hl. apply~ lc_trm_app. apply* IHdsub.
  - inverts Hl. apply~ lc_trm_app. apply* IHdsub.
  - inverts Hl. forwards~ [? ?]: IHdsub EL.
    apply_fresh lc_trm_prod as x; auto. apply* H1. apply~ envlc_push; apply~ remove_lc.
  - inverts Hl. forwards~ [? ?]: IHdsub EL.
    apply_fresh lc_trm_prod as x; auto. apply* H1. apply~ envlc_push; apply~ remove_lc.
  - inverts Hl. apply~ lc_trm_castup. apply* IHdsub.
  - inverts Hl. apply~ lc_trm_castup. apply* IHdsub.
  - inverts Hl. apply~ lc_trm_castdn. apply* IHdsub.
  - inverts Hl. apply~ lc_trm_castdn. apply* IHdsub.
Qed.

Lemma dsub_lc_r : forall G e1 e2, dsub G e1 e2 -> envlc G -> lc_trm e1 -> lc_trm e2.
Proof. introv H E L. destruct (dsub_lc_iff H E). auto. Qed.

Lemma dsub_lc_l : forall G e1 e2, dsub G e1 e2 -> envlc G -> lc_trm e2 -> lc_trm e1.
Proof. introv H E L. destruct (dsub_lc_iff H E). auto. Qed.

Lemma dsub_trans' : forall G e1 e2 e3,
  envlc G -> lc_trm e1 -> dsub G e1 e2 -> dsub G e2 e3 -> dsub G e1 e3.
Proof.
  intros. apply* dsub_trans. apply* (@dsub_lc_r G e2). apply* (@dsub_lc_r G e1).
Qed.

(* ---- A8 ---- *)

Lemma binds_map_inv : forall A B (f : A -> B) x v (E : LibEnv.env A),
  binds x v (map f E) -> exists w, binds x w E /\ v = f w.
Proof.
  intros. induction E using env_ind.
  rewrite map_empty in H. false. apply* binds_empty_inv.
  rewrite map_push in H. destruct (binds_push_inv H) as [[? ?]|[? ?]].
  subst. exists v0. split~.
  destruct (IHE H1) as [w [? ?]]. exists w. split~.
Qed.

Lemma envlc_subst : forall G1 G2 z b a, envlc (G1 & z ~ b & G2) -> lc_trm a ->
  ok (G1 & z ~ b & G2) ->
  envlc (G1 & map (subst_bind z a) G2).
Proof.
  unfold envlc. introv E La Ok B. destruct (binds_concat_inv B) as [B2|[F B1]].
  - destruct (binds_map_inv B2) as [[e1 A1] [B3 Eq]]. inverts Eq.
    forwards [? ?]: E x e1 A1. apply~ binds_concat_right.
    split; apply~ subst_lc.
  - rewrite dom_map in F. apply E with (x := x). apply~ binds_weaken.
Qed.

Lemma ok_subst_env : forall (G1 G2 : env) z b (f : binding -> binding),
  ok (G1 & z ~ b & G2) -> ok (G1 & map f G2).
Proof. intros. apply ok_concat_map. apply* ok_remove. Qed.

Lemma dsub_weaken_r : forall G1 G2 e1 e2, dsub G1 e1 e2 -> ok (G1 & G2) -> dsub (G1 & G2) e1 e2.
Proof.
  intros. rewrite <- (concat_empty_r (G1 & G2)). apply dsub_weaken.
  rewrite~ concat_empty_r. rewrite~ concat_empty_r.
Qed.

Lemma binds_subst_env : forall (G1 G2 : env) z b x v (f : binding -> binding),
  binds x v (G1 & z ~ b & G2) -> x <> z -> ok (G1 & z ~ b & G2) ->
  binds x (f v) (G1 & map f G2) \/ (binds x v (G1 & map f G2) /\ binds x v G1).
Proof.
  intros. destruct (binds_middle_inv H) as [?|[[? [? ?]]|[? [? ?]]]].
  left. exact (binds_concat_right G1 (binds_map f H2)).
  false.
  right. split~.
Qed.

Lemma dsub_subst : forall G1 G2 z e3 B s1 s2 a,
  dsub (G1 & z ~ bind_sub e3 B & G2) s1 s2 ->
  envlc (G1 & z ~ bind_sub e3 B & G2) -> lc_trm s1 ->
  dsub G1 a e3 -> dsub G1 a a -> lc_trm a -> [#a#] = a -> z \notin fv e3 ->
  (forall y e A, binds y (bind_sub e A) G1 -> z \notin fv e) ->
  dsub (G1 & map (subst_bind z a) G2) (subst z a s1) (subst z a s2).
Proof.
  introv H. gen_eq G: (G1 & z ~ bind_sub e3 B & G2). gen G2.
  induction H; intros G2 EqG EL Ls1 Ha Haa La Ea Fz FG1; subst; simpl.
  - apply dsub_star. apply* ok_subst_env.
  - case_var.
    + apply~ dsub_weaken_r.
    + destruct (binds_subst_env (subst_bind z a) H0 C H) as [B1|[B1 _]].
      apply* dsub_var_refl.
      apply* dsub_var_refl.
  - forwards~ IH: IHdsub G2. eapply proj1. apply* EL.
    forwards Ok: dsub_ok H0.
    case_var.
    + forwards~ Eq: binds_middle_eq_inv H. inverts Eq.
      rewrite~ subst_fresh in IH.
      apply dsub_trans' with e3; auto. apply* envlc_subst.
      apply~ dsub_weaken_r.
    + destruct (binds_subst_env (subst_bind z a) H C Ok) as [B1|[B1 B2]].
      apply* dsub_var_trans.
      apply* dsub_var_trans. rewrite~ subst_fresh in IH. apply* FG1.
  - apply dsub_top. apply* ok_subst_env. apply~ subst_lc.
  - inverts Ls1. apply_fresh dsub_lam as y. apply* ok_subst_env.
    rewrite 2 subst_open_var; auto. do 2 rewrite remove_subst. rewrite Ea.
    match goal with |- dsub (_ & _ & y ~ bind_sub (subst z a ?p) (subst z a ?q)) _ _ =>
      replace (bind_sub (subst z a p) (subst z a q)) with (subst_bind z a (bind_sub p q)) by reflexivity end.
    rewrite <- concat_assoc, <- map_push.
    apply H1; auto. rewrite~ concat_assoc. apply~ envlc_push; apply~ remove_lc.
  - inverts Ls1. apply~ dsub_app. apply~ subst_lc.
  - inverts Ls1. forwards LC: dsub_lc_l H EL; auto.
    apply_fresh dsub_pi as y. apply~ IHdsub.
    rewrite 2 subst_open_var; auto. do 2 rewrite remove_subst. rewrite Ea.
    match goal with |- dsub (_ & _ & y ~ bind_sub (subst z a ?p) (subst z a ?q)) _ _ =>
      replace (bind_sub (subst z a p) (subst z a q)) with (subst_bind z a (bind_sub p q)) by reflexivity end.
    rewrite <- concat_assoc, <- map_push.
    apply H1; auto. rewrite~ concat_assoc. apply~ envlc_push; apply~ remove_lc.
  - inverts Ls1. apply~ dsub_castup. apply~ subst_lc.
  - inverts Ls1. apply~ dsub_castdn.
Qed.

(* ---- A9 ---- *)

Lemma reduct_lc : forall e e', reduct e e' -> lc_trm e /\ lc_trm e'.
Proof.
  introv H. induction H; split; auto; try solve [intuition auto].
  inverts H1. apply* lc_open_body.
Qed.

Lemma reduct_subst : forall z u e e', reduct e e' -> lc_trm u ->
  reduct (subst z u e) (subst z u e').
Proof.
  introv H Lu. induction H; simpl.
  - rewrite~ subst_open. apply~ reduct_beta; try apply~ subst_lc.
    change (lc_trm (subst z u (trm_abs e3 A e1))). apply~ subst_lc.
  - apply~ reduct_app. apply~ subst_lc.
  - apply~ reduct_castdn.
  - apply~ reduct_castelim; apply~ subst_lc.
Qed.

Lemma dtyping_weaken : forall d G e A, dtyping d G e A ->
  forall G1 G2 G3, G = G1 & G3 -> dwf (G1 & G2 & G3) -> dtyping d (G1 & G2 & G3) e A.
Proof.
  introv H. induction H; intros G1 G2 G3 EqG W; subst; eauto.
  - apply* dtyping_var. apply* binds_weaken.
  - forwards~ Ha: IHdtyping1 G1 G2 G3. forwards~ Hb: IHdtyping2 G1 G2 G3.
    apply_fresh dtyping_lam as x; auto.
    rewrite <- concat_assoc. apply~ H2. rewrite~ concat_assoc.
    rewrite concat_assoc. apply~ dwf_cons.
  - apply* dtyping_app. apply* dsub_weaken.
  - forwards~ Ha: IHdtyping1 G1 G2 G3. forwards~ Hb: IHdtyping2 G1 G2 G3.
    apply_fresh dtyping_pi as x; auto.
    rewrite <- concat_assoc. apply~ H2. rewrite~ concat_assoc.
    rewrite concat_assoc. apply~ dwf_cons.
  - apply* dtyping_sub. apply* dsub_weaken.
Qed.

Lemma dtyping_weaken_r : forall d G1 G2 e A, dtyping d G1 e A -> dwf (G1 & G2) ->
  dtyping d (G1 & G2) e A.
Proof.
  intros. rewrite <- (concat_empty_r (G1 & G2)). apply* dtyping_weaken.
  rewrite~ concat_empty_r. rewrite~ concat_empty_r.
Qed.

Lemma dwf_push_inv : forall G x b, dwf (G & x ~ b) ->
  x # G /\ exists e A, b = bind_sub [#e#] [#A#] /\
    dtyping chk G e [#A#] /\ dtyping chk G A trm_star.
Proof.
  introv H. inverts H as.
  - intros E. false. apply* empty_push_inv.
  - introv Fr T1 T2 E. destruct (eq_push_inv E) as [? [? ?]]. subst. split~. eauto 6.
Qed.

Lemma env_middle_push_inv : forall (G G1 G2 : env) x v z b,
  G & x ~ v = G1 & z ~ b & G2 ->
  (G2 = empty /\ x = z /\ v = b /\ G = G1) \/
  (exists G2', G2 = G2' & x ~ v /\ G = G1 & z ~ b & G2').
Proof.
  intros. destruct (env_case G2) as [?|[y [w [G2' ?]]]]; subst.
  - rewrite concat_empty_r in H. destruct (eq_push_inv H) as [? [? ?]]. left~.
  - rewrite concat_assoc in H. destruct (eq_push_inv H) as [? [? ?]]. subst. right. eauto.
Qed.

Lemma dwf_envlc : forall G, dwf G -> envlc G.
Proof. intros G W x e A B. exact (dwf_binds_lc W B). Qed.

Section SubstR.
Context (G1 : env) (z : var) (e3 B a : trm).
Context (Ta : dtyping inf G1 a B) (Sa : dsub G1 a e3) (Ea : [#a#] = a)
  (Wz : dwf (G1 & z ~ bind_sub e3 B)).

Lemma subst_facts : z # G1 /\ z \notin fv e3 /\ z \notin fv B /\
  (forall y e A, binds y (bind_sub e A) G1 -> z \notin fv e /\ z \notin fv A).
Proof.
  destruct (dwf_push_inv Wz) as [Fr [e [A [Eq [T1 T2]]]]]. inverts Eq.
  forwards [? ?]: dtyping_fv z T1; auto. forwards [? ?]: dtyping_fv z T2; auto.
  splits; auto using notin_fv_remove.
  intros. apply (dwf_fv (dtyping_dwf T1) H3 Fr).
Qed.

Ltac fold_env z a :=
  match goal with |- context [?G0 & ?y ~ bind_sub (subst z a ?p) (subst z a ?q)] =>
    replace (bind_sub (subst z a p) (subst z a q)) with (subst_bind z a (bind_sub p q)) by reflexivity;
    rewrite <- concat_assoc, <- map_push end.

Lemma rem_subst_a : forall t, [#subst z a t#] = subst z a [#t#].
Proof. intros. rewrite remove_subst. rewrite~ Ea. Qed.

Lemma dsub_subst_a : forall G2 s1 s2,
  dsub (G1 & z ~ bind_sub e3 B & G2) s1 s2 -> dwf (G1 & z ~ bind_sub e3 B & G2) -> lc_trm s1 ->
  dsub (G1 & map (subst_bind z a) G2) (subst z a s1) (subst z a s2).
Proof.
  destruct subst_facts as [Fz [Fe3 [FB FG1]]]. intros.
  forwards La: dtyping_lc Ta. forwards W1: dtyping_dwf Ta.
  apply dsub_subst with (B := B) (e3 := e3); auto. apply~ dwf_envlc.
  assert (Hr: dsub G1 [#a#] [#a#]). apply dsub_refl; auto.
    intros y Fy. exact (proj1 (dtyping_fv Ta Fy)).
  rewrite Ea in Hr. exact Hr.
  intros. apply (proj1 (FG1 _ _ _ H2)).
Qed.

Lemma dtyping_substR_mut :
  (forall d G t T, dtyping d G t T -> forall G2, G = G1 & z ~ bind_sub e3 B & G2 ->
     dtyping d (G1 & map (subst_bind z a) G2) (subst z a t) (subst z a T)) /\
  (forall G, dwf G -> forall G2, G = G1 & z ~ bind_sub e3 B & G2 ->
     dwf (G1 & map (subst_bind z a) G2)).
Proof.
  destruct subst_facts as [Fz [Fe3 [FB FG1]]].
  forwards La: dtyping_lc Ta.
  apply dtyping_dwf_mut; intros; subst; simpl.
  - apply dtyping_star. apply~ H.
  - (* var *)
    forwards W: H G2. auto. forwards Ok: dwf_ok d. case_var.
    + forwards~ Eq: binds_middle_eq_inv b Ok. inverts Eq. rewrite~ subst_fresh.
      apply~ dtyping_weaken_r.
    + destruct (binds_subst_env (subst_bind z a) b C Ok) as [B1|[B1 B2]].
      * simpl in B1. apply* dtyping_var.
      * rewrite subst_fresh. apply* dtyping_var. apply (proj2 (FG1 _ _ _ B2)).
  - apply dtyping_top. apply~ H.
  - (* lam *)
    rewrite <- 2 rem_subst_a. apply_fresh dtyping_lam as y.
    + rewrite rem_subst_a. apply~ H.
    + apply~ H0.
    + rewrite 2 subst_open_var; auto. rewrite 2 rem_subst_a. fold_env z a.
      apply H1; auto. rewrite~ concat_assoc.
  - (* app *)
    rewrite~ subst_open. rewrite <- rem_subst_a.
    apply dtyping_app with (e3 := subst z a e0) (B := subst z a B0).
    + apply~ H.
    + rewrite rem_subst_a. apply~ dsub_subst_a. apply* dtyping_dwf. apply~ remove_lc. apply* dtyping_lc.
    + apply~ H0.
  - (* pi *)
    apply_fresh dtyping_pi as y.
    + rewrite rem_subst_a. apply~ H.
    + apply~ H0.
    + rewrite subst_open_var; auto. rewrite 2 rem_subst_a. fold_env z a.
      apply H1; auto. rewrite~ concat_assoc.
  - (* castup *)
    rewrite <- rem_subst_a. apply dtyping_castup with (A := subst z a A); auto.
    rewrite 2 rem_subst_a. apply~ reduct_subst.
  - (* castdn *)
    apply dtyping_castdn with (A := subst z a A); auto.
    rewrite 2 rem_subst_a. apply~ reduct_subst.
  - (* anno *)
    rewrite <- rem_subst_a. apply~ dtyping_anno.
  - (* sub *)
    apply dtyping_sub with (A := subst z a A); auto.
    rewrite rem_subst_a. apply~ dsub_subst_a. apply* dtyping_dwf. apply* dtyping_lc_ty.
  - apply~ dtyping_chk.
  - false. apply* empty_middle_inv.
  - destruct (env_middle_push_inv H1) as [[? [? [? ?]]]|[G2' [? ?]]]; subst.
    + rewrite map_empty, concat_empty_r. apply* dtyping_dwf.
    + rewrite map_push, concat_assoc. simpl. rewrite <- 2 rem_subst_a.
      apply dwf_cons; auto. rewrite rem_subst_a. apply~ H.
Qed.

End SubstR.

(* ---- A10 ---- *)

Lemma dtyping_substR : forall G1 z e3 B a d G2 t T,
  dtyping inf G1 a B -> dsub G1 a e3 -> [#a#] = a -> dwf (G1 & z ~ bind_sub e3 B) ->
  dtyping d (G1 & z ~ bind_sub e3 B & G2) t T ->
  dtyping d (G1 & map (subst_bind z a) G2) (subst z a t) (subst z a T).
Proof. intros. apply* (proj1 (dtyping_substR_mut H H0 H1 H2)). Qed.

Lemma dwf_push_weaken : forall G x b y b', dwf (G & x ~ b) -> dwf (G & y ~ b') -> y <> x -> x # G ->
  dwf (G & y ~ b' & x ~ b).
Proof.
  intros. destruct (dwf_push_inv H) as [Fr [e [A [Eq [T1 T2]]]]]. subst.
  apply dwf_cons. auto.
  apply~ dtyping_weaken_r. apply~ dtyping_weaken_r.
Qed.

Lemma dtyping_rename : forall G x y e A d t T,
  dtyping d (G & x ~ bind_sub e A) (t ^ x) (T ^ x) ->
  x \notin fv t -> x \notin fv T -> y # G -> dwf (G & y ~ bind_sub e A) ->
  dtyping d (G & y ~ bind_sub e A) (t ^ y) (T ^ y).
Proof.
  introv H Fx1 Fx2 Fy Wy. destruct (classic (x = y)) as [EQ|NEQ]. subst. assumption.
  forwards W: dtyping_dwf H. forwards Fx: proj1 (dwf_push_inv W).
  assert (W2: dwf (G & y ~ bind_sub e A & x ~ bind_sub e A)). apply~ dwf_push_weaken.
  assert (H2: dtyping d (G & y ~ bind_sub e A & x ~ bind_sub e A) (t ^ x) (T ^ x)).
    apply (dtyping_weaken H); auto.
  destruct (dwf_push_inv Wy) as [_ [e0 [A0 [Eq [T1 T2]]]]]. inverts Eq.
  forwards W1: dtyping_dwf T1.
  rewrite (@subst_intro x (trm_var_f y) t); auto. rewrite (@subst_intro x (trm_var_f y) T); auto.
  rewrite <- (concat_empty_r (G & y ~ bind_sub [#e0#] [#A0#])).
  rewrite <- (map_empty (subst_bind x (trm_var_f y))).
  apply dtyping_substR with (e3 := [#e0#]) (B := [#A0#]); auto.
  - apply* dtyping_var.
  - apply dsub_var_trans with (e1 := [#e0#]) (A := [#A0#]). auto.
    apply dsub_refl. apply* dwf_ok. apply* dtyping_lc.
    intros z Fz. destruct (fresh_push_inv Fz) as [Fz1 _]. exact (proj1 (dtyping_fv T1 Fz1)).
  - rewrite~ concat_empty_r.
Qed.

Lemma close_open_var_rec : forall y E k, y \notin fv E ->
  close_rec k y (open_trm_wrt_trm_rec k (trm_var_f y) E) = E.
Proof.
  induction E; intros; simpl in *; repeat rewrite notin_union in *;
  try solve [f_equal; intuition eauto].
  - case_nat; simpl. case_var~. auto.
  - case_var~.
Qed.

Lemma close_open_var : forall y E, y \notin fv E -> close_trm y (E ^ y) = E.
Proof. intros. apply~ close_open_var_rec. Qed.

Lemma remove_close_rec : forall t y k, [#close_rec k y t#] = close_rec k y [#t#].
Proof. induction t; intros; simpl; try congruence. case_var~. Qed.

Lemma dwf_push_change : forall G x y b, dwf (G & x ~ b) -> y # G -> dwf (G & y ~ b).
Proof.
  intros. destruct (dwf_push_inv H) as [Fr [e [A [Eq [T1 T2]]]]]. subst. apply~ dwf_cons.
Qed.

Lemma dtyping_uniform : forall L G e A d E T,
  (forall x, x \notin L -> exists t, [#t#] = E ^ x /\ dtyping d (G & x ~ bind_sub e A) t (T ^ x)) ->
  exists t0, [#t0#] = E /\ exists L', forall x, x \notin L' ->
    dtyping d (G & x ~ bind_sub e A) (t0 ^ x) (T ^ x).
Proof.
  introv H. pick_fresh y. destruct (H y) as [ty [Ey Ty]]. auto.
  exists (close_trm y ty). split.
  - unfold close_trm. rewrite remove_close_rec. rewrite Ey. apply~ close_open_var.
  - exists (L \u \{y} \u dom G). intros x Fx.
    forwards W: dtyping_dwf Ty. forwards Fy: proj1 (dwf_push_inv W).
    apply dtyping_rename with (x := y); auto.
    rewrite~ close_open. apply* dtyping_lc.
    apply close_fresh.
    apply* dwf_push_change.
Qed.

(* ---- A11 ---- *)

Definition enverased (G:env) := forall x e A, binds x (bind_sub e A) G -> [#e#] = e /\ [#A#] = A.

Lemma erased_mut :
  (forall d G e A, dtyping d G e A -> enverased G /\ (d = inf -> [#A#] = A)) /\
  (forall G, dwf G -> enverased G).
Proof.
  apply dtyping_dwf_mut; unfold enverased; intros; try solve [intuition (try discriminate)].
  - split~. intros _. apply* H.
  - destruct H. destruct H0. split~. intros _. pick_fresh y.
    forwards~ [_ E]: H1 y. forwards~ E2: E. rewrite remove_open_var in E2.
    simpl. rewrite 2 remove_idem. f_equal. apply* (@open_var_inj y).
    apply notin_fv_remove. auto.
  - destruct H. destruct H0. split~. intros _. forwards E: H2. auto.
    rewrite remove_open. rewrite remove_idem. simpl in E. inversion E. congruence.
  - destruct H. split~. intros _. apply remove_idem.
  - destruct H. split~. intros _. apply remove_idem.
  - false. apply* binds_empty_inv.
  - destruct H. destruct (binds_push_inv H1) as [[? E]|[? ?]].
    inverts E. split; apply remove_idem. apply* H.
Qed.

Lemma inf_erased : forall G e A, dtyping inf G e A -> [#A#] = A.
Proof. intros. apply* (proj1 erased_mut). Qed.

Lemma dwf_erased : forall G x e A, dwf G -> binds x (bind_sub e A) G -> [#e#] = e /\ [#A#] = A.
Proof. introv W B. exact (proj2 erased_mut G W x e A B). Qed.

(* ---- A12 ---- *)

Lemma dsub_refl_inf : forall G e A, dtyping inf G e A -> dsub G A A.
Proof.
  introv H. rewrite <- (inf_erased H). apply dsub_refl. eauto.
  apply* dtyping_lc_ty. intros. apply* dtyping_fv.
Qed.

Definition target G T := dtyping chk G T trm_star \/ [#T#] = T.

Lemma chk_retarget : forall G e A T, dtyping inf G e A -> target G T -> [#T#] = A ->
  dtyping chk G e T.
Proof.
  introv H [Tt|Te] E.
  - apply* dtyping_sub. rewrite E. apply* dsub_refl_inf.
  - rewrite Te in E. subst. auto.
Qed.

Lemma chk_retarget_anno : forall G e B T, dtyping chk G e B -> dtyping chk G B trm_star ->
  target G T -> [#T#] = [#B#] -> exists e', [#e'#] = [#e#] /\ dtyping chk G e' T.
Proof.
  intros. exists (trm_anno e B). split~. apply* chk_retarget.
Qed.

Lemma target_star : forall G, target G trm_star.
Proof. intros. right. auto. Qed.

Lemma target_erased : forall G T, target G [#T#].
Proof. intros. right. apply remove_idem. Qed.

Hint Resolve target_star target_erased : core.

Section SubstS.
Context (G1 : env) (z : var) (e3 B a : trm).
Context (Ta : dtyping inf G1 a B) (Sa : dsub G1 [#a#] e3)
  (Wz : dwf (G1 & z ~ bind_sub e3 B)).

Definition PS d G t T := forall G2, G = G1 & z ~ bind_sub e3 B & G2 ->
  (d = inf -> exists t', [#t'#] = subst z [#a#] [#t#] /\
     dtyping inf (G1 & map (subst_bind z [#a#]) G2) t' (subst z [#a#] T)) /\
  (d = chk -> forall T', [#T'#] = subst z [#a#] [#T#] ->
     target (G1 & map (subst_bind z [#a#]) G2) T' ->
     exists t', [#t'#] = subst z [#a#] [#t#] /\
     dtyping chk (G1 & map (subst_bind z [#a#]) G2) t' T').

Definition QS G := forall G2, G = G1 & z ~ bind_sub e3 B & G2 ->
  dwf (G1 & map (subst_bind z [#a#]) G2).

Lemma substS_facts : z # G1 /\ z \notin fv e3 /\ z \notin fv B /\
  (forall y e A, binds y (bind_sub e A) G1 -> z \notin fv e /\ z \notin fv A).
Proof.
  destruct (dwf_push_inv Wz) as [Fr [e [A [Eq [T1 T2]]]]]. inverts Eq.
  forwards [? ?]: dtyping_fv z T1; auto. forwards [? ?]: dtyping_fv z T2; auto.
  splits; auto using notin_fv_remove.
  intros. apply (dwf_fv (dtyping_dwf T1) H3 Fr).
Qed.

Lemma dsub_substS : forall G2 s1 s2,
  dsub (G1 & z ~ bind_sub e3 B & G2) s1 s2 -> dwf (G1 & z ~ bind_sub e3 B & G2) -> lc_trm s1 ->
  dsub (G1 & map (subst_bind z [#a#]) G2) (subst z [#a#] s1) (subst z [#a#] s2).
Proof.
  destruct substS_facts as [Fz [Fe3 [FB FG1]]]. intros.
  forwards La: dtyping_lc Ta. forwards W1: dtyping_dwf Ta.
  apply dsub_subst with (B := B) (e3 := e3); auto. apply~ dwf_envlc.
  apply dsub_refl; auto. intros y Fy. exact (proj1 (dtyping_fv Ta Fy)).
  apply~ remove_lc. apply remove_idem.
  intros. apply (proj1 (FG1 _ _ _ H2)).
Qed.

Lemma rem_substS : forall t, [#subst z [#a#] t#] = subst z [#a#] [#t#].
Proof. intros. rewrite remove_subst. rewrite~ remove_idem. Qed.

Lemma dtyping_substS_mut :
  (forall d G t T, dtyping d G t T -> PS d G t T) /\ (forall G, dwf G -> QS G).
Proof.
  destruct substS_facts as [Fz [Fe3 [FB FG1]]].
  forwards La: dtyping_lc Ta. forwards Lu: remove_lc La.
  apply dtyping_dwf_mut; unfold PS, QS; intros; subst;
    try (split; intros Hd; [ try discriminate | try discriminate ]).
  - (* star *) exists trm_star. split; simpl; auto.
  - (* var *) forwards W: H G2. auto. forwards Ok: dwf_ok d. simpl. case_var.
    + exists a. split~. forwards~ Eq: binds_middle_eq_inv b Ok. inverts Eq. rewrite~ subst_fresh.
      apply~ dtyping_weaken_r.
    + exists (trm_var_f x). split~.
      destruct (binds_subst_env (subst_bind z [#a#]) b C Ok) as [B1|[B1 B2]].
      * simpl in B1. apply* dtyping_var.
      * rewrite subst_fresh. apply* dtyping_var. apply (proj2 (FG1 _ _ _ B2)).
  - (* top *) intros T' ET Tg. destruct (H G2 eq_refl) as [_ Hc].
    destruct (Hc eq_refl trm_star) as [A' [EA TA]]. simpl; auto. auto.
    destruct (@chk_retarget_anno (G1 & map (subst_bind z [#a#]) G2) trm_top A' T') as [t' [E1 T1]]; auto.
    rewrite ET. auto.
    exists t'. split~.
  - (* lam *) destruct (H G2 eq_refl) as [_ Hc1]. destruct (H0 G2 eq_refl) as [_ Hc2].
    destruct (Hc2 eq_refl trm_star) as [A' [EA TA]]. simpl; auto. auto.
    destruct (Hc1 eq_refl [#A'#]) as [e1' [E1 T1]]. rewrite 2 remove_idem. auto. auto.
    assert (Hb: forall x, x \notin (L \u \{z} \u dom G1 \u dom G2) -> exists t,
      [#t#] = (subst z [#a#] [#e2#]) ^ x /\
      dtyping inf (G1 & map (subst_bind z [#a#]) G2 & x ~ bind_sub [#e1'#] [#A'#]) t
        ((subst z [#a#] B0) ^ x)).
    { intros x Fx. destruct (H1 x) with (G2 := G2 & x ~ bind_sub [#e1#] [#A#]) as [Hi _].
      auto. rewrite~ concat_assoc. destruct (Hi eq_refl) as [t [Et Tt]].
      exists t. rewrite map_push, concat_assoc in Tt. simpl in Tt.
      rewrite E1, EA. rewrite 2 subst_open_var; auto. rewrite <- remove_open_var. auto. }
    destruct (@dtyping_uniform _ _ _ _ _ _ _ Hb) as [e2' [E2 [L' T2]]].
    exists (trm_abs e1' A' e2'). split. simpl. rewrite E1, EA, E2. auto.
    simpl. rewrite <- E1, <- EA. apply_fresh dtyping_lam as y; auto.
  - (* app *) destruct (H0 G2 eq_refl) as [Hi _]. destruct (Hi eq_refl) as [e' [Ee Te]].
    simpl in Te. forwards HE: inf_erased d1. simpl in HE. injection HE; intros HC HB0 HE1.
    destruct (H G2 eq_refl) as [_ Hc]. destruct (Hc eq_refl (subst z [#a#] B0)) as [A' [EA TA]].
    rewrite rem_substS, HB0. auto. right. rewrite rem_substS, HB0. auto.
    exists (trm_app e' A'). split. simpl. rewrite Ee, EA. auto.
    rewrite subst_open; auto. rewrite <- EA.
    apply dtyping_app with (e3 := subst z [#a#] e0) (B := subst z [#a#] B0); auto.
    rewrite EA. apply dsub_substS; auto. apply* dtyping_dwf. apply remove_lc. apply* dtyping_lc.
  - (* pi *) destruct (H G2 eq_refl) as [_ Hc1]. destruct (H0 G2 eq_refl) as [_ Hc2].
    destruct (Hc2 eq_refl trm_star) as [A' [EA TA]]. simpl; auto. auto.
    destruct (Hc1 eq_refl [#A'#]) as [e1' [E1 T1]]. rewrite 2 remove_idem. auto. auto.
    assert (Hb: forall x, x \notin (L \u \{z} \u dom G1 \u dom G2) -> exists t,
      [#t#] = (subst z [#a#] [#B0#]) ^ x /\
      dtyping chk (G1 & map (subst_bind z [#a#]) G2 & x ~ bind_sub [#e1'#] [#A'#]) t
        (trm_star ^ x)).
    { intros x Fx. destruct (H1 x) with (G2 := G2 & x ~ bind_sub [#e#] [#A#]) as [_ Hi].
      auto. rewrite~ concat_assoc. destruct (Hi eq_refl trm_star) as [t [Et Tt]].
      simpl; auto. auto.
      exists t. rewrite map_push, concat_assoc in Tt. simpl in Tt.
      rewrite E1, EA. rewrite subst_open_var; auto. rewrite <- remove_open_var. auto. }
    destruct (@dtyping_uniform _ _ _ _ _ _ _ Hb) as [B' [E2 [L' T2]]].
    exists (trm_prod e1' A' B'). split. simpl. rewrite E1, EA, E2. auto.
    simpl. apply_fresh dtyping_pi as y; auto.
  - (* castup *) destruct (H G2 eq_refl) as [_ Hc]. destruct (H0 G2 eq_refl) as [Hi _].
    destruct (Hc eq_refl trm_star) as [B' [EB TB]]. simpl; auto. auto.
    destruct (Hi eq_refl) as [e' [Ee Te]].
    exists (trm_castup B' e'). split. simpl. rewrite EB, Ee. auto.
    rewrite <- EB. apply dtyping_castup with (A := subst z [#a#] A); auto.
    rewrite EB, rem_substS. apply~ reduct_subst.
  - (* castdn *) intros T' ET Tg. destruct (H G2 eq_refl) as [_ Hc]. destruct (H0 G2 eq_refl) as [Hi _].
    destruct (Hc eq_refl trm_star) as [B' [EB TB]]. simpl; auto. auto.
    destruct (Hi eq_refl) as [e' [Ee Te]].
    destruct (@chk_retarget_anno (G1 & map (subst_bind z [#a#]) G2) (trm_castdn e') B' T') as [t' [E1 T1]]; auto.
    apply dtyping_castdn with (A := subst z [#a#] A); auto.
    rewrite EB, rem_substS. apply~ reduct_subst.
    rewrite ET. auto.
    exists t'. split~. rewrite E1. simpl. rewrite~ Ee.
  - (* anno *) destruct (H G2 eq_refl) as [_ Hc1]. destruct (H0 G2 eq_refl) as [_ Hc2].
    destruct (Hc2 eq_refl trm_star) as [A' [EA TA]]. simpl; auto. auto.
    destruct (Hc1 eq_refl A') as [e' [Ee Te]]. auto. left~.
    exists (trm_anno e' A'). split. simpl. auto.
    rewrite <- EA. apply~ dtyping_anno.
  - (* sub *) intros T' ET Tg. destruct (H G2 eq_refl) as [Hi _]. destruct (H0 G2 eq_refl) as [_ Hc].
    destruct (Hc eq_refl trm_star) as [B' [EB TB]]. simpl; auto. auto.
    destruct (Hi eq_refl) as [e' [Ee Te]].
    destruct (@chk_retarget_anno (G1 & map (subst_bind z [#a#]) G2) e' B' T') as [t' [E1 T1]]; auto.
    apply dtyping_sub with (A := subst z [#a#] A); auto.
    rewrite EB. apply dsub_substS; auto. apply* dtyping_dwf. apply* dtyping_lc_ty.
    rewrite ET. auto.
    exists t'. split~. rewrite~ E1.
  - (* chk *) intros T' ET Tg. destruct (H G2 eq_refl) as [Hi _].
    destruct (Hi eq_refl) as [e' [Ee Te]].
    exists e'. split~. apply chk_retarget with (A := subst z [#a#] A); auto.
    rewrite ET. rewrite~ (inf_erased d).
  - false. apply* empty_middle_inv.
  - destruct (env_middle_push_inv H1) as [[? [? [? ?]]]|[G2' [? ?]]]; subst.
    + rewrite map_empty, concat_empty_r. apply* dtyping_dwf.
    + rewrite map_push, concat_assoc. simpl.
      destruct (H G2' eq_refl) as [_ Hc1]. destruct (H0 G2' eq_refl) as [_ Hc2].
      destruct (Hc2 eq_refl trm_star) as [A' [EA TA]]. simpl; auto. auto.
      destruct (Hc1 eq_refl [#A'#]) as [e' [E1 T1]]. rewrite 2 remove_idem. auto. auto.
      rewrite <- E1, <- EA. apply~ dwf_cons.

Qed.

End SubstS.

(* ---- A13 ---- *)

Lemma dtyping_substS : forall G1 z e3 B a d G2 t T,
  dtyping inf G1 a B -> dsub G1 [#a#] e3 -> dwf (G1 & z ~ bind_sub e3 B) ->
  dtyping d (G1 & z ~ bind_sub e3 B & G2) t T -> PS G1 z e3 B a d (G1 & z ~ bind_sub e3 B & G2) t T.
Proof. intros. apply* (proj1 (dtyping_substS_mut H H0 H1)). Qed.

Lemma prod_witness_inv : forall d G W T, dtyping d G W T ->
  forall e3 B C, [#W#] = trm_prod e3 B C ->
  exists e3w Bw Cw L, [#e3w#] = e3 /\ [#Bw#] = B /\ [#Cw#] = C /\
    dtyping chk G e3w [#Bw#] /\ dtyping chk G Bw trm_star /\
    (forall x, x \notin L -> dtyping chk (G & x ~ bind_sub [#e3w#] [#Bw#]) (Cw ^ x) trm_star).
Proof.
  introv H. induction H; introv E; simpl in E; try discriminate; eauto.
  inverts E. exists e A B L. splits~.
Qed.

Lemma dwf_binds_witness : forall G x e A, dwf G -> binds x (bind_sub e A) G ->
  exists W, dtyping chk G W trm_star /\ [#W#] = A.
Proof.
  intros G. induction G using env_ind; introv W B.
  - false. apply* binds_empty_inv.
  - destruct (dwf_push_inv W) as [Fr [e0 [A0 [Eq [T1 T2]]]]]. subst.
    destruct (binds_push_inv B) as [[? E]|[? B1]].
    + inverts E. exists A0. split~. apply~ dtyping_weaken_r.
    + destruct (IHG _ _ _ (dtyping_dwf T1) B1) as [W1 [? ?]].
      exists W1. split~. apply~ dtyping_weaken_r.
Qed.

Scheme sub_mut := Induction for sub Sort Prop
  with wf_mut := Induction for wf Sort Prop.
Combined Scheme sub_wf_mut from sub_mut, wf_mut.

Definition Qs G e1 e2 A := dsub G e1 e2 /\
  (exists e1' e2', dtyping inf G e1' A /\ dtyping inf G e2' A /\ [#e1'#] = e1 /\ [#e2'#] = e2) /\
  (exists W, dtyping chk G W trm_star /\ [#W#] = A).

Lemma sub_to_bidir_mut :
  (forall G e1 e2 A, sub G e1 e2 A -> Qs G e1 e2 A) /\ (forall G, wf G -> dwf G).
Proof.
  apply sub_wf_mut; unfold Qs; intros.
  - (* ax *) splits. auto. exists trm_star trm_star. splits*. exists trm_star. splits*.
  - (* var_refl *) splits. apply* dsub_var_refl. exists (trm_var_f x5) (trm_var_f x5). splits*.
    apply* dwf_binds_witness.
  - (* var_trans *) destruct H as [D [[e1' [e2' [T1 [T2 [E1 E2]]]]] Wt]].
    forwards W: dtyping_dwf T1.
    splits. apply* dsub_var_trans. exists (trm_var_f x5) e2'. splits*. auto.
  - (* top *) destruct H as [D [[e1' [e2' [T1 [T2 [E1 E2]]]]] [W [TW EW]]]].
    splits. apply dsub_top. eauto. rewrite <- E1. apply remove_lc. apply* dtyping_lc.
    exists e1' (trm_anno trm_top W). splits~. rewrite <- EW. apply~ dtyping_anno.
    exists W. splits~.
  - (* top_refl *) destruct H as [D [[e1' [e2' [T1 [T2 [E1 E2]]]]] [W [TW EW]]]].
    splits. apply dsub_top. eauto. auto.
    exists (trm_anno trm_top e1') (trm_anno trm_top e1').
    splits~; rewrite <- E1; apply~ dtyping_anno.
    exists e1'. splits~.
  - (* abs *)
    destruct H as [D1 [[a1 [_ [Ta1 [_ [Ea1 _]]]]] _]].
    destruct H0 as [D2 [[A1 [_ [TA1 [_ [EA1 _]]]]] _]].
    assert (He1: [#e1#] = e1) by (rewrite <- Ea1; apply remove_idem).
    assert (HA: [#A#] = A) by (rewrite <- EA1; apply remove_idem).
    assert (U1: forall x, x \notin L -> exists t, [#t#] = e2 ^ x /\
      dtyping inf (G & x ~ bind_sub e1 A) t (B ^ x)).
    { intros x Fx. destruct (H1 x Fx) as [_ [[t1 [_ [Tt1 [_ [Et1 _]]]]] _]]. eauto. }
    assert (U2: forall x, x \notin L -> exists t, [#t#] = e2' ^ x /\
      dtyping inf (G & x ~ bind_sub e1 A) t (B ^ x)).
    { intros x Fx. destruct (H1 x Fx) as [_ [[_ [t2 [_ [Tt2 [_ Et2]]]]] _]]. eauto. }
    assert (U3: forall x, x \notin L -> exists t, [#t#] = B ^ x /\
      dtyping inf (G & x ~ bind_sub e1 A) t (trm_star ^ x)).
    { intros x Fx. destruct (H2 x Fx) as [_ [[t1 [_ [Tt1 [_ [Et1 _]]]]] _]]. eauto. }
    destruct (@dtyping_uniform _ _ _ _ _ _ _ U1) as [b1 [Eb1 [L1 Tb1]]].
    destruct (@dtyping_uniform _ _ _ _ _ _ _ U2) as [b2 [Eb2 [L2 Tb2]]].
    destruct (@dtyping_uniform _ _ _ _ _ _ _ U3) as [Bw [EBw [L3 TBw]]].
    splits.
    + apply_fresh dsub_lam as x. eauto. rewrite He1, HA. apply* H1.
    + exists (trm_abs a1 A1 b1) (trm_abs a1 A1 b2).
      replace (trm_prod e1 A B) with (trm_prod [#a1#] [#A1#] B) by (rewrite Ea1, EA1; auto).
      splits.
      * apply_fresh dtyping_lam as x; auto. rewrite EA1. auto.
        rewrite Ea1, EA1. apply~ Tb1.
      * apply_fresh dtyping_lam as x; auto. rewrite EA1. auto.
        rewrite Ea1, EA1. apply~ Tb2.
      * simpl. rewrite Ea1, EA1, Eb1. auto.
      * simpl. rewrite Ea1, EA1, Eb2. auto.
    + exists (trm_prod a1 A1 Bw). split.
      * apply dtyping_chk. apply_fresh dtyping_pi as x; auto. rewrite EA1. auto.
        rewrite Ea1, EA1. apply dtyping_chk. apply~ TBw.
      * simpl. rewrite Ea1, EA1, EBw. auto.
  - (* app *)
    destruct H as [D1 [[f1 [f2 [Tf1 [Tf2 [Ef1 Ef2]]]]] [W [TW EW]]]].
    destruct H0 as [D2 [[a1 [_ [Ta1 [_ [Ea1 _]]]]] _]].
    assert (La: lc_trm A). rewrite <- Ea1. apply remove_lc. apply* dtyping_lc.
    splits.
    + apply~ dsub_app.
    + exists (trm_app f1 a1) (trm_app f2 a1).
      replace (C ^^ A) with (C ^^ [#a1#]) by (rewrite~ Ea1).
      splits.
      * apply dtyping_app with (e3 := e3) (B := B); auto. rewrite~ Ea1.
      * apply dtyping_app with (e3 := e3) (B := B); auto. rewrite~ Ea1.
      * simpl. rewrite Ef1, Ea1. auto.
      * simpl. rewrite Ef2, Ea1. auto.
    + destruct (prod_witness_inv TW EW) as [e3w [Bw [Cw [L [E3 [EB [EC [T3 [TB TC]]]]]]]]].
      pick_fresh x.
      forwards Wx: dwf_cons x T3 TB. auto.
      rewrite E3, EB in Wx. rewrite E3, EB in TC.
      forwards Tx: TC x. auto.
      rewrite <- (concat_empty_r (G & x ~ bind_sub e3 B)) in Tx.
      forwards P: dtyping_substS Ta1 Wx Tx. rewrite~ Ea1.
      destruct (P empty eq_refl) as [_ Pc].
      destruct (Pc eq_refl trm_star) as [t' [Et Tt]]. simpl; auto. auto.
      rewrite map_empty, concat_empty_r in Tt. exists t'. split~.
      rewrite Et, remove_open_var, EC, Ea1. rewrite~ <- subst_intro.
  - (* prod *)
    destruct H as [DA [[Ap1 [A1 [TAp1 [TA1 [EAp1 EA1]]]]] _]].
    destruct H0 as [De [[e1 [_ [Te1 [_ [Ee1 _]]]]] _]].
    assert (He: [#e#] = e) by (rewrite <- Ee1; apply remove_idem).
    assert (HAp: [#A'#] = A') by (rewrite <- EAp1; apply remove_idem).
    assert (U1: forall x, x \notin L -> exists t, [#t#] = B ^ x /\
      dtyping inf (G & x ~ bind_sub e A) t (trm_star ^ x)).
    { intros x Fx. destruct (H2 x Fx) as [_ [[t1 [_ [Tt1 [_ [Et1 _]]]]] _]]. eauto. }
    assert (U2: forall x, x \notin L -> exists t, [#t#] = B' ^ x /\
      dtyping inf (G & x ~ bind_sub e A') t (trm_star ^ x)).
    { intros x Fx. destruct (H3 x Fx) as [_ [[_ [t2 [_ [Tt2 [_ Et2]]]]] _]]. eauto. }
    destruct (@dtyping_uniform _ _ _ _ _ _ _ U1) as [Bw [EBw [L1 TBw]]].
    destruct (@dtyping_uniform _ _ _ _ _ _ _ U2) as [Bw' [EBw' [L2 TBw']]].
    splits.
    + apply_fresh dsub_pi as x. auto. rewrite He, HAp. apply* H3.
    + exists (trm_prod (trm_anno e1 A1) A1 Bw) (trm_prod e1 Ap1 Bw'). splits.
      * apply_fresh dtyping_pi as x.
        apply dtyping_chk. apply dtyping_anno; auto.
        apply dtyping_sub with (A := A'); auto. rewrite~ EA1.
        auto.
        simpl. rewrite Ee1, EA1. apply dtyping_chk. apply~ TBw.
      * apply_fresh dtyping_pi as x.
        rewrite EAp1. auto.
        auto.
        rewrite Ee1, EAp1. apply dtyping_chk. apply~ TBw'.
      * simpl. rewrite Ee1, EA1, EBw. auto.
      * simpl. rewrite Ee1, EAp1, EBw'. auto.
    + exists trm_star. split; auto. apply dtyping_chk. apply dtyping_star. apply* dtyping_dwf.
  - (* castup *)
    destruct H as [DB [[B1 [_ [TB1 [_ [EB1 _]]]]] _]].
    destruct H0 as [D [[a1 [a2 [Ta1 [Ta2 [Ea1 Ea2]]]]] _]].
    splits.
    + apply~ dsub_castup. rewrite <- EB1. apply remove_lc. apply* dtyping_lc.
    + exists (trm_castup B1 a1) (trm_castup B1 a2). splits.
      * rewrite <- EB1. apply dtyping_castup with (A := A); auto.
        rewrite EB1, (inf_erased Ta1). auto.
      * rewrite <- EB1. apply dtyping_castup with (A := A); auto.
        rewrite EB1, (inf_erased Ta2). auto.
      * simpl. rewrite EB1, Ea1. auto.
      * simpl. rewrite EB1, Ea2. auto.
    + exists B1. split~.
  - (* castdn *)
    destruct H as [DB [[B1 [_ [TB1 [_ [EB1 _]]]]] _]].
    destruct H0 as [D [[a1 [a2 [Ta1 [Ta2 [Ea1 Ea2]]]]] _]].
    splits.
    + apply~ dsub_castdn.
    + exists (trm_anno (trm_castdn a1) B1) (trm_anno (trm_castdn a2) B1). splits.
      * rewrite <- EB1. apply dtyping_anno; auto.
        apply dtyping_castdn with (A := A); auto. rewrite (inf_erased Ta1), EB1. auto.
      * rewrite <- EB1. apply dtyping_anno; auto.
        apply dtyping_castdn with (A := A); auto. rewrite (inf_erased Ta2), EB1. auto.
      * simpl. rewrite Ea1. auto.
      * simpl. rewrite Ea2. auto.
    + exists B1. split~.
  - (* sub *)
    destruct H as [D [[a1 [a2 [Ta1 [Ta2 [Ea1 Ea2]]]]] _]].
    destruct H0 as [DAB [[_ [B1 [_ [TB1 [_ EB1]]]]] _]].
    splits~.
    + exists (trm_anno a1 B1) (trm_anno a2 B1). splits.
      * rewrite <- EB1. apply dtyping_anno; auto.
        apply dtyping_sub with (A := A); auto. rewrite~ EB1.
      * rewrite <- EB1. apply dtyping_anno; auto.
        apply dtyping_sub with (A := A); auto. rewrite~ EB1.
      * simpl. auto.
      * simpl. auto.
    + exists B1. split~.
  - auto.
  - destruct H as [_ [[e1 [_ [Te1 [_ [Ee1 _]]]]] _]].
    destruct H0 as [_ [[A1 [_ [TA1 [_ [EA1 _]]]]] _]].
    rewrite <- Ee1, <- EA1. apply dwf_cons; auto. rewrite EA1. auto.
Qed.


Theorem sub_to_bidir : forall G e1 e2 A,
  sub G e1 e2 A ->
  dsub G e1 e2 /\
  exists e1' e2',
    dtyping inf G e1' A /\ dtyping inf G e2' A /\
    [#e1'#] = e1 /\ [#e2'#] = e2.
Proof.
  intros. destruct (proj1 sub_to_bidir_mut _ _ _ _ H) as [? [? _]]. auto.
Qed.


(* ---- B1 ---- *)

Hint Constructors sub wf : core.

Lemma sub_ok_mut : (forall G e1 e2 A, sub G e1 e2 A -> ok G) /\ (forall G, wf G -> ok G).
Proof. apply sub_wf_mut; intros; auto. Qed.

Lemma sub_ok : forall G e1 e2 A, sub G e1 e2 A -> ok G.
Proof. intros. apply* (proj1 sub_ok_mut). Qed.

Lemma wf_ok : forall G, wf G -> ok G.
Proof. intros. apply* (proj2 sub_ok_mut). Qed.

Lemma sub_wf : forall G e1 e2 A, sub G e1 e2 A -> wf G.
Proof. introv H. induction H; auto. Qed.

Hint Resolve sub_ok wf_ok sub_wf : core.

Lemma sub_refl_l : forall G e1 e2 A, sub G e1 e2 A -> sub G e1 e1 A.
Proof.
  introv H. induction H; eauto.
Qed.

Lemma sub_weaken : forall G e1 e2 A, sub G e1 e2 A ->
  forall G1 G2 G3, G = G1 & G3 -> wf (G1 & G2 & G3) -> sub (G1 & G2 & G3) e1 e2 A.
Proof.
  introv H. induction H; intros G1 G2 G3 EqG W; subst.
  - auto.
  - apply* sub_var_refl. apply* binds_weaken.
  - apply* sub_var_trans. apply* binds_weaken.
  - apply* sub_top.
  - apply* sub_top_refl.
  - forwards~ Ha: IHsub1 G1 G2 G3. forwards~ Hb: IHsub2 G1 G2 G3.
    apply_fresh sub_abs as x; auto.
    + rewrite <- concat_assoc. apply~ H2. rewrite~ concat_assoc.
      rewrite concat_assoc. apply~ wf_cons.
    + rewrite <- concat_assoc. apply~ H4. rewrite~ concat_assoc.
      rewrite concat_assoc. apply~ wf_cons.
  - apply* sub_app.
  - forwards~ Ha: IHsub1 G1 G2 G3. forwards~ Hb: IHsub2 G1 G2 G3. forwards~ Hc: IHsub3 G1 G2 G3.
    apply_fresh sub_prod as x; auto.
    + rewrite <- concat_assoc. apply~ H3. rewrite~ concat_assoc.
      rewrite concat_assoc. apply~ wf_cons. apply* sub_sub.
    + rewrite <- concat_assoc. apply~ H5. rewrite~ concat_assoc.
      rewrite concat_assoc. apply~ wf_cons. apply* sub_refl_l.
  - apply* sub_castup.
  - apply* sub_castdn.
  - apply* sub_sub.
Qed.

Lemma sub_weaken_r : forall G1 G2 e1 e2 A, sub G1 e1 e2 A -> wf (G1 & G2) ->
  sub (G1 & G2) e1 e2 A.
Proof.
  intros. rewrite <- (concat_empty_r (G1 & G2)). apply* sub_weaken.
  rewrite~ concat_empty_r. rewrite~ concat_empty_r.
Qed.


(* ---- B2 ---- *)

Lemma reduct_det : forall e e1 e2, reduct e e1 -> reduct e e2 -> e1 = e2.
Proof.
  intros e e1 e2 H1. revert e2. induction H1; intros e' Hr; inversion Hr; subst; auto;
  try match goal with H: reduct (trm_abs _ _ _) _ |- _ => inversion H end;
  try match goal with H: reduct (trm_castup _ _) _ |- _ => inversion H end;
  f_equal; auto.
Qed.

Section Narrow.
Context (G : env) (z : var) (q T T' : trm).
Context (GTq : forall G0 e1 e3 A B, sub G0 e1 q A -> sub G0 q e3 B -> sub G0 e1 e3 A)
  (HT : sub G T' T trm_star) (Hq : sub G q q T').

Lemma sub_narrow_mut :
  (forall G0 s1 s2 S, sub G0 s1 s2 S -> forall G2, G0 = G & z ~ bind_sub q T & G2 ->
     sub (G & z ~ bind_sub q T' & G2) s1 s2 S) /\
  (forall G0, wf G0 -> forall G2, G0 = G & z ~ bind_sub q T & G2 ->
     wf (G & z ~ bind_sub q T' & G2)).
Proof.
  apply sub_wf_mut; intros; subst.
  - auto.
  - forwards W: H G2. auto. forwards Ok: wf_ok w. tests: (x5 = z).
    + forwards~ Eq: binds_middle_eq_inv b Ok. inverts Eq.
      apply sub_sub with T'. apply sub_var_refl with q; auto.
      apply binds_middle_eq. apply* ok_middle_inv_r.
      rewrite <- concat_assoc. apply~ sub_weaken_r. rewrite~ concat_assoc.
    + apply* sub_var_refl. apply* binds_change_neq.
  - forwards Ok: sub_ok s. forwards IH: H G2. auto. forwards W: sub_wf IH. tests: (x5 = z).
    + forwards~ Eq: binds_middle_eq_inv b Ok. inverts Eq.
      apply sub_sub with T'. apply sub_var_trans with (e1 := q) (A := T'); auto.
      apply binds_middle_eq. apply* ok_middle_inv_r.
      apply GTq with T; auto.
      rewrite <- concat_assoc. apply~ sub_weaken_r. rewrite~ concat_assoc.
      rewrite <- concat_assoc. apply~ sub_weaken_r. rewrite~ concat_assoc.
    + apply* sub_var_trans. apply* binds_change_neq.
  - apply* sub_top.
  - apply* sub_top_refl.
  - apply_fresh sub_abs as y; auto.
    rewrite <- concat_assoc. apply~ H1. rewrite~ concat_assoc.
    rewrite <- concat_assoc. apply~ H2. rewrite~ concat_assoc.
  - apply* sub_app.
  - apply_fresh sub_prod as y; auto.
    rewrite <- concat_assoc. apply~ H2. rewrite~ concat_assoc.
    rewrite <- concat_assoc. apply~ H3. rewrite~ concat_assoc.
  - apply* sub_castup.
  - apply* sub_castdn.
  - apply* sub_sub.
  - false. apply* empty_middle_inv.
  - destruct (env_middle_push_inv H1) as [[? [? [? ?]]]|[G2' [? ?]]]; subst.
    + rewrite concat_empty_r. apply~ wf_cons. apply* sub_refl_l.
    + rewrite concat_assoc. apply~ wf_cons.
Qed.
End Narrow.

(* ---- B3 ---- *)

Lemma sub_narrow : forall G z q T T' G2 s1 s2 S,
  (forall G0 e1 e3 A B, sub G0 e1 q A -> sub G0 q e3 B -> sub G0 e1 e3 A) ->
  sub G T' T trm_star -> sub G q q T' ->
  sub (G & z ~ bind_sub q T & G2) s1 s2 S -> sub (G & z ~ bind_sub q T' & G2) s1 s2 S.
Proof. intros. apply* (proj1 (sub_narrow_mut z H H0 H1)). Qed.

Lemma GT_gen : forall n e2, trm_size e2 < n -> forall G e1 e3 A B,
  sub G e1 e2 A -> sub G e2 e3 B -> sub G e1 e3 A.
Proof.
  induction n as [|n IHn]; introv Sz D1 D2. lia.
  revert e1 A D1. revert Sz. induction D2; intros Sz e1' A1 D1; simpl in Sz.
  - exact D1.
  - exact D1.
  - (* var_trans *)
    clear IHD2. remember (trm_var_f x5) as M eqn:EqM. remember G as GG eqn:EqG in D1.
    revert EqM EqG. induction D1; intros EqM EqG; subst; try discriminate.
    + inverts EqM. forwards Eq: binds_functional H H1. inverts Eq.
      apply* sub_var_trans.
    + apply* sub_var_trans.
    + apply* sub_sub.
  - apply sub_top. apply* sub_refl_l.
  - exact D1.
  - (* abs *)
    clear IHD2_1 IHD2_2 H2.
    remember (trm_abs e1 A e2) as M eqn:EqM. remember G as GG eqn:EqG in D1. revert EqM EqG.
    induction D1; intros EqM EqG; subst; try discriminate.
    + apply* sub_var_trans.
    + inverts EqM. apply_fresh sub_abs as y; auto.
      apply H0; auto. rewrite size_open_var. lia.
    + apply* sub_sub.
  - (* app *)
    remember (trm_app e1 A) as M eqn:EqM. remember G as GG eqn:EqG in D1. revert EqM EqG.
    induction D1; intros EqM EqG; subst; try discriminate.
    + apply* sub_var_trans.
    + inverts EqM. apply* sub_app. apply IHD2_1; auto. lia.
    + apply* sub_sub.
  - (* prod *)
    clear IHD2_1 IHD2_2 IHD2_3 H0.
    remember (trm_prod e A B) as M eqn:EqM. remember G as GG eqn:EqG in D1. revert EqM EqG.
    induction D1; intros EqM EqG; subst; try discriminate.
    + apply* sub_var_trans.
    + inverts EqM. apply_fresh sub_prod as y; auto.
      * apply (IHn A) with (B := trm_star); auto. lia.
      * apply H2; auto. rewrite size_open_var. lia.
        rewrite <- (concat_empty_r (G & y ~ bind_sub e A')).
        apply sub_narrow with (T := A); auto.
        intros. apply (IHn e) with (B := B1); auto. lia.
        rewrite concat_empty_r. auto.
    + apply* sub_sub.
  - (* castup *)
    clear IHD2_1.
    remember (trm_castup B e1) as M eqn:EqM. remember G as GG eqn:EqG in D1. revert EqM EqG.
    induction D1; intros EqM EqG; subst; try discriminate.
    + apply* sub_var_trans.
    + inverts EqM. forwards Eq: reduct_det H H0. subst. apply* sub_castup.
      apply IHD2_2; auto. lia.
    + apply* sub_sub.
  - (* castdn *)
    clear IHD2_1.
    remember (trm_castdn e1) as M eqn:EqM. remember G as GG eqn:EqG in D1. revert EqM EqG.
    induction D1; intros EqM EqG; subst; try discriminate.
    + apply* sub_var_trans.
    + inverts EqM. apply* sub_castdn. apply IHD2_2; auto. lia.
    + apply* sub_sub.
  - apply* IHD2_1.
Qed.

Lemma sub_trans_gen : forall G e1 e2 e3 A B,
  sub G e1 e2 A -> sub G e2 e3 B -> sub G e1 e3 A.
Proof. intros. apply* (@GT_gen (S (trm_size e2)) e2). Qed.

(* ---- B4 ---- *)

Ltac fvsplit := simpl in *; repeat rewrite notin_union in *; intuition auto.

Lemma sub_fv_mut :
  (forall G e1 e2 A, sub G e1 e2 A ->
     (forall y, y # G -> y \notin fv e1 /\ y \notin fv e2 /\ y \notin fv A) /\ envfv G) /\
  (forall G, wf G -> envfv G).
Proof.
  apply sub_wf_mut; unfold envfv in *; intros.
  - split. intros; simpl; auto. eapply H.
  - split. 2: eapply H. intros y Fy. simpl.
    assert (y \notin \{x5}). rewrite notin_singleton. intro; subst. applys binds_fresh_inv b Fy.
    forwards [? ?]: H x5 e A y; auto.
  - destruct H as [Ha Hb]. split. 2: eapply Hb. intros y Fy.
    forwards [? [? ?]]: Ha y Fy. simpl.
    assert (y \notin \{x5}). rewrite notin_singleton. intro; subst. applys binds_fresh_inv b Fy.
    auto.
  - destruct H as [Ha Hb]. split. 2: eapply Hb. intros y Fy. forwards: Ha y Fy. fvsplit.
  - destruct H as [Ha Hb]. split. 2: eapply Hb. intros y Fy. forwards: Ha y Fy. fvsplit.
  - destruct H as [Ha Hb]. destruct H0 as [Hc _]. split. 2: eapply Hb. intros y Fy.
    forwards: Ha y Fy. forwards: Hc y Fy.
    pick_fresh z. forwards~ [He _]: H1 z. forwards~ [Hg _]: H2 z.
    forwards [? [? ?]]: He y. auto. forwards [? _]: Hg y. auto.
    simpl. repeat rewrite notin_union. intuition auto; eapply notin_fv_open_inv; eauto.
  - destruct H as [Ha Hb]. destruct H0 as [Hc _]. split. 2: eapply Hb. intros y Fy.
    forwards [? [? Hp]]: Ha y Fy. forwards [? [? ?]]: Hc y Fy. simpl in Hp.
    repeat rewrite notin_union in Hp. simpl. repeat rewrite notin_union.
    splits; try tauto. apply~ notin_fv_open. tauto.
  - destruct H as [Ha Hb]. destruct H0 as [Hc _]. destruct H1 as [Hd _]. split. 2: eapply Hb.
    intros y Fy. forwards: Ha y Fy. forwards: Hc y Fy. forwards: Hd y Fy.
    pick_fresh z. forwards~ [He _]: H2 z. forwards~ [Hg _]: H3 z.
    forwards [? _]: He y. auto. forwards [? [? _]]: Hg y. auto.
    simpl. repeat rewrite notin_union. intuition auto; eapply notin_fv_open_inv; eauto.
  - destruct H as [Ha Hb]. destruct H0 as [Hc _]. split. 2: eapply Hb. intros y Fy.
    forwards: Ha y Fy. forwards: Hc y Fy. fvsplit.
  - destruct H as [Ha Hb]. destruct H0 as [Hc _]. split. 2: eapply Hb. intros y Fy.
    forwards: Ha y Fy. forwards: Hc y Fy. fvsplit.
  - destruct H as [Ha Hb]. destruct H0 as [Hc _]. split. 2: eapply Hb. intros y Fy.
    forwards: Ha y Fy. forwards: Hc y Fy. fvsplit.
  - intros. false. apply* binds_empty_inv.
  - destruct (fresh_push_inv H2).
    destruct H as [Ha Hb]. destruct H0 as [Hc _].
    destruct (binds_push_inv H1) as [[? E]|[? B1]].
    + inverts E. forwards [? [? ?]]: Ha y. auto. auto.
    + eapply Hb; eauto.
Qed.

Lemma wf_fv : forall G x e A y, wf G -> binds x (bind_sub e A) G -> y # G ->
  y \notin fv e /\ y \notin fv A.
Proof. introv W. apply (proj2 sub_fv_mut _ W). Qed.

Lemma sub_fv : forall G e1 e2 A y, sub G e1 e2 A -> y # G ->
  y \notin fv e1 /\ y \notin fv e2 /\ y \notin fv A.
Proof. introv H. apply (proj1 (proj1 sub_fv_mut _ _ _ _ H)). Qed.

(* ---- B5 ---- *)

Lemma sub_lc : forall G e1 e2 A, sub G e1 e2 A -> lc_trm e1 /\ lc_trm e2 /\ lc_trm A.
Proof.
  intros. destruct (sub_to_bidir H) as [_ [e1' [e2' [T1 [T2 [E1 E2]]]]]].
  splits. rewrite <- E1. apply remove_lc. apply* dtyping_lc.
  rewrite <- E2. apply remove_lc. apply* dtyping_lc. apply* dtyping_lc_ty.
Qed.

Lemma wf_push_inv : forall G x b, wf (G & x ~ b) ->
  x # G /\ exists e A, b = bind_sub e A /\ sub G e e A /\ sub G A A trm_star.
Proof.
  introv H. inverts H as.
  - intros E. false. apply* empty_push_inv.
  - introv S1 S2 Fr E. destruct (eq_push_inv E) as [? [? ?]]. subst. split~. eauto 6.
Qed.

Section USubst.
Context (G1 : env) (z : var) (e3 B a : trm).
Context (Ha : sub G1 a e3 B) (Wz : wf (G1 & z ~ bind_sub e3 B)).

Lemma usubst_facts : z # G1 /\ z \notin fv e3 /\ z \notin fv B /\
  (forall y e A, binds y (bind_sub e A) G1 -> z \notin fv e /\ z \notin fv A).
Proof.
  destruct (wf_push_inv Wz) as [Fr [e [A [Eq [S1 S2]]]]]. inverts Eq.
  forwards [? _]: sub_fv z S1; auto. forwards [? _]: sub_fv z S2; auto.
  splits; auto. intros y e0 A0 Hb. apply (wf_fv (sub_wf S1) Hb Fr).
Qed.

Ltac fold_env z a :=
  match goal with |- context [?G0 & ?y ~ bind_sub (subst z a ?p) (subst z a ?q)] =>
    replace (bind_sub (subst z a p) (subst z a q)) with (subst_bind z a (bind_sub p q)) by reflexivity;
    rewrite <- concat_assoc, <- map_push end.

Lemma sub_subst_mut :
  (forall G t1 t2 T, sub G t1 t2 T -> forall G2, G = G1 & z ~ bind_sub e3 B & G2 ->
     sub (G1 & map (subst_bind z a) G2) (subst z a t1) (subst z a t2) (subst z a T)) /\
  (forall G, wf G -> forall G2, G = G1 & z ~ bind_sub e3 B & G2 ->
     wf (G1 & map (subst_bind z a) G2)).
Proof.
  destruct usubst_facts as [Fz [Fe3 [FB FG1]]].
  destruct (sub_lc Ha) as [La _].
  apply sub_wf_mut; intros; subst; simpl.
  - apply sub_ax. apply~ H.
  - (* var_refl *)
    forwards W: H G2. auto. forwards Ok: wf_ok w. case_var.
    + forwards~ Eq: binds_middle_eq_inv b. inverts Eq. rewrite~ subst_fresh.
      apply~ sub_weaken_r. apply* sub_refl_l.
    + destruct (binds_subst_env (subst_bind z a) b C Ok) as [B1|[B1 B2]].
      * simpl in B1. apply* sub_var_refl.
      * rewrite subst_fresh. apply* sub_var_refl. apply (proj2 (FG1 _ _ _ B2)).
  - (* var_trans *)
    forwards Ok: sub_ok s. forwards IH: H G2. auto. forwards W: sub_wf IH. case_var.
    + forwards~ Eq: binds_middle_eq_inv b. inverts Eq.
      rewrite (@subst_fresh z e3 a Fe3) in IH. rewrite (@subst_fresh z B a FB) in *.
      apply sub_trans_gen with e3 B; auto. apply~ sub_weaken_r.
    + destruct (binds_subst_env (subst_bind z a) b C Ok) as [B1|[B1 B2]].
      * simpl in B1. apply* sub_var_trans.
      * destruct (FG1 _ _ _ B2). rewrite (@subst_fresh z e1 a) in IH; auto.
        rewrite (@subst_fresh z A a) in *; auto. apply* sub_var_trans.
  - apply sub_top. apply~ H.
  - apply sub_top_refl. apply~ H.
  - (* abs *)
    apply_fresh sub_abs as y; auto.
    + rewrite 3 subst_open_var; auto. fold_env z a.
      apply H1; auto. rewrite~ concat_assoc.
    + rewrite subst_open_var; auto. fold_env z a.
      apply H2; auto. rewrite~ concat_assoc.
  - (* app *)
    rewrite~ subst_open. apply* sub_app.
  - (* prod *)
    apply_fresh sub_prod as y; auto.
    + rewrite subst_open_var; auto. fold_env z a.
      apply H2; auto. rewrite~ concat_assoc.
    + rewrite 2 subst_open_var; auto. fold_env z a.
      apply H3; auto. rewrite~ concat_assoc.
  - apply* sub_castup. apply~ reduct_subst.
  - apply* sub_castdn. apply~ reduct_subst.
  - apply* sub_sub.
  - false. apply* empty_middle_inv.
  - destruct (env_middle_push_inv H1) as [[? [? [? ?]]]|[G2' [? ?]]]; subst.
    + rewrite map_empty, concat_empty_r. apply* sub_wf.
    + rewrite map_push, concat_assoc. simpl. apply~ wf_cons.
Qed.

End USubst.

Lemma sub_subst : forall G1 z e3 B a G2 t1 t2 T,
  sub G1 a e3 B -> wf (G1 & z ~ bind_sub e3 B) ->
  sub (G1 & z ~ bind_sub e3 B & G2) t1 t2 T ->
  sub (G1 & map (subst_bind z a) G2) (subst z a t1) (subst z a t2) (subst z a T).
Proof. intros. apply* (proj1 (sub_subst_mut H H0)). Qed.

(* ---- B6 ---- *)

Lemma sub_prod_inv : forall G P X T, sub G P X T -> forall e A B, P = trm_prod e A B ->
  sub G A A trm_star /\ sub G e e A /\ exists L, forall x, x \notin L ->
    sub (G & x ~ bind_sub e A) (B ^ x) (B ^ x) trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate; eauto.
  inverts EqP. splits~. apply* sub_sub. eauto.
Qed.

Lemma wf_binds_reg : forall G x e A, wf G -> binds x (bind_sub e A) G ->
  sub G A A trm_star /\ sub G e e A.
Proof.
  intros G. induction G using env_ind; introv W B.
  - false. apply* binds_empty_inv.
  - destruct (wf_push_inv W) as [Fr [e0 [A0 [Eq [S1 S2]]]]]. subst.
    destruct (binds_push_inv B) as [[? E]|[? B1]].
    + inverts E. split; apply~ sub_weaken_r.
    + destruct (IHG _ _ _ (sub_wf S1) B1). split; apply~ sub_weaken_r.
Qed.

Lemma sub_regular : forall G e1 e2 A, sub G e1 e2 A ->
  sub G A A trm_star /\ sub G e2 e2 A.
Proof.
  introv H. induction H.
  - auto.
  - destruct (wf_binds_reg H H0). split~. apply* sub_var_refl.
  - auto.
  - destruct IHsub. split~.
  - split~.
  - split.
    + apply_fresh sub_prod as x; auto.
    + apply_fresh sub_abs as x; auto. apply* H2.
  - destruct IHsub1 as [P1 P2]. split.
    + destruct (sub_prod_inv P1 eq_refl) as [_ [_ [L HL]]].
      pick_fresh x. forwards Hx: HL x. auto.
      forwards W: sub_wf Hx.
      rewrite <- (concat_empty_r (G & x ~ _)) in Hx.
      forwards S: sub_subst H0 W Hx.
      rewrite map_empty, concat_empty_r in S. simpl in S.
      rewrite <- subst_intro in S; auto. exact (proj1 (sub_lc H0)).
    + apply* sub_app.
  - split. apply sub_ax. eauto. apply_fresh sub_prod as x; auto.
    all: try (apply sub_refl_l with A; exact H); try (edestruct H5 as [_ Hb]; [ | exact Hb]; auto).
  - destruct IHsub2. split~. apply* sub_castup.
  - destruct IHsub2. split~. apply* sub_castdn.
  - destruct IHsub1. destruct IHsub2. split~. apply* sub_sub.
Qed.

(* ---- B7 ---- *)

Lemma sub_erased : forall G e1 e2 A, sub G e1 e2 A -> [#e1#] = e1 /\ [#e2#] = e2 /\ [#A#] = A.
Proof.
  intros. destruct (sub_to_bidir H) as [_ [e1' [e2' [T1 [T2 [E1 E2]]]]]].
  subst. splits; try apply remove_idem. apply* inf_erased.
Qed.

Lemma sub_ty_trans : forall G T0 A0 A, sub G T0 A0 trm_star -> sub G A0 A trm_star ->
  sub G T0 A trm_star.
Proof. intros. apply* sub_trans_gen. Qed.

Lemma inv_var : forall G P X A, sub G P X A -> forall x, P = trm_var_f x ->
  exists e T, binds x (bind_sub e T) G /\ sub G T A trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate.
  - inverts EqP. exists e A. split~. eapply proj1. apply* wf_binds_reg.
  - inverts EqP. exists e1 A. split~. eapply proj1. apply* sub_regular.
  - auto.
  - destruct (IHsub1 _ EqP) as [e' [T [? ?]]]. exists e' T. split~. apply sub_ty_trans with A; auto.
Qed.

Lemma inv_abs : forall G P X A, sub G P X A -> forall e T b, P = trm_abs e T b ->
  exists L Bb, sub G e e T /\ sub G T T trm_star /\
    (forall x, x \notin L -> sub (G & x ~ bind_sub e T) (b ^ x) (b ^ x) (Bb ^ x)) /\
    sub G (trm_prod e T Bb) A trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate.
  - auto.
  - inverts EqP. exists L B. splits~.
    + intros. apply* sub_refl_l.
    + apply sub_regular with (e1 := trm_abs e T b) (e2 := trm_abs e T e2').
      apply_fresh* sub_abs as y.
  - destruct (IHsub1 _ _ _ EqP) as [L [Bb [? [? [? ?]]]]]. exists L Bb. splits~. apply sub_ty_trans with A; auto.
Qed.

Lemma inv_app : forall G P X A, sub G P X A -> forall f a, P = trm_app f a ->
  exists q Bq Cq, sub G f f (trm_prod q Bq Cq) /\ sub G a q Bq /\ sub G (Cq ^^ a) A trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate.
  - auto.
  - inverts EqP. exists e3 B C. splits~. apply* sub_refl_l.
    eapply proj1. apply sub_regular with (e1 := trm_app f a) (e2 := trm_app e2 a). apply* sub_app.
  - destruct (IHsub1 _ _ EqP) as [q [Bq [Cq [? [? ?]]]]]. exists q Bq Cq. splits~. apply sub_ty_trans with A; auto.
Qed.

Lemma inv_prod_ty : forall G P X A, sub G P X A -> forall e T U, P = trm_prod e T U ->
  sub G trm_star A trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate.
  - eapply IHsub; eauto.
  - apply sub_ax. eauto.
  - apply sub_ty_trans with A. eapply IHsub1; eauto. auto.
Qed.

Lemma inv_castup : forall G P X A, sub G P X A -> forall S b, P = trm_castup S b ->
  exists R, sub G b b R /\ reduct S R /\ sub G S S trm_star /\ sub G S A trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate.
  - auto.
  - inverts EqP. exists A. splits~. apply* sub_refl_l.
  - destruct (IHsub1 _ _ EqP) as [R [? [? [? ?]]]]. exists R. splits~. apply sub_ty_trans with A; auto.
Qed.

Lemma inv_castdn : forall G P X A, sub G P X A -> forall b, P = trm_castdn b ->
  exists R S, sub G b b R /\ reduct R S /\ sub G S S trm_star /\ sub G S A trm_star.
Proof.
  introv H. induction H; introv EqP; try discriminate.
  - auto.
  - inverts EqP. exists A B. splits~. apply* sub_refl_l.
  - destruct (IHsub1 _ EqP) as [R [S [? [? [? ?]]]]]. exists R S. splits~. apply sub_ty_trans with A; auto.
Qed.

(* ---- B8 ---- *)

Lemma dsub_to_sub : forall G t1 t2, dsub G t1 t2 -> forall T1 T2,
  sub G t1 t1 T1 -> sub G t2 t2 T2 -> sub G t1 t2 T1.
Proof.
  introv H. induction H; intros T1 T2 S1 S2.
  - exact S1.
  - exact S1.
  - (* var_trans *)
    destruct (inv_var S1 eq_refl) as [e' [T [B Hs]]].
    forwards Eq: binds_functional H B. inverts Eq.
    apply sub_sub with T; auto. apply sub_var_trans with (e1 := e') (A := T); auto.
    apply IHdsub with T2; auto. apply (proj2 (wf_binds_reg (sub_wf S1) B)).
  - apply sub_top. exact S1.
  - (* lam *)
    destruct (inv_abs S1 eq_refl) as [L1 [Bb [He [HA [Hb Hp]]]]].
    destruct (inv_abs S2 eq_refl) as [L2 [Bb2 [_ [_ [Hb2 _]]]]].
    destruct (sub_erased He) as [Ee _]. destruct (sub_erased HA) as [EA _].
    rewrite Ee, EA in H1.
    apply sub_sub with (trm_prod e3 A Bb); auto. apply_fresh sub_abs as x; auto.
    + apply H1 with (T2 := Bb2 ^ x); auto.
    + eapply proj1. apply sub_regular with (e1 := e1 ^ x) (e2 := e1 ^ x). auto.
  - (* app *)
    destruct (inv_app S1 eq_refl) as [q [Bq [Cq [Hf [Ha Hc]]]]].
    destruct (inv_app S2 eq_refl) as [q' [Bq' [Cq' [Hf' _]]]].
    apply sub_sub with (Cq ^^ A); auto. apply sub_app with (e3 := q) (B := Bq); auto.
    apply IHdsub with (T2 := trm_prod q' Bq' Cq'); auto.
  - (* pi *)
    destruct (sub_prod_inv S1 eq_refl) as [HA [He [L1 HB]]].
    destruct (sub_prod_inv S2 eq_refl) as [HC [HeC [L2 HD]]].
    forwards Hs: (@inv_prod_ty _ _ _ _ S1 e A B eq_refl).
    destruct (sub_erased HeC) as [Ee [_ EC]].
    rewrite Ee, EC in H1.
    forwards HCA: IHdsub HC HA.
    apply sub_sub with trm_star; auto. apply_fresh sub_prod as x; auto.
    apply H1 with (T2 := trm_star); auto.
    rewrite <- (concat_empty_r (G & x ~ bind_sub e C)).
    apply sub_narrow with (T := A); auto.
    + intros. apply* sub_trans_gen.
    + rewrite concat_empty_r. auto.
  - (* castup *)
    destruct (inv_castup S1 eq_refl) as [R [Hb [Hr [HS Hs]]]].
    destruct (inv_castup S2 eq_refl) as [R' [Hb' [Hr' _]]].
    forwards Eq: reduct_det Hr Hr'. subst R'.
    apply sub_sub with A; auto. apply sub_castup with R; auto.
    apply IHdsub with R; auto.
  - (* castdn *)
    destruct (inv_castdn S1 eq_refl) as [R [S [Hb [Hr [HS Hs]]]]].
    destruct (inv_castdn S2 eq_refl) as [R' [S' [Hb' _]]].
    apply sub_sub with S; auto. apply sub_castdn with R; auto.
    apply IHdsub with R'; auto.
Qed.

(* ---- B9 ---- *)

Lemma bidir_sound_mut :
  (forall d G e A, dtyping d G e A -> sub G [#e#] [#e#] [#A#]) /\
  (forall G, dwf G -> wf G).
Proof.
  apply dtyping_dwf_mut; intros; simpl.
  - apply~ sub_ax.
  - destruct (dwf_erased d b) as [_ EA]. rewrite EA. apply* sub_var_refl.
  - apply~ sub_top_refl.
  - (* lam *)
    rewrite remove_idem in H. rewrite 2 remove_idem.
    apply_fresh sub_abs as x; auto.
    + rewrite <- remove_open_var. rewrite <- remove_open_var. apply~ H1.
    + rewrite <- remove_open_var. eapply proj1. apply sub_regular with (e1 := [#e2 ^ x#]) (e2 := [#e2 ^ x#]).
      apply~ H1.
  - (* app *)
    forwards Ef: inf_erased d1. simpl in Ef. injection Ef. intros EC EB Ee3.
    simpl in H0. rewrite EC, EB, Ee3 in H0. rewrite EB in H.
    rewrite remove_open, remove_idem, EC.
    apply sub_app with (e3 := e3) (B := B); auto.
    destruct (sub_prod_inv (proj1 (sub_regular H0)) eq_refl) as [_ [He3 _]].
    apply dsub_to_sub with (T2 := B); auto.
  - (* pi *)
    rewrite remove_idem in H.
    apply_fresh sub_prod as x; auto.
    + rewrite <- remove_open_var. apply~ H1.
    + rewrite <- remove_open_var. apply~ H1.
  - (* castup *)
    rewrite remove_idem. apply sub_castup with [#A#]; auto.
  - (* castdn *)
    apply sub_castdn with [#A#]; auto.
  - (* anno *)
    rewrite remove_idem. auto.
  - (* sub *)
    apply sub_sub with [#A#]; auto.
    rewrite (inf_erased d). rewrite (inf_erased d) in H.
    apply dsub_to_sub with (T2 := trm_star); auto.
    eapply proj1. apply* sub_regular.
  - auto.
  - auto.
  - apply~ wf_cons. rewrite remove_idem in H. auto.
Qed.

(* ---- B10 ---- *)

Lemma enverased_push : forall G x e A, enverased G -> enverased (G & x ~ bind_sub [#e#] [#A#]).
Proof.
  unfold enverased. intros. destruct (binds_push_inv H0) as [[? E]|[? ?]].
  inverts E. split; apply remove_idem. eauto.
Qed.

Lemma dsub_erase : forall G e1 e2, dsub G e1 e2 -> enverased G -> dsub G [#e1#] [#e2#].
Proof.
  introv H. induction H; intros EG; simpl; eauto.
  - destruct (EG _ _ _ H) as [E _]. apply dsub_var_trans with (e1 := e1) (A := A); auto.
    rewrite <- E. auto.
  - apply~ dsub_top. apply~ remove_lc.
  - apply_fresh dsub_lam as x; auto. rewrite 2 remove_idem.
    rewrite <- 2 remove_open_var. apply~ H1. apply~ enverased_push.
  - apply~ dsub_app. apply~ remove_lc.
  - apply_fresh dsub_pi as x; auto. rewrite 2 remove_idem.
    rewrite <- 2 remove_open_var. apply~ H1. apply~ enverased_push.
  - apply~ dsub_castup. apply~ remove_lc.
Qed.

Lemma dwf_env_erase : forall G, dwf G -> {#G#} = G.
Proof.
  intros G. induction G using env_ind; intros W.
  - apply map_empty.
  - destruct (dwf_push_inv W) as [_ [e [A [Eq [T1 _]]]]]. subst.
    rewrite map_push. simpl. rewrite 2 remove_idem. rewrite~ IHG. apply* dtyping_dwf.
Qed.

Theorem bidir_to_sub : forall G d e1 e2 A,
  dtyping d G e1 A ->
  dtyping d G e2 A ->
  dsub G e1 e2 ->
  sub {#G#} [#e1#] [#e2#] [#A#].
Proof.
  intros. rewrite dwf_env_erase; [ | apply* dtyping_dwf].
  apply dsub_to_sub with (T2 := [#A#]).
  apply~ dsub_erase. intros x e T B. apply (dwf_erased (dtyping_dwf H) B).
  apply* (proj1 bidir_sound_mut).
  apply* (proj1 bidir_sound_mut).
Qed.

