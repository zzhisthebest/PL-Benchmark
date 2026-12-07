From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.syntax.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

Import syntax.notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Module Infra.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

(** * Locally nameless infrastructure *)

Fixpoint fv (e : expr) : aset :=
  match e with
  | EFVar x => {[x]}
  | EPi _ τ1 τ2 | EProd τ1 τ2 | ESum _ τ1 τ2 => fv τ1 ∪ fv τ2
  | EAbs _ τ e => fv τ ∪ fv e
  | EApp e1 e2 | ELet e1 e2 | EPair e1 e2 => fv e1 ∪ fv e2
  | EIte _ e0 e1 e2 | ECase _ e0 e1 e2 | EMux e0 e1 e2 => fv e0 ∪ fv e1 ∪ fv e2
  | EProj _ e | EFold _ e | EUnfold _ e | ESec e | ETape e => fv e
  | EInj _ _ τ e => fv τ ∪ fv e
  | _ => ∅
  end.

Fixpoint subst (x : atom) (s : expr) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then s else e
  | EPi l τ1 τ2 => EPi l (subst x s τ1) (subst x s τ2)
  | EAbs l τ e => EAbs l (subst x s τ) (subst x s e)
  | EApp e1 e2 => EApp (subst x s e1) (subst x s e2)
  | ELet e1 e2 => ELet (subst x s e1) (subst x s e2)
  | ECase l e0 e1 e2 => ECase l (subst x s e0) (subst x s e1) (subst x s e2)
  | ESec e => ESec (subst x s e)
  | EIte l e0 e1 e2 => EIte l (subst x s e0) (subst x s e1) (subst x s e2)
  | EProd τ1 τ2 => EProd (subst x s τ1) (subst x s τ2)
  | EPair e1 e2 => EPair (subst x s e1) (subst x s e2)
  | EProj b e => EProj b (subst x s e)
  | ESum l τ1 τ2 => ESum l (subst x s τ1) (subst x s τ2)
  | EInj l b τ e => EInj l b (subst x s τ) (subst x s e)
  | EFold X e => EFold X (subst x s e)
  | EUnfold X e => EUnfold X (subst x s e)
  | ETape e => ETape (subst x s e)
  | EMux e0 e1 e2 => EMux (subst x s e0) (subst x s e1) (subst x s e2)
  | _ => e
  end.

Fixpoint close_ (k : nat) (x : atom) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then EBVar k else e
  | EPi l τ1 τ2 => EPi l (close_ k x τ1) (close_ (S k) x τ2)
  | EAbs l τ e => EAbs l (close_ k x τ) (close_ (S k) x e)
  | EApp e1 e2 => EApp (close_ k x e1) (close_ k x e2)
  | ELet e1 e2 => ELet (close_ k x e1) (close_ (S k) x e2)
  | ECase l e0 e1 e2 => ECase l (close_ k x e0) (close_ (S k) x e1) (close_ (S k) x e2)
  | ESec e => ESec (close_ k x e)
  | EIte l e0 e1 e2 => EIte l (close_ k x e0) (close_ k x e1) (close_ k x e2)
  | EProd τ1 τ2 => EProd (close_ k x τ1) (close_ k x τ2)
  | EPair e1 e2 => EPair (close_ k x e1) (close_ k x e2)
  | EProj b e => EProj b (close_ k x e)
  | ESum l τ1 τ2 => ESum l (close_ k x τ1) (close_ k x τ2)
  | EInj l b τ e => EInj l b (close_ k x τ) (close_ k x e)
  | EFold X e => EFold X (close_ k x e)
  | EUnfold X e => EUnfold X (close_ k x e)
  | ETape e => ETape (close_ k x e)
  | EMux e0 e1 e2 => EMux (close_ k x e0) (close_ k x e1) (close_ k x e2)
  | _ => e
  end.

Fixpoint lc_at (k : nat) (e : expr) : Prop :=
  match e with
  | EBVar n => n < k
  | EPi l τ1 τ2 => lc_at k τ1 /\ lc_at (S k) τ2
  | EAbs l τ e => lc_at k τ /\ lc_at (S k) e
  | EApp e1 e2 => lc_at k e1 /\ lc_at k e2
  | ELet e1 e2 => lc_at k e1 /\ lc_at (S k) e2
  | ECase l e0 e1 e2 => lc_at k e0 /\ lc_at (S k) e1 /\ lc_at (S k) e2
  | ESec e => lc_at k e
  | EIte l e0 e1 e2 => lc_at k e0 /\ lc_at k e1 /\ lc_at k e2
  | EProd τ1 τ2 => lc_at k τ1 /\ lc_at k τ2
  | EPair e1 e2 => lc_at k e1 /\ lc_at k e2
  | EProj b e => lc_at k e
  | ESum l τ1 τ2 => lc_at k τ1 /\ lc_at k τ2
  | EInj l b τ e => lc_at k τ /\ lc_at k e
  | EFold X e => lc_at k e
  | EUnfold X e => lc_at k e
  | ETape e => lc_at k e
  | EMux e0 e1 e2 => lc_at k e0 /\ lc_at k e1 /\ lc_at k e2
  | EBoxedInj b ω v => otval ω /\ oval v
  | _ => True
  end.

Fixpoint size (e : expr) : nat :=
  match e with
  | EPi _ τ1 τ2 | EProd τ1 τ2 | ESum _ τ1 τ2 => S (size τ1 + size τ2)
  | EAbs _ τ e => S (size τ + size e)
  | EApp e1 e2 | ELet e1 e2 | EPair e1 e2 => S (size e1 + size e2)
  | EIte _ e0 e1 e2 | ECase _ e0 e1 e2 | EMux e0 e1 e2 => S (size e0 + size e1 + size e2)
  | EProj _ e | EFold _ e | EUnfold _ e | ESec e | ETape e => S (size e)
  | EInj _ _ τ e => S (size τ + size e)
  | _ => 1
  end.

(** Gathering atoms *)
Ltac gather_atoms :=
  let rec gather V :=
    match goal with
    | H : aset |- _ =>
        lazymatch V with
        | context [H] => fail
        | _ => gather constr:(H ∪ V)
        end
    | H : atom |- _ =>
        lazymatch V with
        | context [{[H]}] => fail
        | _ => gather constr:({[H]} ∪ V)
        end
    | H : expr |- _ =>
        lazymatch V with
        | context [fv H] => fail
        | _ => gather constr:(fv H ∪ V)
        end
    | H : amap _ |- _ =>
        lazymatch V with
        | context [dom H] => fail
        | _ => gather constr:(dom H ∪ V)
        end
    | _ => V
    end in
  gather (∅ : aset).

Tactic Notation "pick_fresh" ident(x) :=
  let L := gather_atoms in
  let Hx := fresh "Hfresh" in
  destruct (exist_fresh L) as [x Hx].

Tactic Notation "pick_fresh" ident(x) "excluding" constr(L0) :=
  let L := gather_atoms in
  let Hx := fresh "Hfresh" in
  destruct (exist_fresh (L ∪ L0)) as [x Hx].

Ltac inst_cofin :=
  match goal with
  | |- forall y, y ∉ ?L -> _ => is_evar L; let L0 := gather_atoms in unify L L0
  end.

Ltac simpl_open := repeat (simpl in *; try case_decide; simplify_eq; try lia).

(** ** Basic lemmas *)

Lemma open_lc_core e : forall j v i u,
  i <> j -> open_ i u (open_ j v e) = open_ j v e -> open_ i u e = e.
Proof.
  induction e; intros j v i u Hne H; simpl in *;
    repeat (case_decide; simpl in *); simplify_eq; try lia; f_equal; eauto.
Qed.

Lemma open_lc e : lc e -> forall k s, open_ k s e = e.
Proof.
  induction 1; intros; simpl; f_equal; eauto;
    match goal with
    | H : forall x, x ∉ ?L -> forall k s, open_ k s (open ?u ?e) = _ |- open_ (S ?k) ?s ?e = ?e =>
        destruct (exist_fresh L) as [y Hy];
        apply (open_lc_core e 0 (EFVar y) (S k) s); [lia | apply H; auto]
    end.
Qed.

Lemma subst_fresh x s e : x ∉ fv e -> subst x s e = e.
Proof.
  induction e; intros; simpl in *; try case_decide; subst; f_equal; set_solver.
Qed.

Lemma subst_open x s t e k :
  lc s -> subst x s (open_ k t e) = open_ k (subst x s t) (subst x s e).
Proof.
  intros Hs. revert k.
  induction e; intros; simpl; repeat case_decide; subst; simpl;
    try case_decide; try congruence; f_equal; eauto.
  rewrite open_lc; auto.
Qed.

Lemma subst_open_var x y s e k :
  x <> y -> lc s -> subst x s (open_ k (EFVar y) e) = open_ k (EFVar y) (subst x s e).
Proof.
  intros. rewrite subst_open by auto. simpl. case_decide; congruence.
Qed.

Lemma subst_intro x s e k :
  x ∉ fv e -> open_ k s e = subst x s (open_ k (EFVar x) e).
Proof.
  revert k. induction e; intros; simpl in *; repeat case_decide; simpl;
    try case_decide; subst; try congruence; try set_solver;
    f_equal; (apply IHe || apply IHe1 || apply IHe2 || apply IHe3); set_solver.
Qed.

Lemma subst_lc x s e : lc e -> lc s -> lc (subst x s e).
Proof.
  induction 1; intros Hs; simpl; try (case_decide; first [assumption|apply LCFVar]).
  all: try (econstructor; eauto; fail).
  all: econstructor; eauto; try inst_cofin; intros y Hy; unfold open in *;
    rewrite <- subst_open_var by (set_solver || auto);
    match goal with H : forall _, _ -> lc _ -> _ |- _ => apply H; [set_solver|auto] end.
Qed.

Lemma lc_open L e s :
  (forall x, x ∉ L -> lc (open (EFVar x) e)) -> lc s -> lc (open s e).
Proof.
  intros H Hs. destruct (exist_fresh (L ∪ fv e)) as [x Hx].
  unfold open. rewrite (subst_intro x) by set_solver.
  apply subst_lc; auto. apply H. set_solver.
Qed.

Lemma fv_open_upper e s k : fv (open_ k s e) ⊆ fv e ∪ fv s.
Proof. revert k; induction e; intros; simpl; try case_decide; simpl; set_solver. Qed.

Lemma fv_open_lower e s k : fv e ⊆ fv (open_ k s e).
Proof. revert k; induction e; intros; simpl; try case_decide; simpl; set_solver. Qed.

Lemma fv_subst x s e : fv (subst x s e) ⊆ (fv e ∖ {[x]}) ∪ fv s.
Proof. induction e; simpl; try case_decide; simpl; set_solver. Qed.

Lemma fv_subst_lower x s e : fv e ∖ {[x]} ⊆ fv (subst x s e).
Proof. induction e; simpl; try case_decide; simpl; set_solver. Qed.

Lemma size_open_var e x k : size (open_ k (EFVar x) e) = size e.
Proof. revert k; induction e; intros; simpl; try case_decide; simpl; auto. Qed.

Lemma open_swap e : forall i j s u,
  i <> j -> lc s -> lc u -> open_ i s (open_ j u e) = open_ j u (open_ i s e).
Proof.
  induction e; intros i j s u Hne Hs Hu; simpl;
    repeat (case_decide; simpl); subst; try congruence;
    try (rewrite open_lc by auto; reflexivity);
    f_equal; auto.
Qed.

Lemma lc_open_swap_aux t : lc t -> forall s e k, t = open_ k s e -> lc s ->
  forall u, lc u -> lc (open_ k u e).
Proof.
  induction 1; intros s0 ee k Heq Hs u Hu;
    destruct ee; simpl in Heq; repeat (case_decide; simpl in *); simplify_eq; simpl;
    repeat (case_decide; simpl in *); simplify_eq; auto; try lia.
  all: try (econstructor; eauto; fail).
  all: econstructor; try inst_cofin;
    match goal with
    | |- forall y, y ∉ _ -> _ =>
      intros y Hy; unfold open in *;
      rewrite open_swap by (auto || constructor);
      match goal with
      | H : forall x, x ∉ ?L -> forall s e k, _ = _ -> _ |- lc (open_ ?k2 _ ?e2) =>
          apply (H y ltac:(set_solver) s0 e2 k2);
          [rewrite open_swap by (auto || constructor); reflexivity | auto | auto]
      end
    | H : forall s e k, _ = open_ k s e -> _ |- lc (open_ _ _ _) =>
        eapply H; [reflexivity | eauto | eauto]
    end.
Qed.

Lemma lc_open_swap s e k u : lc s -> lc (open_ k s e) -> lc u -> lc (open_ k u e).
Proof. intros Hs H Hu. eapply (lc_open_swap_aux _ H s e k); auto. Qed.

Lemma lc_body s e : lc s -> lc (open s e) -> forall u, lc u -> lc (open u e).
Proof. intros Hs H u Hu. unfold open in *. eapply (lc_open_swap s); eauto. Qed.

(** lc_at and closing *)

Lemma lc_at_open_rev e : forall k s, lc_at k (open_ k s e) -> lc_at (S k) e.
Proof.
  induction e; intros kk s H; simpl in *; try case_decide; simpl in *;
    intuition eauto; lia.
Qed.

Lemma lc_lc_at e : lc e -> lc_at 0 e.
Proof.
  induction 1; simpl; intuition eauto;
    match goal with
    | H : forall x, x ∉ ?L -> lc_at 0 (open _ ?e) |- lc_at 1 ?e =>
        destruct (exist_fresh L) as [y Hy]; eapply lc_at_open_rev; apply (H y Hy)
    end.
Qed.

Lemma open_close_at e : forall k x, lc_at k e -> open_ k (EFVar x) (close_ k x e) = e.
Proof.
  induction e; intros kk y H; simpl in *; repeat (case_decide; simpl in *);
    subst; try lia; try reflexivity; f_equal; intuition eauto.
Qed.

Lemma open_close e x : lc e -> open (EFVar x) (close_ 0 x e) = e.
Proof. intros. apply open_close_at. apply lc_lc_at. auto. Qed.

Lemma fv_close e x k : fv (close_ k x e) ⊆ fv e ∖ {[x]}.
Proof. revert k; induction e; intros; simpl; try case_decide; simpl; set_solver. Qed.

Lemma close_open_var e x y : lc e ->
  open (EFVar y) (close_ 0 x e) = subst x (EFVar y) e.
Proof.
  intros. unfold open. rewrite (subst_intro x) by (pose proof (fv_close e x 0) as Hc; set_solver).
  f_equal. apply open_close. auto.
Qed.

(** Values *)

Lemma otval_lc ω : otval ω -> lc ω.
Proof. induction 1; constructor; auto. Qed.

Lemma otval_fv ω : otval ω -> fv ω = ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma oval_lc v : oval v -> lc v.
Proof. induction 1; constructor; auto. Qed.

Lemma oval_fv v : oval v -> fv v = ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma ovalty_oval v ω : ovalty v ω -> oval v /\ otval ω.
Proof.
  induction 1; try solve [intuition (try constructor; auto)].
  destruct IHovalty. split; [constructor|]; try constructor; destruct b; auto.
Qed.

Lemma woval_lc v : woval v -> lc v.
Proof. induction 1; constructor; auto; constructor. Qed.

Lemma woval_fv v : woval v -> fv v = ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma subst_closed x s e : fv e = ∅ -> subst x s e = e.
Proof. intros. apply subst_fresh. set_solver. Qed.

Lemma open_closed_lc k s e : lc e -> open_ k s e = e.
Proof. intros. apply open_lc. auto. Qed.
End Infra.
Import Infra.

Module Pared.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

#[export] Hint Constructors lc : core.
#[export] Hint Resolve otval_lc oval_lc woval_lc : core.

Lemma lc_ite b (a c : expr) : lc a -> lc c -> lc (if b then a else c).
Proof. destruct b; auto. Qed.
#[export] Hint Resolve lc_ite : core.

Definition gdef_wf (D : gdef) : Prop :=
  match D with
  | DADT τ => lc τ /\ fv τ = ∅
  | DFun (_, τ) e => lc e /\ fv e = ∅ /\ lc τ /\ fv τ = ∅
  | DOADT τ e => lc τ /\ fv τ = ∅ /\ (forall s, lc s -> lc (open s e)) /\ fv e = ∅
  end.

Definition gctx_wf (Σ : gctx) : Prop :=
  forall X D, Σ !! X = Some D -> gdef_wf D.

Section pared.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Local Notation "a ==> c" := (pared Σ a c).

Lemma gctx_fun X T e : Σ !! X = Some (DFun T e) -> lc e /\ fv e = ∅.
Proof. intros H. apply Hwf in H. destruct T; simpl in *; intuition. Qed.

Lemma gctx_fun_ty X l τ e : Σ !! X = Some (DFun (l, τ) e) -> lc τ /\ fv τ = ∅.
Proof. intros H. apply Hwf in H. simpl in *; intuition. Qed.

Lemma gctx_oadt X τ e : Σ !! X = Some (DOADT τ e) ->
  lc τ /\ fv τ = ∅ /\ (forall s, lc s -> lc (open s e)) /\ fv e = ∅.
Proof. intros H. apply Hwf in H. simpl in *; intuition. Qed.

Lemma gctx_adt X τ : Σ !! X = Some (DADT τ) -> lc τ /\ fv τ = ∅.
Proof. intros H. apply Hwf in H. simpl in *; intuition. Qed.

Ltac lc_cofin :=
  match goal with
  | |- forall y, y ∉ ?L -> _ => intros ?y ?Hy; eauto
  end.

Lemma pared_lc_l e e' : e ==> e' -> lc e.
Proof.
  induction 1; eauto;
    try match goal with
    | H : ovalty _ ?ω1, H' : ovalty _ ?ω2 |- _ =>
        apply ovalty_oval in H; apply ovalty_oval in H'
    end;
    repeat econstructor; intuition eauto.
Qed.

Lemma pared_lc_r e e' : e ==> e' -> lc e'.
Proof.
  induction 1; eauto;
    try match goal with
    | H : ovalty _ ?ω1, H' : ovalty _ ?ω2 |- _ =>
        apply ovalty_oval in H; apply ovalty_oval in H'
    end;
    try solve [repeat econstructor; intuition eauto].
  - eapply lc_open; eauto.
  - eapply gctx_fun; eauto.
  - edestruct gctx_oadt as (?&?&?&?); eauto.
  - eapply lc_open; eauto.
  - eapply lc_ite; eapply lc_open; eauto.
  - econstructor; eauto; apply lc_ite; eapply lc_open; intuition eauto.
Qed.


Ltac rw_open_subst :=
  unfold open in *;
  repeat match goal with
  | |- context [open_ ?k (EFVar ?y) (subst ?x ?s ?e)] =>
      rewrite <- (subst_open_var x y s e k) by (auto || set_solver)
  end.

Lemma pared_refl_subst x s s' e :
  lc e -> s ==> s' -> subst x s e ==> subst x s' e.
Proof.
  intros He Hs.
  assert (lc s) by (eapply pared_lc_l; eauto).
  assert (lc s') by (eapply pared_lc_r; eauto).
  induction He; simpl; try (case_decide; [subst; assumption | apply RRefl; auto]);
    try solve [apply RRefl; eauto];
    econstructor; eauto; try inst_cofin; intros y Hy; rw_open_subst;
    match goal with H : forall _, _ -> _ |- _ => apply H; set_solver end.
Qed.

Lemma subst_ite x s b (a c : expr) :
  subst x s (if b then a else c) = if b then subst x s a else subst x s c.
Proof. destruct b; auto. Qed.

Lemma otval_pared ω e : otval ω -> ω ==> e -> e = ω.
Proof.
  intros H. revert e. induction H; intros e He; inversion He; subst; auto;
    f_equal; auto.
Qed.

Lemma oval_pared v e : oval v -> v ==> e -> e = v.
Proof.
  intros H. revert e. induction H; intros e He; inversion He; subst; auto;
    f_equal; auto.
Qed.

Lemma woval_pared v e : woval v -> v ==> e -> woval e.
Proof.
  intros H. revert e. induction H; intros e He; inversion He; subst; auto;
    try solve [constructor; auto].
  - destruct b; auto.
  - match goal with H : <{ [_] }> ==> _ |- _ => inversion H; subst end;
    constructor; auto.
Qed.

Ltac rw_closed :=
  repeat match goal with
  | H : otval ?ω |- context [subst ?x ?s ?ω] => rewrite (subst_closed x s ω) by (apply otval_fv; auto)
  | H : oval ?ω |- context [subst ?x ?s ?ω] => rewrite (subst_closed x s ω) by (apply oval_fv; auto)
  | H : woval ?ω |- context [subst ?x ?s ?ω] => rewrite (subst_closed x s ω) by (apply woval_fv; auto)
  | H : ovalty ?v ?ω |- context [subst ?x ?s ?v] =>
      rewrite (subst_closed x s v) by (apply oval_fv; apply (ovalty_oval _ _ H))
  | H : ovalty ?v ?ω |- context [subst ?x ?s ?ω] =>
      rewrite (subst_closed x s ω) by (apply otval_fv; apply (ovalty_oval _ _ H))
  end.

Ltac pared_subst_tac :=
  econstructor; eauto using subst_lc; try inst_cofin;
  try (intros ?y ?Hy; rw_open_subst;
       match goal with H : forall _, _ -> subst _ _ _ ==> _ |- _ => apply H; set_solver end).

Lemma pared_subst x s s' e e' :
  e ==> e' -> s ==> s' -> subst x s e ==> subst x s' e'.
Proof.
  intros He Hs.
  assert (lc s) by (eapply pared_lc_l; eauto).
  assert (lc s') by (eapply pared_lc_r; eauto).
  induction He; simpl; rewrite ?subst_ite; unfold open in *; rewrite ?subst_open by auto;
    try solve [apply pared_refl_subst; auto].
  all: rw_closed.
  all: try solve [pared_subst_tac].
  - edestruct gctx_fun as [? Hfv]; eauto. rewrite subst_closed by auto. econstructor; eauto.
  - edestruct gctx_oadt as (?&Hfv&?&?); eauto. rewrite (subst_closed _ _ τ) by auto.
    econstructor; eauto.
  - pose proof (woval_pared _ _ H1 He1) as W1.
    pose proof (woval_pared _ _ H2 He2) as W2.
    rw_closed. econstructor; eauto.
Qed.


Lemma pared_open L e e' s s' :
  (forall y, y ∉ L -> open (EFVar y) e ==> open (EFVar y) e') ->
  s ==> s' -> open s e ==> open s' e'.
Proof.
  intros H Hs. destruct (exist_fresh (L ∪ fv e ∪ fv e')) as [y Hy].
  unfold open in *.
  rewrite (subst_intro y s e), (subst_intro y s' e') by set_solver.
  apply pared_subst; auto. apply H. set_solver.
Qed.

Lemma pared_open_refl L e s s' :
  (forall y, y ∉ L -> lc (open (EFVar y) e)) ->
  s ==> s' -> open s e ==> open s' e.
Proof.
  intros H Hs. apply (pared_open L); auto. intros. apply RRefl. auto.
Qed.

Lemma pared_rename y e c z :
  y ∉ fv e -> open (EFVar y) e ==> c -> open (EFVar z) e ==> open (EFVar z) (close_ 0 y c).
Proof.
  intros Hy H.
  assert (lc c) by (eapply pared_lc_r; eauto).
  rewrite close_open_var by auto.
  unfold open. rewrite (subst_intro y (EFVar z) e) by auto.
  apply pared_subst; auto. apply RRefl. auto.
Qed.

Lemma step_pared e e' : lc e -> Σ ⊨ e -->! e' -> e ==> e'.
Proof.
  intros Hlc H. revert Hlc. induction H; intros Hlc.
  all: try match goal with
       | H : ectx _ |- _ => destruct H; inversion Hlc; subst; econstructor; eauto
       | H : lectx _ |- _ => destruct H; inversion Hlc; subst;
                           match goal with H : lc (EIte _ _ _ _) |- _ => inversion H; subst end;
                           econstructor; eauto
       end.
  all: repeat match goal with
       | H : lc ?e |- _ => assert_fails (is_var e); inversion H; clear H; subst
       end.
  all: try solve [apply RRefl; eauto].
  all: econstructor; eauto; try inst_cofin; try (intros; apply RRefl; eauto);
    match goal with H : forall _, _ ∉ _ -> lc _ |- _ => apply H; set_solver end.
Qed.

End pared.
End Pared.
Import Pared.

Module ConflA.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section confl.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Local Notation "a ==> c" := (pared Σ a c).

Ltac inv_lc :=
  repeat match goal with
  | H : lc ?e |- _ => assert_fails (is_var e); inversion H; clear H; subst
  end.

Lemma inv_abs l τ e h : EAbs l τ e ==> h ->
  exists τ' e' L, h = EAbs l τ' e' /\ τ ==> τ' /\
             forall x, x ∉ L -> open (EFVar x) e ==> open (EFVar x) e'.
Proof.
  intros H; inversion H; subst; eauto 10.
  inv_lc. do 3 eexists; split; eauto using RRefl.
Qed.

Lemma inv_oif b e1 e2 h : EIte true (EBoxedLit b) e1 e2 ==> h ->
  exists e1' e2', e1 ==> e1' /\ e2 ==> e2' /\
             (h = (if b then e1' else e2') \/ h = EIte true (EBoxedLit b) e1' e2').
Proof.
  intros H; inversion H; subst; eauto 10.
  - match goal with H : EBoxedLit _ ==> _ |- _ => inversion H; subst end; eauto 10.
  - inv_lc. eauto 10 using RRefl.
Qed.

Lemma inv_pair e1 e2 h : EPair e1 e2 ==> h ->
  exists e1' e2', h = EPair e1' e2' /\ e1 ==> e1' /\ e2 ==> e2'.
Proof. intros H; inversion H; subst; eauto 10. inv_lc. eauto 10 using RRefl. Qed.

Lemma inv_fold X e h : EFold X e ==> h -> exists e', h = EFold X e' /\ e ==> e'.
Proof. intros H; inversion H; subst; eauto 10. inv_lc. eauto 10 using RRefl. Qed.

Lemma inv_lit b h : ELit b ==> h -> h = ELit b.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma inv_blit b h : EBoxedLit b ==> h -> h = EBoxedLit b.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma inv_unitv h : EUnitV ==> h -> h = EUnitV.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma inv_binj b ω v h : EBoxedInj b ω v ==> h -> h = EBoxedInj b ω v.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma inv_inj b τ e h : EInj false b τ e ==> h ->
  exists τ' e', h = EInj false b τ' e' /\ τ ==> τ' /\ e ==> e'.
Proof. intros H; inversion H; subst; eauto 10. inv_lc. eauto 10 using RRefl. Qed.

Lemma inv_gvar X h : EGVar X ==> h ->
  h = EGVar X \/ exists T e, Σ !! X = Some (DFun T e) /\ h = e.
Proof. intros H; inversion H; subst; eauto. Qed.

Definition joinable e1 e2 := exists e3, e1 ==> e3 /\ e2 ==> e3.

Lemma joinable_sym e1 e2 : joinable e1 e2 -> joinable e2 e1.
Proof. intros (?&?&?); eexists; eauto. Qed.

Lemma joinable_refl_l e1 e2 : e1 ==> e2 -> joinable e1 e2.
Proof. intros H. exists e2. split; auto. apply RRefl. eapply pared_lc_r; eauto. Qed.

Lemma joinable_refl_r e1 e2 : e2 ==> e1 -> joinable e1 e2.
Proof. intros. apply joinable_sym. apply joinable_refl_l. auto. Qed.

Definition diamond_at e := forall e1 e2, e ==> e1 -> e ==> e2 -> joinable e1 e2.

Section dia.

Context (n : nat) (IH : forall e, size e < n -> diamond_at e).

Lemma join_bodies u u1 u2 L1 L2 : size u < n ->
  (forall x, x ∉ L1 -> open (EFVar x) u ==> open (EFVar x) u1) ->
  (forall x, x ∉ L2 -> open (EFVar x) u ==> open (EFVar x) u2) ->
  exists B, (forall x, x ∉ (∅:aset) -> open (EFVar x) u1 ==> open (EFVar x) B) /\
       (forall x, x ∉ (∅:aset) -> open (EFVar x) u2 ==> open (EFVar x) B).
Proof.
  intros Hs H1 H2.
  destruct (exist_fresh (L1 ∪ L2 ∪ fv u1 ∪ fv u2)) as [y Hy].
  destruct (IH (open (EFVar y) u)) with (e1 := open (EFVar y) u1) (e2 := open (EFVar y) u2)
    as (c & Hc1 & Hc2).
  { unfold open. rewrite size_open_var. auto. }
  { apply H1. set_solver. }
  { apply H2. set_solver. }
  exists (close_ 0 y c). split; intros; eapply pared_rename; eauto; set_solver.
Qed.

Ltac join_all :=
  repeat match goal with
  | H1 : ?a ==> ?a1, H2 : ?a ==> ?a2 |- _ =>
      assert_fails (unify a1 a2);
      let a3 := fresh "J" in
      destruct (IH a) with (e1 := a1) (e2 := a2) as (a3 & ? & ?);
      [simpl size in *; lia | exact H1 | exact H2 | clear H1 H2]
  | H1 : forall x, x ∉ ?L1 -> open (EFVar x) ?b ==> open (EFVar x) ?b1,
    H2 : forall x, x ∉ ?L2 -> open (EFVar x) ?b ==> open (EFVar x) ?b2 |- _ =>
      assert_fails (unify b1 b2);
      let B := fresh "JB" in
      destruct (join_bodies b b1 b2 L1 L2) as (B & ? & ?);
      [simpl size in *; lia | exact H1 | exact H2 | clear H1 H2]
  end.


Ltac inv_subs :=
  repeat match goal with
  | H : EAbs _ _ _ ==> ?h |- _ => is_var h; apply inv_abs in H as (?&?&?&->&?&?)
  | H : EIte true (EBoxedLit _) _ _ ==> ?h |- _ =>
      is_var h; apply inv_oif in H as (?&?&?&?&[->| ->])
  | H : EPair _ _ ==> ?h |- _ => is_var h; apply inv_pair in H as (?&?&->&?&?)
  | H : EFold _ _ ==> ?h |- _ => is_var h; apply inv_fold in H as (?&->&?)
  | H : ELit _ ==> ?h |- _ => is_var h; apply inv_lit in H as ->
  | H : EBoxedLit _ ==> ?h |- _ => is_var h; apply inv_blit in H as ->
  | H : EUnitV ==> ?h |- _ => is_var h; apply inv_unitv in H as ->
  | H : EBoxedInj _ _ _ ==> ?h |- _ => is_var h; apply inv_binj in H as ->
  | H : EInj false _ _ _ ==> ?h |- _ => is_var h; apply inv_inj in H as (?&?&->&?&?)
  | H : EGVar _ ==> ?h |- _ => is_var h; apply inv_gvar in H as [-> | (?&?&?&->)]
  end.

Ltac start_dia := intros; match goal with H : _ ==> ?e2 |- joinable _ ?e2 =>
                    inversion H; subst; [..|apply joinable_refl_r; econstructor; eauto] end;
                  inv_subs; join_all.

Ltac lc_r := eapply pared_lc_r; eauto.

Lemma dia_RApp l τ u c c1 u1 L e2 :
  size (EApp (EAbs l τ u) c) <= n ->
  c ==> c1 -> (forall x, x ∉ L -> open (EFVar x) u ==> open (EFVar x) u1) -> lc τ ->
  EApp (EAbs l τ u) c ==> e2 -> joinable (open c1 u1) e2.
Proof.
  start_dia.
  - exists (open J JB). split; eapply pared_open; eauto.
  - exists (open J JB). split; [eapply pared_open; eauto|].
    econstructor; eauto. lc_r.
Qed.

Lemma dia_RFun x0 T e e2 :
  Σ !! x0 = Some (DFun T e) -> EGVar x0 ==> e2 -> joinable e e2.
Proof.
  intros Hx H. inversion H; subst.
  - match goal with H : Σ !! _ = _ |- _ => rewrite Hx in H end. simplify_eq.
    apply joinable_refl_l. apply RRefl. eapply gctx_fun; eauto.
  - apply joinable_refl_r. econstructor; eauto.
Qed.

Lemma dia_ROADT X τ' τ a a1 e2 :
  size (EApp (EGVar X) a) <= n ->
  Σ !! X = Some (DOADT τ' τ) -> a ==> a1 -> EApp (EGVar X) a ==> e2 ->
  joinable (open a1 τ) e2.
Proof.
  intros Hsz HX. edestruct (gctx_oadt Σ Hwf) as (?&?&Hb&?); [exact HX|].
  start_dia; try congruence.
  - rewrite HX in *. simplify_eq. eexists. split; eapply (pared_open_refl Σ Hwf ∅);
      eauto; intros; apply Hb; auto.
  - exists (open J τ). split; [eapply (pared_open_refl Σ Hwf ∅); eauto; intros; apply Hb; auto|].
    econstructor; eauto.
Qed.


Ltac jn a := lazymatch goal with _ : a ==> ?A |- _ => A end.
Ltac jnb u := lazymatch goal with _ : forall x, _ -> open (EFVar x) u ==> open (EFVar x) ?A |- _ => A end.
Ltac popen := eapply (pared_open Σ Hwf ∅); eauto.

Lemma dia_RLet a u a1 u1 L e2 :
  size (ELet a u) <= n -> a ==> a1 ->
  (forall x, x ∉ L -> open (EFVar x) u ==> open (EFVar x) u1) ->
  ELet a u ==> e2 -> joinable (open a1 u1) e2.
Proof.
  start_dia; let A := jn a1 in let U := jnb u1 in exists (open A U).
  - split; popen.
  - split; [popen|]. econstructor; eauto.
Qed.

Lemma dia_RProj b a c a1 c1 e2 :
  size (EProj b (EPair a c)) <= n -> a ==> a1 -> c ==> c1 ->
  EProj b (EPair a c) ==> e2 -> joinable (if b then a1 else c1) e2.
Proof.
  start_dia; let A := jn a1 in let C := jn c1 in exists (if b then A else C).
  - destruct b; split; auto.
  - split; [destruct b; auto|]. econstructor; eauto.
Qed.

Lemma dia_RFold X X' a a1 e2 :
  size (EUnfold X (EFold X' a)) <= n -> a ==> a1 ->
  EUnfold X (EFold X' a) ==> e2 -> joinable a1 e2.
Proof.
  start_dia; let A := jn a1 in exists A.
  - split; auto.
  - split; [auto|]. econstructor; eauto.
Qed.

Lemma dia_RIf b a c a1 c1 e2 :
  size (EIte false (ELit b) a c) <= n -> a ==> a1 -> c ==> c1 ->
  EIte false (ELit b) a c ==> e2 -> joinable (if b then a1 else c1) e2.
Proof.
  start_dia; let A := jn a1 in let C := jn c1 in exists (if b then A else C).
  - destruct b; split; auto.
  - split; [destruct b; auto|]. econstructor; eauto.
Qed.

Lemma dia_RCase b τ a u1 u2 a' u1' u2' L1 L2 e2 :
  size (ECase false (EInj false b τ a) u1 u2) <= n -> a ==> a' ->
  (forall x, x ∉ L1 -> open (EFVar x) u1 ==> open (EFVar x) u1') ->
  (forall x, x ∉ L2 -> open (EFVar x) u2 ==> open (EFVar x) u2') ->
  lc τ ->
  ECase false (EInj false b τ a) u1 u2 ==> e2 ->
  joinable (if b then open a' u1' else open a' u2') e2.
Proof.
  start_dia; let A := jn a' in let U1 := jnb u1' in let U2 := jnb u2' in
    exists (if b then open A U1 else open A U2).
  - destruct b; split; popen.
  - split; [destruct b; popen|]. econstructor; eauto. lc_r.
Qed.

Lemma dia_RMux b a c a1 c1 e2 :
  size (EMux (EBoxedLit b) a c) <= n -> a ==> a1 -> c ==> c1 ->
  EMux (EBoxedLit b) a c ==> e2 -> joinable (if b then a1 else c1) e2.
Proof.
  start_dia; let A := jn a1 in let C := jn c1 in exists (if b then A else C).
  - destruct b; split; auto.
  - split; [destruct b; auto|]. econstructor; eauto.
Qed.

Lemma dia_RSec b e2 :
  ESec (ELit b) ==> e2 -> joinable (EBoxedLit b) e2.
Proof.
  intros H. inversion H; subst; inv_subs.
  - apply joinable_refl_l. constructor. constructor.
  - apply joinable_refl_r. constructor.
  - apply joinable_refl_r. constructor.
Qed.

Lemma dia_ROInj b ω v e2 :
  otval ω -> oval v ->
  EInj true b ω v ==> e2 -> joinable (EBoxedInj b ω v) e2.
Proof.
  intros Hω Hv H. inversion H; subst.
  - apply joinable_refl_l. apply RRefl. constructor; auto.
  - match goal with H1 : v ==> _, H2 : ω ==> _ |- _ =>
      apply (oval_pared Σ) in H1; [|auto]; apply (otval_pared Σ) in H2; [|auto]; subst end.
    apply joinable_refl_r. constructor; auto.
  - apply joinable_refl_r. constructor; auto.
Qed.

Lemma dia_ROIf b a c a1 c1 e2 :
  size (EIte true (EBoxedLit b) a c) <= n -> a ==> a1 -> c ==> c1 ->
  EIte true (EBoxedLit b) a c ==> e2 -> joinable (if b then a1 else c1) e2.
Proof.
  start_dia; let A := jn a1 in let C := jn c1 in exists (if b then A else C).
  - destruct b; split; auto.
  - split; [destruct b; auto|]. econstructor; eauto.
Qed.


Ltac refl_ovals :=
  repeat match goal with
  | H : ovalty ?w _ |- _ =>
      lazymatch goal with _ : w ==> w |- _ => fail | _ => idtac end;
      assert (w ==> w) by (apply RRefl; apply oval_lc; apply (ovalty_oval _ _ H))
  end.

Ltac prs := solve [repeat (eassumption || econstructor)].

Lemma dia_ROCase b ω1 ω2 v v1 v2 u1 u2 u1' u2' L1 L2 e2 :
  size (ECase true (EBoxedInj b (ESum true ω1 ω2) v) u1 u2) <= n ->
  oval v -> ovalty v1 ω1 -> ovalty v2 ω2 ->
  (forall x, x ∉ L1 -> open (EFVar x) u1 ==> open (EFVar x) u1') ->
  (forall x, x ∉ L2 -> open (EFVar x) u2 ==> open (EFVar x) u2') ->
  ECase true (EBoxedInj b (ESum true ω1 ω2) v) u1 u2 ==> e2 ->
  joinable (EIte true (EBoxedLit b) (if b then open v u1' else open v1 u1')
                                      (if b then open v2 u2' else open v u2')) e2.
Proof.
  intros Hsz Hv Hv1 Hv2.
  pose proof (ovalty_oval _ _ Hv1) as [? ?].
  pose proof (ovalty_oval _ _ Hv2) as [? ?].
  assert (v ==> v) by (apply RRefl; auto).
  assert (v1 ==> v1) by (apply RRefl; auto).
  assert (v2 ==> v2) by (apply RRefl; auto).
  start_dia; let U1 := jnb u1' in let U2 := jnb u2' in idtac.
  - let U1 := jnb u1' in let U2 := jnb u2' in exists (if b then open v U1 else open v U2).
    refl_ovals; destruct b; split; [eapply (ROIf Σ true)|eapply (ROIf Σ true)|eapply (ROIf Σ false)|eapply (ROIf Σ false)]; popen.
  - let U1 := jnb u1' in let U2 := jnb u2' in
    exists (EIte true (EBoxedLit b) (if b then open v U1 else open v1 U1)
                                   (if b then open v2 U2 else open v U2)).
    split.
    + apply RCgrIf; [prs | destruct b; popen ..].
    + econstructor; eauto.
Qed.

Lemma dia_ROIfApp b a1 a2 c a1' a2' c' e2 :
  size (EApp (EIte true (EBoxedLit b) a1 a2) c) <= n ->
  a1 ==> a1' -> a2 ==> a2' -> c ==> c' ->
  EApp (EIte true (EBoxedLit b) a1 a2) c ==> e2 ->
  joinable (EIte true (EBoxedLit b) (EApp a1' c') (EApp a2' c')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in let C := jn c' in
    first [ exists (EIte true (EBoxedLit b) (EApp A1 C) (EApp A2 C)); split; prs
          | exists (if b then EApp A1 C else EApp A2 C); split;
            [ eapply ROIf; prs | destruct b; prs ] ].
Qed.

Lemma dia_ROIfSec b a1 a2 a1' a2' e2 :
  size (ESec (EIte true (EBoxedLit b) a1 a2)) <= n ->
  a1 ==> a1' -> a2 ==> a2' ->
  ESec (EIte true (EBoxedLit b) a1 a2) ==> e2 ->
  joinable (EIte true (EBoxedLit b) (ESec a1') (ESec a2')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in
    first [ exists (EIte true (EBoxedLit b) (ESec A1) (ESec A2)); split; prs
          | exists (if b then ESec A1 else ESec A2); split;
            [ eapply ROIf; prs | destruct b; prs ] ].
Qed.

Lemma dia_ROIfIf b a1 a2 a3 a4 a1' a2' a3' a4' e2 :
  size (EIte false (EIte true (EBoxedLit b) a1 a2) a3 a4) <= n ->
  a1 ==> a1' -> a2 ==> a2' -> a3 ==> a3' -> a4 ==> a4' ->
  EIte false (EIte true (EBoxedLit b) a1 a2) a3 a4 ==> e2 ->
  joinable (EIte true (EBoxedLit b) (EIte false a1' a3' a4') (EIte false a2' a3' a4')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in let A3 := jn a3' in let A4 := jn a4' in
    first [ exists (EIte true (EBoxedLit b) (EIte false A1 A3 A4) (EIte false A2 A3 A4));
            split; prs
          | exists (if b then EIte false A1 A3 A4 else EIte false A2 A3 A4); split;
            [ eapply ROIf; prs | destruct b; prs ] ].
Qed.

Lemma dia_ROIfProj b b' a1 a2 a1' a2' e2 :
  size (EProj b' (EIte true (EBoxedLit b) a1 a2)) <= n ->
  a1 ==> a1' -> a2 ==> a2' ->
  EProj b' (EIte true (EBoxedLit b) a1 a2) ==> e2 ->
  joinable (EIte true (EBoxedLit b) (EProj b' a1') (EProj b' a2')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in
    first [ exists (EIte true (EBoxedLit b) (EProj b' A1) (EProj b' A2)); split; prs
          | exists (if b then EProj b' A1 else EProj b' A2); split;
            [ eapply ROIf; prs | destruct b; prs ] ].
Qed.

Lemma dia_ROIfUnfold X b a1 a2 a1' a2' e2 :
  size (EUnfold X (EIte true (EBoxedLit b) a1 a2)) <= n ->
  a1 ==> a1' -> a2 ==> a2' ->
  EUnfold X (EIte true (EBoxedLit b) a1 a2) ==> e2 ->
  joinable (EIte true (EBoxedLit b) (EUnfold X a1') (EUnfold X a2')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in
    first [ exists (EIte true (EBoxedLit b) (EUnfold X A1) (EUnfold X A2)); split; prs
          | exists (if b then EUnfold X A1 else EUnfold X A2); split;
            [ eapply ROIf; prs | destruct b; prs ] ].
Qed.

Lemma dia_ROIfCase b a1 a2 u3 u4 a1' a2' u3' u4' L1 L2 e2 :
  size (ECase false (EIte true (EBoxedLit b) a1 a2) u3 u4) <= n ->
  a1 ==> a1' -> a2 ==> a2' ->
  (forall x, x ∉ L1 -> open (EFVar x) u3 ==> open (EFVar x) u3') ->
  (forall x, x ∉ L2 -> open (EFVar x) u4 ==> open (EFVar x) u4') ->
  ECase false (EIte true (EBoxedLit b) a1 a2) u3 u4 ==> e2 ->
  joinable (EIte true (EBoxedLit b) (ECase false a1' u3' u4') (ECase false a2' u3' u4')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in let U3 := jnb u3' in let U4 := jnb u4' in
    first [ exists (EIte true (EBoxedLit b) (ECase false A1 U3 U4) (ECase false A2 U3 U4));
            split; solve [repeat (eassumption || econstructor)]
          | exists (if b then ECase false A1 U3 U4 else ECase false A2 U3 U4); split;
            [ eapply ROIf; prs | destruct b; prs ] ].
Qed.

Lemma dia_RTapeOIf b a1 a2 a1' a2' e2 :
  size (ETape (EIte true (EBoxedLit b) a1 a2)) <= n ->
  a1 ==> a1' -> a2 ==> a2' ->
  ETape (EIte true (EBoxedLit b) a1 a2) ==> e2 ->
  joinable (EMux (EBoxedLit b) (ETape a1') (ETape a2')) e2.
Proof.
  start_dia; let A1 := jn a1' in let A2 := jn a2' in
    first [ exists (EMux (EBoxedLit b) (ETape A1) (ETape A2)); split; prs
          | exists (if b then ETape A1 else ETape A2); split;
            [ eapply RMux; prs | destruct b; prs ] ].
Qed.

End dia.

End confl.
End ConflA.
Import ConflA.

Module ConflB.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section confl.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Local Notation "a ==> c" := (pared Σ a c).
Local Notation joinable := (joinable Σ).
Local Notation diamond_at := (diamond_at Σ).

Section dia.

Context (n : nat) (IH : forall e, size e < n -> diamond_at e).

Ltac join_all :=
  repeat match goal with
  | H1 : ?a ==> ?a1, H2 : ?a ==> ?a2 |- _ =>
      assert_fails (unify a1 a2);
      let a3 := fresh "J" in
      destruct (IH a) with (e1 := a1) (e2 := a2) as (a3 & ? & ?);
      [simpl size in *; lia | exact H1 | exact H2 | clear H1 H2]
  | H1 : forall x, x ∉ ?L1 -> open (EFVar x) ?b ==> open (EFVar x) ?b1,
    H2 : forall x, x ∉ ?L2 -> open (EFVar x) ?b ==> open (EFVar x) ?b2 |- _ =>
      assert_fails (unify b1 b2);
      let B := fresh "JB" in
      destruct (join_bodies Σ Hwf n IH b b1 b2 L1 L2) as (B & ? & ?);
      [simpl size in *; lia | exact H1 | exact H2 | clear H1 H2]
  end.


Ltac inv_subs :=
  repeat match goal with
  | H : EAbs _ _ _ ==> ?h |- _ => is_var h; apply inv_abs in H as (?&?&?&->&?&?)
  | H : EIte true (EBoxedLit _) _ _ ==> ?h |- _ =>
      is_var h; apply inv_oif in H as (?&?&?&?&[->| ->])
  | H : EPair _ _ ==> ?h |- _ => is_var h; apply inv_pair in H as (?&?&->&?&?)
  | H : EFold _ _ ==> ?h |- _ => is_var h; apply inv_fold in H as (?&->&?)
  | H : ELit _ ==> ?h |- _ => is_var h; apply inv_lit in H as ->
  | H : EBoxedLit _ ==> ?h |- _ => is_var h; apply inv_blit in H as ->
  | H : EUnitV ==> ?h |- _ => is_var h; apply inv_unitv in H as ->
  | H : EBoxedInj _ _ _ ==> ?h |- _ => is_var h; apply inv_binj in H as ->
  | H : EInj false _ _ _ ==> ?h |- _ => is_var h; apply inv_inj in H as (?&?&->&?&?)
  | H : EGVar _ ==> ?h |- _ => is_var h; apply inv_gvar in H as [-> | (?&?&?&->)]
  end.

Ltac start_dia := intros; match goal with H : _ ==> ?e2 |- joinable _ ?e2 =>
                    inversion H; subst; [..|apply (joinable_refl_r Σ Hwf); econstructor; eauto] end;
                  inv_subs; join_all.

Ltac lc_r := eapply pared_lc_r; eauto.
Ltac jn a := lazymatch goal with _ : a ==> ?A |- _ => A end.
Ltac jnb u := lazymatch goal with _ : forall x, _ -> open (EFVar x) u ==> open (EFVar x) ?A |- _ => A end.
Ltac popen := eapply (pared_open Σ Hwf ∅); eauto.
Ltac refl_ovals :=
  repeat match goal with
  | H : ovalty ?w _ |- _ =>
      lazymatch goal with _ : w ==> w |- _ => fail | _ => idtac end;
      assert (w ==> w) by (apply RRefl; apply oval_lc; apply (ovalty_oval _ _ H))
  end.

Ltac prs := solve [repeat (eassumption || econstructor)].

Lemma dia_RTapePair a1 a2 a1' a2' e2 :
  size (ETape (EPair a1 a2)) <= n ->
  a1 ==> a1' -> a2 ==> a2' -> woval a1 -> woval a2 ->
  ETape (EPair a1 a2) ==> e2 ->
  joinable (EPair (ETape a1') (ETape a2')) e2.
Proof.
  intros Hsz H1 H2 W1 W2 H.
  inversion H; subst; inv_subs.
  - join_all. let A1 := jn a1' in let A2 := jn a2' in
      exists (EPair (ETape A1) (ETape A2)); split; prs.
  - match goal with Ha : a1 ==> ?z1, Hb : a2 ==> ?z2 |- joinable _ (ETape (EPair ?z1 ?z2)) =>
      pose proof (woval_pared Σ _ _ W1 Ha) as Wz1; pose proof (woval_pared Σ _ _ W2 Hb) as Wz2 end.
    join_all. let A1 := jn a1' in let A2 := jn a2' in
      exists (EPair (ETape A1) (ETape A2)); split; [prs | apply RTapePair; eauto].
  - apply (joinable_refl_r Σ Hwf). econstructor; eauto.
Qed.

Lemma dia_RTapeUnitV e2 : ETape EUnitV ==> e2 -> joinable EUnitV e2.
Proof.
  intros H. inversion H; subst; inv_subs; apply (joinable_refl_r Σ Hwf); prs.
Qed.

Lemma dia_RTapeBoxedLit b e2 : ETape (EBoxedLit b) ==> e2 -> joinable (EBoxedLit b) e2.
Proof.
  intros H. inversion H; subst; inv_subs; apply (joinable_refl_r Σ Hwf); prs.
Qed.

Lemma dia_RTapeBoxedInj b ω v e2 : otval ω -> oval v ->
  ETape (EBoxedInj b ω v) ==> e2 -> joinable (EBoxedInj b ω v) e2.
Proof.
  intros Hω Hv H. inversion H; subst; inv_subs; apply (joinable_refl_r Σ Hwf);
    solve [repeat (eassumption || econstructor)].
Qed.

End dia.

Ltac join_all_g :=
  repeat match goal with
  | IHh : forall e, size e < ?m -> _ ,
    H1 : ?a ==> ?a1, H2 : ?a ==> ?a2 |- _ =>
      assert_fails (unify a1 a2);
      let a3 := fresh "J" in
      destruct (IHh a) with (e1 := a1) (e2 := a2) as (a3 & ? & ?);
      [simpl size in *; lia | exact H1 | exact H2 | clear H1 H2]
  | IHh : forall e, size e < ?m -> _ ,
    H1 : forall x, x ∉ ?L1 -> open (EFVar x) ?b ==> open (EFVar x) ?b1,
    H2 : forall x, x ∉ ?L2 -> open (EFVar x) ?b ==> open (EFVar x) ?b2 |- _ =>
      assert_fails (unify b1 b2);
      let B := fresh "JB" in
      destruct (join_bodies Σ Hwf m IHh b b1 b2 L1 L2) as (B & ? & ?);
      [simpl size in *; lia | exact H1 | exact H2 | clear H1 H2]
  end.

Ltac try_dia :=
  first [ solve [eapply dia_RApp; eauto] | solve [eapply dia_RFun; eauto]
        | solve [eapply dia_ROADT; eauto] | solve [eapply dia_RLet; eauto]
        | solve [eapply dia_RProj; eauto] | solve [eapply dia_RFold; eauto]
        | solve [eapply dia_RIf; eauto] | solve [eapply dia_RCase; eauto]
        | solve [eapply dia_RMux; eauto] | solve [eapply dia_RSec; eauto]
        | solve [eapply dia_ROInj; eauto] | solve [eapply dia_ROIf; eauto]
        | solve [eapply dia_ROCase; eauto] | solve [eapply dia_ROIfApp; eauto]
        | solve [eapply dia_ROIfSec; eauto] | solve [eapply dia_ROIfIf; eauto]
        | solve [eapply dia_ROIfProj; eauto] | solve [eapply dia_ROIfUnfold; eauto]
        | solve [eapply dia_ROIfCase; eauto] | solve [eapply dia_RTapeOIf; eauto]
        | solve [eapply dia_RTapePair; eauto] | solve [eapply dia_RTapeUnitV; eauto]
        | solve [eapply dia_RTapeBoxedLit; eauto] | solve [eapply dia_RTapeBoxedInj; eauto] ].

Lemma pared_diamond_n n : forall e, size e < n -> diamond_at e.
Proof.
  induction n; intros e Hsz e1 e2 H1 H2; [lia|].
  assert (Hsz' : size e <= n) by lia. clear Hsz.
  rename IHn into IH.
  inversion H1; subst.
  all: try solve [ try_dia ].
  all: try solve [ apply (joinable_refl_l Σ Hwf); auto ].
  all: inversion H2; subst.
  all: try solve [ apply (joinable_sym Σ); try_dia ].
  all: try solve [ apply (joinable_refl_r Σ Hwf); auto ].
  all: join_all_g.
  all: eexists; split; econstructor; eauto.
Qed.

End confl.
End ConflB.
Import ConflB.

Module Equiv.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section equiv.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Local Notation "a ==> c" := (pared Σ a c).
Local Notation "a ==>* c" := (rtc (pared Σ) a c) (at level 70).
Local Notation "a ≡≡ c" := (pared_equiv Σ a c) (at level 70).

Lemma pared_diamond e e1 e2 : e ==> e1 -> e ==> e2 -> exists e3, e1 ==> e3 /\ e2 ==> e3.
Proof. intros. eapply (pared_diamond_n Σ Hwf (S (size e))); eauto. Qed.

Lemma pared_strip e e1 e2 : e ==> e1 -> e ==>* e2 -> exists e3, e1 ==>* e3 /\ e2 ==> e3.
Proof.
  intros H1 H2. revert e1 H1. induction H2 as [|e e' e2 Hs Hr IH]; intros e1 H1.
  - exists e1. split; [apply rtc_refl | auto].
  - destruct (pared_diamond _ _ _ H1 Hs) as (e3 & H13 & H'3).
    destruct (IH _ H'3) as (e4 & ? & ?).
    exists e4. split; auto. eapply rtc_l; eauto.
Qed.

Lemma pared_confluent e e1 e2 : e ==>* e1 -> e ==>* e2 -> exists e3, e1 ==>* e3 /\ e2 ==>* e3.
Proof.
  intros H1 H2. revert e2 H2. induction H1 as [|e e' e1 Hs Hr IH]; intros e2 H2.
  - exists e2. split; [auto | apply rtc_refl].
  - destruct (pared_strip _ _ _ Hs H2) as (e3 & ? & ?).
    destruct (IH _ H) as (e4 & ? & ?).
    exists e4. split; auto. eapply rtc_l; eauto.
Qed.

Definition rjoin e1 e2 := exists e3, e1 ==>* e3 /\ e2 ==>* e3.

Lemma equiv_rjoin e1 e2 : e1 ≡≡ e2 -> rjoin e1 e2.
Proof.
  induction 1 as [|? ? ? ? ? (?&?&?)|? ? ? ? ? (?&?&?)].
  - exists e. split; apply rtc_refl.
  - eexists; split; [eapply rtc_l|]; eauto.
  - eexists; split; [|eapply rtc_l]; eauto.
Qed.

Lemma rjoin_equiv e1 e2 : rjoin e1 e2 -> e1 ≡≡ e2.
Proof.
  intros (e3 & H1 & H2). revert e2 H2. induction H1; intros e2 H2.
  - induction H2; [constructor|]. eapply QRRedR; eauto.
  - eapply QRRedL; eauto.
Qed.

Lemma equiv_refl e : e ≡≡ e.
Proof. constructor. Qed.

Lemma equiv_sym e1 e2 : e1 ≡≡ e2 -> e2 ≡≡ e1.
Proof. intros H. apply equiv_rjoin in H as (?&?&?). apply rjoin_equiv. eexists; eauto. Qed.

Lemma equiv_trans e1 e2 e3 : e1 ≡≡ e2 -> e2 ≡≡ e3 -> e1 ≡≡ e3.
Proof.
  intros H1 H2. apply equiv_rjoin in H1 as (a&?&Ha). apply equiv_rjoin in H2 as (c&Hc&?).
  destruct (pared_confluent _ _ _ Ha Hc) as (d&?&?).
  apply rjoin_equiv. exists d. split; etrans; eauto.
Qed.

Lemma pared_equiv_l e1 e2 : e1 ==> e2 -> e1 ≡≡ e2.
Proof. intros. eapply QRRedL; eauto. constructor. Qed.

Lemma pared_equiv_r e1 e2 : e2 ==> e1 -> e1 ≡≡ e2.
Proof. intros. eapply QRRedR; eauto. constructor. Qed.

Lemma rtc_equiv e1 e2 : e1 ==>* e2 -> e1 ≡≡ e2.
Proof. intros. apply rjoin_equiv. exists e2. split; auto. apply rtc_refl. Qed.

(** lc along rtc *)
Lemma rtc_lc e1 e2 : e1 ==>* e2 -> lc e2 -> lc e1.
Proof. destruct 1; auto. intros. eapply pared_lc_l; eauto. Qed.

Lemma rtc_lc_r e1 e2 : e1 ==>* e2 -> lc e1 -> lc e2.
Proof. induction 1; auto. intros. apply IHrtc. eapply pared_lc_r; eauto. Qed.

(** normal forms *)
Lemma otval_rtc ω e : otval ω -> ω ==>* e -> e = ω.
Proof.
  intros Hω H. induction H; auto. apply (otval_pared Σ) in H; auto. subst. auto.
Qed.

Lemma rjoin_otval ω1 ω2 : otval ω1 -> otval ω2 -> ω1 ≡≡ ω2 -> ω1 = ω2.
Proof.
  intros H1 H2 H. apply equiv_rjoin in H as (e & Ha & Hb).
  apply otval_rtc in Ha; apply otval_rtc in Hb; congruence.
Qed.

(** Congruence of rtc *)
Ltac rtc_cong C :=
  let H := fresh in
  intros H; induction H; [ | eapply rtc_l; [ | eauto ]]; [apply rtc_refl | econstructor; eauto].

Lemma rtc_prod_l a a' c : a ==>* a' -> lc c -> EProd a c ==>* EProd a' c.
Proof.
  intros H Hc. induction H; [apply rtc_refl|]. eapply rtc_l; [|eauto].
  apply RCgrProd; auto. apply RRefl; auto.
Qed.

Lemma rtc_prod_r a c c' : c ==>* c' -> lc a -> EProd a c ==>* EProd a c'.
Proof.
  intros H Hc. induction H; [apply rtc_refl|]. eapply rtc_l; [|eauto].
  apply RCgrProd; auto. apply RRefl; auto.
Qed.

Lemma rtc_prod a a' c c' : a ==>* a' -> c ==>* c' -> lc a' -> lc c -> EProd a c ==>* EProd a' c'.
Proof.
  intros. etrans. apply rtc_prod_l; eauto. apply rtc_prod_r; eauto.
Qed.

(** Inversion of rtc for type formers *)

Lemma rtc_pi_inv l τ1 τ2 T : EPi l τ1 τ2 ==>* T ->
  exists τ1' τ2' L, T = EPi l τ1' τ2' /\ τ1 ==>* τ1' /\
               forall x, x ∉ L -> open (EFVar x) τ2 ==>* open (EFVar x) τ2'.
Proof.
  intros H. remember (EPi l τ1 τ2) as e. revert τ1 τ2 Heqe.
  induction H; intros; subst.
  - do 2 eexists; exists ∅; split; [reflexivity|]. split; [apply rtc_refl|].
    intros. apply rtc_refl.
  - inversion H; subst.
    + edestruct IHrtc as (?&?&L'&->&?&?); eauto.
      do 3 eexists. split; [reflexivity|]. split; [eapply rtc_l; eauto|].
      instantiate (1 := L ∪ L'). intros.
      match goal with
      | Ha : forall x, x ∉ L -> _ ==> _, Hb : forall x, x ∉ L' -> _ ==>* _ |- _ =>
          eapply rtc_l; [apply Ha | apply Hb]; set_solver end.
    + edestruct IHrtc as (?&?&L'&->&?&?); eauto.
Qed.


Lemma rtc_prod_inv τ1 τ2 T : EProd τ1 τ2 ==>* T ->
  exists τ1' τ2', T = EProd τ1' τ2' /\ τ1 ==>* τ1' /\ τ2 ==>* τ2'.
Proof.
  intros H. remember (EProd τ1 τ2) as e. revert τ1 τ2 Heqe.
  induction H; intros; subst.
  - do 2 eexists; split; [reflexivity|]. split; apply rtc_refl.
  - inversion H; subst.
    + edestruct IHrtc as (?&?&->&?&?); eauto.
      do 2 eexists. split; [reflexivity|]. split; eapply rtc_l; eauto.
    + edestruct IHrtc as (?&?&->&?&?); eauto.
Qed.

Lemma rtc_sum_inv l τ1 τ2 T : ESum l τ1 τ2 ==>* T ->
  exists τ1' τ2', T = ESum l τ1' τ2' /\ τ1 ==>* τ1' /\ τ2 ==>* τ2'.
Proof.
  intros H. remember (ESum l τ1 τ2) as e. revert τ1 τ2 Heqe.
  induction H; intros; subst.
  - do 2 eexists; split; [reflexivity|]. split; apply rtc_refl.
  - inversion H; subst.
    + edestruct IHrtc as (?&?&->&?&?); eauto.
      do 2 eexists. split; [reflexivity|]. split; eapply rtc_l; eauto.
    + edestruct IHrtc as (?&?&->&?&?); eauto.
Qed.

Lemma rtc_gvar_inv X T : (forall T' e, Σ !! X <> Some (DFun T' e)) ->
  EGVar X ==>* T -> T = EGVar X.
Proof.
  intros HX H. remember (EGVar X) as e. revert Heqe.
  induction H; intros; subst; auto.
  inversion H; subst; auto. exfalso; eapply HX; eauto.
Qed.

Lemma rtc_atom_inv e T : (forall e', e ==> e' -> e' = e) -> e ==>* T -> T = e.
Proof.
  intros He H. induction H; auto. apply He in H. subst. auto.
Qed.

Lemma equiv_pi_inv l τ1 τ2 l' τ1' τ2' :
  EPi l τ1 τ2 ≡≡ EPi l' τ1' τ2' ->
  l = l' /\ τ1 ≡≡ τ1' /\ exists L, forall x, x ∉ L ->
                         open (EFVar x) τ2 ≡≡ open (EFVar x) τ2'.
Proof.
  intros H. apply equiv_rjoin in H as (S & H1 & H2).
  apply rtc_pi_inv in H1 as (?&?&L1&->&?&?).
  apply rtc_pi_inv in H2 as (?&?&L2&?&?&?). simplify_eq.
  split; [auto|]. split.
  - apply rjoin_equiv. eexists; eauto.
  - exists (L1 ∪ L2). intros. apply rjoin_equiv. eexists; split; [apply H0 | apply H3]; set_solver.
Qed.

Lemma equiv_prod_inv τ1 τ2 τ1' τ2' :
  EProd τ1 τ2 ≡≡ EProd τ1' τ2' -> τ1 ≡≡ τ1' /\ τ2 ≡≡ τ2'.
Proof.
  intros H. apply equiv_rjoin in H as (S & H1 & H2).
  apply rtc_prod_inv in H1 as (?&?&->&?&?).
  apply rtc_prod_inv in H2 as (?&?&?&?&?). simplify_eq.
  split; apply rjoin_equiv; eexists; eauto.
Qed.

Lemma equiv_sum_inv l τ1 τ2 l' τ1' τ2' :
  ESum l τ1 τ2 ≡≡ ESum l' τ1' τ2' -> l = l' /\ τ1 ≡≡ τ1' /\ τ2 ≡≡ τ2'.
Proof.
  intros H. apply equiv_rjoin in H as (S & H1 & H2).
  apply rtc_sum_inv in H1 as (?&?&->&?&?).
  apply rtc_sum_inv in H2 as (?&?&?&?&?). simplify_eq.
  split; auto. split; apply rjoin_equiv; eexists; eauto.
Qed.

End equiv.
End Equiv.
Import Equiv.

Module Typing.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Scheme typing_kinding_ind := Minimality for typing Sort Prop
  with kinding_typing_ind := Minimality for kinding Sort Prop.
Combined Scheme typing_kinding_mutind from typing_kinding_ind, kinding_typing_ind.

Lemma typing_lc Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> lc e) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> lc τ).
Proof.
  apply typing_kinding_mutind; intros; try solve [eauto | econstructor; eauto].
  match goal with H : ovalty _ _ |- _ => apply ovalty_oval in H as [? ?] end.
  apply oval_lc; auto.
Qed.

Lemma typing_lc_e Σ Γ e l τ : typing Σ Γ e l τ -> lc e.
Proof. apply typing_lc. Qed.
Lemma kinding_lc Σ Γ τ κ : kinding Σ Γ τ κ -> lc τ.
Proof. apply typing_lc. Qed.

Lemma weakening Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> forall Γ', Γ ⊆ Γ' -> typing Σ Γ' e l τ) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> forall Γ', Γ ⊆ Γ' -> kinding Σ Γ' τ κ).
Proof.
  apply typing_kinding_mutind; intros;
    econstructor; eauto using lookup_weaken, insert_mono;
    intros ?x ?Hx; match goal with H : forall x, x ∉ _ -> forall Γ', _ ⊆ Γ' -> _ |- _ =>
      eapply H; [exact Hx | apply insert_mono; auto] end.
Qed.

Lemma fv_cofin {A} L e (Γ : amap A) (f : atom -> A) :
  (forall x, x ∉ L -> fv (open (EFVar x) e) ⊆ dom (<[x:=f x]>Γ)) -> fv e ⊆ dom Γ.
Proof.
  intros H. destruct (exist_fresh (L ∪ fv e)) as [x Hx].
  pose proof (H x ltac:(set_solver)) as Hx'.
  pose proof (fv_open_lower e (EFVar x) 0) as Hl.
  rewrite dom_insert_L in Hx'. unfold open in Hx'. set_solver.
Qed.

Lemma typing_fv Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> fv e ⊆ dom Γ) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> fv τ ⊆ dom Γ).
Proof.
  apply typing_kinding_mutind; intros; simpl;
    repeat match goal with
    | H : forall x, x ∉ ?L -> fv (open (EFVar x) ?e) ⊆ dom (<[x:=?v]> ?Γ) |- _ =>
        apply (fv_cofin L e Γ (fun _ => v)) in H
    end; try set_solver.
  apply singleton_subseteq_l. eapply elem_of_dom_2; eauto.
Qed.

Lemma gctx_typing_wf Σ : gctx_typing Σ -> gctx_wf Σ.
Proof.
  intros H X D HX. apply H in HX. destruct HX as [? τ Hk|? τ e L Hk Hb|? l τ e κ Hk Ht];
    simpl.
  - split; [eapply kinding_lc; eauto|]. apply (typing_fv Σ) in Hk. set_solver.
  - repeat split.
    + solve [eapply typing_lc_e; eauto | eapply kinding_lc; eauto].
    + apply (typing_fv Σ) in Hk. set_solver.
    + intros s Hs. destruct (exist_fresh L) as [x Hx].
      eapply lc_body; [| eapply (kinding_lc Σ); apply (Hb x Hx) |]; auto.
    + assert (fv e ⊆ dom (∅ : tctx)); [|set_solver].
      eapply (fv_cofin L e ∅ (fun _ => (false, τ))).
      intros x Hx. rewrite insert_empty. eapply (proj2 (typing_fv Σ)). apply Hb. auto.
  - repeat split.
    + solve [eapply typing_lc_e; eauto | eapply kinding_lc; eauto].
    + apply (typing_fv Σ) in Ht. set_solver.
    + solve [eapply typing_lc_e; eauto | eapply kinding_lc; eauto].
    + apply (typing_fv Σ) in Hk. set_solver.
Qed.

Definition tctx_subst x s (Γ : tctx) : tctx := (fun lt : lexpr => (lt.1, subst x s lt.2)) <$> Γ.

Lemma tctx_subst_insert x s y l τ Γ :
  tctx_subst x s (<[y:=(l, τ)]>Γ) = <[y:=(l, subst x s τ)]>(tctx_subst x s Γ).
Proof. unfold tctx_subst. rewrite fmap_insert. auto. Qed.

Lemma tctx_subst_lookup x s y l τ Γ :
  Γ !! y = Some (l, τ) -> tctx_subst x s Γ !! y = Some (l, subst x s τ).
Proof. intros H. unfold tctx_subst. rewrite lookup_fmap. unfold lexpr in *. rewrite H. auto. Qed.

Lemma tctx_subst_dom x s Γ : dom (tctx_subst x s Γ) = dom Γ.
Proof. unfold tctx_subst. apply dom_fmap_L. Qed.

Lemma subseteq_insert_fresh (Γ0 Γ : tctx) y v :
  Γ0 ⊆ Γ -> y ∉ dom Γ -> Γ0 ⊆ <[y:=v]>Γ.
Proof.
  intros H Hy. etrans; [eauto|]. apply insert_subseteq. apply not_elem_of_dom. auto.
Qed.

Lemma pared_equiv_subst Σ (Hwf : gctx_wf Σ) x s τ1 τ2 :
  lc s -> pared_equiv Σ τ1 τ2 -> pared_equiv Σ (subst x s τ1) (subst x s τ2).
Proof.
  intros Hs H. induction H.
  - constructor.
  - eapply QRRedL; eauto. apply pared_subst; auto. apply RRefl; auto.
  - eapply QRRedR; eauto. apply pared_subst; auto. apply RRefl; auto.
Qed.

Ltac subst_binder x :=
  intros ?y ?Hy;
  match goal with
  | IH : forall z, z ∉ ?L -> _ -> _ -> _ |- _ =>
      let H := fresh "IHy" in
      pose proof (IH y ltac:(set_solver)) as H;
      rewrite lookup_insert_ne in H by set_solver;
      specialize (H ltac:(assumption));
      rewrite delete_insert_ne in H by set_solver;
      rewrite tctx_subst_insert in H;
      specialize (H ltac:(apply subseteq_insert_fresh; [assumption|];
                          rewrite tctx_subst_dom, dom_delete_L; set_solver));
      unfold open in H |- *; rewrite ?subst_open in H by auto; simpl in H;
      repeat match type of H with context [@decide ?P ?d] =>
        destruct (@decide P d); [subst; exfalso; set_solver|] end;
      exact H
  end.

Lemma subst_preservation Σ (Hwf : gctx_wf Σ) x s l' τ' Γ0 :
  typing Σ Γ0 s l' τ' -> x ∉ fv τ' ->
  (forall Δ e l τ, typing Σ Δ e l τ -> Δ !! x = Some (l', τ') ->
     Γ0 ⊆ tctx_subst x s (delete x Δ) ->
     typing Σ (tctx_subst x s (delete x Δ)) (subst x s e) l (subst x s τ)) /\
  (forall Δ τ κ, kinding Σ Δ τ κ -> Δ !! x = Some (l', τ') ->
     Γ0 ⊆ tctx_subst x s (delete x Δ) ->
     kinding Σ (tctx_subst x s (delete x Δ)) (subst x s τ) κ).
Proof.
  intros Hs Hx.
  assert (lc s) by (eapply typing_lc_e; eauto).
  apply typing_kinding_mutind; intros; simpl in *; unfold open in *;
    rewrite ?subst_open, ?subst_ite in * by auto; simpl in *.
  all: repeat match goal with
       | H : ?S !! _ = Some (DADT ?τ) |- _ =>
           let Hc := fresh in pose proof (gctx_adt Σ Hwf _ _ H) as [_ Hc];
           progress rewrite (subst_closed x s τ Hc) in *
       | H : ?S !! _ = Some (DOADT ?τ _) |- _ =>
           let Hc := fresh in pose proof (gctx_oadt Σ Hwf _ _ _ H) as [_ [Hc _]];
           progress rewrite (subst_closed x s τ Hc) in *
       | H : ?S !! _ = Some (DFun (_, ?τ) _) |- _ =>
           let Hc := fresh in pose proof (gctx_fun_ty Σ Hwf _ _ _ _ H) as [_ Hc];
           progress rewrite (subst_closed x s τ Hc) in *
       end.
  all: try solve [econstructor; eauto; try inst_cofin; subst_binder x].
  - match goal with
    | Hl : ?G !! ?z = Some (?l, ?t), Hx : ?G !! x = Some (l', τ') |- _ =>
        destruct (decide (x = z)); subst;
        [ rewrite Hx in Hl; simplify_eq; rewrite subst_fresh by auto;
          eapply (proj1 (weakening Σ)); eauto
        | econstructor; eauto; apply tctx_subst_lookup; rewrite lookup_delete_ne; auto ]
    end.
  - match goal with H : ovalty _ _ |- _ =>
      pose proof H as Hov; apply ovalty_oval in Hov as [_ Hov] end.
    rewrite subst_closed by (apply otval_fv; auto). constructor; auto.
  - econstructor; eauto. apply pared_equiv_subst; auto.
Qed.

Definition tctx_fv (Γ : tctx) : aset :=
  ⋃ ((fun kv : atom * lexpr => fv kv.2.2) <$> map_to_list Γ).

Lemma elem_of_tctx_fv z Γ : z ∈ tctx_fv Γ <-> exists i lt, Γ !! i = Some lt /\ z ∈ fv lt.2.
Proof.
  unfold tctx_fv. rewrite elem_of_union_list. split.
  - intros (S & HS & Hz). apply list_elem_of_fmap in HS as ([i lt] & -> & Hin).
    apply elem_of_map_to_list in Hin. eauto.
  - intros (i & lt & Hi & Hz). exists (fv lt.2). split; auto.
    apply list_elem_of_fmap. exists (i, lt). split; auto. apply elem_of_map_to_list. auto.
Qed.

Lemma tctx_fv_lookup Γ i l τ : Γ !! i = Some (l, τ) -> fv τ ⊆ tctx_fv Γ.
Proof. intros H z Hz. apply elem_of_tctx_fv. exists i, (l, τ). auto. Qed.

Lemma tctx_fv_insert Γ i l τ : tctx_fv (<[i:=(l,τ)]>Γ) ⊆ fv τ ∪ tctx_fv Γ.
Proof.
  intros z Hz. apply elem_of_tctx_fv in Hz as (j & lt & Hj & Hz).
  destruct (decide (i = j)); subst.
  - unfold lexpr in *. rewrite lookup_insert_eq in Hj. simplify_eq. set_solver.
  - rewrite lookup_insert_ne in Hj by auto. apply elem_of_union_r.
    apply elem_of_tctx_fv. eauto.
Qed.

Lemma tctx_subst_fresh x s Γ : x ∉ tctx_fv Γ -> tctx_subst x s Γ = Γ.
Proof.
  intros Hx. apply map_eq. intros i. unfold tctx_subst. rewrite lookup_fmap.
  destruct (Γ !! i) as [[l τ]|] eqn:E; simpl; auto.
  rewrite subst_fresh; auto. pose proof (tctx_fv_lookup _ _ _ _ E). set_solver.
Qed.

Section subst_cor.
Context (Σ : gctx) (Hwf : gctx_wf Σ).

Lemma subst_typing Γ x s l' τ' e l τ :
  typing Σ (<[x:=(l',τ')]>Γ) e l τ -> typing Σ Γ s l' τ' ->
  x ∉ dom Γ ∪ fv τ' ∪ tctx_fv Γ ->
  typing Σ Γ (subst x s e) l (subst x s τ).
Proof.
  intros He Hs Hx.
  assert (Heq : tctx_subst x s (delete x (<[x:=(l',τ')]>Γ)) = Γ).
  { rewrite delete_insert_eq, delete_id by (apply not_elem_of_dom; set_solver).
    apply tctx_subst_fresh. set_solver. }
  rewrite <- Heq. eapply subst_preservation; eauto.
  - set_solver.
  - unfold lexpr. rewrite lookup_insert_eq. auto.
  - rewrite Heq. reflexivity.
Qed.

Lemma subst_kinding Γ x s l' τ' τ κ :
  kinding Σ (<[x:=(l',τ')]>Γ) τ κ -> typing Σ Γ s l' τ' ->
  x ∉ dom Γ ∪ fv τ' ∪ tctx_fv Γ ->
  kinding Σ Γ (subst x s τ) κ.
Proof.
  intros He Hs Hx.
  assert (Heq : tctx_subst x s (delete x (<[x:=(l',τ')]>Γ)) = Γ).
  { rewrite delete_insert_eq, delete_id by (apply not_elem_of_dom; set_solver).
    apply tctx_subst_fresh. set_solver. }
  rewrite <- Heq. eapply subst_preservation; eauto.
  - set_solver.
  - unfold lexpr. rewrite lookup_insert_eq. auto.
  - rewrite Heq. reflexivity.
Qed.

Lemma open_typing Γ x s l' τ' e l τ :
  typing Σ (<[x:=(l',τ')]>Γ) (open (EFVar x) e) l (open (EFVar x) τ) ->
  typing Σ Γ s l' τ' ->
  x ∉ dom Γ ∪ fv τ' ∪ tctx_fv Γ ∪ fv e ∪ fv τ ->
  typing Σ Γ (open s e) l (open s τ).
Proof.
  intros. unfold open in *. rewrite (subst_intro x s e), (subst_intro x s τ) by set_solver.
  eapply subst_typing; eauto. set_solver.
Qed.

Lemma open_typing_nodep Γ x s l' τ' e l τ :
  typing Σ (<[x:=(l',τ')]>Γ) (open (EFVar x) e) l τ ->
  typing Σ Γ s l' τ' ->
  x ∉ dom Γ ∪ fv τ' ∪ tctx_fv Γ ∪ fv e ∪ fv τ ->
  typing Σ Γ (open s e) l τ.
Proof.
  intros. unfold open in *. rewrite (subst_intro x s e) by set_solver.
  rewrite <- (subst_fresh x s τ) by set_solver.
  eapply subst_typing; eauto. set_solver.
Qed.

Lemma open_kinding Γ x s l' τ' τ κ :
  kinding Σ (<[x:=(l',τ')]>Γ) (open (EFVar x) τ) κ ->
  typing Σ Γ s l' τ' ->
  x ∉ dom Γ ∪ fv τ' ∪ tctx_fv Γ ∪ fv τ ->
  kinding Σ Γ (open s τ) κ.
Proof.
  intros. unfold open in *. rewrite (subst_intro x s τ) by set_solver.
  eapply subst_kinding; eauto. set_solver.
Qed.

End subst_cor.

Lemma kind_le_M (κ : kind) : κ ⊑ KMixed.
Proof. destruct κ; reflexivity. Qed.

Lemma kind_le_refl (κ : kind) : κ ⊑ κ.
Proof. destruct κ; reflexivity. Qed.

Lemma kinding_M Σ Γ τ κ : kinding Σ Γ τ κ -> kinding Σ Γ τ KMixed.
Proof. intros. eapply KSub; eauto. apply kind_le_M. Qed.

Lemma otval_kinding Σ Γ ω : otval ω -> kinding Σ Γ ω KObliv.
Proof.
  induction 1.
  - eapply KSub. constructor. reflexivity.
  - apply (KBool Σ Γ true).
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma kinding_pi_inv Σ Γ l τ1 τ2 κ : kinding Σ Γ (EPi l τ1 τ2) κ ->
  (exists L κ2, forall x, x ∉ L -> kinding Σ (<[x:=(l,τ1)]>Γ) (open (EFVar x) τ2) κ2) /\
  (exists κ1, kinding Σ Γ τ1 κ1).
Proof.
  intros H. remember (EPi l τ1 τ2) as T eqn:HeqT. revert HeqT.
  induction H; intros; simplify_eq; eauto.
Qed.

Lemma kinding_prod_inv Σ Γ τ1 τ2 κ : kinding Σ Γ (EProd τ1 τ2) κ ->
  kinding Σ Γ τ1 κ /\ kinding Σ Γ τ2 κ.
Proof.
  intros H. remember (EProd τ1 τ2) as T. revert HeqT.
  induction H; intros; simplify_eq; eauto.
  destruct IHkinding as [? ?]; auto. split; eapply KSub; eauto.
Qed.

Lemma kinding_sum_inv Σ Γ l τ1 τ2 κ : kinding Σ Γ (ESum l τ1 τ2) κ ->
  exists κ', kinding Σ Γ τ1 κ' /\ kinding Σ Γ τ2 κ'.
Proof.
  intros H. remember (ESum l τ1 τ2) as T. revert HeqT.
  induction H; intros; simplify_eq; eauto.
Qed.

Ltac app_cofin :=
  match goal with H : forall x, x ∉ _ -> _ |- _ => apply H; set_solver end.

Section regularity.
Context (Σ : gctx) (Hty : gctx_typing Σ).

Lemma regularity Γ e l τ : typing Σ Γ e l τ -> kinding Σ Γ τ KMixed.
Proof.
  pose proof (gctx_typing_wf _ Hty) as Hwf.
  induction 1; try solve [eapply kinding_M; eauto; econstructor; eauto].
  all: try solve [eapply kinding_M; apply (KBool Σ Γ true)].
  all: try solve [eapply kinding_M; apply otval_kinding;
    match goal with H : ovalty _ _ |- _ => apply ovalty_oval in H as [_ ?] end; auto].
  - (* TFun *)
    match goal with H : ?S !! _ = Some _ |- _ => apply Hty in H; inversion H; subst end.
    eapply kinding_M. eapply (proj2 (weakening Σ)); eauto. apply map_empty_subseteq.
  - (* TLet *)
    pick_fresh y excluding (tctx_fv Γ).
    eapply (open_kinding Σ Hwf Γ y); [app_cofin | eauto | set_solver].
  - (* TApp *)
    apply kinding_pi_inv in IHtyping1 as [(L & κ2 & HL) _].
    pick_fresh y excluding (tctx_fv Γ).
    eapply kinding_M. eapply (open_kinding Σ Hwf Γ y); [app_cofin | eauto | set_solver].
  - (* TProj *)
    apply kinding_prod_inv in IHtyping as [? ?]. destruct b; auto.
  - (* TUnfold *)
    match goal with H : ?S !! _ = Some _ |- _ => apply Hty in H; inversion H; subst end.
    eapply kinding_M. eapply (proj2 (weakening Σ)); eauto. apply map_empty_subseteq.
Qed.

End regularity.
End Typing.
Import Typing.

Module Inv.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Lemma label_trans (l1 l2 l3 : bool) : l1 ⊑ l2 -> l2 ⊑ l3 -> l1 ⊑ l3.
Proof. destruct l1, l2, l3; cbv; tauto. Qed.

Lemma label_refl (l : bool) : l ⊑ l.
Proof. destruct l; cbv; tauto. Qed.

Lemma label_top (l : bool) : l ⊑ true.
Proof. destruct l; cbv; tauto. Qed.

Lemma label_top_inv (l : bool) : true ⊑ l -> l = true.
Proof. destruct l; cbv; tauto. Qed.

Lemma label_bot (l : bool) : false ⊑ l.
Proof. destruct l; cbv; tauto. Qed.

Lemma label_bot_inv (l : bool) : l ⊑ false -> l = false.
Proof. destruct l; cbv; tauto. Qed.

Lemma label_join_l (l1 l2 : bool) : l1 ⊑ (l1 ⊔ l2).
Proof. destruct l1, l2; cbv; tauto. Qed.

Lemma label_join_r (l1 l2 : bool) : l2 ⊑ (l1 ⊔ l2).
Proof. destruct l1, l2; cbv; tauto. Qed.

Lemma label_join_lub (l1 l2 l : bool) : l1 ⊑ l -> l2 ⊑ l -> (l1 ⊔ l2) ⊑ l.
Proof. destruct l1, l2, l; cbv; tauto. Qed.

Lemma label_join_inv (l1 l2 l : bool) : (l1 ⊔ l2) ⊑ l -> l1 ⊑ l /\ l2 ⊑ l.
Proof. destruct l1, l2, l; cbv; tauto. Qed.

#[export] Hint Resolve label_refl label_top label_bot label_join_l label_join_r : core.

Section inv.
Context (Σ : gctx) (Hwf : gctx_wf Σ).

Local Notation "a ≡≡ c" := (pared_equiv Σ a c) (at level 70).

Ltac inv_start :=
  let H := fresh in
  intros H; match type of H with typing _ _ ?e _ _ =>
    let E := fresh "E" in remember e as ee eqn:E; revert E end;
  induction H; intros; simplify_eq.

Lemma inv_abs Γ l2 τ2 e l T : typing Σ Γ (EAbs l2 τ2 e) l T ->
  exists l1 τ1 L κ, (forall x, x ∉ L -> typing Σ (<[x:=(l2,τ2)]>Γ) (open (EFVar x) e) l1 (open (EFVar x) τ1)) /\
               kinding Σ Γ τ2 κ /\ EPi l2 τ2 τ1 ≡≡ T /\ l1 ⊑ l.
Proof.
  inv_start.
  - repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (?&?&?&?&?&?&?&?); [reflexivity|].
    repeat eexists; eauto using equiv_trans, label_trans.
Qed.

Lemma inv_pair Γ e1 e2 l T : typing Σ Γ (EPair e1 e2) l T ->
  exists l1 l2 τ1 τ2, typing Σ Γ e1 l1 τ1 /\ typing Σ Γ e2 l2 τ2 /\
                 EProd τ1 τ2 ≡≡ T /\ (l1 ⊔ l2) ⊑ l.
Proof.
  inv_start.
  - repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (?&?&?&?&?&?&?&?); [reflexivity|].
    repeat eexists; eauto using equiv_trans, label_trans.
Qed.

Lemma inv_unitv Γ l T : typing Σ Γ EUnitV l T -> EUnitT ≡≡ T.
Proof.
  inv_start; eauto using equiv_refl, equiv_trans.
Qed.

Lemma inv_lit Γ b l T : typing Σ Γ (ELit b) l T -> EBool false ≡≡ T.
Proof.
  inv_start; eauto using equiv_refl, equiv_trans.
Qed.

Lemma inv_blit Γ b l T : typing Σ Γ (EBoxedLit b) l T -> EBool true ≡≡ T.
Proof.
  inv_start; eauto using equiv_refl, equiv_trans.
Qed.

Lemma inv_binj Γ b ω v l T : typing Σ Γ (EBoxedInj b ω v) l T ->
  ovalty (EBoxedInj b ω v) ω /\ ω ≡≡ T.
Proof.
  inv_start.
  - split; auto using equiv_refl.
  - edestruct IHtyping as (?&?); [reflexivity|]. eauto using equiv_trans.
Qed.

Lemma inv_inj Γ b τ e l T : typing Σ Γ (EInj false b τ e) l T ->
  exists τ1 τ2 l' κ, τ = ESum false τ1 τ2 /\ typing Σ Γ e l' (if b then τ1 else τ2) /\
                kinding Σ Γ (ESum false τ1 τ2) κ /\ ESum false τ1 τ2 ≡≡ T /\ l' ⊑ l.
Proof.
  inv_start.
  - repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (?&?&?&?&?&?&?&?&?); [reflexivity|].
    repeat eexists; eauto using equiv_trans, label_trans.
Qed.

Lemma inv_oinj Γ b τ e l T : typing Σ Γ (EInj true b τ e) l T ->
  exists τ1 τ2, τ = ESum true τ1 τ2 /\ typing Σ Γ e false (if b then τ1 else τ2) /\
           kinding Σ Γ (ESum true τ1 τ2) KObliv /\ ESum true τ1 τ2 ≡≡ T.
Proof.
  inv_start.
  - repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (?&?&?&?&?&?); [reflexivity|].
    repeat eexists; eauto using equiv_trans, label_trans.
Qed.

Lemma inv_fold Γ X e l T : typing Σ Γ (EFold X e) l T ->
  exists τ l', Σ !! X = Some (DADT τ) /\ typing Σ Γ e l' τ /\ EGVar X ≡≡ T /\ l' ⊑ l.
Proof.
  inv_start.
  - repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (?&?&?&?&?&?); [reflexivity|].
    repeat eexists; eauto using equiv_trans, label_trans.
Qed.

Lemma inv_oif Γ e0 e1 e2 l T : typing Σ Γ (EIte true e0 e1 e2) l T ->
  l = true /\ exists l1 l2 τ κ, typing Σ Γ e0 false (EBool true) /\
                         typing Σ Γ e1 l1 τ /\ typing Σ Γ e2 l2 τ /\
                         kinding Σ Γ τ κ /\ τ ≡≡ T.
Proof.
  inv_start.
  - split; [reflexivity|]. repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (->&?&?&?&?&?&?&?&?&?); [reflexivity|].
    split; [apply label_top_inv; auto|].
    repeat eexists; eauto using equiv_trans, label_trans.
Qed.

Lemma inv_gvar Γ x0 l T : typing Σ Γ (EGVar x0) l T -> exists T' e, Σ !! x0 = Some (DFun T' e).
Proof. inv_start; eauto. Qed.

Lemma inv_mux Γ e0 e1 e2 l T : typing Σ Γ (EMux e0 e1 e2) l T ->
  exists τ, typing Σ Γ e0 false (EBool true) /\ typing Σ Γ e1 false τ /\
       typing Σ Γ e2 false τ /\ kinding Σ Γ τ KObliv /\ τ ≡≡ T.
Proof.
  inv_start.
  - repeat eexists; eauto using equiv_refl.
  - edestruct IHtyping as (?&?&?&?&?&?); [reflexivity|].
    repeat eexists; eauto using equiv_trans.
Qed.

End inv.
End Inv.
Import Inv.

Module Pres.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section pres.
Context (Σ : gctx) (Hty : gctx_typing Σ).

Local Notation "a ==> c" := (pared Σ a c).
Local Notation "a ≡≡ c" := (pared_equiv Σ a c) (at level 70).

Lemma Hwf : gctx_wf Σ.
Proof. apply gctx_typing_wf; auto. Qed.

Lemma conv Γ e l τ' τ κ : typing Σ Γ e l τ' -> τ' ≡≡ τ -> kinding Σ Γ τ κ -> typing Σ Γ e l τ.
Proof. intros. eapply TConv; eauto. Qed.

Lemma label_raise Γ e l' l τ : typing Σ Γ e l' τ -> l' ⊑ l -> typing Σ Γ e l τ.
Proof.
  intros. eapply TConv; eauto using equiv_refl. eapply regularity; eauto.
Qed.

Lemma open_pared_arg τ e e' : lc (open e τ) -> e ==> e' -> open e τ ==> open e' τ.
Proof.
  intros H He. assert (lc e) by (eapply pared_lc_l; eauto using Hwf).
  apply (pared_open_refl Σ Hwf ∅); auto.
  intros. eapply lc_body; eauto.
Qed.

Lemma ins_sub (Γ : tctx) x y vx vy :
  x <> y -> y ∉ dom Γ -> <[x:=vx]>Γ ⊆ <[x:=vx]>(<[y:=vy]>Γ).
Proof.
  intros. apply insert_mono. apply insert_subseteq. apply not_elem_of_dom. auto.
Qed.

Lemma ctx_conv_typing Γ x y l0 τa τb e l T κa κb :
  typing Σ (<[x:=(l0,τa)]>Γ) (open (EFVar x) e) l (open (EFVar x) T) ->
  kinding Σ Γ τa κa -> kinding Σ Γ τb κb -> τb ≡≡ τa ->
  x ∉ dom Γ ∪ tctx_fv Γ ∪ fv τa ∪ fv τb ∪ fv e ∪ fv T ∪ {[y]} -> y ∉ dom Γ ->
  typing Σ (<[y:=(l0,τb)]>Γ) (open (EFVar y) e) l (open (EFVar y) T).
Proof.
  intros H Ha Hb Heq Hx Hy.
  assert (Hwk : forall τ κ, kinding Σ Γ τ κ -> kinding Σ (<[y:=(l0,τb)]>Γ) τ κ).
  { intros. eapply (proj2 (weakening Σ)); eauto. apply insert_subseteq.
    apply not_elem_of_dom; auto. }
  eapply (proj1 (weakening Σ)) in H; [|apply (ins_sub _ x y); auto; set_solver].
  unfold open in *.
  rewrite (subst_intro x (EFVar y) e), (subst_intro x (EFVar y) T) by set_solver.
  eapply (subst_typing Σ Hwf); eauto.
  - eapply TConv; [econstructor; [unfold lexpr; rewrite lookup_insert_eq; eauto | eauto] | eauto | eauto | apply label_refl].
  - pose proof (tctx_fv_insert Γ y l0 τb). rewrite dom_insert_L. set_solver.
Qed.

Lemma ctx_conv_kinding Γ x y l0 τa τb T κ κa κb :
  kinding Σ (<[x:=(l0,τa)]>Γ) (open (EFVar x) T) κ ->
  kinding Σ Γ τa κa -> kinding Σ Γ τb κb -> τb ≡≡ τa ->
  x ∉ dom Γ ∪ tctx_fv Γ ∪ fv τa ∪ fv τb ∪ fv T ∪ {[y]} -> y ∉ dom Γ ->
  kinding Σ (<[y:=(l0,τb)]>Γ) (open (EFVar y) T) κ.
Proof.
  intros H Ha Hb Heq Hx Hy.
  assert (Hwk : forall τ κ, kinding Σ Γ τ κ -> kinding Σ (<[y:=(l0,τb)]>Γ) τ κ).
  { intros. eapply (proj2 (weakening Σ)); eauto. apply insert_subseteq.
    apply not_elem_of_dom; auto. }
  eapply (proj2 (weakening Σ)) in H; [|apply (ins_sub _ x y); auto; set_solver].
  unfold open in *.
  rewrite (subst_intro x (EFVar y) T) by set_solver.
  eapply (subst_kinding Σ Hwf); eauto.
  - eapply TConv; [econstructor; [unfold lexpr; rewrite lookup_insert_eq; eauto | eauto] | eauto | eauto | apply label_refl].
  - pose proof (tctx_fv_insert Γ y l0 τb). rewrite dom_insert_L. set_solver.
Qed.


Lemma ovalty_typing Γ v ω : ovalty v ω -> typing Σ Γ v false ω.
Proof.
  induction 1.
  - apply TUnit.
  - apply TBoxedLit.
  - eapply TPair; eauto.
  - apply TBoxedInj. constructor; auto.
Qed.

Lemma equiv_otval_rtc τ ω : otval ω -> τ ≡≡ ω -> rtc (pared Σ) τ ω.
Proof.
  intros Hω H. apply (equiv_rjoin Σ) in H as (S & H1 & H2).
  apply (otval_rtc Σ) in H2; auto. subst. auto.
Qed.

Lemma oval_canonical Γ v l τ ω : oval v -> typing Σ Γ v l τ -> otval ω -> τ ≡≡ ω -> ovalty v ω.
Proof.
  intros Hv. revert l τ ω. induction Hv; intros l τ ω0 Ht Hω Heq.
  - apply (inv_unitv Σ Hwf) in Ht. assert (EUnitT = ω0); [|subst; constructor].
    eapply (rjoin_otval Σ); [constructor | exact Hω | eapply (equiv_trans Σ Hwf); eauto].
  - apply (inv_blit Σ Hwf) in Ht. assert (EBool true = ω0); [|subst; constructor].
    eapply (rjoin_otval Σ); [constructor | exact Hω | eapply (equiv_trans Σ Hwf); eauto].
  - apply (inv_pair Σ Hwf) in Ht as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hq & _).
    pose proof (equiv_otval_rtc _ _ Hω (equiv_trans Σ Hwf _ _ _ Hq Heq)) as Hr.
    apply (rtc_prod_inv Σ) in Hr as (ω1 & ω2 & -> & Hr1 & Hr2).
    inversion Hω; subst.
    constructor; [eapply IHHv1 | eapply IHHv2]; eauto using rtc_equiv.
  - apply (inv_binj Σ Hwf) in Ht as [Hov Hq].
    pose proof Hov as Hov'. apply ovalty_oval in Hov' as [_ ?].
    assert (ω = ω0) by (eapply (rjoin_otval Σ); [auto | exact Hω | eapply (equiv_trans Σ Hwf); eauto]).
    subst. auto.
Qed.

Lemma woval_canonical Γ v l τ : woval v -> typing Σ Γ v l τ ->
  exists ω, otval ω /\ τ ≡≡ ω.
Proof.
  intros Hv. revert l τ. induction Hv; intros l τ Ht.
  - apply (inv_unitv Σ Hwf) in Ht. exists EUnitT. split; [constructor|].
    apply equiv_sym; auto.
  - apply (inv_blit Σ Hwf) in Ht. exists (EBool true). split; [constructor|].
    apply equiv_sym; auto.
  - apply (inv_pair Σ Hwf) in Ht as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hq & _).
    destruct (IHHv1 _ _ H1) as (ω1 & ? & Hq1).
    destruct (IHHv2 _ _ H2) as (ω2 & ? & Hq2).
    exists (EProd ω1 ω2). split; [constructor; auto|].
    eapply equiv_trans; [apply Hwf| apply equiv_sym; eauto |].
    apply rtc_equiv. apply (rtc_prod Σ); auto using equiv_otval_rtc.
    all: solve [apply otval_lc; auto | eapply kinding_lc; eapply regularity; eauto].
  - apply (inv_binj Σ Hwf) in Ht as [Hov Hq].
    pose proof Hov as Hov'. apply ovalty_oval in Hov' as [_ ?].
    exists ω. split; auto. apply equiv_sym; auto.
  - apply (inv_oif Σ Hwf) in Ht as (_ & l1 & l2 & τ' & κ & _ & H1 & _ & _ & Hq).
    destruct (IHHv1 _ _ H1) as (ω & ? & Hq1).
    exists ω. split; auto. eapply equiv_trans; [apply Hwf| apply equiv_sym; eauto | auto].
Qed.


Lemma rtc_open_arg τ a a' : lc (open a τ) -> rtc (pared Σ) a a' -> rtc (pared Σ) (open a τ) (open a' τ).
Proof.
  intros Hl H. induction H; [apply rtc_refl|].
  assert (lc x) by (eapply pared_lc_l; eauto using Hwf).
  assert (lc y) by (eapply pared_lc_r; eauto using Hwf).
  eapply rtc_l; [apply open_pared_arg; eauto|].
  apply IHrtc. apply (lc_body x); auto.
Qed.

Lemma rtc_inj l b A A' e e' : rtc (pared Σ) A A' -> rtc (pared Σ) e e' -> lc A' -> lc e ->
  rtc (pared Σ) (EInj l b A e) (EInj l b A' e').
Proof.
  intros HA He HA' Hle. transitivity (EInj l b A' e).
  - clear He. induction HA; [apply rtc_refl|]. eapply rtc_l; [|eauto].
    apply RCgrInj; auto. apply RRefl; auto.
  - assert (lc A') by auto. clear HA. induction He; [apply rtc_refl|].
    eapply rtc_l; [|apply IHHe; eapply pared_lc_r; eauto using Hwf].
    apply RCgrInj; auto. apply RRefl; auto.
Qed.

Lemma open_typing_gen Γ x s l' τ' e l T :
  typing Σ (<[x:=(l',τ')]>Γ) (open (EFVar x) e) l T ->
  typing Σ Γ s l' τ' ->
  x ∉ dom Γ ∪ fv τ' ∪ tctx_fv Γ ∪ fv e ->
  typing Σ Γ (open s e) l (subst x s T).
Proof.
  intros. unfold open in *. rewrite (subst_intro x s e) by set_solver.
  eapply subst_typing; eauto using Hwf. set_solver.
Qed.

Lemma subst_open_inj x s b A τ :
  lc s -> x ∉ fv A ∪ fv τ ->
  subst x s (open (EInj false b A (EFVar x)) τ) = open (EInj false b A s) τ.
Proof.
  intros. unfold open. rewrite subst_open by auto. simpl.
  rewrite !subst_fresh by set_solver. case_decide; congruence.
Qed.

Lemma pared_sum_inv l τ1 τ2 T : pared Σ (ESum l τ1 τ2) T ->
  exists τ1' τ2', T = ESum l τ1' τ2' /\ pared Σ τ1 τ1' /\ pared Σ τ2 τ2'.
Proof.
  intros H. inversion H; subst; eauto.
  match goal with H : lc _ |- _ => inversion H; subst end.
  do 2 eexists; split; eauto using RRefl.
Qed.

End pres.
End Pres.
Import Pres.

Module Pres2.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section pres2.
Context (Σ : gctx) (Hty : gctx_typing Σ).

Local Notation "a ==> c" := (pared Σ a c).
Local Notation "a ≡≡ c" := (pared_equiv Σ a c) (at level 70).

Ltac pared_inv :=
  match goal with
  | Hp : pared _ ?e ?e' |- typing _ _ ?e' _ _ => inversion Hp; subst
  | Hp : pared _ ?e ?e' |- kinding _ _ ?e' _ => inversion Hp; subst
  end.

Ltac cofin_ih :=
  intros ?y ?Hy;
  match goal with
  | IH : forall x, x ∉ ?L -> forall e', pared _ (open (EFVar x) ?u) e' -> _,
    Hr : forall x, x ∉ ?L' -> pared _ (open (EFVar x) ?u) (open (EFVar x) ?u') |- _ =>
      apply IH; [set_solver | apply Hr; set_solver]
  end.

Ltac lbl := cbv; repeat match goal with |- context [if ?l then _ else _] => is_var l; destruct l end; simpl; tauto.

Ltac oif_contra := match goal with H : typing _ _ (EIte true _ _ _) _ _ |- _ =>
   apply (inv_oif _ (Hwf _ Hty)) in H as [Hc _]; cbv in Hc; discriminate end.

Lemma pared_preservation :
  (forall Γ e l τ, typing Σ Γ e l τ -> forall e', e ==> e' -> typing Σ Γ e' l τ) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> forall τ', τ ==> τ' -> kinding Σ Γ τ' κ).
Proof.
  pose proof (Hwf Σ Hty) as Hwf'.
  apply typing_kinding_mutind; intros; pared_inv.
  all: try solve [econstructor; eauto].
  all: try solve [econstructor; eauto; inst_cofin; cofin_ih].
  all: idtac.
  - (* 1 TFun RFun *)
    rewrite H in H2. simplify_eq. apply Hty in H. inversion H; subst.
    eapply (proj1 (weakening Σ)); eauto. apply map_empty_subseteq.
  - (* 2 TAbs RCgrAbs *)
    assert (Ho : typing Σ Γ (EAbs l2 τ2 e) l1 (EPi l2 τ2 τ1)) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    assert (Hk' : kinding Σ Γ τ' κ) by auto.
    apply (conv Σ _ _ _ (EPi l2 τ' τ1) _ KMixed); auto.
    + eapply TAbs; [|eauto].
      inst_cofin. intros y Hy. pick_fresh z excluding (tctx_fv Γ).
      eapply (ctx_conv_typing Σ Hty Γ z y l2 τ2 τ' e'0 l1 τ1 κ κ); eauto.
      * apply H0; [set_solver | apply H9; set_solver].
      * apply pared_equiv_r; auto.
      * set_solver.
      * set_solver.
    + apply pared_equiv_r. apply RCgrPi with (L := L); auto.
      intros. apply RRefl. eapply kinding_lc. eapply regularity; eauto.
  - (* 3 TLet RLet *)
    assert (Ho : typing Σ Γ (ELet e1 e2) (l1 ⊔ l2) (open e1 τ2)) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    pick_fresh z excluding (tctx_fv Γ).
    eapply TConv with (τ' := open e1' τ2); [ | | eauto | apply label_join_r].
    + eapply (open_typing Σ Hwf' Γ z); [apply H2; [set_solver| apply H9; set_solver] | eauto | set_solver].
    + apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
  - (* 4 TLet RCgrLet *)
    assert (Ho : typing Σ Γ (ELet e1 e2) (l1 ⊔ l2) (open e1 τ2)) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    eapply TConv with (τ' := open e1' τ2); [ | | eauto | apply label_refl].
    + eapply TLet; [eauto | inst_cofin; cofin_ih | reflexivity].
    + apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
  - (* 5 TApp RApp *)
    assert (Habs : typing Σ Γ (EAbs l τ e2') l1 (EPi l2 τ2 τ1)).
    { apply H0. apply RCgrAbs with (L := L); auto. apply RRefl; auto. }
    apply (inv_abs Σ Hwf') in Habs as (l1' & τ1' & L' & κ' & Hb & Hkτ & Hq & Hl).
    apply (equiv_pi_inv Σ) in Hq as (<- & Hq1 & L'' & Hq2).
    assert (Ho : typing Σ Γ (EApp (EAbs l τ e3) e2) l1 (open e2 τ1)) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    assert (He1 : typing Σ Γ e1' l τ).
    { eapply (conv Σ); [eauto | apply equiv_sym; eauto | eauto]. }
    assert (lc e1') by (eapply typing_lc_e; eauto).
    pick_fresh z excluding (tctx_fv Γ).
    eapply TConv with (τ' := open e1' τ1'); [ | | eauto | eauto ].
    + eapply (open_typing Σ Hwf' Γ z); [apply Hb; set_solver | eauto | set_solver].
    + apply (equiv_trans Σ Hwf' _ (open e1' τ1)).
      * unfold open. rewrite (subst_intro z e1' τ1'), (subst_intro z e1' τ1) by set_solver.
        apply pared_equiv_subst; auto. apply Hq2. set_solver.
      * apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
    + exact Hwf'.
  - (* 6 TApp ROADT *)
    apply (inv_gvar Σ) in H as (?&?&?). congruence.
  - (* 7 TApp ROIfApp *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l1 (EPi l2 τ2 τ1)).
    { apply H0. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    pose proof (regularity Σ Hty _ _ _ _ H) as Hkpi.
    assert (Ho : typing Σ Γ (EApp (EIte true (EBoxedLit b) e0 e3) e2) true (open e2 τ1)) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    assert (He : typing Σ Γ e'0 l2 τ2) by auto.
    assert (Hq' : pared_equiv Σ (open e'0 τ1) (open e2 τ1)).
    { apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto. }
    eapply TOIf; [eauto | | | eauto].
    + eapply (conv Σ); [ | exact Hq' | eauto]. econstructor; [eapply (conv Σ); eauto | eauto].
    + eapply (conv Σ); [ | exact Hq' | eauto]. econstructor; [eapply (conv Σ); eauto | eauto].
  - (* 8 TApp RCgrApp *)
    assert (Ho : typing Σ Γ (EApp e1 e2) l1 (open e2 τ1)) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    eapply (conv Σ); [econstructor; eauto | | eauto].
    apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
  - (* 9 TProj RProj *)
    assert (Hp : typing Σ Γ (EPair e1' e2') l (EProd τ1 τ2)) by (apply H0; apply RCgrPair; auto).
    apply (inv_pair Σ Hwf') in Hp as (la & lb & A & B & Ha & Hb & Hq & Hl).
    apply (equiv_prod_inv Σ) in Hq as [Hq1 Hq2].
    apply label_join_inv in Hl as [? ?].
    pose proof (regularity Σ Hty _ _ _ _ H) as Hk. apply kinding_prod_inv in Hk as [? ?].
    destruct b; eapply TConv; eauto.
  - (* 10 TProj ROIfProj *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b0) e1' e2') l (EProd τ1 τ2)).
    { apply H0. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    pose proof (regularity Σ Hty _ _ _ _ H) as Hk.
    pose proof Hk as Hk'. apply kinding_prod_inv in Hk' as [? ?].
    eapply TOIf; [eauto | | | ].
    + econstructor. eapply (conv Σ); eauto.
    + econstructor. eapply (conv Σ); eauto.
    + destruct b; eauto.
  - (* 11 TInj RCgrInj *)
    apply (pared_sum_inv Σ) in H10 as (τ1' & τ2' & -> & Hp1 & Hp2).
    assert (Hk' : kinding Σ Γ (ESum false τ1' τ2') κ) by (apply H2; apply RCgrSum; auto).
    pose proof Hk' as Hk''. apply kinding_sum_inv in Hk'' as (κ'' & ? & ?).
    eapply (conv Σ); [ | | eauto].
    + eapply TInj; [ | eauto]. eapply (conv Σ); [apply H0; eauto | | ].
      * destruct b; apply pared_equiv_l; auto.
      * destruct b; eauto.
    + apply pared_equiv_r. apply RCgrSum; auto.
  - (* 12 TIf RIf *)
    destruct b; simpl; (eapply TConv; [eauto | apply equiv_refl | eauto | lbl]).
  - (* 13 TIf ROIfIf *)
    oif_contra.
  - (* 14 TIf RCgrIf *)
    eapply (conv Σ); [ | | exact H5].
    + eapply TIf; eauto. apply H6. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
    + apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
  - (* 15 TIfNoDep RIf *)
    destruct b; simpl; (eapply TConv; [eauto | apply equiv_refl | eapply regularity; eauto | lbl]).
  - (* 16 TIfNoDep ROIfIf *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l0 (EBool false)).
    { apply H0. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    pose proof (regularity Σ Hty _ _ _ _ H1) as Hk.
    assert (Hkb : kinding Σ Γ (EBool false) KPublic) by apply (KBool Σ Γ false).
    eapply TOIf; [eauto | eapply TIfNoDep | eapply TIfNoDep | eauto].
    all: try solve [eapply (conv Σ); eauto | eauto | reflexivity].
  - (* 17 TCase RCase *)
    assert (Hi : typing Σ Γ (EInj false b τ0 e0') false (ESum false τ1 τ2)).
    { apply H0. apply RCgrInj; auto. apply RRefl; auto. }
    apply (inv_inj Σ Hwf') in Hi as (τ1' & τ2' & l' & κ' & -> & He0 & Hk0 & Hq & Hl).
    apply label_bot_inv in Hl. subst l'.
    pose proof Hq as Hq'. apply (equiv_sum_inv Σ) in Hq' as (_ & Hq1 & Hq2).
    pose proof (regularity Σ Hty _ _ _ _ H) as Hks. apply kinding_sum_inv in Hks as (κs & Hk1 & Hk2).
    assert (Hl0 : lc e0') by (eapply typing_lc_e; eauto).
    assert (Hl3 : lc e3) by (eapply pared_lc_l; eauto).
    apply (equiv_rjoin Σ) in Hq as (S & HS1 & HS2).
    assert (HlS : lc S) by (eapply (rtc_lc_r Σ Hwf'); [exact HS2 | eapply kinding_lc; eapply regularity; eauto]).
    pick_fresh z excluding (tctx_fv Γ).
    destruct b; simpl in He0.
    + assert (He : typing Σ Γ e0' false τ1) by (eapply (conv Σ); eauto).
      pose proof (open_typing_gen Σ Hty Γ z e0' false τ1 e1' l1 _
        ltac:(apply H2; [set_solver | apply H13; set_solver]) He ltac:(set_solver)) as Hb.
      rewrite (subst_open_inj Σ Hty) in Hb by (auto; set_solver).
      eapply TConv; [exact Hb | | exact H5 | apply label_join_l].
      apply (rjoin_equiv Σ). exists (open (EInj false true S e0') τ). split.
      * apply (rtc_open_arg Σ Hty); [eapply kinding_lc; eapply regularity; eauto | ].
        apply (rtc_inj Σ Hty); auto using rtc_refl.
      * apply (rtc_open_arg Σ Hty); [eapply kinding_lc; eauto | ].
        apply (rtc_inj Σ Hty); auto. apply rtc_once; auto.
    + assert (He : typing Σ Γ e0' false τ2) by (eapply (conv Σ); eauto).
      pose proof (open_typing_gen Σ Hty Γ z e0' false τ2 e2' l2 _
        ltac:(apply H4; [set_solver | apply H15; set_solver]) He ltac:(set_solver)) as Hb.
      rewrite (subst_open_inj Σ Hty) in Hb by (auto; set_solver).
      eapply TConv; [exact Hb | | exact H5 | apply label_join_r].
      apply (rjoin_equiv Σ). exists (open (EInj false false S e0') τ). split.
      * apply (rtc_open_arg Σ Hty); [eapply kinding_lc; eapply regularity; eauto | ].
        apply (rtc_inj Σ Hty); auto using rtc_refl.
      * apply (rtc_open_arg Σ Hty); [eapply kinding_lc; eauto | ].
        apply (rtc_inj Σ Hty); auto. apply rtc_once; auto.
  - (* 18 TCase ROIfCase *)
    oif_contra.
  - (* 19 TCase RCgrCase *)
    eapply (conv Σ); [ | | exact H5].
    + eapply TCase with (τ := τ) (τ1 := τ1) (τ2 := τ2);
        [eauto | inst_cofin; cofin_ih | inst_cofin; cofin_ih | | reflexivity].
      apply H6. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
    + apply pared_equiv_r. eapply open_pared_arg; eauto. eapply kinding_lc; eauto.
  - (* 20 TCaseNoDep RCase *)
    assert (Hi : typing Σ Γ (EInj false b τ0 e0') l0 (ESum false τ1 τ2)).
    { apply H0. apply RCgrInj; auto. apply RRefl; auto. }
    apply (inv_inj Σ Hwf') in Hi as (τ1' & τ2' & l' & κ' & -> & He0 & Hk0 & Hq & Hl).
    apply (equiv_sum_inv Σ) in Hq as (_ & Hq1 & Hq2).
    pose proof (regularity Σ Hty _ _ _ _ H) as Hks. apply kinding_sum_inv in Hks as (κs & Hk1 & Hk2).
    pick_fresh z excluding (tctx_fv Γ).
    destruct b; simpl in He0; simpl.
    + assert (He : typing Σ Γ e0' l0 τ1) by (eapply TConv; eauto).
      eapply TConv; [eapply (open_typing_nodep Σ Hwf' Γ z);
        [apply H2; [set_solver | apply H13; set_solver] | exact He | set_solver]
        | apply equiv_refl | eauto | lbl].
    + assert (He : typing Σ Γ e0' l0 τ2) by (eapply TConv; eauto).
      eapply TConv; [eapply (open_typing_nodep Σ Hwf' Γ z);
        [apply H4; [set_solver | apply H15; set_solver] | exact He | set_solver]
        | apply equiv_refl | eauto | lbl].
  - (* 21 TCaseNoDep ROIfCase *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l0 (ESum false τ1 τ2)).
    { apply H0. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    pose proof (regularity Σ Hty _ _ _ _ H) as Hk.
    eapply TOIf; [eauto | eapply TCaseNoDep with (l0 := true) | eapply TCaseNoDep with (l0 := true) | eauto].
    all: try solve [eapply TConv; eauto | inst_cofin; cofin_ih | eauto | reflexivity].
  - (* 22 TUnfold RFold *)
    assert (Hf : typing Σ Γ (EFold X' e') l (EGVar X)) by (apply H1; apply RCgrFold; auto).
    apply (inv_fold Σ Hwf') in Hf as (τ'' & l' & HX' & He & Hq & Hl).
    assert (X' = X).
    { apply (equiv_rjoin Σ) in Hq as (S & HS1 & HS2).
      apply (rtc_gvar_inv Σ) in HS1; [|intros ? ? ?; congruence].
      apply (rtc_gvar_inv Σ) in HS2; [|intros ? ? ?; congruence]. congruence. }
    subst. rewrite H in HX'. simplify_eq.
    eapply TConv; [eauto | apply equiv_refl | eapply regularity; eauto | auto].
  - (* 23 TUnfold ROIfUnfold *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l (EGVar X)).
    { apply H1. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    assert (Ho : typing Σ Γ (EUnfold X (EIte true (EBoxedLit b) e1 e2)) true τ) by (econstructor; eauto).
    pose proof (regularity Σ Hty _ _ _ _ Ho) as Hk.
    assert (Hkx : kinding Σ Γ (EGVar X) KPublic) by (econstructor; eauto).
    eapply TOIf; [eauto | | | eauto]; econstructor; eauto; eapply (conv Σ); eauto.
  - (* 24 TSec RSec *)
    eapply TConv; [apply TBoxedLit | apply equiv_refl | apply (KBool Σ Γ true) | apply label_bot].
  - (* 25 TSec ROIfSec *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l (EBool false)).
    { apply H0. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    assert (Hkb : kinding Σ Γ (EBool false) KPublic) by apply (KBool Σ Γ false).
    eapply TOIf; [eauto | | | apply (KBool Σ Γ true)]; econstructor; eapply (conv Σ); eauto.
  - (* 26 TMux RMux *)
    destruct b; simpl; eauto.
  - (* 27 TOInj ROInj *)
    apply TBoxedInj. inversion H8; subst. constructor.
    + eapply (oval_canonical Σ Hty); eauto. destruct b; auto. apply equiv_refl.
    + destruct b; auto.
  - (* 28 TOInj RCgrInj *)
    apply (pared_sum_inv Σ) in H10 as (τ1' & τ2' & -> & Hp1 & Hp2).
    assert (Hk' : kinding Σ Γ (ESum true τ1' τ2') KObliv) by (apply H2; apply RCgrSum; auto).
    pose proof Hk' as Hk''. apply kinding_sum_inv in Hk'' as (κ'' & ? & ?).
    eapply (conv Σ); [ | | eauto].
    + eapply TOInj; [ | eauto]. eapply (conv Σ); [apply H0; eauto | | ].
      * destruct b; apply pared_equiv_l; auto.
      * destruct b; eauto.
    + apply pared_equiv_r. apply RCgrSum; auto.
  - (* 29 TOIf ROIf *)
    destruct b; simpl; (eapply TConv; [eauto | apply equiv_refl | eauto | apply label_top]).
  - (* 30 TOCase ROCase *)
    pose proof (regularity Σ Hty _ _ _ _ H) as Hks. apply kinding_sum_inv in Hks as (κs & Hk1 & Hk2).
    apply (inv_binj Σ Hwf') in H as [Hov Hq].
    apply (equiv_sum_inv Σ) in Hq as (_ & Hq1 & Hq2).
    inversion Hov; subst.
    assert (Hv : typing Σ Γ v false (if b then τ1 else τ2)).
    { destruct b; (eapply TConv; [apply (ovalty_typing Σ); eauto | eauto | eauto | apply label_refl]). }
    assert (Hv1 : typing Σ Γ v1 false τ1).
    { eapply TConv; [apply (ovalty_typing Σ); eauto | eauto | eauto | apply label_refl]. }
    assert (Hv2 : typing Σ Γ v2 false τ2).
    { eapply TConv; [apply (ovalty_typing Σ); eauto | eauto | eauto | apply label_refl]. }
    pick_fresh z excluding (tctx_fv Γ).
    assert (B1 : forall s, typing Σ Γ s false τ1 -> typing Σ Γ (open s e1') l1 τ).
    { intros s Hs. eapply (open_typing_nodep Σ Hwf' Γ z);
        [apply H2; [set_solver | apply H15; set_solver] | exact Hs | set_solver]. }
    assert (B2 : forall s, typing Σ Γ s false τ2 -> typing Σ Γ (open s e2') l2 τ).
    { intros s Hs. eapply (open_typing_nodep Σ Hwf' Γ z);
        [apply H4; [set_solver | apply H16; set_solver] | exact Hs | set_solver]. }
    eapply TOIf; [apply TBoxedLit | | | eauto]; destruct b; simpl in *; eauto.
  - (* 31 TTape RTapeOIf *)
    assert (Hif : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l τ).
    { apply H0. apply RCgrIf; auto. apply RRefl; constructor. }
    apply (inv_oif Σ Hwf') in Hif as (-> & la & lb & τ' & κ' & Hb0 & Ha & Hb & Hkτ & Hq).
    eapply TMux; eauto; econstructor; eauto; eapply (conv Σ); eauto.
  - (* 32 TTape RTapePair *)
    assert (Hp : typing Σ Γ (EPair e1' e2') l τ) by (apply H0; apply RCgrPair; auto).
    assert (W1 : woval e1') by (apply (woval_pared Σ e1); auto).
    assert (W2 : woval e2') by (apply (woval_pared Σ e2); auto).
    pose proof (woval_canonical Σ Hty _ _ _ _ (OWPair _ _ W1 W2) Hp) as (ω & Hω & Hqω).
    apply (inv_pair Σ Hwf') in Hp as (la & lb & A & B & Ha & Hb & Hq & Hl).
    pose proof (equiv_otval_rtc Σ _ _ Hω (equiv_trans Σ Hwf' _ _ _ Hq Hqω)) as Hr.
    apply (rtc_prod_inv Σ) in Hr as (ω1 & ω2 & -> & Hr1 & Hr2).
    inversion Hω; subst.
    eapply TConv; [ | apply equiv_sym; exact Hqω | exact H1 | apply label_refl].
    eapply TPair with (l1 := false) (l2 := false); [ | | reflexivity];
      (eapply TTape; [eapply (conv Σ); [eauto | apply rtc_equiv; eauto | apply otval_kinding; auto]
                     | apply otval_kinding; auto]).
  - (* 33 TTape RTapeUnitV *)
    apply (inv_unitv Σ Hwf') in H. eapply TConv; [apply TUnit | eauto | eauto | apply label_refl].
  - (* 34 *)
    apply (inv_blit Σ Hwf') in H. eapply TConv; [apply TBoxedLit | eauto | eauto | apply label_refl].
  - (* 35 *)
    apply (inv_binj Σ Hwf') in H as [? ?]. eapply TConv; [apply TBoxedInj; eauto | eauto | eauto | apply label_refl].
  - (* 36 KADT RFun *)
    congruence.
  - (* 37 KPi RCgrPi *)
    assert (Hk' : kinding Σ Γ τ1' κ1) by auto.
    eapply KPi; [|eauto].
    inst_cofin. intros y Hy. pick_fresh z excluding (tctx_fv Γ).
    eapply (ctx_conv_kinding Σ Hty Γ z y l τ1 τ1' τ2' κ2 κ1 κ1); eauto.
    * apply H0; [set_solver | apply H9; set_solver].
    * apply pared_equiv_r; auto.
    * set_solver.
    * set_solver.
  - (* 38 KOADT ROADT *)
    rewrite H in H5. simplify_eq.
    pose proof H as Hd. apply Hty in Hd. inversion Hd; subst.
    pick_fresh z excluding (tctx_fv Γ).
    eapply (open_kinding Σ Hwf' Γ z); [ | eauto | set_solver].
    eapply (proj2 (weakening Σ)); [ match goal with Hb : forall x, x ∉ _ -> kinding _ _ _ _ |- _ => apply Hb; set_solver end |].
    rewrite <- insert_empty. apply insert_mono. apply map_empty_subseteq.
  - (* 39 KOADT RCgrApp *)
    apply (ConflA.inv_gvar Σ) in H5 as [-> | (?&?&?&->)]; [|congruence].
    econstructor; eauto.
  - (* 40 KIf RIf *)
    destruct b; simpl; eauto.
  - (* 41 KIf ROIfIf *)
    oif_contra.
  - (* 42 KCase RCase *)
    assert (Hi : typing Σ Γ (EInj false b τ e0') false (ESum false τ1' τ2')).
    { apply H0. apply RCgrInj; auto. apply RRefl; auto. }
    apply (inv_inj Σ Hwf') in Hi as (τa & τb & l' & κ' & -> & He0 & Hk0 & Hq & Hl).
    apply label_bot_inv in Hl. subst l'.
    apply (equiv_sum_inv Σ) in Hq as (_ & Hq1 & Hq2).
    pose proof (regularity Σ Hty _ _ _ _ H) as Hks. apply kinding_sum_inv in Hks as (κs & Hk1 & Hk2).
    pick_fresh z excluding (tctx_fv Γ).
    destruct b; simpl in He0; simpl.
    + eapply (open_kinding Σ Hwf' Γ z); [apply H2; [set_solver | apply H10; set_solver]
                                       | eapply (conv Σ); eauto | set_solver].
    + eapply (open_kinding Σ Hwf' Γ z); [apply H4; [set_solver | apply H12; set_solver]
                                       | eapply (conv Σ); eauto | set_solver].
  - (* 43 KCase ROIfCase *)
    oif_contra.
  - (* 44 KLet RLet *)
    pick_fresh z excluding (tctx_fv Γ).
    eapply (open_kinding Σ Hwf' Γ z); [ apply H2; [set_solver | apply H8; set_solver] | eauto | set_solver].
Qed.

End pres2.
End Pres2.
Import Pres2.

Module Canon.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section canon.
Context (Σ : gctx) (Hty : gctx_typing Σ).

Local Notation "a ==> c" := (pared Σ a c).
Local Notation "a ==>* c" := (rtc (pared Σ) a c) (at level 70).
Local Notation "a ≡≡ c" := (pared_equiv Σ a c) (at level 70).

Inductive OT : expr -> Prop :=
| OTyUnit : OT EUnitT
| OTyBool : OT (EBool true)
| OTyProd τ1 τ2 : OT τ1 -> OT τ2 -> OT (EProd τ1 τ2)
| OTyOSum τ1 τ2 : OT τ1 -> OT τ2 -> OT (ESum true τ1 τ2)
| OTyApp X τ e e' : Σ !! X = Some (DOADT τ e') -> OT (EApp (EGVar X) e)
| OTyIte l e0 τ1 τ2 : OT τ1 -> OT τ2 -> OT (EIte l e0 τ1 τ2)
| OTyCase l e0 τ1 τ2 : OT τ1 -> OT τ2 -> OT (ECase l e0 τ1 τ2)
| OTyLet e τ : OT τ -> OT (ELet e τ).

Hint Constructors OT : core.

Lemma OT_open τ : OT τ -> forall k s, OT (open_ k s τ).
Proof. induction 1; intros; simpl; eauto. Qed.

Lemma OT_open_rev τ : forall k x, OT (open_ k (EFVar x) τ) -> OT τ.
Proof.
  induction τ; intros kk x0 H; simpl in H; try case_decide; inversion H; subst; eauto.
  match goal with H : EGVar _ = open_ _ _ ?t |- _ => destruct t; simpl in H; try case_decide; simplify_eq end; eauto.
Qed.

Lemma kinding_OT Γ τ κ : kinding Σ Γ τ κ -> κ = KAny \/ κ = KObliv -> OT τ.
Proof.
  induction 1; intros Hk; try (destruct Hk; discriminate); eauto.
  - destruct l; simpl in *; eauto. destruct Hk; discriminate.
  - destruct κ; destruct Hk; discriminate.
  - econstructor; [|].
    + destruct (exist_fresh L1) as [y Hy]. eapply (OT_open_rev _ 0 y). unfold open in *. eauto.
    + destruct (exist_fresh L2) as [y Hy]. eapply (OT_open_rev _ 0 y). unfold open in *. eauto.
  - constructor. destruct (exist_fresh L) as [y Hy]. eapply (OT_open_rev _ 0 y). unfold open in *. eauto.
  - apply IHkinding. destruct κ, κ'; destruct Hk; try discriminate; auto;
      match goal with H : _ ⊑ _ |- _ => cbv in H; discriminate end.
Qed.

Ltac ot_body :=
  match goal with
  | IH : forall x, x ∉ ?L -> OT (open (EFVar x) ?u) -> OT (open (EFVar x) ?u'), Hu : OT ?u |- OT ?u' =>
      let y := fresh "y" in destruct (exist_fresh L) as [y ?];
      apply (OT_open_rev _ 0 y); apply IH; [assumption | apply OT_open; exact Hu]
  end.

Lemma OT_pared τ τ' : OT τ -> τ ==> τ' -> OT τ'.
Proof.
  intros Ho H. revert Ho. induction H; intros Ho; inversion Ho; subst; eauto.
  all: repeat match goal with |- context [if ?c then _ else _] => is_var c; destruct c end.
  all: simpl.
  all: try solve [repeat (constructor || apply OT_open); try ot_body; eauto].
  - match goal with H : _ !! _ = Some (DOADT _ ?t) |- OT (open _ ?t) =>
      pose proof H as Hd; apply Hty in Hd; inversion Hd; subst end.
    apply OT_open. destruct (exist_fresh L) as [y Hy]. apply (OT_open_rev _ 0 y).
    eapply kinding_OT; [apply H6; auto | auto].
  - match goal with H : EGVar _ ==> _ |- _ =>
      apply (ConflA.inv_gvar Σ) in H as [-> | (?&?&?&->)] end; [eauto | congruence].
Qed.

Lemma OT_rtc τ τ' : OT τ -> τ ==>* τ' -> OT τ'.
Proof. intros Ho H. induction H; eauto using OT_pared. Qed.


Lemma ovalty_indist v v' ω : ovalty v ω -> ovalty v' ω -> v ≈ v'.
Proof.
  intros H. revert v'. induction H; intros v' H'; inversion H'; subst; constructor; eauto.
Qed.

Lemma ot_transfer A τ T : A ≡≡ τ -> τ ==>* T -> OT T -> exists U, A ==>* U /\ OT U.
Proof.
  intros Hq Hr Ho. apply (equiv_rjoin Σ) in Hq as (S & H1 & H2).
  destruct (pared_confluent Σ (Hwf Σ Hty) _ _ _ H2 Hr) as (U & HS & HT).
  exists U. split; [etrans; eauto | eapply OT_rtc; eauto].
Qed.

Lemma atom_rtc e T : (forall e', e ==> e' -> e' = e) -> e ==>* T -> T = e.
Proof. apply rtc_atom_inv. Qed.

Lemma wval_canonical Γ v τ T : wval v -> typing Σ Γ v false τ -> τ ==>* T -> OT T ->
  exists ω, ovalty v ω /\ τ ==>* ω.
Proof.
  pose proof (Hwf Σ Hty) as Hwf'.
  intros Hv. revert τ T. induction Hv; intros τx T Ht Hr Ho.
  - apply (inv_unitv Σ Hwf') in Ht. exists EUnitT. split; [constructor|].
    apply (equiv_otval_rtc Σ); [constructor | apply equiv_sym; auto].
  - apply (inv_lit Σ Hwf') in Ht. destruct (ot_transfer _ _ _ Ht Hr Ho) as (U & HU & HoU).
    apply atom_rtc in HU; [subst; inversion HoU|].
    intros e' He'. inversion He'; auto.
  - apply (inv_pair Σ Hwf') in Ht as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hq & Hl).
    apply label_join_inv in Hl as [Hl1 Hl2].
    apply label_bot_inv in Hl1. apply label_bot_inv in Hl2. subst.
    destruct (ot_transfer _ _ _ Hq Hr Ho) as (U & HU & HoU).
    apply (rtc_prod_inv Σ) in HU as (A & B & -> & HA & HB). inversion HoU; subst.
    destruct (IHHv1 _ _ H1 HA ltac:(auto)) as (ω1 & Ho1 & Hr1).
    destruct (IHHv2 _ _ H2 HB ltac:(auto)) as (ω2 & Ho2 & Hr2).
    exists (EProd ω1 ω2). split; [constructor; auto|].
    pose proof (ovalty_oval _ _ Ho1) as [_ ?]. pose proof (ovalty_oval _ _ Ho2) as [_ ?].
    apply (equiv_otval_rtc Σ); [constructor; auto|].
    eapply (equiv_trans Σ Hwf'); [apply equiv_sym; eauto|].
    apply rtc_equiv. apply (rtc_prod Σ); auto.
    eapply kinding_lc. eapply regularity; eauto.
  - apply (inv_abs Σ Hwf') in Ht as (?&?&?&?&?&?&Hq&?).
    destruct (ot_transfer _ _ _ Hq Hr Ho) as (U & HU & HoU).
    apply (rtc_pi_inv Σ Hwf') in HU as (?&?&?&->&?&?). inversion HoU.
  - apply (inv_inj Σ Hwf') in Ht as (?&?&?&?&->&?&?&Hq&?).
    destruct (ot_transfer _ _ _ Hq Hr Ho) as (U & HU & HoU).
    apply (rtc_sum_inv Σ) in HU as (?&?&->&?&?). inversion HoU.
  - apply (inv_fold Σ Hwf') in Ht as (?&?&HX&?&Hq&?).
    destruct (ot_transfer _ _ _ Hq Hr Ho) as (U & HU & HoU).
    apply (rtc_gvar_inv Σ) in HU; [subst; inversion HoU|]. intros ? ? ?. congruence.
  - apply (inv_blit Σ Hwf') in Ht. exists (EBool true). split; [constructor|].
    apply (equiv_otval_rtc Σ); [constructor | apply equiv_sym; auto].
  - apply (inv_binj Σ Hwf') in Ht as [Hov Hq]. exists ω. split; auto.
    pose proof (ovalty_oval _ _ Hov) as [_ ?].
    apply (equiv_otval_rtc Σ); [auto | apply equiv_sym; auto].
  - apply (inv_oif Σ Hwf') in Ht as [Hc _]. discriminate.
Qed.

Lemma mux_safe Γ b v1 v2 l T :
  wval v1 -> wval v2 -> typing Σ Γ (EMux (EBoxedLit b) v1 v2) l T -> v1 ≈ v2.
Proof.
  pose proof (Hwf Σ Hty) as Hwf'.
  intros W1 W2 H. apply (inv_mux Σ Hwf') in H as (τ & _ & H1 & H2 & Hk & _).
  assert (Ho : OT τ) by (eapply kinding_OT; eauto).
  destruct (wval_canonical _ _ _ _ W1 H1 (rtc_refl _ _) Ho) as (ω1 & Ho1 & Hr1).
  destruct (wval_canonical _ _ _ _ W2 H2 (rtc_refl _ _) Ho) as (ω2 & Ho2 & Hr2).
  destruct (pared_confluent Σ Hwf' _ _ _ Hr1 Hr2) as (U & HU1 & HU2).
  pose proof (ovalty_oval _ _ Ho1) as [_ ?]. pose proof (ovalty_oval _ _ Ho2) as [_ ?].
  apply (otval_rtc Σ) in HU1; auto. apply (otval_rtc Σ) in HU2; auto. subst.
  eapply ovalty_indist; eauto.
Qed.

End canon.
End Canon.
Import Canon.

Module Obliv.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Fixpoint wfb (e : expr) : Prop :=
  match e with
  | EBoxedInj b τ v => ovalty (EBoxedInj b τ v) τ
  | EPi _ a c | EProd a c | ESum _ a c | EAbs _ a c | EApp a c | ELet a c
  | EPair a c | EInj _ _ a c => wfb a /\ wfb c
  | EIte _ a c d | ECase _ a c d | EMux a c d => wfb a /\ wfb c /\ wfb d
  | EProj _ a | EFold _ a | EUnfold _ a | ESec a | ETape a => wfb a
  | _ => True
  end.

Lemma wfb_open_rev e : forall k s, wfb (open_ k s e) -> wfb e.
Proof.
  induction e; intros kk s H; simpl in *; try case_decide; simpl in *; intuition eauto.
Qed.

Lemma typing_wfb Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> wfb e) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> wfb τ).
Proof.
  apply typing_kinding_mutind; intros; simpl; auto;
    repeat match goal with
    | H : forall x, x ∉ ?L -> wfb (open (EFVar x) ?e) |- _ =>
        let y := fresh "y" in destruct (exist_fresh L) as [y ?];
        apply (wfb_open_rev _ 0 (EFVar y)) in H; [|eauto]
    end; intuition.
Qed.

#[export] Hint Constructors indistinguishable : core.

Lemma indist_refl e : e ≈ e.
Proof. induction e; constructor; auto. Qed.

Lemma indist_sym e e' : e ≈ e' -> e' ≈ e.
Proof. induction 1; constructor; auto. Qed.

Lemma indist_trans e1 e2 e3 : e1 ≈ e2 -> e2 ≈ e3 -> e1 ≈ e3.
Proof.
  intros H. revert e3. induction H; intros e3 H'; inversion H'; subst; constructor; eauto.
Qed.

Lemma indist_open e e' s s' : e ≈ e' -> s ≈ s' -> forall k, open_ k s e ≈ open_ k s' e'.
Proof.
  induction 1; intros Hs kk; simpl; try case_decide; auto using indist_refl.
Qed.

#[export] Hint Resolve indist_refl indist_open : core.

Lemma otval_indist ω ω' : otval ω -> ω ≈ ω' -> ω' = ω.
Proof.
  intros H. revert ω'. induction H; intros ω' Hi; inversion Hi; subst; f_equal; auto.
Qed.

Lemma oval_indist v v' : oval v -> v ≈ v' -> wfb v' -> oval v'.
Proof.
  intros H. revert v'. induction H; intros v' Hi Hw; inversion Hi; subst; simpl in Hw;
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try solve [constructor; eauto].
  apply ovalty_oval in Hw as [? _]. auto.
Qed.

Lemma wval_indist v v' : wval v -> v ≈ v' -> wfb v' -> wval v'.
Proof.
  intros H. revert v'. induction H; intros v' Hi Hw; inversion Hi; subst; simpl in Hw;
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try solve [constructor; eauto].
  all: try solve [apply ovalty_oval in Hw as [Ho _]; inversion Ho; subst; constructor; auto].
  all: match goal with H : EBoxedLit _ ≈ _ |- _ => inversion H; subst end; constructor; eauto.
Qed.

Lemma woval_indist v v' : woval v -> v ≈ v' -> wfb v' -> woval v'.
Proof.
  intros H. revert v'. induction H; intros v' Hi Hw; inversion Hi; subst; simpl in Hw;
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try solve [constructor; eauto].
  all: try solve [apply ovalty_oval in Hw as [Ho _]; inversion Ho; subst; constructor; auto].
  all: match goal with H : EBoxedLit _ ≈ _ |- _ => inversion H; subst end; constructor; eauto.
Qed.

Section obliv.
Context (Σ : gctx).

Ltac inv_step H :=
  inversion H; subst;
  repeat match goal with
  | Hc : ectx ?E, Heq : ?E _ = _ |- _ => destruct Hc; simpl in Heq; simplify_eq
  | Hc : ectx ?E, Heq : _ = ?E _ |- _ => destruct Hc; simpl in Heq; simplify_eq
  | Hc : lectx ?E, Heq : ?E _ = _ |- _ => destruct Hc; simpl in Heq; simplify_eq
  | Hc : lectx ?E, Heq : _ = ?E _ |- _ => destruct Hc; simpl in Heq; simplify_eq
  end.

Lemma wval_no_step v e : wval v -> step Σ v e -> False.
Proof.
  intros H. revert e. induction H; intros e' Hs; inv_step Hs; eauto.
  all: match goal with H : step _ (EBoxedLit _) _ |- _ => inv_step H end.
Qed.


Lemma sc_1 τ2 e e' :  step Σ e e' -> step Σ (EProd e τ2) (EProd e' τ2).
Proof. intros. apply (SCtx Σ (fun t => EProd t τ2)); [constructor; auto | auto]. Qed.
Lemma sc_2 ω1 e e' : otval ω1 -> step Σ e e' -> step Σ (EProd ω1 e) (EProd ω1 e').
Proof. intros. apply (SCtx Σ (fun t => EProd ω1 t)); [constructor; auto | auto]. Qed.
Lemma sc_3 τ2 e e' :  step Σ e e' -> step Σ (ESum true e τ2) (ESum true e' τ2).
Proof. intros. apply (SCtx Σ (fun t => ESum true t τ2)); [constructor; auto | auto]. Qed.
Lemma sc_4 ω1 e e' : otval ω1 -> step Σ e e' -> step Σ (ESum true ω1 e) (ESum true ω1 e').
Proof. intros. apply (SCtx Σ (fun t => ESum true ω1 t)); [constructor; auto | auto]. Qed.
Lemma sc_5 v2 e e' : wval v2 -> step Σ e e' -> step Σ (EApp e v2) (EApp e' v2).
Proof. intros. apply (SCtx Σ (fun t => EApp t v2)); [constructor; auto | auto]. Qed.
Lemma sc_6 e1 e e' :  step Σ e e' -> step Σ (EApp e1 e) (EApp e1 e').
Proof. intros. apply (SCtx Σ (fun t => EApp e1 t)); [constructor; auto | auto]. Qed.
Lemma sc_7 e2 e e' :  step Σ e e' -> step Σ (ELet e e2) (ELet e' e2).
Proof. intros. apply (SCtx Σ (fun t => ELet t e2)); [constructor; auto | auto]. Qed.
Lemma sc_8  e e' :  step Σ e e' -> step Σ (ESec e) (ESec e').
Proof. intros. apply (SCtx Σ (fun t => ESec t)); [constructor; auto | auto]. Qed.
Lemma sc_9 e1 e2 e e' :  step Σ e e' -> step Σ (EIte false e e1 e2) (EIte false e' e1 e2).
Proof. intros. apply (SCtx Σ (fun t => EIte false t e1 e2)); [constructor; auto | auto]. Qed.
Lemma sc_10 e1 e2 e e' :  step Σ e e' -> step Σ (EIte true e e1 e2) (EIte true e' e1 e2).
Proof. intros. apply (SCtx Σ (fun t => EIte true t e1 e2)); [constructor; auto | auto]. Qed.
Lemma sc_11 v0 e2 e e' : wval v0 -> step Σ e e' -> step Σ (EIte true v0 e e2) (EIte true v0 e' e2).
Proof. intros. apply (SCtx Σ (fun t => EIte true v0 t e2)); [constructor; auto | auto]. Qed.
Lemma sc_12 v0 v1 e e' : wval v0 -> wval v1 -> step Σ e e' -> step Σ (EIte true v0 v1 e) (EIte true v0 v1 e').
Proof. intros. apply (SCtx Σ (fun t => EIte true v0 v1 t)); [constructor; auto | auto]. Qed.
Lemma sc_13 e2 e e' :  step Σ e e' -> step Σ (EPair e e2) (EPair e' e2).
Proof. intros. apply (SCtx Σ (fun t => EPair t e2)); [constructor; auto | auto]. Qed.
Lemma sc_14 v1 e e' : wval v1 -> step Σ e e' -> step Σ (EPair v1 e) (EPair v1 e').
Proof. intros. apply (SCtx Σ (fun t => EPair v1 t)); [constructor; auto | auto]. Qed.
Lemma sc_15 b e e' :  step Σ e e' -> step Σ (EProj b e) (EProj b e').
Proof. intros. apply (SCtx Σ (fun t => EProj b t)); [constructor; auto | auto]. Qed.
Lemma sc_16 b τ e e' :  step Σ e e' -> step Σ (EInj false b τ e) (EInj false b τ e').
Proof. intros. apply (SCtx Σ (fun t => EInj false b τ t)); [constructor; auto | auto]. Qed.
Lemma sc_17 b e0 e e' :  step Σ e e' -> step Σ (EInj true b e e0) (EInj true b e' e0).
Proof. intros. apply (SCtx Σ (fun t => EInj true b t e0)); [constructor; auto | auto]. Qed.
Lemma sc_18 b ω e e' : otval ω -> step Σ e e' -> step Σ (EInj true b ω e) (EInj true b ω e').
Proof. intros. apply (SCtx Σ (fun t => EInj true b ω t)); [constructor; auto | auto]. Qed.
Lemma sc_19 e1 e2 e e' :  step Σ e e' -> step Σ (ECase false e e1 e2) (ECase false e' e1 e2).
Proof. intros. apply (SCtx Σ (fun t => ECase false t e1 e2)); [constructor; auto | auto]. Qed.
Lemma sc_20 e1 e2 e e' :  step Σ e e' -> step Σ (ECase true e e1 e2) (ECase true e' e1 e2).
Proof. intros. apply (SCtx Σ (fun t => ECase true t e1 e2)); [constructor; auto | auto]. Qed.
Lemma sc_21 X e e' :  step Σ e e' -> step Σ (EFold X e) (EFold X e').
Proof. intros. apply (SCtx Σ (fun t => EFold X t)); [constructor; auto | auto]. Qed.
Lemma sc_22 X e e' :  step Σ e e' -> step Σ (EUnfold X e) (EUnfold X e').
Proof. intros. apply (SCtx Σ (fun t => EUnfold X t)); [constructor; auto | auto]. Qed.
Lemma sc_23  e e' :  step Σ e e' -> step Σ (ETape e) (ETape e').
Proof. intros. apply (SCtx Σ (fun t => ETape t)); [constructor; auto | auto]. Qed.
Lemma sc_24 e1 e2 e e' :  step Σ e e' -> step Σ (EMux e e1 e2) (EMux e' e1 e2).
Proof. intros. apply (SCtx Σ (fun t => EMux t e1 e2)); [constructor; auto | auto]. Qed.
Lemma sc_25 v0 e2 e e' : wval v0 -> step Σ e e' -> step Σ (EMux v0 e e2) (EMux v0 e' e2).
Proof. intros. apply (SCtx Σ (fun t => EMux v0 t e2)); [constructor; auto | auto]. Qed.
Lemma sc_26 v0 v1 e e' : wval v0 -> wval v1 -> step Σ e e' -> step Σ (EMux v0 v1 e) (EMux v0 v1 e').
Proof. intros. apply (SCtx Σ (fun t => EMux v0 v1 t)); [constructor; auto | auto]. Qed.

#[local] Hint Resolve sc_1 sc_2 sc_3 sc_4 sc_5 sc_6 sc_7 sc_8 sc_9 sc_10 sc_11 sc_12 sc_13 sc_14 sc_15 sc_16 sc_17 sc_18 sc_19 sc_20 sc_21 sc_22 sc_23 sc_24 sc_25 sc_26 : core.

Lemma so_1 b v1 v2 vv : wval vv -> wval v1 -> wval v2 -> step Σ (EApp (EIte true (EBoxedLit b) v1 v2) vv) (EIte true (EBoxedLit b) (EApp v1 vv) (EApp v2 vv)).
Proof. intros. apply (SOIf Σ b v1 v2 (fun t => EApp t vv)); [constructor; auto | auto | auto]. Qed.
Lemma so_2 b v1 v2  :  wval v1 -> wval v2 -> step Σ (ESec (EIte true (EBoxedLit b) v1 v2)) (EIte true (EBoxedLit b) (ESec v1) (ESec v2)).
Proof. intros. apply (SOIf Σ b v1 v2 (fun t => ESec t)); [constructor; auto | auto | auto]. Qed.
Lemma so_3 b v1 v2 a c :  wval v1 -> wval v2 -> step Σ (EIte false (EIte true (EBoxedLit b) v1 v2) a c) (EIte true (EBoxedLit b) (EIte false v1 a c) (EIte false v2 a c)).
Proof. intros. apply (SOIf Σ b v1 v2 (fun t => EIte false t a c)); [constructor; auto | auto | auto]. Qed.
Lemma so_4 b v1 v2 bb :  wval v1 -> wval v2 -> step Σ (EProj bb (EIte true (EBoxedLit b) v1 v2)) (EIte true (EBoxedLit b) (EProj bb v1) (EProj bb v2)).
Proof. intros. apply (SOIf Σ b v1 v2 (fun t => EProj bb t)); [constructor; auto | auto | auto]. Qed.
Lemma so_5 b v1 v2 a c :  wval v1 -> wval v2 -> step Σ (ECase false (EIte true (EBoxedLit b) v1 v2) a c) (EIte true (EBoxedLit b) (ECase false v1 a c) (ECase false v2 a c)).
Proof. intros. apply (SOIf Σ b v1 v2 (fun t => ECase false t a c)); [constructor; auto | auto | auto]. Qed.
Lemma so_6 b v1 v2 X :  wval v1 -> wval v2 -> step Σ (EUnfold X (EIte true (EBoxedLit b) v1 v2)) (EIte true (EBoxedLit b) (EUnfold X v1) (EUnfold X v2)).
Proof. intros. apply (SOIf Σ b v1 v2 (fun t => EUnfold X t)); [constructor; auto | auto | auto]. Qed.
#[local] Hint Resolve so_1 so_2 so_3 so_4 so_5 so_6 : core.

Definition TK Γ e := (exists l τ, typing Σ Γ e l τ) \/ (exists κ, kinding Σ Γ e κ).

Lemma typing_ectx Γ t l τ : typing Σ Γ t l τ -> forall ℇ e, ectx ℇ -> t = ℇ e ->
  (exists e', step Σ e e') -> TK Γ e.
Proof.
  induction 1; intros ℇ ee Hc Heq Hs; destruct Hc; simpl in Heq; simplify_eq;
    try solve [left; do 2 eexists; eauto | right; eexists; eauto
              | eapply IHtyping; [econstructor; eauto | reflexivity | eauto]].
  - eapply (IHtyping (fun t => EIte true v0 v1 t)); [constructor; auto | reflexivity | auto].
  - eapply (IHtyping (fun t => EMux v0 v1 t)); [constructor; auto | reflexivity | auto].
Qed.

Lemma kinding_ectx Γ t κ : kinding Σ Γ t κ -> forall ℇ e, ectx ℇ -> t = ℇ e ->
  (exists e', step Σ e e') -> TK Γ e.
Proof.
  induction 1; intros ℇ ee Hc Heq Hs; destruct Hc; simpl in Heq; simplify_eq;
    try solve [left; do 2 eexists; eauto | right; eexists; eauto
              | eapply IHkinding; [econstructor; eauto | reflexivity | eauto]].
  all: try (destruct Hs as [? Hs]; inv_step Hs; congruence).
  - eapply (IHkinding (fun t => EIte true v0 v1 t)); [constructor; auto | reflexivity | auto].
  - eapply (IHkinding (fun t => EMux v0 v1 t)); [constructor; auto | reflexivity | auto].
Qed.

Lemma TK_ectx Γ ℇ e : ectx ℇ -> TK Γ (ℇ e) -> (exists e', step Σ e e') -> TK Γ e.
Proof.
  intros Hc [(l & τ & Ht) | (κ & Hk)] Hs; [eapply typing_ectx | eapply kinding_ectx]; eauto.
Qed.

Lemma kinding_mux_false Γ e0 e1 e2 κ : kinding Σ Γ (EMux e0 e1 e2) κ -> False.
Proof. intros H. remember (EMux e0 e1 e2) as t. induction H; simplify_eq; auto. Qed.

Lemma otval_indist' ω ω' : otval ω -> ω ≈ ω' -> otval ω'.
Proof. intros H Hi. rewrite (otval_indist _ _ H Hi). auto. Qed.

Lemma wfb_binj b ω v : wfb (EBoxedInj b ω v) -> oval v /\ otval ω.
Proof. simpl. intros H. apply ovalty_oval in H as [Ho _]. inversion Ho; subst. auto. Qed.

Ltac inv_indist :=
  repeat match goal with
  | H : ?a ≈ ?c |- _ => is_var c; assert_fails (is_var a); inversion H; subst; clear H
  end.

Ltac destruct_conj :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

#[local] Hint Resolve wval_indist woval_indist oval_indist otval_indist' : core.

Lemma indist_step_exists e1 e1' e2 : step Σ e1 e1' -> e1 ≈ e2 -> wfb e2 ->
  exists e2', step Σ e2 e2'.
Proof.
  intros Hs. revert e2. induction Hs; intros f2 Hi Hw.
  all: try match goal with Hc : ectx _ |- _ => destruct Hc end;
       try match goal with Hc : lectx _ |- _ => destruct Hc end; simpl in *.
  all: inv_indist; simpl in Hw; destruct_conj.
  all: repeat match goal with H : ovalty (EBoxedInj ?b ?ω ?v) ?ω |- _ =>
         pose proof (wfb_binj b ω v H) as [? ?]; clear H end.
  all: try solve [edestruct IHHs as [? ?]; eauto].
  all: try solve [eexists; econstructor; eauto].
  all: try solve [eexists; eauto].
Qed.


Lemma wval_indist_r v v' : wval v' -> v ≈ v' -> wfb v -> wval v.
Proof. intros. eapply wval_indist; eauto using indist_sym. Qed.

Lemma woval_indist_r v v' : woval v' -> v ≈ v' -> wfb v -> woval v.
Proof. intros. eapply woval_indist; eauto using indist_sym. Qed.

#[local] Hint Resolve wval_indist_r woval_indist_r : core.

Lemma otval_no_step ω e : otval ω -> step Σ ω e -> False.
Proof. intros H. revert e. induction H; intros e' Hs; inv_step Hs; eauto. Qed.

Lemma oval_wval v : oval v -> wval v.
Proof. induction 1; constructor; auto. Qed.

Lemma woval_wval v : woval v -> wval v.
Proof. induction 1; constructor; auto. Qed.

Lemma oval_indist_r v v' : oval v' -> v ≈ v' -> wfb v -> oval v.
Proof. intros. eapply oval_indist; eauto using indist_sym. Qed.

Ltac sat_wval :=
  repeat match goal with
  | Hv : oval ?a, Hi : ?a ≈ ?c, Hw : wfb ?c |- _ =>
      lazymatch goal with _ : oval c |- _ => fail | _ => idtac end;
      pose proof (oval_indist _ _ Hv Hi Hw)
  | Hv : oval ?c, Hi : ?a ≈ ?c, Hw : wfb ?a |- _ =>
      lazymatch goal with _ : oval a |- _ => fail | _ => idtac end;
      pose proof (oval_indist_r _ _ Hv Hi Hw)
  | Hv : oval ?a |- _ =>
      lazymatch goal with _ : wval a |- _ => fail | _ => idtac end;
      pose proof (oval_wval _ Hv)
  | Hv : woval ?a |- _ =>
      lazymatch goal with _ : wval a |- _ => fail | _ => idtac end;
      pose proof (woval_wval _ Hv)
  | Hv : wval ?a, Hi : ?a ≈ ?c, Hw : wfb ?c |- _ =>
      lazymatch goal with _ : wval c |- _ => fail | _ => idtac end;
      pose proof (wval_indist _ _ Hv Hi Hw)
  | Hv : wval ?c, Hi : ?a ≈ ?c, Hw : wfb ?a |- _ =>
      lazymatch goal with _ : wval a |- _ => fail | _ => idtac end;
      pose proof (wval_indist_r _ _ Hv Hi Hw)
  end.

Ltac no_step :=
  exfalso;
  match goal with
  | H : step _ ?a _ |- _ =>
      eapply (wval_no_step a); [ solve [repeat constructor; assumption] | exact H ]
  | H : step _ ?a _ |- _ => inv_step H; congruence
  end.

Lemma indist_step_det (Hty : gctx_typing Σ) Γ e1 e1' : step Σ e1 e1' ->
  forall e2 e2', step Σ e2 e2' -> e1 ≈ e2 -> wfb e1 -> wfb e2 -> TK Γ e1 -> e1' ≈ e2'.
Proof.
  intros Hs1. induction Hs1; intros f2 f2' Hs2 Hi Hw1 Hw2 HT.
  all: try match goal with Hc : ectx ?E, Hst : step _ ?e _ |- _ =>
         assert (TK Γ e) by (eapply TK_ectx; [exact Hc | exact HT | eexists; exact Hst]) end.
  all: try match goal with Hc : ectx _ |- _ => destruct Hc end;
       try match goal with Hc : lectx _ |- _ => destruct Hc end; simpl in *.
  all: inv_indist; simpl in Hw1, Hw2; destruct_conj.
  all: inv_step Hs2.
  all: repeat match goal with
       | H : ?a ≈ ?c |- _ => is_var a; assert_fails (is_var c); inversion H; subst; clear H
       end; simpl in *; destruct_conj.
  all: sat_wval.
  all: try solve [no_step].
  all: repeat match goal with H1 : ?S !! ?x = Some ?a, H2 : ?S !! ?x = Some ?c |- _ =>
         assert_fails (unify a c); rewrite H1 in H2; simplify_eq end.
  all: repeat match goal with Ho : otval ?w, Hi : ?w ≈ ?w' |- _ =>
         is_var w'; pose proof (otval_indist _ _ Ho Hi) as Heqw; subst w' end.
  all: repeat match goal with Ho : otval ?w, Hi : ?w' ≈ ?w |- _ =>
         is_var w'; pose proof (otval_indist _ _ Ho (indist_sym _ _ Hi)) as Heqw; subst w' end.
  all: repeat match goal with |- context [if ?c then _ else _] => is_var c; destruct c end; simpl.
  all: try solve [unfold open; eauto 7].
  all: try solve [constructor; eauto].
  (* remaining: oblivious injection, mux, oblivious case *)
  all: try solve [exfalso; match goal with
         | H : step _ ?a _, Ho : otval ?a |- _ => eapply otval_no_step; eauto
         | H : step _ ?a _, Ho : oval ?c, Hi : ?c ≈ ?a, Hw : wfb ?a |- _ =>
             eapply (wval_no_step a); [apply oval_wval; eapply oval_indist; eauto | exact H] end].
  all: try (assert (v1 ≈ v2) by
             (destruct HT as [(?&?&Ht)|(?&Hk)];
              [eapply (mux_safe Σ Hty); eauto | exfalso; eapply kinding_mux_false; eauto]);
            solve [eauto using indist_trans, indist_sym]).
  all: repeat match goal with H : ovalty (EBoxedInj _ _ _) _ |- _ => inversion H; clear H; subst end;
       simpl in *.
  all: apply IIte; [apply IBoxedLit | |]; unfold open; eauto using ovalty_indist.
Qed.

End obliv.
End Obliv.
Import Obliv.

Module Main.
Import syntax.notations.
Import semantics.notations.
Import typing.notations.

Section main.
Context (Σ : gctx) (Hty : gctx_typing Σ).

Lemma step_preservation Γ e e' l τ : typing Σ Γ e l τ -> step Σ e e' -> typing Σ Γ e' l τ.
Proof.
  intros Ht Hs. eapply (proj1 (pared_preservation Σ Hty)); eauto.
  apply step_pared; [apply gctx_typing_wf; auto | eapply typing_lc_e; eauto | auto].
Qed.

Lemma obliv_n n : forall e1 e2 e1',
  (exists l τ, typing Σ ∅ e1 l τ) -> (exists l τ, typing Σ ∅ e2 l τ) -> e1 ≈ e2 ->
  nsteps (step Σ) n e1 e1' ->
  (exists e2', nsteps (step Σ) n e2 e2') /\
  (forall e2', nsteps (step Σ) n e2 e2' -> e1' ≈ e2').
Proof.
  induction n; intros e1 e2 e1' (l1&τ1&H1) (l2&τ2&H2) Hi Hs.
  - inversion Hs; subst. split; [eexists; constructor|].
    intros e2' H. inversion H; subst; auto.
  - inversion Hs as [|? ? a ? Ha Hr]; subst.
    assert (Hw1 : wfb e1) by (eapply (proj1 (typing_wfb Σ)); eauto).
    assert (Hw2 : wfb e2) by (eapply (proj1 (typing_wfb Σ)); eauto).
    assert (Hdet : forall c, step Σ e2 c -> a ≈ c).
    { intros c Hc. eapply (indist_step_det Σ Hty ∅); eauto. left; eauto. }
    destruct (indist_step_exists Σ _ _ _ Ha Hi Hw2) as [c Hc].
    edestruct (IHn a c e1') as [[e2'' ?] _]; eauto using step_preservation.
    split; [eexists; econstructor; eauto|].
    intros e2' Hn. inversion Hn as [|? ? c' ? Hc' Hr']; subst.
    edestruct (IHn a c' e1') as [_ Hall]; eauto using step_preservation.
Qed.

End main.

End Main.
Import Main.

Definition trace_indistinguishable Σ e1 e2 : Prop :=
  forall n e1',
    Σ ⊨ e1 -->{n} e1' ->
    (exists e2', Σ ⊨ e2 -->{n} e2') /\
    (forall e2', Σ ⊨ e2 -->{n} e2' -> e1' ≈ e2').

Theorem obliviousness Σ e1 e2 τ1 τ2 :
  Σ; e1 ▷ τ1 ->
  Σ; e2 ▷ τ2 ->
  e1 ≈ e2 ->
  trace_indistinguishable Σ e1 e2.
Proof.
  intros [Hg H1] [_ H2] Hi n e1' Hs. eapply (obliv_n Σ Hg n e1 e2 e1'); eauto.
Qed.
