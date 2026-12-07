From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.syntax.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

Import syntax.notations.

Import semantics.notations.

Import typing.notations.

(* ===== chunk P1 ===== *)

Fixpoint fv (e : expr) : aset :=
  match e with
  | EFVar x => {[x]}
  | EProd a b | ESum _ a b | EPi _ a b | EAbs _ a b | EApp a b | ELet a b | EPair a b
  | EInj _ _ a b => fv a ∪ fv b
  | EIte _ a b c | ECase _ a b c | EMux a b c => fv a ∪ fv b ∪ fv c
  | EProj _ a | EFold _ a | EUnfold _ a | ESec a | ETape a => fv a
  | _ => ∅
  end.

Fixpoint subst (x : atom) (s : expr) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then s else e
  | EProd a b => EProd (subst x s a) (subst x s b)
  | ESum l a b => ESum l (subst x s a) (subst x s b)
  | EPi l a b => EPi l (subst x s a) (subst x s b)
  | EAbs l a b => EAbs l (subst x s a) (subst x s b)
  | EApp a b => EApp (subst x s a) (subst x s b)
  | ELet a b => ELet (subst x s a) (subst x s b)
  | EPair a b => EPair (subst x s a) (subst x s b)
  | EInj l b a c => EInj l b (subst x s a) (subst x s c)
  | EIte l a b c => EIte l (subst x s a) (subst x s b) (subst x s c)
  | ECase l a b c => ECase l (subst x s a) (subst x s b) (subst x s c)
  | EMux a b c => EMux (subst x s a) (subst x s b) (subst x s c)
  | EProj b a => EProj b (subst x s a)
  | EFold X a => EFold X (subst x s a)
  | EUnfold X a => EUnfold X (subst x s a)
  | ESec a => ESec (subst x s a)
  | ETape a => ETape (subst x s a)
  | _ => e
  end.

Fixpoint close_ (k : nat) (x : atom) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then EBVar k else e
  | EProd a b => EProd (close_ k x a) (close_ k x b)
  | ESum l a b => ESum l (close_ k x a) (close_ k x b)
  | EPi l a b => EPi l (close_ k x a) (close_ (S k) x b)
  | EAbs l a b => EAbs l (close_ k x a) (close_ (S k) x b)
  | EApp a b => EApp (close_ k x a) (close_ k x b)
  | ELet a b => ELet (close_ k x a) (close_ (S k) x b)
  | EPair a b => EPair (close_ k x a) (close_ k x b)
  | EInj l b a c => EInj l b (close_ k x a) (close_ k x c)
  | EIte l a b c => EIte l (close_ k x a) (close_ k x b) (close_ k x c)
  | ECase l a b c => ECase l (close_ k x a) (close_ (S k) x b) (close_ (S k) x c)
  | EMux a b c => EMux (close_ k x a) (close_ k x b) (close_ k x c)
  | EProj b a => EProj b (close_ k x a)
  | EFold X a => EFold X (close_ k x a)
  | EUnfold X a => EUnfold X (close_ k x a)
  | ESec a => ESec (close_ k x a)
  | ETape a => ETape (close_ k x a)
  | _ => e
  end.

Fixpoint lcn (n : nat) (e : expr) : Prop :=
  match e with
  | EBVar k => k < n
  | EProd a b | ESum _ a b | EApp a b | EPair a b | EInj _ _ a b => lcn n a /\ lcn n b
  | EPi _ a b | EAbs _ a b | ELet a b => lcn n a /\ lcn (S n) b
  | EIte _ a b c | EMux a b c => lcn n a /\ lcn n b /\ lcn n c
  | ECase _ a b c => lcn n a /\ lcn (S n) b /\ lcn (S n) c
  | EProj _ a | EFold _ a | EUnfold _ a | ESec a | ETape a => lcn n a
  | EBoxedInj _ w v => otval w /\ oval v
  | _ => True
  end.

Fixpoint esize (e : expr) : nat :=
  match e with
  | EProd a b | ESum _ a b | EPi _ a b | EAbs _ a b | EApp a b | ELet a b | EPair a b
  | EInj _ _ a b => S (esize a + esize b)
  | EIte _ a b c | ECase _ a b c | EMux a b c => S (esize a + esize b + esize c)
  | EProj _ a | EFold _ a | EUnfold _ a | ESec a | ETape a => S (esize a)
  | _ => 1
  end.

(* generic syntactic-induction tactic *)
Ltac sy_simpl :=
  repeat match goal with
  | |- context [decide (?a = ?b)] => destruct (decide (a = b)); subst
  | H : context [decide (?a = ?b)] |- _ => destruct (decide (a = b)); subst
  end.

Ltac sy :=
  intros; 
  match goal with
  | e : expr |- _ => induction e
  end; simpl in *; sy_simpl; simpl in *;
  try (f_equal; auto; fail);
  auto; try congruence; try lia; try set_solver.

(* ===== chunk P1b ===== *)

Ltac dest_and := repeat match goal with H : _ ∧ _ |- _ => destruct H end.

Ltac ihs tac :=
  match goal with IH : forall _, _ |- _ => eapply IH; tac end.

Lemma lcn_mono e : ∀ n m, lcn n e → n ≤ m → lcn m e.
Proof.
  induction e; intros nn mm H Hle; simpl in *; dest_and; repeat split; try lia;
    try (ihs ltac:(eauto; try lia)); eauto.
Qed.

Lemma open_lcn e : ∀ kk s, lcn kk e → open_ kk s e = e.
Proof.
  induction e; intros kk ss H; simpl in *; dest_and; try (f_equal; eauto; fail); eauto.
  destruct (decide (kk = k)); [lia|reflexivity].
Qed.

Lemma lcn_open e : ∀ kk s, lcn (S kk) e → lcn kk s → lcn kk (open_ kk s e).
Proof.
  induction e; intros kk ss H Hs; simpl in *; dest_and; repeat split; eauto 3 using lcn_mono;
    try (ihs ltac:(eauto 3 using lcn_mono)).
  - destruct (decide (kk = k)); simpl; auto; lia.
Qed.

Lemma lcn_open_inv e : ∀ kk x, lcn kk (open_ kk (EFVar x) e) → lcn (S kk) e.
Proof.
  induction e; intros kk xx H; simpl in *; dest_and; repeat split; eauto.
  - destruct (decide (kk = k)); simpl in *; lia.
Qed.

Lemma fv_open_sub e : ∀ kk s, fv (open_ kk s e) ⊆ fv e ∪ fv s.
Proof.
  induction e; intros kk ss; simpl in *; try set_solver.
  all: try (repeat match goal with H : forall _ _, fv (open_ _ _ _) ⊆ _ |- _ => specialize (H kk ss) end; set_solver).
  all: try (destruct (decide (kk = k)); simpl; set_solver).
Qed.

Lemma fv_open_sup e : ∀ kk s, fv e ⊆ fv (open_ kk s e).
Proof.
  induction e; intros kk ss; simpl in *; try set_solver.
  all: try (repeat match goal with H : forall _ _, fv _ ⊆ fv (open_ _ _ _) |- _ => specialize (H kk ss) end; set_solver).
  all: try (destruct (decide (kk = k)); simpl; set_solver).
Qed.

Lemma subst_fresh e : ∀ x s, x ∉ fv e → subst x s e = e.
Proof.
  induction e; intros xx ss H; simpl in *; try (f_equal; eauto; set_solver; fail); eauto.
  destruct (decide (xx = x)); [set_solver|reflexivity].
Qed.

Lemma subst_lcn e : ∀ n x s, lcn n s → lcn n e → lcn n (subst x s e).
Proof.
  induction e; intros nn xx ss Hs H; simpl in *; dest_and; repeat split; eauto 3 using lcn_mono.
  all: try (ihs ltac:(eauto 3 using lcn_mono)).
  - destruct (decide (xx = x)); simpl; auto.
Qed.

Lemma subst_open e : ∀ kk x s t, lcn 0 s →
  subst x s (open_ kk t e) = open_ kk (subst x s t) (subst x s e).
Proof.
  induction e; intros kk xx ss tt Hs; simpl in *; try (f_equal; eauto; fail); eauto.
  - destruct (decide (kk = k)); simpl; auto.
  - destruct (decide (xx = x)); simpl; auto.
    symmetry; apply open_lcn; apply (lcn_mono ss 0); [auto|lia].
Qed.

Lemma subst_open_var e : ∀ kk x y s, x ≠ y → lcn 0 s →
  subst x s (open_ kk (EFVar y) e) = open_ kk (EFVar y) (subst x s e).
Proof.
  intros. rewrite subst_open; auto. simpl. destruct (decide (x = y)); [congruence|]. reflexivity.
Qed.

Lemma subst_intro e : ∀ kk x s, x ∉ fv e → lcn 0 s →
  open_ kk s e = subst x s (open_ kk (EFVar x) e).
Proof.
  intros. rewrite subst_open; auto. simpl. destruct (decide (x = x)); [|congruence].
  rewrite (subst_fresh e); auto.
Qed.

Ltac dec_all :=
  repeat match goal with
  | |- context [decide (?a = ?b)] => destruct (decide (a = b)); subst; simpl
  | H : context [decide (?a = ?b)] |- _ => destruct (decide (a = b)); subst; simpl in *
  end.

Lemma open_close e : ∀ kk x, lcn kk e → open_ kk (EFVar x) (close_ kk x e) = e.
Proof.
  induction e; intros kk xx H; simpl in *; dest_and; try (f_equal; eauto; fail); eauto.
  all: dec_all; auto; try lia.
Qed.

Lemma fv_close e : ∀ kk x, fv (close_ kk x e) = fv e ∖ {[x]}.
Proof.
  induction e; intros kk xx; simpl in *; try set_solver.
  all: try (repeat match goal with H : forall _ _, fv (close_ _ _ _) = _ |- _ => specialize (H kk xx); rewrite ?H end; set_solver).
  all: dec_all; set_solver.
Qed.

Lemma esize_open e : ∀ kk x, esize (open_ kk (EFVar x) e) = esize e.
Proof.
  induction e; intros kk xx; simpl; try (rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; auto; fail); auto.
  all: try (repeat match goal with H : forall _ _, esize (open_ _ _ _) = _ |- _ => rewrite (H kk xx) end; auto).
  - destruct (decide (kk = k)); simpl; auto.
Qed.

Lemma lc_lcn e : lc e → lcn 0 e.
Proof.
  induction 1; simpl; repeat split; auto; unfold open in *.
  all: try (match goal with |- lcn 1 ?b =>
    match goal with H : ∀ x : atom, x ∉ ?L → lcn 0 (open_ 0 (EFVar x) b) |- _ =>
      let x := fresh in destruct (exist_fresh L) as [x ?]; apply (lcn_open_inv b 0 x); apply H; assumption
    end end).
Qed.

Ltac bodyc IH := intros x _; apply IH; [unfold open; rewrite esize_open; lia | unfold open; apply lcn_open; [assumption | exact I]].

Lemma lcn_lc_aux m : ∀ e, esize e ≤ m → lcn 0 e → lc e.
Proof.
  induction m; intros e Hs H; [destruct e; simpl in *; lia|].
  destruct e; simpl in *; dest_and.
  all: try lia.
  all: try (constructor; fail).
  all: try (constructor; (apply IHm; [lia|assumption]); fail).
  all: try (constructor; (apply IHm; [lia|assumption])).
  all: try (constructor; (apply IHm; [lia|assumption])).
  all: try (constructor; (apply IHm; [lia|assumption])).
  all: try (apply LCBoxedInj; assumption).
  - apply (LCPi _ _ _ ∅); [bodyc IHm | apply IHm; [lia|assumption]].
  - apply (LCAbs _ _ _ ∅); [bodyc IHm | apply IHm; [lia|assumption]].
  - apply (LCLet _ _ ∅); [bodyc IHm | apply IHm; [lia|assumption]].
  - apply (LCCase _ _ _ _ ∅ ∅); [bodyc IHm | bodyc IHm | apply IHm; [lia|assumption]].
Qed.

Lemma lcn_lc e : lcn 0 e → lc e.
Proof. intros. eapply lcn_lc_aux; eauto. Qed.

Lemma lc_iff e : lc e ↔ lcn 0 e.
Proof. split; [apply lc_lcn | apply lcn_lc]. Qed.

Lemma otval_lcn w : otval w → ∀ n, lcn n w.
Proof. induction 1; simpl; auto. Qed.

Lemma oval_lcn v : oval v → ∀ n, lcn n v.
Proof. induction 1; simpl; auto; split; auto using otval_lcn. Qed.

Lemma otval_fv w : otval w → fv w = ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma oval_fv v : oval v → fv v = ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma otval_subst w : otval w → ∀ x s, subst x s w = w.
Proof. intros; apply subst_fresh; rewrite otval_fv; auto; set_solver. Qed.

Lemma oval_subst v : oval v → ∀ x s, subst x s v = v.
Proof. intros; apply subst_fresh; rewrite oval_fv; auto; set_solver. Qed.

Lemma otval_open w : otval w → ∀ k s, open_ k s w = w.
Proof. intros; apply open_lcn; apply otval_lcn; auto. Qed.

Lemma oval_open v : oval v → ∀ k s, open_ k s v = v.
Proof. intros; apply open_lcn; apply oval_lcn; auto. Qed.

(* ===== chunk P1c ===== *)

Lemma lcn_open_inv_gen e : ∀ kk s, lcn kk (open_ kk s e) → lcn (S kk) e.
Proof.
  induction e; intros kk ss H; simpl in *; dest_and; repeat split; eauto.
  - destruct (decide (kk = k)); simpl in *; lia.
Qed.

Lemma lcn_open_inv0 e s : lcn 0 (open s e) → lcn 1 e.
Proof. intros. eapply lcn_open_inv_gen; eauto. Qed.

(* ===== chunk Defs ===== *)

(** Closedness assumptions on the global context (derived from [gctx_typing] later). *)
Definition gctx_cl (Σ : gctx) : Prop :=
  ∀ x D, Σ !! x = Some D →
    match D with
    | DADT τ => lcn 0 τ ∧ fv τ = ∅
    | DFun (_, τ) e => lcn 0 e ∧ fv e = ∅ ∧ lcn 0 τ ∧ fv τ = ∅
    | DOADT _ τ => lcn 1 τ ∧ fv τ = ∅
    end.

(** Head tags of rigid type formers. *)
Inductive htag := HUnit | HBool (l : bool) | HProd | HSum (l : bool) | HPi (l : bool) | HGVar (X : atom) | HNone.

Definition hd (e : expr) : htag :=
  match e with
  | EUnitT => HUnit | EBool l => HBool l | EProd _ _ => HProd
  | ESum l _ _ => HSum l | EPi l _ _ => HPi l | EGVar X => HGVar X | _ => HNone
  end.

Definition rigid (Σ : gctx) (e : expr) : Prop :=
  match e with
  | EUnitT | EBool _ | EProd _ _ | ESum _ _ _ | EPi _ _ _ => True
  | EGVar X => ∃ τ, Σ !! X = Some (DADT τ)
  | _ => False
  end.

(** Substitution of [x] by [s] in a context, in the one-directional form. *)
Definition ctx_subst (x : atom) (s : expr) (Γ Γ' : tctx) : Prop :=
  ∀ y l A, Γ !! y = Some (l, A) → Γ' !! y = Some (l, subst x s A).

(* ===== chunk C2 ===== *)

Lemma ovalty_inv v ω : ovalty v ω → oval v ∧ otval ω.
Proof.
  induction 1; dest_and; repeat split; try constructor; auto.
  all: destruct b; simpl in *; try (constructor; auto; fail); auto.
Qed.

Lemma c2_ite_lcn (b : bool) (a c : expr) n : lcn n a → lcn n c → lcn n (if b then a else c).
Proof. destruct b; auto. Qed.

Lemma c2_body (L : aset) (e e' : expr) :
  (∀ x, x ∉ L → lcn 0 (open (EFVar x) e) → lcn 0 (open (EFVar x) e')) →
  lcn 1 e → lcn 1 e'.
Proof.
  intros H He. destruct (exist_fresh L) as [x Hx].
  apply (lcn_open_inv e' 0 x). apply H; auto. apply lcn_open; [exact He | exact I].
Qed.

Lemma c2_woval_closed e : woval e → fv e = ∅ ∧ ∀ n, lcn n e.
Proof.
  induction 1; simpl; dest_and; split; try set_solver.
  all: try (rewrite (otval_fv _ H), (oval_fv _ H0); set_solver).
  all: intros n; simpl; repeat split; auto using otval_lcn, oval_lcn.
Qed.

Ltac c2_pl_prep :=
  repeat match goal with
  | IH : ∀ x, x ∉ ?L → lcn 0 (open (EFVar x) ?e) → lcn 0 (open (EFVar x) ?e'), Hb : lcn 1 ?e |- _ =>
      let H' := fresh "Hb" in
      assert (lcn 1 e') as H' by (apply (c2_body L e e' IH Hb)); clear IH
  | IH : lcn 0 ?e → lcn 0 ?e', H : lcn 0 ?e |- _ => specialize (IH H)
  end.

Lemma pared_lcn Σ e e' : gctx_cl Σ → lcn 0 e → pared Σ e e' → lcn 0 e'.
Proof.
  intros HΣ. intros He Hp. revert He.
  induction Hp; intros He; simpl in He; dest_and; c2_pl_prep; simpl.
  all: try match goal with H : _ !! _ = Some (DFun ?T _) |- _ => destruct T as [? ?]; apply HΣ in H; simpl in H; dest_and end.
  all: try match goal with H : _ !! _ = Some (DOADT _ _) |- _ => apply HΣ in H; simpl in H; dest_and end.
  all: repeat match goal with H : ovalty ?v1 _ |- _ => pose proof (ovalty_inv _ _ H) as [? ?]; clear H end.
  all: repeat match goal with
   | |- lcn _ (if ?b then _ else _) => destruct b; simpl
   | |- lcn _ (open _ _) => apply lcn_open
   | |- _ ∧ _ => split
   end.
  all: auto using otval_lcn, oval_lcn.
Qed.

Lemma pared_refl Σ e : lcn 0 e → pared Σ e e.
Proof. intros; apply RRefl; apply lcn_lc; auto. Qed.

Lemma c2_subst_ite (b : bool) x s (a c : expr) :
  subst x s (if b then a else c) = if b then subst x s a else subst x s c.
Proof. destruct b; reflexivity. Qed.

Lemma c2_cof_refl Σ (e : expr) x y s s' (L : aset) :
  x ≠ y → lcn 0 s → lcn 0 s' →
  (pared Σ (subst x s (open (EFVar y) e)) (subst x s' (open (EFVar y) e))) →
  pared Σ (open (EFVar y) (subst x s e)) (open (EFVar y) (subst x s' e)).
Proof.
  intros. unfold open in *. rewrite <- (subst_open_var e 0 x y s), <- (subst_open_var e 0 x y s'); auto.
Qed.

Lemma pared_subst_refl Σ e s s' x :
  gctx_cl Σ → lcn 0 e → lcn 0 s → pared Σ s s' → pared Σ (subst x s e) (subst x s' e).
Proof.
  intros HΣ He Hs Hp. apply lcn_lc in He.
  pose proof (pared_lcn _ _ _ HΣ Hs Hp) as Hs'.
  induction He; simpl.
  all: try (apply RRefl; constructor; assumption; fail).
  all: try (constructor; auto; fail).
  - destruct (decide (x = x0)); auto. apply RRefl. constructor.
  - apply RCgrPi with (L := L ∪ {[x]}); [assumption|].
    intros y Hy. apply c2_cof_refl; auto; [set_solver|]. apply H0; set_solver.
  - apply RCgrAbs with (L := L ∪ {[x]}); [assumption|].
    intros y Hy. apply c2_cof_refl; auto; [set_solver|]. apply H0; set_solver.
  - apply RCgrLet with (L := L ∪ {[x]}); [assumption|].
    intros y Hy. apply c2_cof_refl; auto; [set_solver|]. apply H0; set_solver.
  - apply RCgrCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); [assumption| |].
    + intros y Hy. apply c2_cof_refl; auto; [set_solver|]. apply H0; set_solver.
    + intros y Hy. apply c2_cof_refl; auto; [set_solver|]. apply H2; set_solver.
Qed.

Lemma c2_cof Σ (e e' : expr) x y s s' :
  x ≠ y → lcn 0 s → lcn 0 s' →
  (pared Σ (subst x s (open (EFVar y) e)) (subst x s' (open (EFVar y) e'))) →
  pared Σ (open (EFVar y) (subst x s e)) (open (EFVar y) (subst x s' e')).
Proof.
  intros. unfold open in *. rewrite <- (subst_open_var e 0 x y s), <- (subst_open_var e' 0 x y s'); auto.
Qed.

Ltac c2_cofg := intros ? ?; apply c2_cof; [set_solver|auto|auto|match goal with IH : forall z, z ∉ _ → pared _ (subst _ _ _) _ |- _ => apply IH; set_solver end].

Create HintDb c2db.
#[export] Hint Constructors pared : c2db.

Lemma pared_subst Σ e e' s s' x :
  gctx_cl Σ → lcn 0 s → pared Σ s s' → pared Σ e e' →
  pared Σ (subst x s e) (subst x s' e').
Proof.
  intros HΣ Hs Hp He.
  pose proof (pared_lcn _ _ _ HΣ Hs Hp) as Hs'.
  induction He; simpl; rewrite ?c2_subst_ite; unfold open; repeat rewrite subst_open by assumption.
  1: { eapply RApp with (L := L ∪ {[x]}); [assumption| |].
    - c2_cofg.
    - apply lcn_lc, subst_lcn; auto. apply lc_lcn; auto. }
  all: try (solve [eauto 4 with c2db]).
  - destruct T as [? ?]. pose proof (HΣ _ _ H) as Hc. simpl in Hc. dest_and.
    rewrite (subst_fresh e) by (match goal with Hf : fv e = ∅ |- _ => rewrite Hf; set_solver end). eapply RFun; eauto.
  - pose proof (HΣ _ _ H) as Hc. simpl in Hc. dest_and.
    rewrite (subst_fresh τ) by (match goal with Hf : fv τ = ∅ |- _ => rewrite Hf; set_solver end). eapply ROADT; eauto.
  - eapply RLet with (L := L ∪ {[x]}); [assumption|]. c2_cofg.
  - eapply RCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); [assumption| c2_cofg | c2_cofg |].
    apply lcn_lc, subst_lcn; auto. apply lc_lcn; auto.
  - rewrite (otval_subst _ H), (oval_subst _ H0). apply ROInj; auto.
  - pose proof (ovalty_inv _ _ H0) as [? ?]. pose proof (ovalty_inv _ _ H1) as [? ?].
    rewrite (oval_subst _ H), (oval_subst _ H6), (oval_subst _ H8).
    eapply ROCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); eauto; c2_cofg.
  - eapply ROIfCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); eauto; c2_cofg.
  - pose proof (c2_woval_closed _ H) as [Hf1 _]. pose proof (c2_woval_closed _ H0) as [Hf2 _].
    apply RTapePair; auto.
    + rewrite (subst_fresh e1) by (rewrite Hf1; set_solver). auto.
    + rewrite (subst_fresh e2) by (rewrite Hf2; set_solver). auto.
  - eapply RCgrPi with (L := L ∪ {[x]}); [assumption|]. c2_cofg.
  - eapply RCgrAbs with (L := L ∪ {[x]}); [assumption|]. c2_cofg.
  - eapply RCgrLet with (L := L ∪ {[x]}); [assumption|]. c2_cofg.
  - eapply RCgrCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); [assumption| c2_cofg | c2_cofg].
  - apply pared_subst_refl; auto. apply lc_lcn; auto.
Qed.

Lemma pared_open_cof Σ e e' s s' (L : aset) :
  gctx_cl Σ → lcn 0 s → pared Σ s s' →
  (∀ x, x ∉ L → pared Σ (open (EFVar x) e) (open (EFVar x) e')) →
  pared Σ (open s e) (open s' e').
Proof.
  intros HΣ Hs Hp H.
  pose proof (pared_lcn _ _ _ HΣ Hs Hp) as Hs'.
  destruct (exist_fresh (L ∪ fv e ∪ fv e')) as [x Hx].
  unfold open in *.
  rewrite (subst_intro e 0 x s), (subst_intro e' 0 x s') by (auto; set_solver).
  apply pared_subst; auto. apply H; set_solver.
Qed.

Lemma pared_open_arg Σ e s s' :
  gctx_cl Σ → lcn 1 e → lcn 0 s → pared Σ s s' → pared Σ (open s e) (open s' e).
Proof.
  intros HΣ He Hs Hp.
  apply (pared_open_cof Σ e e s s' ∅); auto.
  intros x _. apply pared_refl. apply lcn_open; [exact He | exact I].
Qed.

Lemma pared_rename Σ e e' x y :
  gctx_cl Σ → x ∉ fv e ∪ fv e' →
  pared Σ (open (EFVar x) e) (open (EFVar x) e') →
  pared Σ (open (EFVar y) e) (open (EFVar y) e').
Proof.
  intros HΣ Hx H. unfold open in *.
  rewrite (subst_intro e 0 x (EFVar y)), (subst_intro e' 0 x (EFVar y)) by (simpl; auto; set_solver).
  apply pared_subst; auto; [exact I|]. apply pared_refl. exact I.
Qed.

Lemma otval_pared Σ w w' : otval w → pared Σ w w' → w' = w.
Proof.
  intros H. revert w'. induction H; intros w' Hp; inversion Hp; subst; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma oval_pared Σ v v' : oval v → pared Σ v v' → v' = v.
Proof.
  intros H. revert v'. induction H; intros w' Hp; inversion Hp; subst; auto.
  - f_equal; auto.
Qed.

Lemma woval_closed e : woval e → fv e = ∅ ∧ ∀ n, lcn n e.
Proof. apply c2_woval_closed. Qed.

Lemma woval_pared Σ e e' : woval e → pared Σ e e' → woval e'.
Proof.
  intros H. revert e'. induction H; intros w' Hp; inversion Hp; subst; try constructor; auto.
  - destruct b; auto.
  - match goal with Hq : pared _ (EBoxedLit _) _ |- _ => apply oval_pared in Hq; [subst|constructor] end.
    constructor; auto.
Qed.

Ltac c2_fin :=
  solve [ assumption
        | (apply pared_refl; assumption)
        | (intros ? ?; apply pared_refl; apply lcn_open; [assumption|exact I])
        | (apply lcn_lc; assumption)
        | (match goal with IH : lcn 0 _ → pared _ _ _ |- _ => apply IH; assumption end) ].

Lemma step_pared Σ e e' : lcn 0 e → step Σ e e' → pared Σ e e'.
Proof.
  intros He Hs. revert He. induction Hs; intros He; simpl in He; dest_and.
  - eapply RApp with (L := ∅); c2_fin.
  - eapply RLet with (L := ∅); c2_fin.
  - eapply RIf; c2_fin.
  - eapply RCase with (L1 := ∅) (L2 := ∅); c2_fin.
  - eapply RProj; c2_fin.
  - eapply RFold; c2_fin.
  - eapply RFun; eauto.
  - eapply ROADT; [eauto | c2_fin].
  - eapply RSec.
  - eapply ROInj; auto.
  - eapply RMux; c2_fin.
  - pose proof (ovalty_inv _ _ H0) as [? ?]. pose proof (ovalty_inv _ _ H1) as [? ?].
    eapply ROCase with (L1 := ∅) (L2 := ∅); try c2_fin; auto.
  - eapply RTapeOIf; c2_fin.
  - eapply RTapePair; c2_fin.
  - apply RTapeUnitV.
  - apply RTapeBoxedLit.
  - apply RTapeBoxedInj; auto.
  - destruct H; cbv beta in *; simpl in He; dest_and.
    + eapply ROIfApp; c2_fin.
    + eapply ROIfSec; c2_fin.
    + eapply ROIfIf; c2_fin.
    + eapply ROIfProj; c2_fin.
    + eapply ROIfCase with (L1 := ∅) (L2 := ∅); c2_fin.
    + eapply ROIfUnfold; c2_fin.
  - destruct H; cbv beta in *; simpl in He; dest_and.
    all: first [ eapply RCgrProd; c2_fin | eapply RCgrSum; c2_fin | eapply RCgrApp; c2_fin
      | eapply RCgrLet with (L := ∅); c2_fin | eapply RCgrSec; c2_fin | eapply RCgrIf; c2_fin
      | eapply RCgrPair; c2_fin | eapply RCgrProj; c2_fin | eapply RCgrInj; c2_fin
      | eapply RCgrCase with (L1 := ∅) (L2 := ∅); c2_fin | eapply RCgrFold; c2_fin
      | eapply RCgrUnfold; c2_fin | eapply RCgrMux; c2_fin | eapply RCgrTape; c2_fin ].
Qed.

(* ===== chunk C3a ===== *)

(** Confluence (chunk C3a) *)

Definition c3a_dia (Σ : gctx) (n : nat) : Prop :=
  ∀ e, esize e < n → lcn 0 e → ∀ a b, pared Σ e a → pared Σ e b →
    ∃ d, pared Σ a d ∧ pared Σ b d.

Lemma c3a_J Σ n e a b : c3a_dia Σ n → esize e < n → lcn 0 e →
  pared Σ e a → pared Σ e b → ∃ d, pared Σ a d ∧ pared Σ b d.
Proof. intros IH He Hl Ha Hb; exact (IH e He Hl a b Ha Hb). Qed.

Lemma c3a_open_lcn e x : lcn 1 e → lcn 0 (open (EFVar x) e).
Proof. intros; unfold open; apply lcn_open; [assumption | exact I]. Qed.

Lemma c3a_bind Σ n e a b (L1 L2 : aset) :
  gctx_cl Σ → c3a_dia Σ n → esize e < n → lcn 1 e →
  (∀ x, x ∉ L1 → pared Σ (open (EFVar x) e) (open (EFVar x) a)) →
  (∀ x, x ∉ L2 → pared Σ (open (EFVar x) e) (open (EFVar x) b)) →
  ∃ d, (∀ x, pared Σ (open (EFVar x) a) (open (EFVar x) d)) ∧
       (∀ x, pared Σ (open (EFVar x) b) (open (EFVar x) d)).
Proof.
  intros Hg IH Hs Hl H1 H2.
  destruct (exist_fresh (L1 ∪ L2 ∪ fv a ∪ fv b)) as [x Hx].
  assert (Hlx : lcn 0 (open (EFVar x) e)) by (apply c3a_open_lcn; auto).
  assert (H1x : pared Σ (open (EFVar x) e) (open (EFVar x) a)) by (apply H1; set_solver).
  assert (H2x : pared Σ (open (EFVar x) e) (open (EFVar x) b)) by (apply H2; set_solver).
  assert (Hsx : esize (open (EFVar x) e) < n) by (unfold open; rewrite esize_open; lia).
  destruct (IH _ Hsx Hlx _ _ H1x H2x) as (dx & Ha & Hb).
  assert (Hdx : lcn 0 dx) by (eapply pared_lcn; [exact Hg | | exact Ha]; eapply pared_lcn; [exact Hg|exact Hlx|exact H1x]).
  assert (Hod : open (EFVar x) (close_ 0 x dx) = dx) by (apply open_close; exact Hdx).
  assert (Hfd : x ∉ fv (close_ 0 x dx)) by (rewrite fv_close; set_solver).
  exists (close_ 0 x dx); split; intros y.
  - apply (pared_rename Σ a (close_ 0 x dx) x y Hg); [set_solver | rewrite Hod; exact Ha].
  - apply (pared_rename Σ b (close_ 0 x dx) x y Hg); [set_solver | rewrite Hod; exact Hb].
Qed.

Lemma c3a_abs_inv Σ l τ e f :
  gctx_cl Σ → lcn 0 τ → lcn 1 e → pared Σ (EAbs l τ e) f →
  ∃ τ' e' (L : aset), f = EAbs l τ' e' ∧ pared Σ τ τ' ∧
    ∀ x, x ∉ L → pared Σ (open (EFVar x) e) (open (EFVar x) e').
Proof.
  intros Hg Ht He H; inversion H; subst.
  - eexists _, _, _; split; [reflexivity|]; split; eassumption.
  - exists τ, e, ∅; split; [reflexivity|]; split; [apply pared_refl; auto|].
    intros x _; apply pared_refl; apply c3a_open_lcn; auto.
Qed.

Lemma c3a_pair_inv Σ a b f :
  gctx_cl Σ → lcn 0 a → lcn 0 b → pared Σ (EPair a b) f →
  ∃ a' b', f = EPair a' b' ∧ pared Σ a a' ∧ pared Σ b b'.
Proof.
  intros Hg Ha Hb H; inversion H; subst.
  - eexists _, _; split; [reflexivity|]; split; eassumption.
  - exists a, b; split; [reflexivity|]; split; apply pared_refl; auto.
Qed.

Lemma c3a_fold_inv Σ X a f :
  gctx_cl Σ → lcn 0 a → pared Σ (EFold X a) f →
  ∃ a', f = EFold X a' ∧ pared Σ a a'.
Proof.
  intros Hg Ha H; inversion H; subst.
  - eexists; split; [reflexivity|]; eassumption.
  - exists a; split; [reflexivity|]; apply pared_refl; auto.
Qed.

Lemma c3a_inj_inv Σ b τ a f :
  gctx_cl Σ → lcn 0 τ → lcn 0 a → pared Σ (EInj LPub b τ a) f →
  ∃ τ' a', f = EInj LPub b τ' a' ∧ pared Σ τ τ' ∧ pared Σ a a'.
Proof.
  intros Hg Ht Ha H; inversion H; subst.
  - eexists _, _; split; [reflexivity|]; split; eassumption.
  - exists τ, a; split; [reflexivity|]; split; apply pared_refl; auto.
Qed.

Lemma c3a_oadt_inv Σ X τ' τ f :
  Σ !! X = Some (DOADT τ' τ) → pared Σ (EGVar X) f → f = EGVar X.
Proof.
  intros HX H; inversion H; subst; [congruence | reflexivity].
Qed.

Lemma c3a_oif_inv Σ b e1 e2 f :
  gctx_cl Σ → lcn 0 e1 → lcn 0 e2 → pared Σ (EIte LObliv (EBoxedLit b) e1 e2) f →
  (∃ e1' e2', f = (if b then e1' else e2') ∧ pared Σ e1 e1' ∧ pared Σ e2 e2') ∨
  (∃ e1' e2', f = EIte LObliv (EBoxedLit b) e1' e2' ∧ pared Σ e1 e1' ∧ pared Σ e2 e2').
Proof.
  intros Hg H1 H2 H; inversion H; subst.
  - left; eexists _, _; split; [reflexivity|]; split; eassumption.
  - right. match goal with H : pared _ (EBoxedLit _) _ |- _ => inversion H; subst end.
    eexists _, _; split; [reflexivity|]; split; eassumption.
  - right. exists e1, e2; split; [reflexivity|]; split; apply pared_refl; auto.
Qed.

Section c3a_wrappers.
Context (Σ : gctx).

Lemma c3a_open e e' s s' : gctx_cl Σ → lcn 0 s → pared Σ s s' →
  (∀ x, pared Σ (open (EFVar x) e) (open (EFVar x) e')) →
  pared Σ (open s e) (open s' e').
Proof. intros; eapply pared_open_cof with (L := ∅); eauto. Qed.

Lemma c3a_RApp l τ e1 e2 e1' e2' :
  pared Σ e1 e1' → (∀ x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) → lc τ →
  pared Σ (EApp (EAbs l τ e2) e1) (open e1' e2').
Proof. intros; eapply RApp with (L := ∅); eauto. Qed.

Lemma c3a_RLet e1 e2 e1' e2' :
  pared Σ e1 e1' → (∀ x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) →
  pared Σ (ELet e1 e2) (open e1' e2').
Proof. intros; eapply RLet with (L := ∅); eauto. Qed.

Lemma c3a_RCase b τ e0 e1 e2 e0' e1' e2' :
  pared Σ e0 e0' →
  (∀ x, pared Σ (open (EFVar x) e1) (open (EFVar x) e1')) →
  (∀ x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) → lc τ →
  pared Σ (ECase LPub (EInj LPub b τ e0) e1 e2) (if b then open e0' e1' else open e0' e2').
Proof. intros; eapply RCase with (L1 := ∅) (L2 := ∅); eauto. Qed.

Lemma c3a_ROCase b ω1 ω2 v v1 v2 e1 e2 e1' e2' :
  oval v → ovalty v1 ω1 → ovalty v2 ω2 →
  (∀ x, pared Σ (open (EFVar x) e1) (open (EFVar x) e1')) →
  (∀ x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) →
  pared Σ (ECase LObliv (EBoxedInj b (ESum LObliv ω1 ω2) v) e1 e2)
    (EIte LObliv (EBoxedLit b) (if b then open v e1' else open v1 e1')
                               (if b then open v2 e2' else open v e2')).
Proof. intros; eapply ROCase with (L1 := ∅) (L2 := ∅); eauto. Qed.

Lemma c3a_ROIfCase b e1 e2 e3 e4 e1' e2' e3' e4' :
  pared Σ e1 e1' → pared Σ e2 e2' →
  (∀ x, pared Σ (open (EFVar x) e3) (open (EFVar x) e3')) →
  (∀ x, pared Σ (open (EFVar x) e4) (open (EFVar x) e4')) →
  pared Σ (ECase LPub (EIte LObliv (EBoxedLit b) e1 e2) e3 e4)
    (EIte LObliv (EBoxedLit b) (ECase LPub e1' e3' e4') (ECase LPub e2' e3' e4')).
Proof. intros; eapply ROIfCase with (L1 := ∅) (L2 := ∅); eauto. Qed.

Lemma c3a_RCgrPi l τ1 τ2 τ1' τ2' :
  pared Σ τ1 τ1' → (∀ x, pared Σ (open (EFVar x) τ2) (open (EFVar x) τ2')) →
  pared Σ (EPi l τ1 τ2) (EPi l τ1' τ2').
Proof. intros; eapply RCgrPi with (L := ∅); eauto. Qed.

Lemma c3a_RCgrAbs l τ e τ' e' :
  pared Σ τ τ' → (∀ x, pared Σ (open (EFVar x) e) (open (EFVar x) e')) →
  pared Σ (EAbs l τ e) (EAbs l τ' e').
Proof. intros; eapply RCgrAbs with (L := ∅); eauto. Qed.

Lemma c3a_RCgrLet e1 e2 e1' e2' :
  pared Σ e1 e1' → (∀ x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) →
  pared Σ (ELet e1 e2) (ELet e1' e2').
Proof. intros; eapply RCgrLet with (L := ∅); eauto. Qed.

Lemma c3a_RCgrCase l e0 e1 e2 e0' e1' e2' :
  pared Σ e0 e0' →
  (∀ x, pared Σ (open (EFVar x) e1) (open (EFVar x) e1')) →
  (∀ x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) →
  pared Σ (ECase l e0 e1 e2) (ECase l e0' e1' e2').
Proof. intros; eapply RCgrCase with (L1 := ∅) (L2 := ∅); eauto. Qed.

End c3a_wrappers.

Create HintDb c3a.
#[export] Hint Resolve c3a_open c3a_RApp c3a_RLet c3a_RCase c3a_ROCase c3a_ROIfCase
  c3a_RCgrPi c3a_RCgrAbs c3a_RCgrLet c3a_RCgrCase : c3a.
#[export] Hint Resolve ROADT RProj RFold RIf RMux RSec ROInj ROIf ROIfApp ROIfSec ROIfIf ROIfProj
  ROIfUnfold RTapeOIf RTapePair RTapeUnitV RTapeBoxedLit RTapeBoxedInj
  RCgrApp RCgrSec RCgrIf RCgrProd RCgrPair RCgrProj RCgrSum RCgrInj RCgrFold RCgrUnfold RCgrMux
  RCgrTape RFun : c3a.
#[export] Hint Resolve lcn_lc conj : c3a.

Lemma c3a_rboxed Σ b : pared Σ (EBoxedLit b) (EBoxedLit b).
Proof. apply RRefl; constructor. Qed.
#[export] Hint Resolve c3a_rboxed pared_open_arg : c3a.

#[export] Hint Extern 1 (pared _ (EIte LObliv (EBoxedLit true) _ _) _) => eapply (ROIf _ true) : c3a.
#[export] Hint Extern 1 (pared _ (EIte LObliv (EBoxedLit false) _ _) _) => eapply (ROIf _ false) : c3a.

Lemma c3a_refl_hint Σ e : lcn 0 e → pared Σ e e.
Proof. apply pared_refl. Qed.

Lemma c3a_rbi Σ b ω v : otval ω → oval v → pared Σ (EBoxedInj b ω v) (EBoxedInj b ω v).
Proof. intros; apply RRefl; constructor; assumption. Qed.

#[export] Hint Resolve c3a_refl_hint | 100 : c3a.
#[export] Hint Resolve c3a_rbi oval_lcn otval_lcn : c3a.

#[export] Hint Extern 1 (pared _ (EIte LPub (ELit true) _ _) _) => eapply (RIf _ true) : c3a.
#[export] Hint Extern 1 (pared _ (EIte LPub (ELit false) _ _) _) => eapply (RIf _ false) : c3a.
#[export] Hint Extern 1 (pared _ (EProj true (EPair _ _)) _) => eapply (RProj _ true) : c3a.
#[export] Hint Extern 1 (pared _ (EProj false (EPair _ _)) _) => eapply (RProj _ false) : c3a.
#[export] Hint Extern 1 (pared _ (EMux (EBoxedLit true) _ _) _) => eapply (RMux _ true) : c3a.
#[export] Hint Extern 1 (pared _ (EMux (EBoxedLit false) _ _) _) => eapply (RMux _ false) : c3a.
#[export] Hint Extern 1 (pared _ (ECase LPub (EInj LPub true _ _) _ _) _) => eapply (c3a_RCase _ true) : c3a.
#[export] Hint Extern 1 (pared _ (ECase LPub (EInj LPub false _ _) _ _) _) => eapply (c3a_RCase _ false) : c3a.

#[export] Hint Extern 1 (pared _ (ECase LObliv (EBoxedInj true _ _) _ _) _) => eapply (c3a_ROCase _ true) : c3a.
#[export] Hint Extern 1 (pared _ (ECase LObliv (EBoxedInj false _ _) _ _) _) => eapply (c3a_ROCase _ false) : c3a.

Definition c3a_sh (Σ : gctx) (n : nat) (e : expr) : Prop :=
  gctx_cl Σ → c3a_dia Σ n → esize e ≤ n → lcn 0 e → ∀ a b, pared Σ e a → pared Σ e b →
  ∃ d, pared Σ a d ∧ pared Σ b d.

Inductive c3a_j (a b : expr) : Prop := c3a_jI.

Ltac c3a_unm a b := tryif (match goal with _ : c3a_j a b |- _ => idtac end) then fail else idtac.

Ltac c3a_norm := repeat (progress (simpl lcn in *; dest_and)).

Ltac c3a_r1 :=
  match goal with
  | Hg : gctx_cl ?Σ, Hl : lcn 0 _, H2 : pared ?Σ ?e ?b |- ∃ d, pared ?Σ ?e d ∧ pared ?Σ ?b d =>
    exists b; split; [exact H2 | apply pared_refl; eapply pared_lcn; [exact Hg | exact Hl | exact H2]]
  end.

Ltac c3a_r2 :=
  match goal with
  | Hg : gctx_cl ?Σ, Hl : lcn 0 _, H1 : pared ?Σ ?e ?a |- ∃ d, pared ?Σ ?a d ∧ pared ?Σ ?e d =>
    exists a; split; [apply pared_refl; eapply pared_lcn; [exact Hg | exact Hl | exact H1] | exact H1]
  end.

Ltac c3a_pair :=
  match goal with
  | Hsz : esize _ ≤ ?n, IH : c3a_dia ?Σ ?n, H1 : pared ?Σ ?e ?a, H2 : pared ?Σ ?e ?b |- _ =>
    c3a_unm a b; c3a_unm b a;
    let Hs := fresh "Hs" in assert (Hs : esize e < n) by (simpl in Hsz; lia);
    let Hl := fresh "Hl" in assert (Hl : lcn 0 e) by assumption;
    let Hj := fresh "Hj" in
    assert (Hj : c3a_j a b) by exact (c3a_jI _ _);
    destruct (c3a_J Σ n e a b IH Hs Hl H1 H2) as (?d & ?Hd1 & ?Hd2)
  | Hsz : esize _ ≤ ?n, Hg : gctx_cl ?Σ, IH : c3a_dia ?Σ ?n,
    H1 : ∀ x, x ∉ ?L1 → pared ?Σ (open (EFVar x) ?e) (open (EFVar x) ?a),
    H2 : ∀ x, x ∉ ?L2 → pared ?Σ (open (EFVar x) ?e) (open (EFVar x) ?b) |- _ =>
    c3a_unm a b; c3a_unm b a;
    let Hs := fresh "Hs" in assert (Hs : esize e < n) by (simpl in Hsz; lia);
    let Hl := fresh "Hl" in assert (Hl : lcn 1 e) by assumption;
    let Hj := fresh "Hj" in
    assert (Hj : c3a_j a b) by exact (c3a_jI _ _);
    destruct (c3a_bind Σ n e a b L1 L2 Hg IH Hs Hl H1 H2) as (?d & ?Hb1 & ?Hb2)
  end.

Ltac c3a_maps :=
  repeat match goal with
  | H1 : ?Σ !! ?X = Some ?a, H2 : ?Σ !! ?X = Some ?b |- _ =>
    tryif (constr_eq a b) then fail else (rewrite H1 in H2; inversion H2; subst)
  end.

Ltac c3a_start :=
  unfold c3a_sh; intros Hg IH Hsz Hl ra rb H1 H2;
  pose proof H1 as H1c; pose proof H2 as H2c;
  inversion H1; subst; try c3a_r1;
  inversion H2; subst; try c3a_r2; c3a_norm; try c3a_maps.

Ltac c3a_sub :=
  match goal with
  | Hg : gctx_cl ?Σ, H : pared ?Σ (EAbs ?l ?τ ?e) ?f |- _ =>
    destruct (c3a_abs_inv Σ l τ e f Hg ltac:(assumption) ltac:(assumption) H)
      as (?τ' & ?e' & ?L & ?Heq & ?Hτ & ?Hb); subst f; clear H
  | Hg : gctx_cl ?Σ, H : pared ?Σ (EPair ?a ?b) ?f |- _ =>
    destruct (c3a_pair_inv Σ a b f Hg ltac:(assumption) ltac:(assumption) H)
      as (?a' & ?b' & ?Heq & ?Ha & ?Hb); subst f; clear H
  | Hg : gctx_cl ?Σ, H : pared ?Σ (EFold ?X ?a) ?f |- _ =>
    destruct (c3a_fold_inv Σ X a f Hg ltac:(assumption) H)
      as (?a' & ?Heq & ?Ha); subst f; clear H
  | Hg : gctx_cl ?Σ, H : pared ?Σ (EInj LPub ?b ?τ ?a) ?f |- _ =>
    destruct (c3a_inj_inv Σ b τ a f Hg ltac:(assumption) ltac:(assumption) H)
      as (?τ' & ?a' & ?Heq & ?Hτ & ?Ha); subst f; clear H
  | HX : ?Σ !! ?X = Some (DOADT _ _), H : pared ?Σ (EGVar ?X) ?f |- _ =>
    pose proof (c3a_oadt_inv _ _ _ _ _ HX H) as ?Heq; subst f; clear H
  | Hg : gctx_cl ?Σ, H : pared ?Σ (EIte LObliv (EBoxedLit ?b) ?e1 ?e2) ?f |- _ =>
    destruct (c3a_oif_inv Σ b e1 e2 f Hg ltac:(assumption) ltac:(assumption) H)
      as [(?e1' & ?e2' & ?Heq & ?Ha1 & ?Ha2) | (?e1' & ?e2' & ?Heq & ?Hb1 & ?Hb2)]; subst f; clear H
  end.

Ltac c3a_unl b := tryif (match goal with _ : lcn 0 b |- _ => idtac end) then fail else idtac.

Ltac c3a_lc1 :=
  match goal with
  | Hg : gctx_cl ?Σ, H : pared ?Σ ?a ?b, Hl : lcn 0 ?a |- _ =>
    c3a_unl b; pose proof (pared_lcn Σ a b Hg Hl H) as ?Hlb; c3a_norm
  end.

Ltac c3a_odt :=
  match goal with
  | Hg : gctx_cl ?Σ, HX : ?Σ !! ?X = Some (DOADT ?t1 ?t) |- _ =>
    tryif (match goal with _ : lcn 1 t |- _ => idtac end) then fail else
    (let Hq := fresh "Hq" in assert (Hq : lcn 1 t ∧ fv t = ∅) by exact (Hg X _ HX); destruct Hq as [?Hlt ?Hft])
  end.

(* values that are reduced stay put *)
Ltac c3a_ov :=
  match goal with
  | H : pared ?Σ ?w ?w', Hw : otval ?w |- _ =>
    is_var w'; tryif (constr_eq w w') then fail else
    (assert (w' = w) by (eapply otval_pared; eassumption); clear H; subst w')
  | H : pared ?Σ ?w ?w', Hw : oval ?w |- _ =>
    is_var w'; tryif (constr_eq w w') then fail else
    (assert (w' = w) by (eapply oval_pared; eassumption); clear H; subst w')
  end.

Ltac c3a_ovt :=
  match goal with
  | H : ovalty ?v ?ω |- _ =>
    tryif (match goal with _ : oval v |- _ => idtac end) then fail else
    (let Hq := fresh "Hq" in assert (Hq : oval v ∧ otval ω) by exact (ovalty_inv _ _ H); destruct Hq as [?Hov ?Hot])
  end.

Ltac c3a_atom :=
  match goal with
  | H : pared _ ?x _ |- _ =>
    match x with
    | ELit _ => inversion H; subst; try clear H
    | EBoxedLit _ => inversion H; subst; try clear H
    | EUnitV => inversion H; subst; try clear H
    | EUnitT => inversion H; subst; try clear H
    | EBool _ => inversion H; subst; try clear H
    | EBoxedInj _ _ _ => inversion H; subst; try clear H
    end
  end.

Ltac c3a_wo :=
  match goal with
  | Hw : woval ?e, H : pared ?Σ ?e ?e' |- _ =>
    tryif (match goal with _ : woval e' |- _ => idtac end) then fail else
    (let Hq := fresh "Hwo" in pose proof (woval_pared Σ e e' Hw H) as Hq)
  end.

Ltac c3a_prep := repeat c3a_atom; repeat c3a_odt; repeat c3a_ov; repeat c3a_ovt; repeat c3a_sub; repeat c3a_wo;
  repeat c3a_pair; repeat c3a_lc1.

Ltac c3a_db := match goal with |- context [if ?b then _ else _] => destruct b; cbv iota end.

Tactic Notation "c3a_try" uconstr(d) := eexists d; solve [eauto 12 with c3a].
Tactic Notation "c3a_try2" uconstr(d) := eexists d; solve [eauto 30 with c3a].

Ltac c3a_fin :=
  first [ c3a_try (open _ _) | c3a_try (EApp _ _) | c3a_try (EIte _ _ _ _) | c3a_try (EProd _ _)
        | c3a_try (ESum _ _ _) | c3a_try (EPi _ _ _) | c3a_try (EAbs _ _ _) | c3a_try (ELet _ _)
        | c3a_try (EPair _ _) | c3a_try (EProj _ _) | c3a_try (EInj _ _ _ _) | c3a_try (ECase _ _ _ _)
        | c3a_try (EFold _ _) | c3a_try (EUnfold _ _) | c3a_try (ESec _) | c3a_try (ETape _)
        | c3a_try (EMux _ _ _) | c3a_try (EBoxedInj _ _ _) | c3a_try _ | c3a_try2 (EIte _ _ _ _) | c3a_try2 (EIte LObliv (EBoxedLit _) (open _ _) (open _ _)) ].

Tactic Notation "c3a_try20" uconstr(d) := eexists d; solve [eauto 20 with c3a].

Ltac c3a_oc :=
  match goal with
  | |- context [ECase LObliv _ _ _] => c3a_try20 (EIte LObliv (EBoxedLit _) (open _ _) (open _ _))
  | |- context [EIte LObliv (EBoxedLit _) (open _ _) (open _ _)] =>
    first [ c3a_try20 (open _ _) | c3a_try20 (EIte LObliv (EBoxedLit _) (open _ _) (open _ _)) ]
  end.

Lemma c3a_prod Σ n t1 t2 : c3a_sh Σ n (EProd t1 t2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_sum Σ n l t1 t2 : c3a_sh Σ n (ESum l t1 t2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_pi Σ n l t1 t2 : c3a_sh Σ n (EPi l t1 t2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_abs Σ n l t1 t2 : c3a_sh Σ n (EAbs l t1 t2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_app Σ n e1 e2 : c3a_sh Σ n (EApp e1 e2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_let Σ n e1 e2 : c3a_sh Σ n (ELet e1 e2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_ite Σ n l e0 e1 e2 : c3a_sh Σ n (EIte l e0 e1 e2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_pair Σ n e1 e2 : c3a_sh Σ n (EPair e1 e2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_fold Σ n X e : c3a_sh Σ n (EFold X e).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_proj Σ n b e : c3a_sh Σ n (EProj b e).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_inj Σ n l b t e : c3a_sh Σ n (EInj l b t e).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_unfold Σ n X e : c3a_sh Σ n (EUnfold X e).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_sec Σ n e : c3a_sh Σ n (ESec e).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_tape Σ n e : c3a_sh Σ n (ETape e).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_mux Σ n e0 e1 e2 : c3a_sh Σ n (EMux e0 e1 e2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_fin. Qed.

Lemma c3a_case Σ n l e0 e1 e2 : c3a_sh Σ n (ECase l e0 e1 e2).
Proof. c3a_start. all: c3a_prep. all: try c3a_db. all: try c3a_oc. all: try c3a_fin. Qed.

Lemma c3a_fvar Σ n x : c3a_sh Σ n (EFVar x).
Proof. c3a_start. Qed.
Lemma c3a_unitt Σ n : c3a_sh Σ n EUnitT.
Proof. c3a_start. Qed.
Lemma c3a_bool Σ n l : c3a_sh Σ n (EBool l).
Proof. c3a_start. Qed.
Lemma c3a_unitv Σ n : c3a_sh Σ n EUnitV.
Proof. c3a_start. Qed.
Lemma c3a_lit Σ n b : c3a_sh Σ n (ELit b).
Proof. c3a_start. Qed.
Lemma c3a_boxedlit Σ n b : c3a_sh Σ n (EBoxedLit b).
Proof. c3a_start. Qed.
Lemma c3a_boxedinj Σ n b t e : c3a_sh Σ n (EBoxedInj b t e).
Proof. c3a_start. Qed.

Lemma c3a_bvar Σ n k : c3a_sh Σ n (EBVar k).
Proof. unfold c3a_sh; intros Hg IH Hsz Hl; simpl in Hl; lia. Qed.

Lemma c3a_gvar Σ n x : c3a_sh Σ n (EGVar x).
Proof.
  c3a_start.
  match goal with
  | HX : _ !! _ = Some (DFun ?T ?e) |- _ =>
    let Hq := fresh in
    assert (Hq : lcn 0 e) by (pose proof (Hg _ _ HX) as Hq0; destruct T; simpl in Hq0; tauto);
    exists e; split; apply pared_refl; exact Hq
  end.
Qed.

Lemma c3a_main Σ : gctx_cl Σ → ∀ n, c3a_dia Σ n.
Proof.
  intros Hg n; induction n as [|n IH]; intros e Hs Hl a b H1 H2; [lia|].
  destruct e.
  - (refine (c3a_bvar Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_fvar Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_gvar Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_unitt Σ n Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_bool Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_prod Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_sum Σ n _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_pi Σ n _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_unitv Σ n Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_lit Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_abs Σ n _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_app Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_let Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_ite Σ n _ _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_pair Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_proj Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_inj Σ n _ _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_case Σ n _ _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_fold Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_unfold Σ n _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_sec Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_tape Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_mux Σ n _ _ _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_boxedlit Σ n _ Hg IH _ Hl a b H1 H2); lia).
  - (refine (c3a_boxedinj Σ n _ _ _ Hg IH _ Hl a b H1 H2); lia).
Qed.

Lemma pared_diamond Σ e a b :
  gctx_cl Σ → lcn 0 e → pared Σ e a → pared Σ e b → ∃ d, pared Σ a d ∧ pared Σ b d.
Proof.
  intros Hg Hl H1 H2.
  exact (c3a_main Σ Hg (S (esize e)) e (Nat.lt_succ_diag_r _) Hl a b H1 H2).
Qed.

Lemma rtc_pared_lcn Σ e e' : gctx_cl Σ → lcn 0 e → rtc (pared Σ) e e' → lcn 0 e'.
Proof.
  intros Hg Hl H; revert Hl; induction H as [|x y z Hxy Hyz IH]; intros Hl; [exact Hl|].
  apply IH; eapply pared_lcn; eauto.
Qed.

Lemma c3a_strip Σ e a b : gctx_cl Σ → lcn 0 e → pared Σ e a → rtc (pared Σ) e b →
  ∃ d, rtc (pared Σ) a d ∧ pared Σ b d.
Proof.
  intros Hg Hl Ha Hb; revert a Ha Hl; induction Hb as [|x y z Hxy Hyz IH]; intros a Ha Hl.
  - exists a; split; [apply rtc_refl | exact Ha].
  - destruct (pared_diamond Σ x a y Hg Hl Ha Hxy) as (d0 & Had & Hyd).
    destruct (IH d0 Hyd ltac:(eapply pared_lcn; eauto)) as (d & Hd0 & Hzd).
    exists d; split; [eapply rtc_l; eauto | exact Hzd].
Qed.

Lemma pared_confluence Σ e a b :
  gctx_cl Σ → lcn 0 e → rtc (pared Σ) e a → rtc (pared Σ) e b →
  ∃ d, rtc (pared Σ) a d ∧ rtc (pared Σ) b d.
Proof.
  intros Hg Hl Ha; revert b; induction Ha as [|x y z Hxy Hyz IH]; intros b Hb.
  - exists b; split; [exact Hb | apply rtc_refl].
  - destruct (c3a_strip Σ x y b Hg Hl Hxy Hb) as (d0 & Hyd0 & Hbd0).
    destruct (IH ltac:(eapply pared_lcn; eauto) d0 Hyd0) as (d & Hzd & Hd0d).
    exists d; split; [exact Hzd | eapply rtc_l; eauto].
Qed.

(* ===== chunk C3b ===== *)

Lemma c3b_body (Σ : gctx) (L : aset) e : (∀ x, x ∉ L → lcn 0 (open (EFVar x) e)) → lcn 1 e.
Proof.
  intros H. destruct (exist_fresh L) as [y Hy]. apply lcn_open_inv with (x := y). apply H. exact Hy.
Qed.

Lemma c3b_pared_src Σ e e' : pared Σ e e' → lcn 0 e.
Proof.
  intros H. induction H; simpl;
    repeat match goal with
    | H : ∀ x, x ∉ ?L → lcn 0 (open (EFVar x) ?e) |- _ => apply (c3b_body Σ) in H
    end;
    repeat match goal with
    | H : ovalty _ _ |- _ => apply ovalty_inv in H; destruct H
    | H : lc _ |- _ => apply lc_lcn in H
    end;
    repeat split; try (eauto using OVOSum; fail); try (apply otval_lcn; assumption); try (apply oval_lcn; assumption).
Qed.

Lemma c3b_eq1 Σ a d c : rtc (pared Σ) a d → pared_equiv Σ d c → pared_equiv Σ a c.
Proof.
  induction 1 as [|x y z Hxy Hyz IH]; intros; [assumption|].
  eapply QRRedL; [exact Hxy|]. auto.
Qed.

Lemma c3b_eq2 Σ a b d : rtc (pared Σ) b d → pared_equiv Σ a d → pared_equiv Σ a b.
Proof.
  induction 1 as [|x y z Hxy Hyz IH]; intros; [assumption|].
  eapply QRRedR; [exact Hxy|]. auto.
Qed.

Lemma equiv_iff Σ a b :
  pared_equiv Σ a b ↔ ∃ d, rtc (pared Σ) a d ∧ rtc (pared Σ) b d.
Proof.
  split.
  - induction 1 as [e|e1 e1' e2 H1 H2 IH|e1 e2 e2' H1 H2 IH].
    + exists e. split; apply rtc_refl.
    + destruct IH as [d [Hd1 Hd2]]. exists d. split; [eapply rtc_l; eauto|auto].
    + destruct IH as [d [Hd1 Hd2]]. exists d. split; [auto|eapply rtc_l; eauto].
  - intros [d [H1 H2]]. eapply c3b_eq2; [exact H2|]. eapply c3b_eq1; [exact H1|]. apply QRRefl.
Qed.

Lemma equiv_refl Σ a : pared_equiv Σ a a.
Proof. apply QRRefl. Qed.

Lemma equiv_sym Σ a b : pared_equiv Σ a b → pared_equiv Σ b a.
Proof.
  rewrite !equiv_iff. intros [d [H1 H2]]. exists d. auto.
Qed.

Lemma equiv_trans Σ a b c :
  gctx_cl Σ → lcn 0 b → pared_equiv Σ a b → pared_equiv Σ b c → pared_equiv Σ a c.
Proof.
  rewrite !equiv_iff. intros HΣ Hb [d1 [H1 H2]] [d2 [H3 H4]].
  destruct (pared_confluence Σ b d1 d2 HΣ Hb H2 H3) as [d [H5 H6]].
  exists d. split; [|]; eapply rtc_trans; eauto.
Qed.

Lemma equiv_of_pared Σ a b : pared Σ a b → pared_equiv Σ a b.
Proof.
  intros H. apply equiv_iff. exists b. split; [apply rtc_once; auto|apply rtc_refl].
Qed.

Lemma equiv_of_rtc Σ a b : rtc (pared Σ) a b → pared_equiv Σ a b.
Proof.
  intros H. apply equiv_iff. exists b. split; [auto|apply rtc_refl].
Qed.

(** An rtc-source is either unchanged or closed. *)
Lemma c3b_rtc_src Σ a d : rtc (pared Σ) a d → a = d ∨ lcn 0 a.
Proof.
  intros H. destruct H as [|x y z Hxy Hyz]; [left; reflexivity|right].
  eapply c3b_pared_src; eauto.
Qed.

Lemma c3b_equiv_lc Σ a b : gctx_cl Σ → pared_equiv Σ a b → (lcn 0 a ∧ lcn 0 b) ∨ a = b.
Proof.
  intros HΣ H. apply equiv_iff in H as [d [H1 H2]].
  destruct (c3b_rtc_src _ _ _ H1) as [E1|L1]; destruct (c3b_rtc_src _ _ _ H2) as [E2|L2].
  - right. congruence.
  - left. subst d. split; [|assumption]. eapply rtc_pared_lcn; eauto.
  - left. subst d. split; [assumption|]. eapply rtc_pared_lcn; eauto.
  - left. auto.
Qed.

Lemma c3b_rtc_subst_arg Σ e s s' x :
  gctx_cl Σ → lcn 0 e → lcn 0 s → rtc (pared Σ) s s' →
  rtc (pared Σ) (subst x s e) (subst x s' e).
Proof.
  intros HΣ He. induction 2 as [|s s1 s2 H1 H2 IH]; [apply rtc_refl|].
  intros. eapply rtc_l.
  - apply pared_subst_refl; eauto.
  - apply IH. eapply pared_lcn; eauto.
Qed.

Lemma rtc_pared_subst Σ e e' s s' x :
  gctx_cl Σ → lcn 0 s → lcn 0 e → rtc (pared Σ) s s' → rtc (pared Σ) e e' →
  rtc (pared Σ) (subst x s e) (subst x s' e').
Proof.
  intros HΣ Hs Hs' Hss'. revert Hs'.
  induction 2 as [|e e1 e2 H1 H2 IH].
  - apply c3b_rtc_subst_arg; auto.
  - eapply rtc_l.
    + apply pared_subst; eauto. apply pared_refl; auto.
    + apply IH. eapply pared_lcn; eauto.
Qed.

Lemma equiv_subst Σ a b s x :
  gctx_cl Σ → lcn 0 s → pared_equiv Σ a b →
  pared_equiv Σ (subst x s a) (subst x s b).
Proof.
  intros HΣ Hs H. destruct (c3b_equiv_lc _ _ _ HΣ H) as [[La Lb]|E].
  - apply equiv_iff in H as [d [H1 H2]]. apply equiv_iff.
    exists (subst x s d). split; eapply rtc_pared_subst; eauto using rtc_refl.
  - subst. apply equiv_refl.
Qed.

Lemma c3b_rtc_open_arg Σ e s s' :
  gctx_cl Σ → lcn 1 e → lcn 0 s → rtc (pared Σ) s s' →
  rtc (pared Σ) (open s e) (open s' e).
Proof.
  intros HΣ He. induction 2 as [|s s1 s2 H1 H2 IH]; [apply rtc_refl|].
  intros. eapply rtc_l.
  - apply pared_open_arg; eauto.
  - apply IH. eapply pared_lcn; eauto.
Qed.

Lemma equiv_open_arg Σ e s s' :
  gctx_cl Σ → lcn 1 e → lcn 0 s → pared_equiv Σ s s' →
  pared_equiv Σ (open s e) (open s' e).
Proof.
  intros HΣ He Hs H. apply equiv_iff in H as [d [H1 H2]]. apply equiv_iff.
  exists (open d e). split; apply c3b_rtc_open_arg; auto.
  destruct (c3b_rtc_src _ _ _ H2) as [E|L]; [subst; eapply rtc_pared_lcn; eauto|assumption].
Qed.

Lemma equiv_open_cof Σ a b s x :
  gctx_cl Σ → x ∉ fv a ∪ fv b → lcn 0 s →
  pared_equiv Σ (open (EFVar x) a) (open (EFVar x) b) →
  pared_equiv Σ (open s a) (open s b).
Proof.
  intros HΣ Hx Hs H.
  unfold open. rewrite (subst_intro a 0 x s) by (auto; set_solver).
  rewrite (subst_intro b 0 x s) by (auto; set_solver).
  apply equiv_subst; auto.
Qed.

Lemma c3b_pared_rigid Σ a b : rigid Σ a → pared Σ a b → hd b = hd a ∧ rigid Σ b.
Proof.
  destruct a; simpl; try contradiction; intros Hr H; inversion H; subst; simpl.
    all: try (split; [reflexivity|exact I]).
    all: try (destruct Hr as [τ Hτ]; congruence).
    all: try (split; [reflexivity|exact Hr]).
Qed.

Lemma c3b_rtc_rigid Σ a b : rigid Σ a → rtc (pared Σ) a b → hd b = hd a ∧ rigid Σ b.
Proof.
  intros Hr. induction 1 as [|x y z Hxy Hyz IH]; [split; auto|].
  destruct (c3b_pared_rigid _ _ _ Hr Hxy) as [E1 R1].
  destruct (IH R1) as [E2 R2]. split; [congruence|assumption].
Qed.

Lemma equiv_rigid_hd Σ a b : rigid Σ a → rigid Σ b → pared_equiv Σ a b → hd a = hd b.
Proof.
  intros Ha Hb H. apply equiv_iff in H as [d [H1 H2]].
  destruct (c3b_rtc_rigid _ _ _ Ha H1) as [E1 _].
  destruct (c3b_rtc_rigid _ _ _ Hb H2) as [E2 _].
  congruence.
Qed.

Lemma rtc_pared_pi Σ l a b d :
  rtc (pared Σ) (EPi l a b) d →
  ∃ a' b' (L : aset), d = EPi l a' b' ∧ rtc (pared Σ) a a' ∧
    ∀ x, x ∉ L → rtc (pared Σ) (open (EFVar x) b) (open (EFVar x) b').
Proof.
  intros H. remember (EPi l a b) as e eqn:He. revert l a b He.
  induction H as [|x y z Hxy Hyz IH]; intros l a b He; subst.
  - exists a, b, ∅. split; [reflexivity|]. split; [apply rtc_refl|]. intros; apply rtc_refl.
  - inversion Hxy; subst.
    + destruct (IH l τ1' τ2' eq_refl) as (a' & b' & L' & E & Ha & Hb).
      exists a', b', (L ∪ L'). split; [assumption|]. split; [eapply rtc_l; eauto|].
      intros x Hx. eapply rtc_l; [apply H4; set_solver|]. apply Hb. set_solver.
    + destruct (IH l a b eq_refl) as (a' & b' & L' & E & Ha & Hb).
      exists a', b', L'. split; [assumption|]. split; assumption.
Qed.

Lemma c3b_rtc_prod Σ a b d :
  rtc (pared Σ) (EProd a b) d →
  ∃ a' b', d = EProd a' b' ∧ rtc (pared Σ) a a' ∧ rtc (pared Σ) b b'.
Proof.
  intros H. remember (EProd a b) as e eqn:He. revert a b He.
  induction H as [|x y z Hxy Hyz IH]; intros a b He; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion Hxy; subst.
    + destruct (IH τ1' τ2' eq_refl) as (a' & b' & E & Ha & Hb).
      exists a', b'. repeat split; [assumption| eapply rtc_l; eauto|eapply rtc_l; eauto].
    + destruct (IH a b eq_refl) as (a' & b' & E & Ha & Hb). exists a', b'. auto.
Qed.

Lemma c3b_rtc_sum Σ l a b d :
  rtc (pared Σ) (ESum l a b) d →
  ∃ a' b', d = ESum l a' b' ∧ rtc (pared Σ) a a' ∧ rtc (pared Σ) b b'.
Proof.
  intros H. remember (ESum l a b) as e eqn:He. revert a b He.
  induction H as [|x y z Hxy Hyz IH]; intros a b He; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion Hxy; subst.
    + destruct (IH τ1' τ2' eq_refl) as (a' & b' & E & Ha & Hb).
      exists a', b'. repeat split; [assumption| eapply rtc_l; eauto|eapply rtc_l; eauto].
    + destruct (IH a b eq_refl) as (a' & b' & E & Ha & Hb). exists a', b'. auto.
Qed.

Lemma equiv_prod_inv Σ a b a' b' :
  pared_equiv Σ (EProd a b) (EProd a' b') → pared_equiv Σ a a' ∧ pared_equiv Σ b b'.
Proof.
  intros H. apply equiv_iff in H as [d [H1 H2]].
  destruct (c3b_rtc_prod _ _ _ _ H1) as (a1 & b1 & E1 & Ha1 & Hb1).
  destruct (c3b_rtc_prod _ _ _ _ H2) as (a2 & b2 & E2 & Ha2 & Hb2).
  rewrite E1 in E2. injection E2 as <- <-.
  split; apply equiv_iff; eexists; split; eauto.
Qed.

Lemma equiv_sum_inv Σ l a b a' b' :
  pared_equiv Σ (ESum l a b) (ESum l a' b') → pared_equiv Σ a a' ∧ pared_equiv Σ b b'.
Proof.
  intros H. apply equiv_iff in H as [d [H1 H2]].
  destruct (c3b_rtc_sum _ _ _ _ _ H1) as (a1 & b1 & E1 & Ha1 & Hb1).
  destruct (c3b_rtc_sum _ _ _ _ _ H2) as (a2 & b2 & E2 & Ha2 & Hb2).
  rewrite E1 in E2. injection E2 as <- <-.
  split; apply equiv_iff; eexists; split; eauto.
Qed.

Lemma equiv_pi_inv Σ l a b l' a' b' :
  pared_equiv Σ (EPi l a b) (EPi l' a' b') →
  l = l' ∧ pared_equiv Σ a a' ∧
  ∃ L : aset, ∀ x, x ∉ L → pared_equiv Σ (open (EFVar x) b) (open (EFVar x) b').
Proof.
  intros H. apply equiv_iff in H as [d [H1 H2]].
  destruct (rtc_pared_pi _ _ _ _ _ H1) as (a1 & b1 & L1 & E1 & Ha1 & Hb1).
  destruct (rtc_pared_pi _ _ _ _ _ H2) as (a2 & b2 & L2 & E2 & Ha2 & Hb2).
  rewrite E1 in E2. injection E2 as <- <- <-.
  split; [reflexivity|]. split; [apply equiv_iff; eexists; split; eauto|].
  exists (L1 ∪ L2). intros x Hx. apply equiv_iff. eexists. split.
  - apply Hb1. set_solver.
  - apply Hb2. set_solver.
Qed.

(* ===== chunk C4a ===== *)

Scheme c4a_typing_ind := Induction for typing Sort Prop
with c4a_kinding_ind := Induction for kinding Sort Prop.
Combined Scheme c4a_typing_kinding_ind from c4a_typing_ind, c4a_kinding_ind.

Ltac c4a_lcn_body :=
  match goal with
  | H : ∀ x, x ∉ ?L → lcn 0 (open (EFVar x) ?b) |- lcn 1 ?b =>
      let x := fresh in destruct (exist_fresh L) as [x ?]; apply (lcn_open_inv b 0 x); apply H; assumption
  end.

Lemma c4a_lcn_mut Σ :
  (∀ Γ e l τ, typing Σ Γ e l τ → lcn 0 e) ∧ (∀ Γ τ κ, kinding Σ Γ τ κ → lcn 0 τ).
Proof.
  apply (c4a_typing_kinding_ind Σ (fun Γ e l τ _ => lcn 0 e) (fun Γ τ κ _ => lcn 0 τ));
    intros; simpl in *; dest_and; repeat split; auto.
  all: try c4a_lcn_body.
  all: try (edestruct ovalty_inv as [Hv ?]; [eassumption|]; inversion Hv; auto; fail).
Qed.

Lemma typing_lcn Σ Γ e l τ : typing Σ Γ e l τ → lcn 0 e.
Proof. intros. eapply (proj1 (c4a_lcn_mut Σ)); eauto. Qed.

Lemma kinding_lcn Σ Γ τ κ : kinding Σ Γ τ κ → lcn 0 τ.
Proof. intros. eapply (proj2 (c4a_lcn_mut Σ)); eauto. Qed.

Lemma c4a_fv_cof b (Γ : tctx) lx A (L : aset) :
  (∀ x, x ∉ L → fv (open (EFVar x) b) ⊆ dom (<[x:=(lx, A)]> Γ)) → fv b ⊆ dom Γ.
Proof.
  intros H. destruct (exist_fresh (L ∪ fv b)) as [x Hx].
  assert (Hx1 : x ∉ L) by set_solver.
  pose proof (H x Hx1) as H1. pose proof (fv_open_sup b 0 (EFVar x)) as H2.
  rewrite dom_insert_L in H1. unfold open in H1.
  intros z Hz. assert (z ∈ {[x]} ∪ dom Γ) by (apply H1, H2; auto).
  set_solver.
Qed.

Lemma c4a_fv_mut Σ :
  (∀ Γ e l τ, typing Σ Γ e l τ → fv e ⊆ dom Γ) ∧ (∀ Γ τ κ, kinding Σ Γ τ κ → fv τ ⊆ dom Γ).
Proof.
  apply (c4a_typing_kinding_ind Σ (fun Γ e l τ _ => fv e ⊆ dom Γ) (fun Γ τ κ _ => fv τ ⊆ dom Γ));
    intros; simpl in *.
  all: try (match goal with H : ∀ x, x ∉ _ → fv (open _ _) ⊆ dom _ |- _ => idtac end).
  all: repeat match goal with H : ∀ x, x ∉ _ → fv (open _ _) ⊆ dom _ |- _ => apply c4a_fv_cof in H end.
  all: try (match goal with H : _ !! ?x = Some _ |- _ => apply elem_of_dom_2 in H; set_solver end).
  all: set_solver.
Qed.

Lemma typing_fv Σ Γ e l τ : typing Σ Γ e l τ → fv e ⊆ dom Γ.
Proof. intros. eapply (proj1 (c4a_fv_mut Σ)); eauto. Qed.

Lemma kinding_fv Σ Γ τ κ : kinding Σ Γ τ κ → fv τ ⊆ dom Γ.
Proof. intros. eapply (proj2 (c4a_fv_mut Σ)); eauto. Qed.


Lemma gctx_typing_cl Σ : gctx_typing Σ → gctx_cl Σ.
Proof.
  intros H X D HD. pose proof (H X D HD) as Hd. inversion Hd; subst.
  - split; [eapply kinding_lcn; eauto|].
    pose proof (kinding_fv _ _ _ _ H0). rewrite dom_empty_L in H1. set_solver.
  - destruct (exist_fresh (L ∪ fv e)) as [x Hx].
    assert (Hx1 : x ∉ L) by set_solver.
    pose proof (H1 x Hx1) as Hk.
    split.
    + apply (lcn_open_inv e 0 x). eapply kinding_lcn; eauto.
    + pose proof (kinding_fv _ _ _ _ Hk) as Hf.
      pose proof (fv_open_sup e 0 (EFVar x)) as H2. unfold open in Hf.
      rewrite dom_singleton_L in Hf. set_solver.
  - repeat split; [eapply typing_lcn; eauto | | eapply kinding_lcn; eauto | ];
    [pose proof (typing_fv _ _ _ _ _ H1) | pose proof (kinding_fv _ _ _ _ H0)]; rewrite dom_empty_L in *; set_solver.
Qed.

Lemma c4a_gctx_oadt Σ X τ e' :
  gctx_typing Σ → Σ !! X = Some (DOADT τ e') → lcn 0 τ ∧ fv τ = ∅.
Proof.
  intros H HX. pose proof (H X _ HX) as Hd. inversion Hd; subst.
  split; [eapply kinding_lcn; eauto|].
  pose proof (kinding_fv _ _ _ _ H3). rewrite dom_empty_L in *. set_solver.
Qed.

Lemma c4a_weaken_mut Σ :
  (∀ Γ e l τ, typing Σ Γ e l τ → ∀ Γ', Γ ⊆ Γ' → typing Σ Γ' e l τ) ∧
  (∀ Γ τ κ, kinding Σ Γ τ κ → ∀ Γ', Γ ⊆ Γ' → kinding Σ Γ' τ κ).
Proof.
  apply (c4a_typing_kinding_ind Σ
    (fun Γ e l τ _ => ∀ Γ', Γ ⊆ Γ' → typing Σ Γ' e l τ)
    (fun Γ τ κ _ => ∀ Γ', Γ ⊆ Γ' → kinding Σ Γ' τ κ));
    intros; match goal with Hs : _ ⊆ _ |- _ => 
      econstructor; eauto using lookup_weaken;
      try (intros x Hx; match goal with H : ∀ x, x ∉ _ → ∀ Γ', _ ⊆ Γ' → _ |- _ =>
        eapply H; [exact Hx | apply insert_mono; exact Hs] end) end.
Qed.

Lemma typing_weaken Σ Γ Γ' e l τ : typing Σ Γ e l τ → Γ ⊆ Γ' → typing Σ Γ' e l τ.
Proof. intros. eapply (proj1 (c4a_weaken_mut Σ)); eauto. Qed.

Lemma kinding_weaken Σ Γ Γ' τ κ : kinding Σ Γ τ κ → Γ ⊆ Γ' → kinding Σ Γ' τ κ.
Proof. intros. eapply (proj2 (c4a_weaken_mut Σ)); eauto. Qed.

Lemma ctx_fresh (Γ : tctx) (L : aset) :
  ∃ x, x ∉ L ∧ x ∉ dom Γ ∧ ∀ y l A, Γ !! y = Some (l, A) → x ∉ fv A.
Proof.
  set (F := map_fold (fun (_ : atom) (v : lexpr) (acc : aset) => fv v.2 ∪ acc) (∅ : aset) Γ).
  assert (HF : ∀ y l A, Γ !! y = Some (l, A) → fv A ⊆ F).
  { subst F. induction Γ as [|y v Γ Hy IH] using map_ind; intros y' l A Hl.
    - rewrite lookup_empty in Hl; discriminate.
    - rewrite map_fold_insert_L; [|intros; set_solver|assumption].
      destruct (decide (y = y')) as [->|Hne].
      + rewrite lookup_insert_eq in Hl. simplify_eq. simpl. set_solver.
      + rewrite lookup_insert_ne in Hl; [|assumption].
        pose proof (IH _ _ _ Hl). set_solver. }
  destruct (exist_fresh (L ∪ dom Γ ∪ F)) as [x Hx].
  exists x. repeat split; [set_solver | set_solver |].
  intros y l A Hl H. apply Hx. apply elem_of_union_r. apply (HF _ _ _ Hl). auto.
Qed.

Definition c4a_ST Σ Γ e l τ : Prop :=
  ∀ Γ0 x lx A s Γ0', Γ = <[x:=(lx, A)]> Γ0 → x ∉ fv A → ctx_subst x s Γ0 Γ0' →
    typing Σ Γ0' s lx A →
    typing Σ Γ0' (subst x s e) l (subst x s τ).

Definition c4a_SK Σ Γ τ κ : Prop :=
  ∀ Γ0 x lx A s Γ0', Γ = <[x:=(lx, A)]> Γ0 → x ∉ fv A → ctx_subst x s Γ0 Γ0' →
    typing Σ Γ0' s lx A →
    kinding Σ Γ0' (subst x s τ) κ.

Lemma c4a_ctx_subst_ins x s Γ0 Γ0' y l B :
  ctx_subst x s Γ0 Γ0' → ctx_subst x s (<[y:=(l, B)]> Γ0) (<[y:=(l, subst x s B)]> Γ0').
Proof.
  intros H z l' A Hz. destruct (decide (y = z)) as [->|Hne].
  - rewrite lookup_insert_eq in Hz. simplify_eq. rewrite lookup_insert_eq. reflexivity.
  - rewrite lookup_insert_ne in Hz; [|assumption]. rewrite lookup_insert_ne; [|assumption].
    apply H; assumption.
Qed.

Lemma c4a_subst_ite (b : bool) x s (a c : expr) :
  subst x s (if b then a else c) = if b then subst x s a else subst x s c.
Proof. destruct b; reflexivity. Qed.

Ltac c4a_lift H cx clx cA cs cG0 cG0p cHeq cHfv cHcs cHs :=
  let Hn := fresh "HL" in
  match type of H with
  | ∀ y, y ∉ ?L → c4a_ST _ (<[y:=(?l, ?B)]> _) _ _ _ =>
      pose proof (fun (y : atom) (Hy : y ∉ L ∪ {[cx]} ∪ dom cG0p) =>
        H y ltac:(set_solver) (<[y:=(l, B)]> cG0) cx clx cA cs (<[y:=(l, subst cx cs B)]> cG0p)
          ltac:(rewrite cHeq; apply insert_insert_ne; set_solver) cHfv
          (c4a_ctx_subst_ins _ _ _ _ _ _ _ cHcs)
          ltac:(apply (typing_weaken _ _ _ _ _ _ cHs); apply insert_subseteq; apply not_elem_of_dom; set_solver)) as Hn
  | ∀ y, y ∉ ?L → c4a_SK _ (<[y:=(?l, ?B)]> _) _ _ =>
      pose proof (fun (y : atom) (Hy : y ∉ L ∪ {[cx]} ∪ dom cG0p) =>
        H y ltac:(set_solver) (<[y:=(l, B)]> cG0) cx clx cA cs (<[y:=(l, subst cx cs B)]> cG0p)
          ltac:(rewrite cHeq; apply insert_insert_ne; set_solver) cHfv
          (c4a_ctx_subst_ins _ _ _ _ _ _ _ cHcs)
          ltac:(apply (typing_weaken _ _ _ _ _ _ cHs); apply insert_subseteq; apply not_elem_of_dom; set_solver)) as Hn
  end.

Ltac c4a_sol cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs :=
  match goal with
  | H : c4a_ST _ _ _ _ _ |- typing _ _ _ _ _ =>
      let H' := fresh "HS" in pose proof (H cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs) as H';
      repeat rewrite subst_open in H' by assumption; cbn [subst] in H';
      repeat rewrite c4a_subst_ite in H';
      repeat match goal with Hc : subst cx cs _ = _ |- _ => rewrite Hc in H' end;
      exact H'
  | H : c4a_SK _ _ _ _ |- kinding _ _ _ _ =>
      let H' := fresh "HS" in pose proof (H cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs) as H';
      repeat rewrite subst_open in H' by assumption; cbn [subst] in H';
      repeat rewrite c4a_subst_ite in H';
      repeat match goal with Hc : subst cx cs _ = _ |- _ => rewrite Hc in H' end;
      exact H'
  end.

Ltac c4a_cof cx cs :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy;
  match goal with H : ∀ y', y' ∉ _ → _ |- _ =>
    let H' := fresh "HC" in pose proof (H y Hy) as H';
    assert (Hxy : cx ≠ y) by set_solver;
    repeat rewrite subst_open in H' by assumption; cbn [subst] in H';
    rewrite ?decide_False in H' by exact Hxy; 
    repeat match goal with Hc : subst cx cs _ = _ |- _ => rewrite Hc in H' end;
    exact H'
  end.

Ltac c4a_fvar cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs :=
  match goal with
  | He : _ !! ?y = Some (_, _) |- typing _ _ (subst _ _ (EFVar ?y)) _ _ =>
     rewrite cHeq in He;
     destruct (decide (cx = y)) as [Hxy|Hne];
     [ subst y; rewrite lookup_insert_eq in He; simplify_eq; cbn [subst]; rewrite decide_True by reflexivity;
       rewrite subst_fresh by assumption; exact cHs
     | rewrite lookup_insert_ne in He by congruence; cbn [subst]; rewrite decide_False by congruence;
       econstructor; [exact (cHcs _ _ _ He) | c4a_sol cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs] ]
  end.

Lemma c4a_subst_mut Σ (Hg : gctx_typing Σ) :
  (∀ Γ e l τ, typing Σ Γ e l τ → c4a_ST Σ Γ e l τ) ∧
  (∀ Γ τ κ, kinding Σ Γ τ κ → c4a_SK Σ Γ τ κ).
Proof.
  apply (c4a_typing_kinding_ind Σ (fun Γ e l τ _ => c4a_ST Σ Γ e l τ) (fun Γ τ κ _ => c4a_SK Σ Γ τ κ));
    intros.
  all: red; intros cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs.
  all: pose proof (typing_lcn _ _ _ _ _ cHs) as Hlcs.
  all: unfold open in *.
  all: repeat match goal with H : ∀ y, y ∉ _ → typing _ _ _ _ _ |- _ => clear H | H : ∀ y, y ∉ _ → kinding _ _ _ _ |- _ => clear H end.
  all: repeat match goal with H : ∀ y, y ∉ _ → c4a_ST _ _ _ _ _ |- _ => c4a_lift H cx clx cA cs cG0 cG0p cHeq cHfv cHcs cHs; clear H
                            | H : ∀ y, y ∉ _ → c4a_SK _ _ _ _ |- _ => c4a_lift H cx clx cA cs cG0 cG0p cHeq cHfv cHcs cHs; clear H end.
  all: try (repeat rewrite subst_open by assumption).
  all: try (repeat rewrite c4a_subst_ite).
  (* closedness facts *)
  all: try (match goal with
    | H : _ !! _ = Some (DFun (_, ?τ) _) |- _ =>
        assert (subst cx cs τ = τ) by (apply subst_fresh; pose proof (gctx_typing_cl _ Hg _ _ H) as Hz; simpl in Hz; dest_and; set_solver)
    | H : _ !! _ = Some (DADT ?τ) |- _ =>
        assert (subst cx cs τ = τ) by (apply subst_fresh; pose proof (gctx_typing_cl _ Hg _ _ H) as Hz; simpl in Hz; dest_and; set_solver)
    | H : _ !! _ = Some (DOADT ?τ _) |- _ =>
        assert (subst cx cs τ = τ) by (apply subst_fresh; pose proof (c4a_gctx_oadt _ _ _ _ Hg H) as Hz; dest_and; set_solver)
    end).
  all: try (repeat match goal with Hc : subst _ _ _ = _ |- _ => rewrite Hc end).
  all: try (match goal with H : ovalty ?v ?ω |- _ =>
         pose proof (ovalty_inv _ _ H) as [Hv Hw]; rewrite (oval_subst _ Hv cx cs); rewrite (otval_subst _ Hw cx cs) end).
  all: try c4a_fvar cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs.
  all: cbn [subst].
  all: try (econstructor; try c4a_sol cG0 cx clx cA cs cG0p cHeq cHfv cHcs cHs; try c4a_cof cx cs; try eassumption;
            try (apply equiv_subst; [apply gctx_typing_cl; assumption | assumption | assumption])).
Qed.

(** General substitution lemma *)
Lemma typing_subst Σ Γ e l τ :
  gctx_typing Σ → typing Σ Γ e l τ →
  ∀ Γ0 x lx A s Γ0', Γ = <[x:=(lx, A)]> Γ0 → x ∉ fv A → ctx_subst x s Γ0 Γ0' →
    typing Σ Γ0' s lx A →
    typing Σ Γ0' (subst x s e) l (subst x s τ).
Proof.
  intros Hg H. exact (proj1 (c4a_subst_mut Σ Hg) Γ e l τ H).
Qed.

Lemma kinding_subst Σ Γ τ κ :
  gctx_typing Σ → kinding Σ Γ τ κ →
  ∀ Γ0 x lx A s Γ0', Γ = <[x:=(lx, A)]> Γ0 → x ∉ fv A → ctx_subst x s Γ0 Γ0' →
    typing Σ Γ0' s lx A →
    kinding Σ Γ0' (subst x s τ) κ.
Proof.
  intros Hg H. exact (proj2 (c4a_subst_mut Σ Hg) Γ τ κ H).
Qed.

Lemma c4a_ctx_subst_id x s (Γ : tctx) :
  (∀ y l A, Γ !! y = Some (l, A) → x ∉ fv A) → ctx_subst x s Γ Γ.
Proof.
  intros H y l A Hy. rewrite (subst_fresh A); [assumption|]. eapply H; eauto.
Qed.

Lemma c4a_ctx_subst_ext x y (s : expr) (Γ : tctx) l A' :
  y ∉ dom Γ → (∀ z l B, Γ !! z = Some (l, B) → x ∉ fv B) →
  ctx_subst x s Γ (<[y:=(l, A')]> Γ).
Proof.
  intros Hy H z l' B Hz. rewrite (subst_fresh B); [|eapply H; eauto].
  rewrite lookup_insert_ne; [assumption|].
  intros ->. apply Hy. apply elem_of_dom. eauto.
Qed.

Lemma typing_open_subst Σ Γ (L : aset) e l τ lx A s :
  gctx_typing Σ →
  (∀ x, x ∉ L → typing Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) e) l (open (EFVar x) τ)) →
  typing Σ Γ s lx A →
  typing Σ Γ (open s e) l (open s τ).
Proof.
  intros Hg H Hs.
  destruct (ctx_fresh Γ (L ∪ fv e ∪ fv τ ∪ fv A)) as [x [Hx [Hxd Hxc]]].
  assert (HxL : x ∉ L) by set_solver.
  pose proof (typing_subst _ _ _ _ _ Hg (H x HxL) Γ x lx A s Γ eq_refl ltac:(set_solver)
    (c4a_ctx_subst_id _ _ _ Hxc) Hs) as H1.
  unfold open in *. rewrite (subst_intro e 0 x s) by (try set_solver; eapply typing_lcn; eauto).
  rewrite (subst_intro τ 0 x s) by (try set_solver; eapply typing_lcn; eauto).
  exact H1.
Qed.

Lemma typing_open_subst_nodep Σ Γ (L : aset) e l τ lx A s :
  gctx_typing Σ → lcn 0 τ →
  (∀ x, x ∉ L → typing Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) e) l τ) →
  typing Σ Γ s lx A →
  typing Σ Γ (open s e) l τ.
Proof.
  intros Hg Hτ H Hs.
  pose proof (typing_open_subst Σ Γ L e l τ lx A s Hg) as H1.
  unfold open in H1. rewrite (open_lcn τ 0 s) in H1 by (apply (lcn_mono τ 0 0); auto).
  unfold open. apply H1; [|assumption].
  intros x Hx. rewrite (open_lcn τ 0 (EFVar x)) by assumption. apply H; assumption.
Qed.

Lemma kinding_open_subst Σ Γ (L : aset) B κ lx A s :
  gctx_typing Σ →
  (∀ x, x ∉ L → kinding Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) B) κ) →
  typing Σ Γ s lx A →
  kinding Σ Γ (open s B) κ.
Proof.
  intros Hg H Hs.
  destruct (ctx_fresh Γ (L ∪ fv B ∪ fv A)) as [x [Hx [Hxd Hxc]]].
  assert (HxL : x ∉ L) by set_solver.
  pose proof (kinding_subst _ _ _ _ Hg (H x HxL) Γ x lx A s Γ eq_refl ltac:(set_solver)
    (c4a_ctx_subst_id _ _ _ Hxc) Hs) as H1.
  unfold open in *. rewrite (subst_intro B 0 x s) by (try set_solver; eapply typing_lcn; eauto).
  exact H1.
Qed.

Lemma c4a_conv_var Σ (Γ : tctx) y lx A A' κ κ' :
  y ∉ dom Γ → pared_equiv Σ A' A → kinding Σ Γ A' κ' → kinding Σ Γ A κ →
  typing Σ (<[y:=(lx, A')]> Γ) (EFVar y) lx A.
Proof.
  intros Hy He Hk' Hk.
  assert (Hsub : Γ ⊆ <[y:=(lx, A')]> Γ) by (apply insert_subseteq; apply not_elem_of_dom; assumption).
  eapply TConv with (l' := lx) (τ' := A') (κ := κ).
  - eapply TFVar; [apply lookup_insert_eq|]. eapply kinding_weaken; eauto.
  - exact He.
  - eapply kinding_weaken; eauto.
  - destruct lx; reflexivity.
Qed.

Lemma c4a_conv_core Σ Γ e0 l t0 x y lx A A' κ κ' :
  gctx_typing Σ →
  typing Σ (<[x:=(lx, A)]> Γ) e0 l t0 →
  x ∉ fv A → y ∉ dom Γ → (∀ z l B, Γ !! z = Some (l, B) → x ∉ fv B) →
  pared_equiv Σ A' A → kinding Σ Γ A' κ' → kinding Σ Γ A κ →
  typing Σ (<[y:=(lx, A')]> Γ) (subst x (EFVar y) e0) l (subst x (EFVar y) t0).
Proof.
  intros Hg H HxA Hy Hxc He Hk' Hk.
  eapply (typing_subst _ _ _ _ _ Hg H Γ x lx A (EFVar y) (<[y:=(lx, A')]> Γ) eq_refl HxA).
  - apply c4a_ctx_subst_ext; assumption.
  - eapply c4a_conv_var; eauto.
Qed.

Lemma c4a_conv_core_k Σ Γ t0 κ0 x y lx A A' κ κ' :
  gctx_typing Σ →
  kinding Σ (<[x:=(lx, A)]> Γ) t0 κ0 →
  x ∉ fv A → y ∉ dom Γ → (∀ z l B, Γ !! z = Some (l, B) → x ∉ fv B) →
  pared_equiv Σ A' A → kinding Σ Γ A' κ' → kinding Σ Γ A κ →
  kinding Σ (<[y:=(lx, A')]> Γ) (subst x (EFVar y) t0) κ0.
Proof.
  intros Hg H HxA Hy Hxc He Hk' Hk.
  eapply (kinding_subst _ _ _ _ Hg H Γ x lx A (EFVar y) (<[y:=(lx, A')]> Γ) eq_refl HxA).
  - apply c4a_ctx_subst_ext; assumption.
  - eapply c4a_conv_var; eauto.
Qed.

Lemma typing_open_conv_ctx Σ Γ (L : aset) e l τ lx A A' κ κ' :
  gctx_typing Σ →
  (∀ x, x ∉ L → typing Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) e) l (open (EFVar x) τ)) →
  pared_equiv Σ A' A → kinding Σ Γ A' κ' → kinding Σ Γ A κ →
  ∃ L' : aset, ∀ x, x ∉ L' →
    typing Σ (<[x:=(lx, A')]> Γ) (open (EFVar x) e) l (open (EFVar x) τ).
Proof.
  intros Hg H He Hk' Hk. exists (dom Γ). intros y Hy.
  destruct (ctx_fresh Γ (L ∪ fv e ∪ fv τ ∪ fv A ∪ {[y]})) as [x [Hx [Hxd Hxc]]].
  assert (HxL : x ∉ L) by set_solver.
  pose proof (c4a_conv_core _ _ _ _ _ x y lx A A' _ _ Hg (H x HxL) ltac:(set_solver) Hy Hxc He Hk' Hk) as H1.
  unfold open in *. 
  rewrite <- (subst_intro e 0 x (EFVar y)) in H1 by (try set_solver; exact I).
  rewrite <- (subst_intro τ 0 x (EFVar y)) in H1 by (try set_solver; exact I).
  exact H1.
Qed.

Lemma typing_open_conv_ctx_nodep Σ Γ (L : aset) e l τ lx A A' κ κ' :
  gctx_typing Σ →
  (∀ x, x ∉ L → typing Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) e) l τ) →
  pared_equiv Σ A' A → kinding Σ Γ A' κ' → kinding Σ Γ A κ →
  ∃ L' : aset, ∀ x, x ∉ L' →
    typing Σ (<[x:=(lx, A')]> Γ) (open (EFVar x) e) l τ.
Proof.
  intros Hg H He Hk' Hk. exists (dom Γ ∪ fv τ). intros y Hy.
  destruct (ctx_fresh Γ (L ∪ fv e ∪ fv τ ∪ fv A ∪ {[y]})) as [x [Hx [Hxd Hxc]]].
  assert (HxL : x ∉ L) by set_solver.
  pose proof (c4a_conv_core _ _ _ _ _ x y lx A A' _ _ Hg (H x HxL) ltac:(set_solver) ltac:(set_solver) Hxc He Hk' Hk) as H1.
  unfold open in *. 
  rewrite <- (subst_intro e 0 x (EFVar y)) in H1 by (try set_solver; exact I).
  rewrite (subst_fresh τ) in H1 by set_solver.
  exact H1.
Qed.

Lemma kinding_open_conv_ctx Σ Γ (L : aset) B κ0 lx A A' κ κ' :
  gctx_typing Σ →
  (∀ x, x ∉ L → kinding Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) B) κ0) →
  pared_equiv Σ A' A → kinding Σ Γ A' κ' → kinding Σ Γ A κ →
  ∃ L' : aset, ∀ x, x ∉ L' →
    kinding Σ (<[x:=(lx, A')]> Γ) (open (EFVar x) B) κ0.
Proof.
  intros Hg H He Hk' Hk. exists (dom Γ). intros y Hy.
  destruct (ctx_fresh Γ (L ∪ fv B ∪ fv A ∪ {[y]})) as [x [Hx [Hxd Hxc]]].
  assert (HxL : x ∉ L) by set_solver.
  pose proof (c4a_conv_core_k _ _ _ _ x y lx A A' _ _ Hg (H x HxL) ltac:(set_solver) Hy Hxc He Hk' Hk) as H1.
  unfold open in *. 
  rewrite <- (subst_intro B 0 x (EFVar y)) in H1 by (try set_solver; exact I).
  exact H1.
Qed.

(* ===== chunk C4b ===== *)

Scheme c4b_kinding_ind := Induction for kinding Sort Prop.
Scheme c4b_typing_ind := Induction for typing Sort Prop
  with c4b_kinding_ind2 := Induction for kinding Sort Prop.
Combined Scheme c4b_mind from c4b_typing_ind, c4b_kinding_ind2.

Lemma ovalty_typing Σ Γ v ω : ovalty v ω → typing Σ Γ v ⊥ ω.
Proof.
  induction 1.
  - apply TUnit.
  - apply TBoxedLit.
  - eapply TPair; eauto.
  - eapply TBoxedInj. by constructor.
Qed.

Lemma c4b_kle_mixed κ : κ ⊑ KMixed.
Proof. destruct κ; reflexivity. Qed.

Lemma c4b_kle_mixed_kinding Σ Γ τ κ : kinding Σ Γ τ κ → kinding Σ Γ τ KMixed.
Proof. intros H. eapply KSub; [exact H|apply c4b_kle_mixed]. Qed.

Lemma otval_kinding Σ Γ ω : otval ω → kinding Σ Γ ω KObliv.
Proof.
  induction 1.
  - eapply KSub; [apply KUnit|]. reflexivity.
  - apply (KBool Σ Γ true).
  - by apply KProd.
  - by apply KOSum.
Qed.

Lemma kinding_pi_inv Σ Γ l a b κ :
  kinding Σ Γ (EPi l a b) κ →
  ∃ κ1 κ2 (L : aset), kinding Σ Γ a κ1 ∧
    ∀ x, x ∉ L → kinding Σ (<[x:=(l, a)]> Γ) (open (EFVar x) b) κ2.
Proof.
  intros H. remember (EPi l a b) as t. revert l a b Heqt.
  induction H using c4b_kinding_ind; intros l0 a0 b0 Heqt; try discriminate.
  - injection Heqt as <- <- <-. eauto.
  - eapply IHkinding. done.
Qed.

Lemma kinding_prod_inv Σ Γ a b κ :
  kinding Σ Γ (EProd a b) κ → ∃ κ', kinding Σ Γ a κ' ∧ kinding Σ Γ b κ'.
Proof.
  intros H. remember (EProd a b) as t. revert a b Heqt.
  induction H using c4b_kinding_ind; intros a0 b0 Heqt; try discriminate.
  - injection Heqt as <- <-. eauto.
  - eapply IHkinding. done.
Qed.

Lemma kinding_sum_inv Σ Γ a b κ :
  kinding Σ Γ (ESum false a b) κ → ∃ κ', kinding Σ Γ a κ' ∧ kinding Σ Γ b κ'.
Proof.
  intros H. remember (ESum false a b) as t. revert a b Heqt.
  induction H using c4b_kinding_ind; intros a0 b0 Heqt; try discriminate.
  - injection Heqt as <- <-. eauto.
  - eapply IHkinding. done.
Qed.

Lemma kinding_osum_inv Σ Γ a b κ :
  kinding Σ Γ (ESum true a b) κ → kinding Σ Γ a KObliv ∧ kinding Σ Γ b KObliv.
Proof.
  intros H. remember (ESum true a b) as t. revert a b Heqt.
  induction H using c4b_kinding_ind; intros a0 b0 Heqt; try discriminate.
  - injection Heqt as <- <-. eauto.
  - eapply IHkinding. done.
Qed.

Lemma c4b_gctx_adt Σ X τ : gctx_typing Σ → Σ !! X = Some (DADT τ) →
  kinding Σ ∅ τ KPublic.
Proof.
  intros HΣ Hx. pose proof (HΣ _ _ Hx) as H. simpl in H. by inversion H.
Qed.

Lemma c4b_gctx_fun Σ X l τ e : gctx_typing Σ → Σ !! X = Some (DFun (l, τ) e) →
  ∃ κ, kinding Σ ∅ τ κ.
Proof.
  intros HΣ Hx. pose proof (HΣ _ _ Hx) as H. simpl in H. inversion H. eauto.
Qed.

(** Regularity *)
Lemma typing_regular Σ Γ e l τ :
  gctx_typing Σ → typing Σ Γ e l τ → ∃ κ, kinding Σ Γ τ κ.
Proof.
  intros HΣ.
  revert Γ e l τ.
  refine (proj1 (c4b_mind Σ (fun Γ e l τ _ => ∃ κ, kinding Σ Γ τ κ)
    (fun _ _ _ _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ )).
  all: try (intros; exact I).
  - (* TFVar *) intros; eauto.
  - intros; eexists; apply KUnit.
  - intros; eexists; apply (KBool Σ _ false).
  - (* TFun *) intros Γ0 x l0 τ0 e0 Hx.
    destruct (c4b_gctx_fun _ _ _ _ _ HΣ Hx) as [κ Hk].
    exists κ. eapply kinding_weaken; [exact Hk|apply map_empty_subseteq].
  - (* TAbs *) intros Γ0 l1 l2 e0 τ1 τ2 κ L Hb IH Hk _.
    exists KMixed. eapply KPi with (L:=L) (κ1:=κ) (κ2:=KMixed); [|exact Hk].
    intros x Hx. destruct (IH x Hx) as [κ' ?]. eapply c4b_kle_mixed_kinding; eauto.
  - (* TLet *) intros Γ0 l1 l2 l e1 e2 τ1 τ2 L H1 _ Hb IH _.
    exists KMixed. eapply kinding_open_subst with (L:=L); [exact HΣ| |exact H1].
    intros x Hx. destruct (IH x Hx) as [κ' ?]. eapply c4b_kle_mixed_kinding; eauto.
  - (* TApp *) intros Γ0 l1 l2 e1 e2 τ1 τ2 H1 IH1 H2 _.
    destruct IH1 as [κ Hk]. destruct (kinding_pi_inv _ _ _ _ _ _ Hk)
      as (κ1 & κ2 & L & _ & Hb).
    exists κ2. eapply kinding_open_subst; eauto.
  - (* TPair *) intros Γ0 l1 l2 l e1 e2 τ1 τ2 H1 [κ1 Hk1] H2 [κ2 Hk2] _.
    exists KMixed. apply KProd; eapply c4b_kle_mixed_kinding; eauto.
  - (* TProj *) intros Γ0 l b e0 τ1 τ2 _ [κ Hk].
    destruct (kinding_prod_inv _ _ _ _ _ Hk) as (κ' & ? & ?).
    exists κ'. destruct b; simpl; eauto.
  - intros; eauto.
  - intros; eauto.
  - intros; eauto.
  - intros; eauto.
  - intros; eauto.
  - (* TFold *) intros Γ0 l X e0 τ Hx _ _. eexists. by eapply KADT.
  - (* TUnfold *) intros Γ0 l X e0 τ Hx _ _.
    eexists. eapply kinding_weaken; [eapply c4b_gctx_adt; eauto|apply map_empty_subseteq].
  - intros; eexists; apply (KBool Σ _ true).
  - intros; eauto.
  - intros; eauto.
  - intros; eauto.
  - intros; eauto.
  - intros; eauto.
  - intros; eexists; apply (KBool Σ _ true).
  - (* TBoxedInj *) intros Γ0 b v ω Hov.
    destruct (ovalty_inv _ _ Hov) as [_ Hω]. eexists. by apply otval_kinding.
  - intros; eauto.
Qed.

(* ===== chunk Defs5 ===== *)

(** Subject reduction predicates for a pair of terms. *)
Definition SRt (Σ : gctx) (e e' : expr) : Prop :=
  ∀ Γ l T, typing Σ Γ e l T → typing Σ Γ e' l T.

Definition SRk (Σ : gctx) (e e' : expr) : Prop :=
  ∀ Γ κ, kinding Σ Γ e κ → kinding Σ Γ e' κ.

Definition SR (Σ : gctx) (e e' : expr) : Prop := SRt Σ e e' ∧ SRk Σ e e'.

Definition PS (Σ : gctx) (e e' : expr) : Prop := pared Σ e e' ∧ SR Σ e e'.

(** Shapes of terms that may be kinded / typed. *)
Definition ty_shape (e : expr) : Prop :=
  match e with
  | EGVar _ | EUnitT | EBool _ | EPi _ _ _ | EProd _ _ | ESum _ _ _
  | EApp _ _ | EIte false _ _ _ | ECase false _ _ _ | ELet _ _ => True
  | _ => False
  end.

Definition tm_shape (e : expr) : Prop :=
  match e with
  | EBVar _ | EUnitT | EBool _ | EPi _ _ _ | EProd _ _ | ESum _ _ _ => False
  | _ => True
  end.

(** A type is "obliv-kinded up to reduction". *)
Definition ok_type (Σ : gctx) (T : expr) : Prop :=
  ∃ d κ, rtc (pared Σ) T d ∧ kinding Σ ∅ d κ ∧ κ ⊑ KObliv.

(* ===== chunk C5a ===== *)


Scheme c5a_typing_ind := Induction for typing Sort Prop
with c5a_kinding_ind := Induction for kinding Sort Prop.

Lemma c5a_lle_refl (l : bool) : l ⊑ l.
Proof. destruct l; reflexivity. Qed.

Lemma c5a_lle_trans (l1 l2 l3 : bool) : l1 ⊑ l2 → l2 ⊑ l3 → l1 ⊑ l3.
Proof. destruct l1, l2, l3; simpl; intros; auto. Qed.

Lemma c5a_lle_top_eq (l : bool) : ⊤ ⊑ l → l = true.
Proof. destruct l; simpl; intros; auto. Qed.

Lemma c5a_equiv_trans Σ a b c :
  gctx_cl Σ → lcn 0 b → pared_equiv Σ a b → pared_equiv Σ b c → pared_equiv Σ a c.
Proof.
  intros H1 H2 H3 H4.
  first [ exact (equiv_trans Σ a b c H1 H2 H3 H4) | exact (equiv_trans Σ a b c H1 H2 H3 H4) ].
Qed.

Ltac c5a_start :=
  intros HΣ H;
  match type of H with typing _ _ ?e0 _ _ =>
    let e1 := fresh "e0" in remember e0 as e1 eqn:Heq; revert Heq end;
  induction H using c5a_typing_ind with (P0 := fun _ _ _ _ => True).

Ltac c5a_leaf :=
  first
    [ eassumption
    | apply QRRefl
    | apply c5a_lle_refl
    | reflexivity
    | match goal with
      | |- pared_equiv ?S ?a ?c =>
          match goal with
          | H1 : pared_equiv S a ?m, H2 : pared_equiv S ?m c, Hl : lcn 0 ?m, Hcl : gctx_cl S |- _ =>
              exact (c5a_equiv_trans S a m c Hcl Hl H1 H2)
          end
      | |- ?a ⊑ ?c =>
          match goal with
          | H1 : a ⊑ ?m, H2 : ?m ⊑ c |- _ => exact (c5a_lle_trans _ _ _ H1 H2)
          end
      | |- ?l = true =>
          match goal with
          | H1 : ?m = true, H2 : ?m ⊑ l |- _ => subst m; apply c5a_lle_top_eq; assumption
          end
      end ].

Ltac c5a_leaf1 :=
  lazymatch goal with
  | |- pared_equiv _ _ _ => fail
  | |- ?a ⊑ ?c => fail
  | _ => eassumption
  end.

Ltac c5a_close := solve [ (repeat eexists); (repeat (apply conj)); try c5a_leaf1; c5a_leaf ].

Ltac c5a_finish := first [ left; c5a_close | right; c5a_close | c5a_close ].

Ltac c5a_conv :=
  match goal with H : pared_equiv _ _ _ |- _ => idtac end;
  match goal with
  | H : typing ?Σ ?Γ ?e ?l' ?τ' |- _ =>
      let Hk := fresh "Hk" in
      match goal with HΣ : gctx_typing Σ |- _ => destruct (typing_regular Σ Γ e l' τ' HΣ H) as [? Hk] end;
      pose proof (kinding_lcn _ _ _ _ Hk) as Hlc
  end;
  match goal with HΣ : gctx_typing _ |- _ => pose proof (gctx_typing_cl _ HΣ) as Hcl end;
  match goal with IH : ?a = ?b → _ |- _ => let Heq := match goal with Heq : _ = _ |- _ => Heq end in specialize (IH Heq) end;
  repeat match goal with
  | H : ex _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  | H : _ ∨ _ |- _ => destruct H
  end;
  c5a_finish.

Ltac c5a_direct :=
  inversion Heq; subst; c5a_finish.

Ltac c5a_run :=
  c5a_start; try exact I; intros Heq; try (inversion Heq; fail); first [ c5a_conv | c5a_direct ].

Lemma typing_shape Σ Γ e l T : typing Σ Γ e l T → tm_shape e.
Proof.
  intros H.
  induction H using c5a_typing_ind with (P0 := fun _ _ _ _ => True); simpl; auto.
Qed.

Lemma gen_unit Σ Γ l T : gctx_typing Σ → typing Σ Γ EUnitV l T → pared_equiv Σ EUnitT T.
Proof. c5a_run. Qed.

Lemma gen_lit Σ Γ b l T : gctx_typing Σ → typing Σ Γ (ELit b) l T → pared_equiv Σ (EBool false) T.
Proof. c5a_run. Qed.

Lemma gen_boxedlit Σ Γ b l T : gctx_typing Σ → typing Σ Γ (EBoxedLit b) l T → pared_equiv Σ (EBool true) T.
Proof. c5a_run. Qed.

Lemma gen_boxedinj Σ Γ b ω v l T :
  gctx_typing Σ → typing Σ Γ (EBoxedInj b ω v) l T →
  ovalty (EBoxedInj b ω v) ω ∧ pared_equiv Σ ω T.
Proof. c5a_run. Qed.

Lemma gen_gvar Σ Γ x l T :
  gctx_typing Σ → typing Σ Γ (EGVar x) l T →
  ∃ l' τ e, Σ !! x = Some (DFun (l', τ) e) ∧ l' ⊑ l ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_abs Σ Γ l2 τ2 e l T :
  gctx_typing Σ → typing Σ Γ (EAbs l2 τ2 e) l T →
  ∃ l1 τ1 κ (L : aset),
    (∀ x, x ∉ L → typing Σ (<[x:=(l2, τ2)]> Γ) (open (EFVar x) e) l1 (open (EFVar x) τ1)) ∧
    kinding Σ Γ τ2 κ ∧ pared_equiv Σ (EPi l2 τ2 τ1) T ∧ l1 ⊑ l.
Proof. c5a_run. Qed.

Lemma gen_app Σ Γ e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (EApp e1 e2) l T →
  ∃ l1 l2 τ1 τ2, l1 ⊑ l ∧ typing Σ Γ e1 l1 (EPi l2 τ2 τ1) ∧ typing Σ Γ e2 l2 τ2 ∧
    pared_equiv Σ (open e2 τ1) T.
Proof. c5a_run. Qed.

Lemma gen_let Σ Γ e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (ELet e1 e2) l T →
  ∃ l1 l2 τ1 τ2 (L : aset),
    typing Σ Γ e1 l1 τ1 ∧
    (∀ x, x ∉ L → typing Σ (<[x:=(l1, τ1)]> Γ) (open (EFVar x) e2) l2 (open (EFVar x) τ2)) ∧
    l1 ⊔ l2 ⊑ l ∧ pared_equiv Σ (open e1 τ2) T.
Proof. c5a_run. Qed.

Lemma gen_pair Σ Γ e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (EPair e1 e2) l T →
  ∃ l1 l2 τ1 τ2, typing Σ Γ e1 l1 τ1 ∧ typing Σ Γ e2 l2 τ2 ∧ l1 ⊔ l2 ⊑ l ∧
    pared_equiv Σ (EProd τ1 τ2) T.
Proof. c5a_run. Qed.

Lemma gen_proj Σ Γ b e l T :
  gctx_typing Σ → typing Σ Γ (EProj b e) l T →
  ∃ l1 τ1 τ2, typing Σ Γ e l1 (EProd τ1 τ2) ∧ l1 ⊑ l ∧
    pared_equiv Σ (if b then τ1 else τ2) T.
Proof. c5a_run. Qed.

Lemma gen_inj Σ Γ b τ e l T :
  gctx_typing Σ → typing Σ Γ (EInj false b τ e) l T →
  ∃ l1 τ1 τ2 κ, τ = ESum false τ1 τ2 ∧
    typing Σ Γ e l1 (if b then τ1 else τ2) ∧ kinding Σ Γ (ESum false τ1 τ2) κ ∧
    l1 ⊑ l ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_if Σ Γ e0 e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (EIte false e0 e1 e2) l T →
  (∃ l1 l2 τ κ, typing Σ Γ e0 ⊥ (EBool false) ∧
     typing Σ Γ e1 l1 (open (ELit true) τ) ∧ typing Σ Γ e2 l2 (open (ELit false) τ) ∧
     kinding Σ Γ (open e0 τ) κ ∧ l1 ⊔ l2 ⊑ l ∧ pared_equiv Σ (open e0 τ) T) ∨
  (∃ l0 l1 l2 τ, typing Σ Γ e0 l0 (EBool false) ∧ typing Σ Γ e1 l1 τ ∧ typing Σ Γ e2 l2 τ ∧
     l0 ⊔ l1 ⊔ l2 ⊑ l ∧ pared_equiv Σ τ T).
Proof. c5a_run. Qed.

Lemma gen_case Σ Γ e0 e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (ECase false e0 e1 e2) l T →
  (∃ l1 l2 τ1 τ2 τ κ (L1 L2 : aset),
     typing Σ Γ e0 ⊥ (ESum false τ1 τ2) ∧
     (∀ x, x ∉ L1 → typing Σ (<[x:=(⊥, τ1)]> Γ) (open (EFVar x) e1) l1
        (open (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) ∧
     (∀ x, x ∉ L2 → typing Σ (<[x:=(⊥, τ2)]> Γ) (open (EFVar x) e2) l2
        (open (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) ∧
     kinding Σ Γ (open e0 τ) κ ∧ l1 ⊔ l2 ⊑ l ∧ pared_equiv Σ (open e0 τ) T) ∨
  (∃ l0 l1 l2 τ1 τ2 τ κ (L1 L2 : aset),
     typing Σ Γ e0 l0 (ESum false τ1 τ2) ∧
     (∀ x, x ∉ L1 → typing Σ (<[x:=(l0, τ1)]> Γ) (open (EFVar x) e1) l1 τ) ∧
     (∀ x, x ∉ L2 → typing Σ (<[x:=(l0, τ2)]> Γ) (open (EFVar x) e2) l2 τ) ∧
     kinding Σ Γ τ κ ∧ l0 ⊔ l1 ⊔ l2 ⊑ l ∧ pared_equiv Σ τ T).
Proof. c5a_run. Qed.

Lemma gen_fold Σ Γ X e l T :
  gctx_typing Σ → typing Σ Γ (EFold X e) l T →
  ∃ l1 τ, Σ !! X = Some (DADT τ) ∧ typing Σ Γ e l1 τ ∧ l1 ⊑ l ∧
    pared_equiv Σ (EGVar X) T.
Proof. c5a_run. Qed.

Lemma gen_unfold Σ Γ X e l T :
  gctx_typing Σ → typing Σ Γ (EUnfold X e) l T →
  ∃ l1 τ, Σ !! X = Some (DADT τ) ∧ typing Σ Γ e l1 (EGVar X) ∧ l1 ⊑ l ∧
    pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_sec Σ Γ e l T :
  gctx_typing Σ → typing Σ Γ (ESec e) l T →
  ∃ l1, typing Σ Γ e l1 (EBool false) ∧ l1 ⊑ l ∧ pared_equiv Σ (EBool true) T.
Proof. c5a_run. Qed.

Lemma gen_mux Σ Γ e0 e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (EMux e0 e1 e2) l T →
  ∃ τ, typing Σ Γ e0 ⊥ (EBool true) ∧ typing Σ Γ e1 ⊥ τ ∧ typing Σ Γ e2 ⊥ τ ∧
    kinding Σ Γ τ KObliv ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_oinj Σ Γ b τ e l T :
  gctx_typing Σ → typing Σ Γ (EInj true b τ e) l T →
  ∃ τ1 τ2, τ = ESum true τ1 τ2 ∧ typing Σ Γ e ⊥ (if b then τ1 else τ2) ∧
    kinding Σ Γ (ESum true τ1 τ2) KObliv ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_oif Σ Γ e0 e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (EIte true e0 e1 e2) l T →
  ∃ l1 l2 τ κ, typing Σ Γ e0 ⊥ (EBool true) ∧ typing Σ Γ e1 l1 τ ∧ typing Σ Γ e2 l2 τ ∧
    kinding Σ Γ τ κ ∧ l = true ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_ocase Σ Γ e0 e1 e2 l T :
  gctx_typing Σ → typing Σ Γ (ECase true e0 e1 e2) l T →
  ∃ l1 l2 τ1 τ2 τ κ (L1 L2 : aset),
    typing Σ Γ e0 ⊥ (ESum true τ1 τ2) ∧
    (∀ x, x ∉ L1 → typing Σ (<[x:=(⊥, τ1)]> Γ) (open (EFVar x) e1) l1 τ) ∧
    (∀ x, x ∉ L2 → typing Σ (<[x:=(⊥, τ2)]> Γ) (open (EFVar x) e2) l2 τ) ∧
    kinding Σ Γ τ κ ∧ l = true ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

Lemma gen_tape Σ Γ e l T :
  gctx_typing Σ → typing Σ Γ (ETape e) l T →
  ∃ l1 τ, typing Σ Γ e l1 τ ∧ kinding Σ Γ τ KObliv ∧ pared_equiv Σ τ T.
Proof. c5a_run. Qed.

(* ===== chunk C5b ===== *)

(** Small lemmas on labels and kinds *)
Lemma lle_refl (l : bool) : l ⊑ l.
Proof. destruct l; reflexivity. Qed.

Lemma lle_trans (l1 l2 l3 : bool) : l1 ⊑ l2 → l2 ⊑ l3 → l1 ⊑ l3.
Proof. destruct l1, l2, l3; compute; intros; tauto. Qed.

Lemma lle_bot (l : bool) : ⊥ ⊑ l.
Proof. destruct l; reflexivity. Qed.

Lemma lle_join_inv (l1 l2 l : bool) : l1 ⊔ l2 ⊑ l → l1 ⊑ l ∧ l2 ⊑ l.
Proof. destruct l1, l2, l; compute; intros; tauto. Qed.

Lemma lle_join_intro (l1 l2 l : bool) : l1 ⊑ l → l2 ⊑ l → l1 ⊔ l2 ⊑ l.
Proof. destruct l1, l2, l; compute; intros; tauto. Qed.

Lemma lle_join_l (l1 l2 : bool) : l1 ⊑ l1 ⊔ l2.
Proof. destruct l1, l2; reflexivity. Qed.

Lemma lle_join_r (l1 l2 : bool) : l2 ⊑ l1 ⊔ l2.
Proof. destruct l1, l2; reflexivity. Qed.

Lemma lle_bot_eq (l : bool) : l ⊑ ⊥ → l = false.
Proof. destruct l; compute; intros; tauto. Qed.

Lemma lle_top_eq (l : bool) : ⊤ ⊑ l → l = true.
Proof. destruct l; compute; intros; tauto. Qed.

Lemma kle_refl (κ : kind) : κ ⊑ κ.
Proof. destruct κ; reflexivity. Qed.

Lemma kle_trans (κ1 κ2 κ3 : kind) : κ1 ⊑ κ2 → κ2 ⊑ κ3 → κ1 ⊑ κ3.
Proof. destruct κ1, κ2, κ3; compute; intros; first [reflexivity | discriminate]. Qed.

Lemma kle_join_l (κ1 κ2 : kind) : κ1 ⊑ κ1 ⊔ κ2.
Proof. destruct κ1, κ2; reflexivity. Qed.

Lemma kle_join_r (κ1 κ2 : kind) : κ2 ⊑ κ1 ⊔ κ2.
Proof. destruct κ1, κ2; reflexivity. Qed.

Lemma kinding_subsume Σ Γ τ κ κ' : kinding Σ Γ τ κ → κ ⊑ κ' → kinding Σ Γ τ κ'.
Proof. intros. eapply KSub; eauto. Qed.

(** Helpers about conversion and labels *)
Lemma typing_conv_reg Σ Γ e e' l l' T S :
  gctx_typing Σ → typing Σ Γ e l T → typing Σ Γ e' l' S →
  pared_equiv Σ S T → l' ⊑ l → typing Σ Γ e' l T.
Proof.
  intros HΣ He He' Heq Hl.
  destruct (typing_regular _ _ _ _ _ HΣ He) as [κ Hk].
  eapply TConv; eauto.
Qed.

Lemma typing_label_up Σ Γ e l l' T :
  gctx_typing Σ → typing Σ Γ e l T → l ⊑ l' → typing Σ Γ e l' T.
Proof.
  intros HΣ He Hl.
  destruct (typing_regular _ _ _ _ _ HΣ He) as [κ Hk].
  eapply TConv; [exact He | exact (equiv_refl _ _) | exact Hk | exact Hl].
Qed.

(** Facts about the global context *)
Lemma c5b_gdef Σ x D : gctx_typing Σ → Σ !! x = Some D → gdef_typing Σ D.
Proof. intros H Hx. exact (H _ _ Hx). Qed.

Lemma gctx_fun_typing Σ x l τ e :
  gctx_typing Σ → Σ !! x = Some (DFun (l, τ) e) → typing Σ ∅ e l τ.
Proof.
  intros H Hx. apply c5b_gdef in Hx; [|exact H].
  inversion Hx; subst. assumption.
Qed.

Lemma gctx_fun_kinding Σ x l τ e :
  gctx_typing Σ → Σ !! x = Some (DFun (l, τ) e) → ∃ κ, kinding Σ ∅ τ κ.
Proof.
  intros H Hx. apply c5b_gdef in Hx; [|exact H].
  inversion Hx; subst. eauto.
Qed.

Lemma gctx_oadt_body Σ X τ' τ :
  gctx_typing Σ → Σ !! X = Some (DOADT τ' τ) →
  ∃ L : aset, ∀ x, x ∉ L → kinding Σ ({[x:=(⊥, τ')]}) (open (EFVar x) τ) KObliv.
Proof.
  intros H Hx. apply c5b_gdef in Hx; [|exact H].
  inversion Hx; subst. eauto.
Qed.

Lemma gctx_adt_kinding Σ X τ :
  gctx_typing Σ → Σ !! X = Some (DADT τ) → kinding Σ ∅ τ KPublic.
Proof.
  intros H Hx. apply c5b_gdef in Hx; [|exact H].
  inversion Hx; subst. assumption.
Qed.

(** Generation lemmas for kinding *)
Scheme c5b_kinding_ind := Induction for kinding Sort Prop.

Lemma kinding_shape Σ Γ τ κ : kinding Σ Γ τ κ → ty_shape τ.
Proof.
  induction 1 using c5b_kinding_ind; simpl; auto.
Qed.

Lemma genk_gvar Σ Γ X κ : kinding Σ Γ (EGVar X) κ → ∃ τ, Σ !! X = Some (DADT τ).
Proof.
  intros H. remember (EGVar X) as e eqn:He.
  induction H using c5b_kinding_ind; try discriminate.
  - inversion He; subst. eauto.
  - eauto.
Qed.

Lemma genk_oadt Σ Γ e1 e2 κ :
  kinding Σ Γ (EApp e1 e2) κ →
  ∃ X τ e', e1 = EGVar X ∧ Σ !! X = Some (DOADT τ e') ∧ typing Σ Γ e2 ⊥ τ ∧ KObliv ⊑ κ.
Proof.
  intros H. remember (EApp e1 e2) as e eqn:He.
  induction H using c5b_kinding_ind; try discriminate.
  - inversion He; subst. do 3 eexists. repeat split; eauto; try apply kle_refl.
  - subst. destruct (IHkinding eq_refl) as (X & τ0 & e' & H1 & H2 & H3 & H4).
    exists X, τ0, e'. repeat split; eauto. eapply kle_trans; eauto.
Qed.

Lemma genk_if Σ Γ e0 τ1 τ2 κ :
  kinding Σ Γ (EIte false e0 τ1 τ2) κ →
  typing Σ Γ e0 ⊥ (EBool false) ∧ kinding Σ Γ τ1 KObliv ∧ kinding Σ Γ τ2 KObliv ∧ KObliv ⊑ κ.
Proof.
  intros H. remember (EIte false e0 τ1 τ2) as e eqn:He.
  induction H using c5b_kinding_ind; try discriminate.
  - inversion He; subst. repeat split; eauto; try apply kle_refl.
  - subst. destruct (IHkinding eq_refl) as (H1 & H2 & H3 & H4).
    repeat split; eauto. eapply kle_trans; eauto.
Qed.

Lemma genk_case Σ Γ e0 τ1 τ2 κ :
  kinding Σ Γ (ECase false e0 τ1 τ2) κ →
  ∃ τ1' τ2' (L1 L2 : aset),
    typing Σ Γ e0 ⊥ (ESum false τ1' τ2') ∧
    (∀ x, x ∉ L1 → kinding Σ (<[x:=(⊥, τ1')]> Γ) (open (EFVar x) τ1) KObliv) ∧
    (∀ x, x ∉ L2 → kinding Σ (<[x:=(⊥, τ2')]> Γ) (open (EFVar x) τ2) KObliv) ∧
    KObliv ⊑ κ.
Proof.
  intros H. remember (ECase false e0 τ1 τ2) as e eqn:He.
  induction H using c5b_kinding_ind; try discriminate.
  - inversion He; subst. do 4 eexists. repeat split; eauto; try apply kle_refl.
  - subst. destruct (IHkinding eq_refl) as (a & b & L1 & L2 & H1 & H2 & H3 & H4).
    exists a, b, L1, L2. repeat split; eauto. eapply kle_trans; eauto.
Qed.

Lemma genk_let Σ Γ e τ κ :
  kinding Σ Γ (ELet e τ) κ →
  ∃ τ' (L : aset), typing Σ Γ e ⊥ τ' ∧
    (∀ x, x ∉ L → kinding Σ (<[x:=(⊥, τ')]> Γ) (open (EFVar x) τ) KObliv) ∧ KObliv ⊑ κ.
Proof.
  intros H. remember (ELet e τ) as e0 eqn:He.
  induction H using c5b_kinding_ind; try discriminate.
  - inversion He; subst. do 2 eexists. repeat split; eauto; try apply kle_refl.
  - subst. destruct (IHkinding eq_refl) as (a & L & H1 & H2 & H3).
    exists a, L. repeat split; eauto. eapply kle_trans; eauto.
Qed.

(* ===== chunk Defs6 ===== *)

(** Subject reduction, derivation-indexed form: every parallel reduct of the term is typed. *)
Definition SRtD (Σ : gctx) (Γ : tctx) (e : expr) (l : bool) (T : expr) : Prop :=
  ∀ e', pared Σ e e' → typing Σ Γ e' l T.

Definition SRkD (Σ : gctx) (Γ : tctx) (τ : expr) (κ : kind) : Prop :=
  ∀ τ', pared Σ τ τ' → kinding Σ Γ τ' κ.

(* ===== chunk C5d1 ===== *)

Lemma c5d1_conv_bool Σ Γ e l τ :
  gctx_typing Σ → typing Σ Γ e l τ → pared_equiv Σ τ (EBool false) →
  typing Σ Γ e l (EBool false).
Proof.
  intros HΣ Ht Hq. eapply TConv; [exact Ht | exact Hq | apply KBool | apply lle_refl].
Qed.

Lemma srd_TFVar Σ Γ x l τ κ :
  gctx_typing Σ → Γ !! x = Some (l, τ) → kinding Σ Γ τ κ → SRkD Σ Γ τ κ →
  SRtD Σ Γ (EFVar x) l τ.
Proof.
  intros HΣ Hx Hk IH e' Hp. inversion Hp; subst. eapply TFVar; eauto.
Qed.

Lemma srd_TUnit Σ Γ : gctx_typing Σ → SRtD Σ Γ EUnitV ⊥ EUnitT.
Proof.
  intros HΣ e' Hp. inversion Hp; subst. apply TUnit.
Qed.

Lemma srd_TLit Σ Γ b : gctx_typing Σ → SRtD Σ Γ (ELit b) ⊥ (EBool false).
Proof.
  intros HΣ e' Hp. inversion Hp; subst. apply TLit.
Qed.

Lemma srd_TFun Σ Γ x l τ e :
  gctx_typing Σ → Σ !! x = Some (DFun (l, τ) e) → SRtD Σ Γ (EGVar x) l τ.
Proof.
  intros HΣ Hx e' Hp. revert Hx. inversion Hp; subst; intros Hx.
  - rewrite Hx in H0. inversion H0; subst.
    eapply typing_weaken; [eapply gctx_fun_typing; eauto | apply map_empty_subseteq].
  - eapply TFun; eauto.
Qed.

Lemma srd_TBoxedLit Σ Γ b : gctx_typing Σ → SRtD Σ Γ (EBoxedLit b) ⊥ (EBool true).
Proof.
  intros HΣ e' Hp. inversion Hp; subst. apply TBoxedLit.
Qed.

Lemma srd_TBoxedInj Σ Γ b v ω :
  gctx_typing Σ → ovalty (EBoxedInj b ω v) ω → SRtD Σ Γ (EBoxedInj b ω v) ⊥ ω.
Proof.
  intros HΣ Hv e' Hp. inversion Hp; subst. apply TBoxedInj; auto.
Qed.

Lemma srd_TConv Σ Γ l l' e τ τ' κ :
  gctx_typing Σ → typing Σ Γ e l' τ' → SRtD Σ Γ e l' τ' →
  pared_equiv Σ τ' τ → kinding Σ Γ τ κ → SRkD Σ Γ τ κ → l' ⊑ l →
  SRtD Σ Γ e l τ.
Proof.
  intros HΣ Ht IH Hq Hk _ Hl e' Hp.
  eapply TConv; eauto.
Qed.

Lemma srd_TPair Σ Γ l1 l2 l e1 e2 τ1 τ2 :
  gctx_typing Σ →
  typing Σ Γ e1 l1 τ1 → SRtD Σ Γ e1 l1 τ1 →
  typing Σ Γ e2 l2 τ2 → SRtD Σ Γ e2 l2 τ2 →
  l = l1 ⊔ l2 →
  SRtD Σ Γ (EPair e1 e2) l (EProd τ1 τ2).
Proof.
  intros HΣ Ht1 IH1 Ht2 IH2 Hl e' Hp. inversion Hp; subst.
  - apply TPair with (l1 := l1) (l2 := l2); auto.
  - apply TPair with (l1 := l1) (l2 := l2); auto.
Qed.

Lemma srd_TFold Σ Γ l X e τ :
  gctx_typing Σ → Σ !! X = Some (DADT τ) →
  typing Σ Γ e l τ → SRtD Σ Γ e l τ →
  SRtD Σ Γ (EFold X e) l (EGVar X).
Proof.
  intros HΣ HX Ht IH e' Hp. inversion Hp; subst.
  - apply TFold with (τ := τ); auto.
  - apply TFold with (τ := τ); auto.
Qed.

Lemma srd_TSec Σ Γ l e :
  gctx_typing Σ → typing Σ Γ e l (EBool false) → SRtD Σ Γ e l (EBool false) →
  SRtD Σ Γ (ESec e) l (EBool true).
Proof.
  intros HΣ Ht IH e' Hp. inversion Hp; subst.
  - (* RSec *)
    eapply TConv; [apply TBoxedLit | apply QRRefl | apply KBool | apply lle_bot].
  - (* ROIfSec *)
    assert (Hr : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l (EBool false)).
    { apply IH. apply RCgrIf; [apply RRefl; apply LCBoxedLit | auto | auto]. }
    destruct (gen_oif _ _ _ _ _ _ _ HΣ Hr) as (l1 & l2 & τ & κ & t0 & t1 & t2 & Hk & Hl & Hq).
    subst l.
    eapply TOIf with (l1 := l1) (l2 := l2).
    + apply TBoxedLit.
    + apply TSec. eapply c5d1_conv_bool; eauto.
    + apply TSec. eapply c5d1_conv_bool; eauto.
    + apply KBool.
  - apply TSec; auto.
  - apply TSec; auto.
Qed.

Lemma srd_TMux Σ Γ e0 e1 e2 τ :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (EBool true) → SRtD Σ Γ e0 ⊥ (EBool true) →
  typing Σ Γ e1 ⊥ τ → SRtD Σ Γ e1 ⊥ τ →
  typing Σ Γ e2 ⊥ τ → SRtD Σ Γ e2 ⊥ τ →
  kinding Σ Γ τ KObliv → SRkD Σ Γ τ KObliv →
  SRtD Σ Γ (EMux e0 e1 e2) ⊥ τ.
Proof.
  intros HΣ Ht0 IH0 Ht1 IH1 Ht2 IH2 Hk _ e' Hp. inversion Hp; subst.
  - destruct b; simpl; auto.
  - eapply TMux; auto.
  - eapply TMux; auto.
Qed.

Lemma srd_KADT Σ Γ X τ :
  gctx_typing Σ → Σ !! X = Some (DADT τ) → SRkD Σ Γ (EGVar X) KPublic.
Proof.
  intros HΣ Hx e' Hp. revert Hx. inversion Hp; subst; intros Hx.
  - rewrite Hx in H0. discriminate.
  - eapply KADT; eauto.
Qed.

Lemma srd_KUnit Σ Γ : gctx_typing Σ → SRkD Σ Γ EUnitT KAny.
Proof.
  intros HΣ e' Hp. inversion Hp; subst. apply KUnit.
Qed.

Lemma srd_KBool Σ Γ l : gctx_typing Σ → SRkD Σ Γ (EBool l) (if l then KObliv else KPublic).
Proof.
  intros HΣ e' Hp. inversion Hp; subst. apply KBool.
Qed.

Lemma srd_KSub Σ Γ τ κ κ' :
  gctx_typing Σ → kinding Σ Γ τ κ' → SRkD Σ Γ τ κ' → κ' ⊑ κ → SRkD Σ Γ τ κ.
Proof.
  intros HΣ Hk IH Hle τ' Hp. eapply kinding_subsume; [apply IH; exact Hp | exact Hle].
Qed.

(* ===== chunk C5d2 ===== *)


(** Helpers *)
Lemma c5d2_fresh (Γ : tctx) (L : aset) : ∃ x, x ∉ L.
Proof. destruct (ctx_fresh Γ L) as (x & H & _). eauto. Qed.

Lemma c5d2_lcn_open_var τ x : lcn 1 τ → lcn 0 (open (EFVar x) τ).
Proof. intros. unfold open. apply lcn_open; [assumption | exact I]. Qed.

Lemma c5d2_lcn1_body Σ Γ (L : aset) e l τ lx A :
  gctx_typing Σ →
  (∀ x, x ∉ L → typing Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) e) l (open (EFVar x) τ)) →
  lcn 1 τ ∧ lcn 1 e.
Proof.
  intros HΣ H. destruct (c5d2_fresh Γ L) as [x Hx].
  specialize (H x Hx).
  split.
  - destruct (typing_regular _ _ _ _ _ HΣ H) as [κ Hk].
    apply kinding_lcn in Hk. eapply lcn_open_inv0; eauto.
  - apply typing_lcn in H. eapply lcn_open_inv0; eauto.
Qed.

Lemma c5d2_lcn1_kbody Σ Γ (L : aset) B κ lx A :
  (∀ x, x ∉ L → kinding Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) B) κ) →
  lcn 1 B.
Proof.
  intros H. destruct (c5d2_fresh Γ L) as [x Hx].
  specialize (H x Hx). apply kinding_lcn in H. eapply lcn_open_inv0; eauto.
Qed.

Lemma c5d2_lcn1_pi Σ Γ e l l2 τ2 τ1 :
  gctx_typing Σ → typing Σ Γ e l (EPi l2 τ2 τ1) → lcn 1 τ1.
Proof.
  intros HΣ H. destruct (typing_regular _ _ _ _ _ HΣ H) as [κ Hk].
  destruct (kinding_pi_inv _ _ _ _ _ _ Hk) as (κ1 & κ2 & L & _ & Hb).
  eapply c5d2_lcn1_kbody; eauto.
Qed.

(** Kinding of an opening of a Pi body. *)
Lemma c5d2_kinding_open_pi Σ Γ e l l2 τ2 τ1 s :
  gctx_typing Σ → typing Σ Γ e l (EPi l2 τ2 τ1) → typing Σ Γ s l2 τ2 →
  ∃ κ, kinding Σ Γ (open s τ1) κ.
Proof.
  intros HΣ H Hs. destruct (typing_regular _ _ _ _ _ HΣ H) as [κ Hk].
  destruct (kinding_pi_inv _ _ _ _ _ _ Hk) as (κ1 & κ2 & L & _ & Hb).
  exists κ2. eapply kinding_open_subst; eauto.
Qed.

(** Reflexivity of the body reduction. *)
Lemma c5d2_refl_body Σ (L : aset) τ : lcn 1 τ →
  ∀ x, x ∉ L → pared Σ (open (EFVar x) τ) (open (EFVar x) τ).
Proof. intros H x _. apply pared_refl. apply c5d2_lcn_open_var. exact H. Qed.

(** Reducing the argument of an opening gives an equivalent (reversed) type. *)
Lemma c5d2_eq_open_arg Σ τ s s' :
  gctx_cl Σ → lcn 1 τ → lcn 0 s → pared Σ s s' →
  pared_equiv Σ (open s' τ) (open s τ).
Proof.
  intros. apply equiv_open_arg; auto.
  - eapply pared_lcn; eauto.
  - apply equiv_sym, equiv_of_pared. auto.
Qed.

Lemma srd_TAbs Σ Γ l1 l2 e τ1 τ2 κ (L : aset) :
  gctx_typing Σ →
  (∀ x, x ∉ L → typing Σ (<[x:=(l2, τ2)]> Γ) (open (EFVar x) e) l1 (open (EFVar x) τ1)) →
  (∀ x, x ∉ L → SRtD Σ (<[x:=(l2, τ2)]> Γ) (open (EFVar x) e) l1 (open (EFVar x) τ1)) →
  kinding Σ Γ τ2 κ → SRkD Σ Γ τ2 κ →
  SRtD Σ Γ (EAbs l2 τ2 e) l1 (EPi l2 τ2 τ1).
Proof.
  intros HΣ Hb IHb Hk IHk σ Hp.
  assert (Horig : typing Σ Γ (EAbs l2 τ2 e) l1 (EPi l2 τ2 τ1)) by (eapply TAbs; [exact Hb | exact Hk]).
  pose proof (gctx_typing_cl Σ HΣ) as HΣc.
  destruct (c5d2_lcn1_body Σ Γ L e l1 τ1 l2 τ2 HΣ Hb) as [Hlτ Hle].
  inversion Hp; subst.
  - pose proof (IHk _ H3) as Hk'.
    destruct (typing_open_conv_ctx Σ Γ (L ∪ L0) e' l1 τ1 l2 τ2 τ' κ κ HΣ) as (L'' & HL'');
      [ intros x Hx; apply IHb; [set_solver | apply H4; set_solver]
      | apply equiv_sym, equiv_of_pared; exact H3
      | exact Hk' | exact Hk | ].
    assert (T : typing Σ Γ (EAbs l2 τ' e') l1 (EPi l2 τ' τ1)) by (eapply TAbs; [exact HL'' | exact Hk']).
    eapply typing_conv_reg; [exact HΣ | exact Horig | exact T | | apply lle_refl].
    apply equiv_sym, equiv_of_pared. eapply (RCgrPi _ _ _ _ _ _ L); [exact H3 | ].
    apply c5d2_refl_body; auto.
  - exact Horig.
Qed.

Lemma srd_TLet Σ Γ l1 l2 l e1 e2 τ1 τ2 (L : aset) :
  gctx_typing Σ →
  typing Σ Γ e1 l1 τ1 → SRtD Σ Γ e1 l1 τ1 →
  (∀ x, x ∉ L → typing Σ (<[x:=(l1, τ1)]> Γ) (open (EFVar x) e2) l2 (open (EFVar x) τ2)) →
  (∀ x, x ∉ L → SRtD Σ (<[x:=(l1, τ1)]> Γ) (open (EFVar x) e2) l2 (open (EFVar x) τ2)) →
  l = l1 ⊔ l2 →
  SRtD Σ Γ (ELet e1 e2) l (open e1 τ2).
Proof.
  intros HΣ He IHe Hb IHb Hl σ Hp.
  assert (Horig : typing Σ Γ (ELet e1 e2) l (open e1 τ2)) by (eapply TLet; eauto).
  pose proof (gctx_typing_cl Σ HΣ) as HΣc.
  destruct (c5d2_lcn1_body Σ Γ L e2 l2 τ2 l1 τ1 HΣ Hb) as [Hlτ Hle2].
  pose proof (typing_lcn _ _ _ _ _ He) as Hle1.
  inversion Hp; subst.
  - pose proof (IHe _ H1) as T1.
    assert (T2 : typing Σ Γ (open e1' e2') l2 (open e1' τ2)).
    { eapply (typing_open_subst Σ Γ (L ∪ L0)); [exact HΣ | | exact T1].
      intros x Hx. apply IHb; [set_solver | apply H3; set_solver]. }
    eapply typing_conv_reg; [exact HΣ | exact Horig | exact T2 | | apply lle_join_r].
    apply c5d2_eq_open_arg; auto.
  - pose proof (IHe _ H1) as T1.
    assert (T2 : typing Σ Γ (ELet e1' e2') (l1 ⊔ l2) (open e1' τ2)).
    { eapply TLet; [exact T1 | | reflexivity].
      instantiate (1 := L ∪ L0).
      intros x Hx. apply IHb; [set_solver | apply H3; set_solver]. }
    eapply typing_conv_reg; [exact HΣ | exact Horig | exact T2 | | apply lle_refl].
    apply c5d2_eq_open_arg; auto.
  - exact Horig.
Qed.

Lemma srd_TApp Σ Γ l1 l2 e1 e2 τ1 τ2 :
  gctx_typing Σ →
  typing Σ Γ e1 l1 (EPi l2 τ2 τ1) → SRtD Σ Γ e1 l1 (EPi l2 τ2 τ1) →
  typing Σ Γ e2 l2 τ2 → SRtD Σ Γ e2 l2 τ2 →
  SRtD Σ Γ (EApp e1 e2) l1 (open e2 τ1).
Proof.
  intros HΣ H1 IH1 H2 IH2 σ Hp.
  assert (Horig : typing Σ Γ (EApp e1 e2) l1 (open e2 τ1)) by (eapply TApp; eauto).
  pose proof (gctx_typing_cl Σ HΣ) as HΣc.
  pose proof (c5d2_lcn1_pi Σ Γ e1 l1 l2 τ2 τ1 HΣ H1) as Hlτ.
  pose proof (typing_lcn _ _ _ _ _ H2) as Hle2.
  inversion Hp; subst.
  - (* RApp *)
    assert (Habs : typing Σ Γ (EAbs l τ e2') l1 (EPi l2 τ2 τ1)).
    { apply IH1. eapply (RCgrAbs _ _ _ _ _ _ L).
      - apply pared_refl; apply lc_lcn; exact H6.
      - exact H4. }
    destruct (gen_abs Σ Γ l τ e2' l1 _ HΣ Habs) as (m & τ1' & κ & L' & Hbody & Hκ & Heq & Hle).
    destruct (equiv_pi_inv Σ l τ τ1' l2 τ2 τ1 Heq) as (Hll & Hτ & L'' & Hbeq).
    subst l.
    pose proof (pared_lcn _ _ _ HΣc Hle2 H3) as Hle1'.
    assert (Targ : typing Σ Γ e1' l2 τ).
    { eapply TConv; [apply IH2; exact H3 | apply equiv_sym; exact Hτ | exact Hκ | apply lle_refl]. }
    pose proof (typing_open_subst Σ Γ L' e2' m τ1' l2 τ e1' HΣ Hbody Targ) as Tbody.
    eapply typing_conv_reg; [exact HΣ | exact Horig | exact Tbody | | exact Hle].
    destruct (c5d2_fresh Γ (L'' ∪ fv τ1' ∪ fv τ1)) as [x Hx].
    assert (Hlt1 : lcn 0 (open e1' τ1)) by (unfold open; apply lcn_open; auto).
    eapply (equiv_trans Σ _ (open e1' τ1)); [exact HΣc | exact Hlt1 | | ].
    + eapply (equiv_open_cof Σ τ1' τ1 e1' x); [exact HΣc | set_solver | exact Hle1' | apply Hbeq; set_solver].
    + apply c5d2_eq_open_arg; auto.
  - (* ROADT *)
    exfalso.
    destruct (gen_gvar Σ Γ X l1 _ HΣ H1) as (l' & τ0 & e0 & Hs & _).
    rewrite H3 in Hs. discriminate.
  - (* ROIfApp *)
    assert (Tite : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l1 (EPi l2 τ2 τ1)).
    { apply IH1. eapply RCgrIf; [apply RRefl; constructor | exact H3 | exact H4]. }
    destruct (gen_oif Σ Γ _ _ _ l1 _ HΣ Tite) as (m1 & m2 & τ & κ & Hb0 & Hf & Hg & Hκ & Hl1 & Heq).
    subst l1.
    destruct (typing_regular _ _ _ _ _ HΣ H1) as [κp Hkp].
    pose proof (IH2 _ H6) as Te2'.
    destruct (c5d2_kinding_open_pi Σ Γ _ _ _ _ _ _ HΣ H1 Te2') as [κ' Hk'].
    assert (T : typing Σ Γ (EIte true (EBoxedLit b) (EApp e1' e') (EApp e2' e')) true (open e' τ1)).
    { eapply TOIf; [exact Hb0 | | | exact Hk'].
      - eapply TApp; [ | exact Te2'].
        eapply TConv; [exact Hf | exact Heq | exact Hkp | apply lle_refl].
      - eapply TApp; [ | exact Te2'].
        eapply TConv; [exact Hg | exact Heq | exact Hkp | apply lle_refl]. }
    eapply typing_conv_reg; [exact HΣ | exact Horig | exact T | | apply lle_refl].
    apply c5d2_eq_open_arg; auto.
  - (* RCgrApp *)
    pose proof (IH1 _ H3) as T1. pose proof (IH2 _ H5) as T2.
    assert (T : typing Σ Γ (EApp e1' e2') l1 (open e2' τ1)) by (eapply TApp; eauto).
    eapply typing_conv_reg; [exact HΣ | exact Horig | exact T | | apply lle_refl].
    apply c5d2_eq_open_arg; auto.
  - exact Horig.
Qed.
Lemma srd_KPi Σ Γ l τ1 τ2 κ1 κ2 (L : aset) :
  gctx_typing Σ →
  (∀ x, x ∉ L → kinding Σ (<[x:=(l, τ1)]> Γ) (open (EFVar x) τ2) κ2) →
  (∀ x, x ∉ L → SRkD Σ (<[x:=(l, τ1)]> Γ) (open (EFVar x) τ2) κ2) →
  kinding Σ Γ τ1 κ1 → SRkD Σ Γ τ1 κ1 →
  SRkD Σ Γ (EPi l τ1 τ2) KMixed.
Proof.
  intros HΣ Hb IHb H1 IH1 τ' Hp. inversion Hp; subst.
  - pose proof (IH1 _ H4) as H1'.
    destruct (kinding_open_conv_ctx Σ Γ (L ∪ L0) τ2' κ2 l τ1 τ1' κ1 κ1 HΣ) as (L'' & HL'');
      [ intros x Hx; apply IHb; [set_solver | apply H5; set_solver]
      | apply equiv_sym, equiv_of_pared; exact H4
      | exact H1' | exact H1 | ].
    eapply KPi; [exact HL'' | exact H1'].
  - eapply KPi; eauto.
Qed.

Lemma srd_KProd Σ Γ τ1 τ2 κ :
  gctx_typing Σ →
  kinding Σ Γ τ1 κ → SRkD Σ Γ τ1 κ → kinding Σ Γ τ2 κ → SRkD Σ Γ τ2 κ →
  SRkD Σ Γ (EProd τ1 τ2) κ.
Proof.
  intros HΣ H1 IH1 H2 IH2 τ' Hp. inversion Hp; subst.
  - apply KProd; auto.
  - apply KProd; auto.
Qed.

Lemma srd_KSum Σ Γ τ1 τ2 κ :
  gctx_typing Σ →
  kinding Σ Γ τ1 κ → SRkD Σ Γ τ1 κ → kinding Σ Γ τ2 κ → SRkD Σ Γ τ2 κ →
  SRkD Σ Γ (ESum false τ1 τ2) (κ ⊔ KPublic).
Proof.
  intros HΣ H1 IH1 H2 IH2 τ' Hp. inversion Hp; subst.
  - apply KSum; auto.
  - apply KSum; auto.
Qed.

Lemma srd_KOSum Σ Γ τ1 τ2 :
  gctx_typing Σ →
  kinding Σ Γ τ1 KObliv → SRkD Σ Γ τ1 KObliv → kinding Σ Γ τ2 KObliv → SRkD Σ Γ τ2 KObliv →
  SRkD Σ Γ (ESum true τ1 τ2) KObliv.
Proof.
  intros HΣ H1 IH1 H2 IH2 τ' Hp. inversion Hp; subst.
  - apply KOSum; auto.
  - apply KOSum; auto.
Qed.

Lemma srd_KLet Σ Γ e τ τ' (L : aset) :
  gctx_typing Σ →
  typing Σ Γ e ⊥ τ' → SRtD Σ Γ e ⊥ τ' →
  (∀ x, x ∉ L → kinding Σ (<[x:=(⊥, τ')]> Γ) (open (EFVar x) τ) KObliv) →
  (∀ x, x ∉ L → SRkD Σ (<[x:=(⊥, τ')]> Γ) (open (EFVar x) τ) KObliv) →
  SRkD Σ Γ (ELet e τ) KObliv.
Proof.
  intros HΣ He IHe Hb IHb σ Hp. inversion Hp; subst.
  - eapply (kinding_open_subst Σ Γ (L ∪ L0)); [exact HΣ | | apply IHe; exact H1].
    intros x Hx. apply IHb; [set_solver | apply H3; set_solver].
  - eapply (KLet _ _ _ _ _ (L ∪ L0)); [apply IHe; exact H1 | ].
    intros x Hx. apply IHb; [set_solver | apply H3; set_solver].
  - eapply KLet; eauto.
Qed.


(* ===== chunk C5d3 ===== *)

Lemma c5d3_equiv_trans Σ a b c :
  gctx_cl Σ → lcn 0 b → pared_equiv Σ a b → pared_equiv Σ b c → pared_equiv Σ a c.
Proof.
  intros H1 H2 H3 H4.
  first [ exact (equiv_trans Σ a b c H1 H2 H3 H4) | exact (equiv_trans Σ a b c H1 H2 H3 H4) ].
Qed.

Lemma c5d3_ite_kinding Σ Γ (b : bool) a c κ :
  kinding Σ Γ a κ → kinding Σ Γ c κ → kinding Σ Γ (if b then a else c) κ.
Proof. destruct b; auto. Qed.

Lemma c5d3_refl Σ e : lcn 0 e → pared Σ e e.
Proof. intros. apply pared_refl; auto. Qed.

Lemma c5d3_lle_true (l : bool) : l ⊑ true.
Proof. destruct l; reflexivity. Qed.

(* the pared step of a boxed-literal oblivious conditional: components reduce *)
Lemma c5d3_oif_pared Σ (b0 : bool) e1 e2 e1' e2' :
  pared Σ e1 e1' → pared Σ e2 e2' →
  pared Σ (EIte true (EBoxedLit b0) e1 e2) (EIte true (EBoxedLit b0) e1' e2').
Proof.
  intros. apply RCgrIf; [apply RRefl; constructor | assumption | assumption].
Qed.

Lemma srd_TProj Σ Γ l (b : bool) e τ1 τ2 :
  gctx_typing Σ →
  typing Σ Γ e l (EProd τ1 τ2) → SRtD Σ Γ e l (EProd τ1 τ2) →
  SRtD Σ Γ (EProj b e) l (if b then τ1 else τ2).
Proof.
  intros HΣ He IH e' Hp.
  assert (Horig : typing Σ Γ (EProj b e) l (if b then τ1 else τ2)) by (apply TProj; exact He).
  destruct (typing_regular _ _ _ _ _ HΣ He) as [κ Hk].
  destruct (kinding_prod_inv _ _ _ _ _ Hk) as (κ' & Hk1 & Hk2).
  inversion Hp; subst.
  all: try exact Horig.
  - (* RProj *)
    assert (Hpp : pared Σ (EPair e1 e2) (EPair e1' e2')) by (apply RCgrPair; assumption).
    pose proof (IH _ Hpp) as Ht.
    destruct (gen_pair _ _ _ _ _ _ HΣ Ht) as (l1 & l2 & σ1 & σ2 & Ht1 & Ht2 & Hl & Hq).
    destruct (equiv_prod_inv _ _ _ _ _ Hq) as [Hq1 Hq2].
    apply lle_join_inv in Hl as [Hl1 Hl2].
    destruct b; simpl; eapply TConv; eauto.
  - (* ROIfProj *)
    assert (Hpp := c5d3_oif_pared Σ b0 e1 e2 e1' e2' H1 H3).
    pose proof (IH _ Hpp) as Ht.
    destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht) as (l1 & l2 & σ & κ0 & Hb & Ht1 & Ht2 & Hks & Hl & Hq).
    subst l.
    assert (Ht1' : typing Σ Γ e1' true (EProd τ1 τ2)) by (eapply TConv; eauto using c5d3_lle_true).
    assert (Ht2' : typing Σ Γ e2' true (EProd τ1 τ2)) by (eapply TConv; eauto using c5d3_lle_true).
    eapply TOIf; eauto using TProj.
    destruct b; eauto.
  - apply TProj. apply IH. assumption.
Qed.

Lemma c5d3_pared_sum Σ l a b t :
  pared Σ (ESum l a b) t → lcn 0 a → lcn 0 b →
  ∃ a' b', t = ESum l a' b' ∧ pared Σ a a' ∧ pared Σ b b'.
Proof.
  intros H Ha Hb. inversion H; subst; [eauto | exists a, b; repeat split; apply c5d3_refl; assumption].
Qed.

Lemma srd_TInj Σ Γ l (b : bool) e τ1 τ2 κ :
  gctx_typing Σ →
  typing Σ Γ e l (if b then τ1 else τ2) → SRtD Σ Γ e l (if b then τ1 else τ2) →
  kinding Σ Γ (ESum false τ1 τ2) κ → SRkD Σ Γ (ESum false τ1 τ2) κ →
  SRtD Σ Γ (EInj false b (ESum false τ1 τ2) e) l (ESum false τ1 τ2).
Proof.
  intros HΣ He IH Hk IHk e' Hp.
  assert (Horig : typing Σ Γ (EInj false b (ESum false τ1 τ2) e) l (ESum false τ1 τ2))
    by (eapply TInj; eauto).
  pose proof (kinding_lcn _ _ _ _ Hk) as Hlc. simpl in Hlc; destruct Hlc as [Hl1 Hl2].
  inversion Hp; subst; try exact Horig.
  match goal with H : pared _ (ESum _ _ _) _ |- _ => rename H into Hps end.
  destruct (c5d3_pared_sum _ _ _ _ _ Hps Hl1 Hl2) as (τ1' & τ2' & -> & P1 & P2).
  assert (Hs : pared Σ (ESum false τ1 τ2) (ESum false τ1' τ2')) by (apply RCgrSum; assumption).
  pose proof (IHk _ Hs) as Hk'.
  destruct (kinding_sum_inv _ _ _ _ _ Hk') as (κ' & Hk1' & Hk2').
  assert (Hei : pared_equiv Σ (if b then τ1 else τ2) (if b then τ1' else τ2'))
    by (destruct b; apply equiv_of_pared; assumption).
  match goal with H : pared _ e _ |- _ => pose proof (IH _ H) as Ht end.
  assert (Ht' : typing Σ Γ e'0 l (if b then τ1' else τ2')).
  { eapply TConv; [exact Ht | exact Hei | apply c5d3_ite_kinding; eassumption | apply lle_refl]. }
  pose proof (TInj _ _ _ _ _ _ _ _ Ht' Hk') as Hi.
  eapply TConv; [exact Hi | apply equiv_sym, equiv_of_pared; exact Hs | exact Hk | apply lle_refl].
Qed.

Lemma c5d3_rtc_gvar Σ X τ d :
  Σ !! X = Some (DADT τ) → rtc (pared Σ) (EGVar X) d → d = EGVar X.
Proof.
  intros HX H. remember (EGVar X) as e eqn:He. revert He.
  induction H as [|x y z Hxy Hyz IH]; intros He; subst; [reflexivity|].
  inversion Hxy; subst; [congruence|]. apply IH; reflexivity.
Qed.

Lemma c5d3_equiv_gvar Σ X X' τ τ' :
  Σ !! X = Some (DADT τ) → Σ !! X' = Some (DADT τ') →
  pared_equiv Σ (EGVar X) (EGVar X') → X = X'.
Proof.
  intros H1 H2 H. apply equiv_iff in H as (d & Hd1 & Hd2).
  rewrite (c5d3_rtc_gvar _ _ _ _ H1 Hd1) in Hd2.
  pose proof (c5d3_rtc_gvar _ _ _ _ H2 Hd2) as E. congruence.
Qed.

Lemma srd_TUnfold Σ Γ l X e τ :
  gctx_typing Σ → Σ !! X = Some (DADT τ) →
  typing Σ Γ e l (EGVar X) → SRtD Σ Γ e l (EGVar X) →
  SRtD Σ Γ (EUnfold X e) l τ.
Proof.
  intros HΣ HX He IH e' Hp.
  assert (Horig : typing Σ Γ (EUnfold X e) l τ) by (eapply TUnfold; eauto).
  destruct (typing_regular _ _ _ _ _ HΣ Horig) as [κ Hk].
  assert (HkX : kinding Σ Γ (EGVar X) KPublic) by (eapply KADT; eauto).
  inversion Hp; subst; try exact Horig.
  - assert (Hpp : pared Σ (EFold X' e0) (EFold X' e')) by (apply RCgrFold; assumption).
    pose proof (IH _ Hpp) as Ht.
    destruct (gen_fold _ _ _ _ _ _ HΣ Ht) as (l1 & σ & HX' & Ht1 & Hl & Hq).
    pose proof (c5d3_equiv_gvar _ _ _ _ _ HX HX' (equiv_sym _ _ _ Hq)) as Hxx. subst.
    assert (Hσ : σ = τ) by congruence. subst σ.
    eapply typing_label_up; eauto.
  - assert (Hpp := c5d3_oif_pared Σ b e1 e2 e1' e2' H1 H3).
    pose proof (IH _ Hpp) as Ht.
    destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht) as (l1 & l2 & σ & κ0 & Hb & Ht1 & Ht2 & Hks & Hl & Hq).
    subst l.
    assert (Ht1' : typing Σ Γ e1' true (EGVar X)) by (eapply TConv; eauto using c5d3_lle_true).
    assert (Ht2' : typing Σ Γ e2' true (EGVar X)) by (eapply TConv; eauto using c5d3_lle_true).
    eapply TOIf; eauto using TUnfold.
  - apply TUnfold with (1 := HX). apply IH. assumption.
Qed.

Lemma srd_TIf Σ Γ l1 l2 l e0 e1 e2 τ κ :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (EBool false) → SRtD Σ Γ e0 ⊥ (EBool false) →
  typing Σ Γ e1 l1 (open (ELit true) τ) → SRtD Σ Γ e1 l1 (open (ELit true) τ) →
  typing Σ Γ e2 l2 (open (ELit false) τ) → SRtD Σ Γ e2 l2 (open (ELit false) τ) →
  kinding Σ Γ (open e0 τ) κ → SRkD Σ Γ (open e0 τ) κ →
  l = l1 ⊔ l2 →
  SRtD Σ Γ (EIte false e0 e1 e2) l (open e0 τ).
Proof.
  intros HΣ He0 IH0 He1 IH1 He2 IH2 Hk IHk Hl e' Hp.
  assert (Horig : typing Σ Γ (EIte false e0 e1 e2) l (open e0 τ)) by (eapply TIf; eauto).
  pose proof (gctx_typing_cl _ HΣ) as Hcl.
  inversion Hp; subst; try exact Horig.
  - pose proof (IH1 _ H3) as Ht1. pose proof (IH2 _ H4) as Ht2.
    destruct b.
    + eapply typing_label_up; [exact HΣ | exact Ht1 | apply lle_join_l].
    + eapply typing_label_up; [exact HΣ | exact Ht2 | apply lle_join_r].
  - exfalso. destruct (gen_oif _ _ _ _ _ _ _ HΣ He0) as (? & ? & ? & ? & _ & _ & _ & _ & Hc & _).
    discriminate.
  - assert (Hl1 : lcn 1 τ) by (apply lcn_open_inv0 with (s := e0); eapply kinding_lcn; exact Hk).
    pose proof (typing_lcn _ _ _ _ _ He0) as Hle0.
    match goal with H : pared _ e0 _ |- _ => pose proof (pared_open_arg _ _ _ _ Hcl Hl1 Hle0 H) as Hpo end.
    pose proof (IHk _ Hpo) as Hk'.
    eapply TConv; [|apply equiv_sym, equiv_of_pared; exact Hpo | exact Hk | apply lle_refl].
    eapply TIf; [apply IH0; assumption | apply IH1; assumption | apply IH2; assumption | exact Hk' | reflexivity].
Qed.

Lemma c5d3_lle_j1 (a b c : bool) : a ⊑ a ⊔ b ⊔ c.
Proof. destruct a, b, c; reflexivity. Qed.
Lemma c5d3_lle_j2 (a b c : bool) : b ⊑ a ⊔ b ⊔ c.
Proof. destruct a, b, c; reflexivity. Qed.
Lemma c5d3_lle_j3 (a b c : bool) : c ⊑ a ⊔ b ⊔ c.
Proof. destruct a, b, c; reflexivity. Qed.

Lemma srd_TIfNoDep Σ Γ l0 l1 l2 l e0 e1 e2 τ :
  gctx_typing Σ →
  typing Σ Γ e0 l0 (EBool false) → SRtD Σ Γ e0 l0 (EBool false) →
  typing Σ Γ e1 l1 τ → SRtD Σ Γ e1 l1 τ →
  typing Σ Γ e2 l2 τ → SRtD Σ Γ e2 l2 τ →
  l = l0 ⊔ l1 ⊔ l2 →
  SRtD Σ Γ (EIte false e0 e1 e2) l τ.
Proof.
  intros HΣ He0 IH0 He1 IH1 He2 IH2 Hl e' Hp. subst l.
  assert (Horig : typing Σ Γ (EIte false e0 e1 e2) (l0 ⊔ l1 ⊔ l2) τ) by (eapply TIfNoDep; eauto).
  destruct (typing_regular _ _ _ _ _ HΣ He1) as [κ Hk].
  inversion Hp; subst; try exact Horig.
  - match goal with Ha : pared _ e1 _, Hb : pared _ e2 _ |- _ =>
      pose proof (IH1 _ Ha) as Ht1; pose proof (IH2 _ Hb) as Ht2 end.
    destruct b.
    + eapply typing_label_up; [exact HΣ | exact Ht1 | apply c5d3_lle_j2].
    + eapply typing_label_up; [exact HΣ | exact Ht2 | apply c5d3_lle_j3].
  - assert (Hpp := c5d3_oif_pared Σ b e3 e4 e1' e2' H2 H3).
    pose proof (IH0 _ Hpp) as Ht.
    destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht) as (la & lb & σ & κ0 & Hbx & Hta & Htb & Hks & Hl0 & Hq).
    subst l0.
    assert (Hta' : typing Σ Γ e1' true (EBool false))
      by (eapply TConv; [exact Hta | exact Hq | apply KBool | apply c5d3_lle_true]).
    assert (Htb' : typing Σ Γ e2' true (EBool false))
      by (eapply TConv; [exact Htb | exact Hq | apply KBool | apply c5d3_lle_true]).
    assert (Hn1 : typing Σ Γ e3' l1 τ) by (apply IH1; assumption).
    assert (Hn2 : typing Σ Γ e4' l2 τ) by (apply IH2; assumption).
    eapply TOIf with (l1 := true) (l2 := true); [exact Hbx | | | exact Hk].
    + eapply TIfNoDep; [exact Hta' | exact Hn1 | exact Hn2 | reflexivity].
    + eapply TIfNoDep; [exact Htb' | exact Hn1 | exact Hn2 | reflexivity].
  - eapply TIfNoDep; [apply IH0 | apply IH1 | apply IH2 | reflexivity]; assumption.
Qed.

Lemma c5d3_open_subst_inj Σ Γ (L : aset) e l τ ω b lx A s :
  gctx_typing Σ →
  (∀ x, x ∉ L → typing Σ (<[x:=(lx, A)]> Γ) (open (EFVar x) e) l
      (open (EInj false b ω (EFVar x)) τ)) →
  typing Σ Γ s lx A →
  typing Σ Γ (open s e) l (open (EInj false b ω s) τ).
Proof.
  intros HΣ H Hs.
  pose proof (typing_lcn _ _ _ _ _ Hs) as Hls.
  destruct (ctx_fresh Γ (L ∪ fv e ∪ fv τ ∪ fv ω ∪ fv A)) as (x & Hx & Hxd & Hxf).
  assert (Hx1 : x ∉ L) by set_solver.
  assert (Hx2 : x ∉ fv e) by set_solver.
  assert (Hx3 : x ∉ fv τ) by set_solver.
  assert (Hx4 : x ∉ fv ω) by set_solver.
  assert (Hx5 : x ∉ fv A) by set_solver.
  assert (Hcs : ctx_subst x s Γ Γ).
  { intros y ly B HB. rewrite (subst_fresh B); [exact HB|]. eapply Hxf; eauto. }
  pose proof (typing_subst Σ _ _ _ _ HΣ (H x Hx1) Γ x lx A s Γ eq_refl Hx5 Hcs Hs) as Ht.
  assert (E1 : open s e = subst x s (open (EFVar x) e)).
  { unfold open. apply subst_intro; assumption. }
  assert (E2 : subst x s (open (EInj false b ω (EFVar x)) τ) = open (EInj false b ω s) τ).
  { unfold open. rewrite subst_open by assumption. simpl.
    case_decide; [|congruence]; simpl.
    rewrite (subst_fresh ω) by assumption. rewrite (subst_fresh τ) by assumption. reflexivity. }
  rewrite E1, <- E2. exact Ht.
Qed.

Lemma c5d3_rtc_inj_l Σ l b a a' e :
  lcn 0 e → rtc (pared Σ) a a' → rtc (pared Σ) (EInj l b a e) (EInj l b a' e).
Proof.
  intros He H. induction H as [|x y z Hxy Hyz IH]; [apply rtc_refl|].
  eapply rtc_l; [|exact IH]. apply RCgrInj; [apply c5d3_refl; assumption | assumption].
Qed.

Lemma c5d3_rtc_inj_r Σ l b a e e' :
  lcn 0 a → rtc (pared Σ) e e' → rtc (pared Σ) (EInj l b a e) (EInj l b a e').
Proof.
  intros Ha H. induction H as [|x y z Hxy Hyz IH]; [apply rtc_refl|].
  eapply rtc_l; [|exact IH]. apply RCgrInj; [assumption | apply c5d3_refl; assumption].
Qed.

Lemma c5d3_equiv_inj Σ l b a a' e e' :
  gctx_cl Σ → lcn 0 a → lcn 0 a' → lcn 0 e → lcn 0 e' →
  pared_equiv Σ a a' → pared_equiv Σ e e' →
  pared_equiv Σ (EInj l b a e) (EInj l b a' e').
Proof.
  intros Hcl Ha Ha' He He' H1 H2.
  apply equiv_iff in H1 as (da & Hda & Hda').
  apply equiv_iff in H2 as (de & Hde & Hde').
  apply equiv_iff. exists (EInj l b da de). split.
  - eapply rtc_trans.
    + apply c5d3_rtc_inj_l; eassumption.
    + apply c5d3_rtc_inj_r; [exact (rtc_pared_lcn _ _ _ Hcl Ha Hda) | assumption].
  - eapply rtc_trans.
    + apply c5d3_rtc_inj_l; eassumption.
    + apply c5d3_rtc_inj_r; [exact (rtc_pared_lcn _ _ _ Hcl Ha' Hda') | assumption].
Qed.
Lemma srd_TCase Σ Γ l1 l2 l e0 e1 e2 τ1 τ2 τ κ (L1 L2 : aset) :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (ESum false τ1 τ2) → SRtD Σ Γ e0 ⊥ (ESum false τ1 τ2) →
  (∀ x, x ∉ L1 → typing Σ (<[x:=(⊥, τ1)]> Γ) (open (EFVar x) e1) l1
      (open (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) →
  (∀ x, x ∉ L1 → SRtD Σ (<[x:=(⊥, τ1)]> Γ) (open (EFVar x) e1) l1
      (open (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) →
  (∀ x, x ∉ L2 → typing Σ (<[x:=(⊥, τ2)]> Γ) (open (EFVar x) e2) l2
      (open (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) →
  (∀ x, x ∉ L2 → SRtD Σ (<[x:=(⊥, τ2)]> Γ) (open (EFVar x) e2) l2
      (open (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) →
  kinding Σ Γ (open e0 τ) κ → SRkD Σ Γ (open e0 τ) κ →
  l = l1 ⊔ l2 →
  SRtD Σ Γ (ECase false e0 e1 e2) l (open e0 τ).
Proof.
  intros HΣ He0 IH0 Hb1 IHb1 Hb2 IHb2 Hk IHk Hl e' Hp. subst l.
  assert (Horig : typing Σ Γ (ECase false e0 e1 e2) (l1 ⊔ l2) (open e0 τ)) by (eapply TCase; eauto).
  pose proof (gctx_typing_cl _ HΣ) as Hcl.
  inversion Hp; subst; try exact Horig.
  - (* RCase *)
    assert (Hlc0 := typing_lcn _ _ _ _ _ He0). simpl in Hlc0. destruct Hlc0 as [Hlτ0 Hle3].
    assert (Hpp : pared Σ (EInj false b τ0 e3) (EInj false b τ0 e0'))
      by (apply RCgrInj; [assumption | apply RRefl; assumption]).
    pose proof (IH0 _ Hpp) as Ht.
    destruct (gen_inj _ _ _ _ _ _ _ HΣ Ht) as (l' & σ1 & σ2 & κ0 & Hτ0 & Ht1 & Hks & Hl' & Hq).
    subst τ0.
    destruct (equiv_sum_inv _ _ _ _ _ _ Hq) as [Hq1 Hq2].
    destruct (typing_regular _ _ _ _ _ HΣ He0) as [κs Hks'].
    destruct (kinding_sum_inv _ _ _ _ _ Hks') as (κ' & Hk1 & Hk2).
    assert (Hl1 : lcn 1 τ) by (apply lcn_open_inv0 with (s := EInj false b (ESum false σ1 σ2) e3); eapply kinding_lcn; exact Hk).
    assert (Hle0' := typing_lcn _ _ _ _ _ Ht1).
    assert (Hlσ := kinding_lcn _ _ _ _ Hks). simpl in Hlσ.
    assert (Hlτ := typing_lcn _ _ _ _ _ He0). simpl in Hlτ.
    assert (Hlτs : lcn 0 (ESum false τ1 τ2)) by (eapply kinding_lcn; exact Hks').
    assert (Heqi : pared_equiv Σ (EInj false b (ESum false τ1 τ2) e0') (EInj false b (ESum false σ1 σ2) e3)).
    { apply c5d3_equiv_inj; auto.
      - apply equiv_sym; exact Hq.
      - apply equiv_sym, equiv_of_pared; assumption. }
    assert (Heqo : pared_equiv Σ (open (EInj false b (ESum false τ1 τ2) e0') τ)
                                 (open (EInj false b (ESum false σ1 σ2) e3) τ)).
    { apply equiv_open_arg; auto. simpl; auto. }
    assert (Ht0' : typing Σ Γ e0' ⊥ (if b then τ1 else τ2)).
    { eapply TConv; [exact Ht1 | | apply c5d3_ite_kinding; eassumption | exact Hl'].
      destruct b; assumption. }
    destruct b.
    + eapply TConv; [|exact Heqo | exact Hk | apply lle_join_l].
      eapply c5d3_open_subst_inj with (L := L1 ∪ L0) (A := τ1) (lx := ⊥); [exact HΣ | | exact Ht0'].
      intros x Hx. apply IHb1; [set_solver|]. apply H3. set_solver.
    + eapply TConv; [|exact Heqo | exact Hk | apply lle_join_r].
      eapply c5d3_open_subst_inj with (L := L2 ∪ L3) (A := τ2) (lx := ⊥); [exact HΣ | | exact Ht0'].
      intros x Hx. apply IHb2; [set_solver|]. apply H5. set_solver.
  - exfalso. destruct (gen_oif _ _ _ _ _ _ _ HΣ He0) as (? & ? & ? & ? & _ & _ & _ & _ & Hc & _).
    discriminate.
  - assert (Hl1 : lcn 1 τ) by (apply lcn_open_inv0 with (s := e0); eapply kinding_lcn; exact Hk).
    pose proof (typing_lcn _ _ _ _ _ He0) as Hle0.
    pose proof (pared_open_arg _ _ _ _ Hcl Hl1 Hle0 H4) as Hpo.
    pose proof (IHk _ Hpo) as Hk'.
    eapply TConv; [|apply equiv_sym, equiv_of_pared; exact Hpo | exact Hk | apply lle_refl].
    eapply TCase with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3); [apply IH0; exact H4 | | | exact Hk' | reflexivity].
    + intros x Hx. apply IHb1; [set_solver|]. apply H5. set_solver.
    + intros x Hx. apply IHb2; [set_solver|]. apply H6. set_solver.
Qed.

Lemma srd_TCaseNoDep Σ Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ κ (L1 L2 : aset) :
  gctx_typing Σ →
  typing Σ Γ e0 l0 (ESum false τ1 τ2) → SRtD Σ Γ e0 l0 (ESum false τ1 τ2) →
  (∀ x, x ∉ L1 → typing Σ (<[x:=(l0, τ1)]> Γ) (open (EFVar x) e1) l1 τ) →
  (∀ x, x ∉ L1 → SRtD Σ (<[x:=(l0, τ1)]> Γ) (open (EFVar x) e1) l1 τ) →
  (∀ x, x ∉ L2 → typing Σ (<[x:=(l0, τ2)]> Γ) (open (EFVar x) e2) l2 τ) →
  (∀ x, x ∉ L2 → SRtD Σ (<[x:=(l0, τ2)]> Γ) (open (EFVar x) e2) l2 τ) →
  kinding Σ Γ τ κ → SRkD Σ Γ τ κ →
  l = l0 ⊔ l1 ⊔ l2 →
  SRtD Σ Γ (ECase false e0 e1 e2) l τ.
Proof.
  intros HΣ He0 IH0 Hb1 IHb1 Hb2 IHb2 Hk IHk Hl e' Hp. subst l.
  assert (Horig : typing Σ Γ (ECase false e0 e1 e2) (l0 ⊔ l1 ⊔ l2) τ)
    by (eapply TCaseNoDep; eauto).
  pose proof (gctx_typing_cl _ HΣ) as Hcl.
  pose proof (kinding_lcn _ _ _ _ Hk) as Hlτ.
  destruct (typing_regular _ _ _ _ _ HΣ He0) as [κs Hks'].
  inversion Hp; subst; try exact Horig.
  - (* RCase *)
    assert (Hlc0 := typing_lcn _ _ _ _ _ He0). simpl in Hlc0. destruct Hlc0 as [Hlτ0 Hle3].
    assert (Hpp : pared Σ (EInj false b τ0 e3) (EInj false b τ0 e0'))
      by (apply RCgrInj; [assumption | apply RRefl; assumption]).
    pose proof (IH0 _ Hpp) as Ht.
    destruct (gen_inj _ _ _ _ _ _ _ HΣ Ht) as (l' & σ1 & σ2 & κ0 & Hτ0 & Ht1 & Hks & Hl' & Hq).
    subst τ0.
    destruct (equiv_sum_inv _ _ _ _ _ _ Hq) as [Hq1 Hq2].
    destruct (kinding_sum_inv _ _ _ _ _ Hks') as (κ' & Hk1 & Hk2).
    assert (Ht0' : typing Σ Γ e0' l0 (if b then τ1 else τ2)).
    { eapply TConv; [exact Ht1 | | apply c5d3_ite_kinding; eassumption | exact Hl'].
      destruct b; assumption. }
    destruct b.
    + eapply typing_label_up; [exact HΣ | | apply c5d3_lle_j2].
      eapply typing_open_subst_nodep with (L := L1 ∪ L0) (A := τ1) (lx := l0); [exact HΣ | assumption | | exact Ht0'].
      intros x Hx. apply IHb1; [set_solver|]. match goal with H : ∀ x, x ∉ L0 → _ |- _ => apply H end. set_solver.
    + eapply typing_label_up; [exact HΣ | | apply c5d3_lle_j3].
      eapply typing_open_subst_nodep with (L := L2 ∪ L3) (A := τ2) (lx := l0); [exact HΣ | assumption | | exact Ht0'].
      intros x Hx. apply IHb2; [set_solver|]. match goal with H : ∀ x, x ∉ L3 → _ |- _ => apply H end. set_solver.
  - assert (Hpp := c5d3_oif_pared Σ b e3 e4 e1' e2' H2 H3).
    pose proof (IH0 _ Hpp) as Ht.
    destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht) as (la & lb & σ & κ0 & Hbx & Hta & Htb & Hks & Hl0 & Hq).
    subst l0.
    assert (Hta' : typing Σ Γ e1' true (ESum false τ1 τ2))
      by (eapply TConv; [exact Hta | exact Hq | exact Hks' | apply c5d3_lle_true]).
    assert (Htb' : typing Σ Γ e2' true (ESum false τ1 τ2))
      by (eapply TConv; [exact Htb | exact Hq | exact Hks' | apply c5d3_lle_true]).
    assert (Hn1 : ∀ x, x ∉ L1 ∪ L0 → typing Σ (<[x:=(true, τ1)]> Γ) (open (EFVar x) e3') l1 τ).
    { intros x Hx. apply IHb1; [set_solver|]. apply H5. set_solver. }
    assert (Hn2 : ∀ x, x ∉ L2 ∪ L3 → typing Σ (<[x:=(true, τ2)]> Γ) (open (EFVar x) e4') l2 τ).
    { intros x Hx. apply IHb2; [set_solver|]. apply H6. set_solver. }
    eapply TOIf with (l1 := true) (l2 := true); [exact Hbx | | | exact Hk].
    + eapply TCaseNoDep with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3); [exact Hta' | exact Hn1 | exact Hn2 | exact Hk | reflexivity].
    + eapply TCaseNoDep with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3); [exact Htb' | exact Hn1 | exact Hn2 | exact Hk | reflexivity].
  - eapply TCaseNoDep with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3); [apply IH0; assumption | | | exact Hk | reflexivity].
    + intros x Hx. apply IHb1; [set_solver|]. match goal with H : ∀ x, x ∉ L0 → _ |- _ => apply H end. set_solver.
    + intros x Hx. apply IHb2; [set_solver|]. match goal with H : ∀ x, x ∉ L3 → _ |- _ => apply H end. set_solver.
Qed.

(* ===== chunk C5d4 ===== *)

Lemma c5d4_otval_rtc Σ a d : otval a → rtc (pared Σ) a d → d = a.
Proof.
  intros Ha H. induction H as [|x y z Hp Hr IH]; [reflexivity|].
  pose proof (otval_pared _ _ _ Ha Hp). subst y. apply IH. exact Ha.
Qed.

Lemma c5d4_otval_equiv Σ a b : otval a → otval b → pared_equiv Σ a b → a = b.
Proof.
  intros Ha Hb H. apply equiv_iff in H. destruct H as (d & H1 & H2).
  rewrite (c5d4_otval_rtc _ _ _ Ha H1) in *. rewrite (c5d4_otval_rtc _ _ _ Hb H2) in *. reflexivity.
Qed.

Lemma c5d4_lcn_ty Σ Γ e l T : gctx_typing Σ → typing Σ Γ e l T → lcn 0 T.
Proof.
  intros HΣ Ht. destruct (typing_regular _ _ _ _ _ HΣ Ht) as [κ Hk]. eapply kinding_lcn; eauto.
Qed.

Lemma c5d4_trans Σ Γ e l T a c : gctx_typing Σ → typing Σ Γ e l T →
  pared_equiv Σ a T → pared_equiv Σ T c → pared_equiv Σ a c.
Proof.
  intros HΣ Ht H1 H2. eapply equiv_trans; [apply gctx_typing_cl; exact HΣ | eapply c5d4_lcn_ty; eauto | exact H1 | exact H2].
Qed.

Lemma c5d4_trans' Σ a b c : gctx_typing Σ → lcn 0 b →
  pared_equiv Σ a b → pared_equiv Σ b c → pared_equiv Σ a c.
Proof.
  intros HΣ Hl H1 H2. eapply equiv_trans; [apply gctx_typing_cl; exact HΣ | exact Hl | exact H1 | exact H2].
Qed.

Lemma c5d4_rtc_prod Σ x y : rtc (pared Σ) x y → ∀ a b, x = EProd a b → ∃ a' b', y = EProd a' b'.
Proof.
  intros H. induction H as [|x y z Hp Hr IH]; intros a b ->; [eauto|].
  inversion Hp; subst; eapply IH; reflexivity.
Qed.

Lemma c5d4_prod_otval Σ a b w : otval w → pared_equiv Σ (EProd a b) w →
  ∃ w1 w2, w = EProd w1 w2 ∧ otval w1 ∧ otval w2.
Proof.
  intros Hw H. apply equiv_iff in H as (d & H1 & H2).
  rewrite (c5d4_otval_rtc _ _ _ Hw H2) in H1.
  destruct (c5d4_rtc_prod _ _ _ H1 _ _ eq_refl) as (a' & b' & ->).
  inversion Hw; subst. eauto.
Qed.

Lemma c5d4_oval_ovalty Σ Γ v l T ω' : gctx_typing Σ → oval v → otval ω' →
  typing Σ Γ v l T → pared_equiv Σ T ω' → ovalty v ω'.
Proof.
  intros HΣ Hv. revert Γ l T ω'. induction Hv; intros Γ l T ω' Hω Ht Hq.
  - pose proof (gen_unit _ _ _ _ HΣ Ht) as H1.
    pose proof (c5d4_trans _ _ _ _ _ _ _ HΣ Ht H1 Hq) as H2.
    assert (ω' = EUnitT).
    { symmetry. apply (c5d4_otval_equiv Σ); [constructor | exact Hω | exact H2]. }
    subst. constructor.
  - pose proof (gen_boxedlit _ _ _ _ _ HΣ Ht) as H1.
    pose proof (c5d4_trans _ _ _ _ _ _ _ HΣ Ht H1 Hq) as H2.
    assert (ω' = EBool true).
    { symmetry. apply (c5d4_otval_equiv Σ); [constructor | exact Hω | exact H2]. }
    subst. constructor.
  - destruct (gen_pair _ _ _ _ _ _ HΣ Ht) as (l1 & l2 & τ1 & τ2 & Ht1 & Ht2 & _ & H1).
    pose proof (c5d4_trans _ _ _ _ _ _ _ HΣ Ht H1 Hq) as H2.
    destruct (c5d4_prod_otval _ _ _ _ Hω H2) as (w1 & w2 & -> & Hw1 & Hw2).
    apply equiv_prod_inv in H2 as [H3 H4].
    constructor; [eapply IHHv1 | eapply IHHv2]; eauto.
  - destruct (gen_boxedinj _ _ _ _ _ _ _ HΣ Ht) as [Hov Hq1].
    pose proof (c5d4_trans _ _ _ _ _ _ _ HΣ Ht Hq1 Hq) as H2.
    assert (ω' = ω).
    { symmetry. apply (c5d4_otval_equiv Σ); [assumption | exact Hω | exact H2]. }
    subst. exact Hov.
Qed.

Lemma c5d4_sum_inv Σ l a b d : pared Σ (ESum l a b) d →
  ∃ a' b', d = ESum l a' b' ∧ pared Σ a a' ∧ pared Σ b b'.
Proof.
  intros H. inversion H; subst.
  - eauto.
  - inversion H0; subst. eexists _, _; split; [reflexivity|]. split; apply pared_refl; apply lc_lcn; assumption.
Qed.

Lemma srd_TOInj Σ Γ (b : bool) e τ1 τ2 :
  gctx_typing Σ →
  typing Σ Γ e ⊥ (if b then τ1 else τ2) → SRtD Σ Γ e ⊥ (if b then τ1 else τ2) →
  kinding Σ Γ (ESum true τ1 τ2) KObliv → SRkD Σ Γ (ESum true τ1 τ2) KObliv →
  SRtD Σ Γ (EInj true b (ESum true τ1 τ2) e) ⊥ (ESum true τ1 τ2).
Proof.
  intros HΣ Ht IHt Hk IHk e' Hp.
  assert (Horig : typing Σ Γ (EInj true b (ESum true τ1 τ2) e) ⊥ (ESum true τ1 τ2))
    by (apply TOInj; assumption).
  inversion Hp; subst.
  - (* ROInj *)
    match goal with Hw : otval _ |- _ => inversion Hw; subst end.
    apply TBoxedInj. apply OTOSum.
    + eapply c5d4_oval_ovalty; [exact HΣ | assumption | | exact Ht | apply QRRefl].
      destruct b; assumption.
    + destruct b; assumption.
  - (* RCgrInj *)
    match goal with Hs : pared _ (ESum _ _ _) _ |- _ => destruct (c5d4_sum_inv _ _ _ _ _ Hs) as (a' & b' & -> & Ha & Hb) end.
    pose proof (IHk _ ltac:(apply RCgrSum; eassumption)) as Hk'.
    apply kinding_osum_inv in Hk' as [Hk1 Hk2].
    apply kinding_osum_inv in Hk as [Hk1o Hk2o].
    assert (Hq : pared_equiv Σ (ESum true τ1 τ2) (ESum true a' b')) by (apply equiv_of_pared; apply RCgrSum; assumption).
    eapply TConv with (l' := ⊥) (τ' := ESum true a' b'); [| apply equiv_sym; exact Hq | apply KOSum; assumption | apply lle_refl].
    apply TOInj.
    + eapply TConv with (l' := ⊥) (τ' := if b then τ1 else τ2) (κ := KObliv).
      * apply IHt. assumption.
      * destruct b; apply equiv_of_pared; assumption.
      * destruct b; assumption.
      * apply lle_refl.
    + apply KOSum; assumption.
  - exact Horig.
Qed.

Lemma c5d4_le_top (l : bool) : l ⊑ ⊤.
Proof. destruct l; reflexivity. Qed.

Lemma srd_TOIf Σ Γ l1 l2 e0 e1 e2 τ κ :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (EBool true) → SRtD Σ Γ e0 ⊥ (EBool true) →
  typing Σ Γ e1 l1 τ → SRtD Σ Γ e1 l1 τ →
  typing Σ Γ e2 l2 τ → SRtD Σ Γ e2 l2 τ →
  kinding Σ Γ τ κ → SRkD Σ Γ τ κ →
  SRtD Σ Γ (EIte true e0 e1 e2) ⊤ τ.
Proof.
  intros HΣ Ht0 IH0 Ht1 IH1 Ht2 IH2 Hk IHk e' Hp.
  assert (Horig : typing Σ Γ (EIte true e0 e1 e2) ⊤ τ) by (eapply TOIf; eauto).
  inversion Hp; subst.
  - (* ROIf *)
    destruct b; simpl; eapply typing_label_up; eauto using c5d4_le_top.
  - (* RCgrIf *)
    eapply TOIf; eauto.
  - exact Horig.
Qed.



Lemma c5d4_rtc_prod_l Σ a a' b : lcn 0 b → rtc (pared Σ) a a' → rtc (pared Σ) (EProd a b) (EProd a' b).
Proof.
  intros Hb H. induction H as [|x y z Hp Hr IH]; [apply rtc_refl|].
  eapply rtc_l; [|exact IH]. apply RCgrProd; [exact Hp | apply pared_refl; exact Hb].
Qed.

Lemma c5d4_rtc_prod_r Σ a b b' : lcn 0 a → rtc (pared Σ) b b' → rtc (pared Σ) (EProd a b) (EProd a b').
Proof.
  intros Ha H. induction H as [|x y z Hp Hr IH]; [apply rtc_refl|].
  eapply rtc_l; [|exact IH]. apply RCgrProd; [apply pared_refl; exact Ha | exact Hp].
Qed.

Lemma c5d4_equiv_prod Σ a a' b b' : gctx_cl Σ → lcn 0 a → lcn 0 b → lcn 0 a' → lcn 0 b' →
  pared_equiv Σ a a' → pared_equiv Σ b b' →
  pared_equiv Σ (EProd a b) (EProd a' b').
Proof.
  intros HΣ La Lb La' Lb' H1 H2.
  apply equiv_iff in H1 as (d1 & A1 & A2). apply equiv_iff in H2 as (d2 & B1 & B2).
  apply equiv_iff. exists (EProd d1 d2). split.
  - etransitivity.
    + apply c5d4_rtc_prod_l; [exact Lb | exact A1].
    + apply c5d4_rtc_prod_r; [eapply rtc_pared_lcn; [exact HΣ | exact La | exact A1] | exact B1].
  - etransitivity; [apply c5d4_rtc_prod_l; [exact Lb' | exact A2] |].
    apply c5d4_rtc_prod_r; [eapply rtc_pared_lcn; [exact HΣ | exact La' | exact A2] | exact B2].
Qed.

Lemma c5d4_woval_otval_type Σ Γ e l τ : gctx_typing Σ → woval e → typing Σ Γ e l τ →
  ∃ ω, otval ω ∧ pared_equiv Σ τ ω.
Proof.
  intros HΣ Hw. revert Γ l τ. induction Hw; intros Γ l τ Ht.
  - exists EUnitT; split; [constructor|]. apply equiv_sym. eapply gen_unit; eauto.
  - exists (EBool true); split; [constructor|]. apply equiv_sym. eapply gen_boxedlit; eauto.
  - destruct (gen_pair _ _ _ _ _ _ HΣ Ht) as (l1 & l2 & τ1 & τ2 & Ht1 & Ht2 & _ & Hq).
    destruct (IHHw1 _ _ _ Ht1) as (ω1 & O1 & Q1).
    destruct (IHHw2 _ _ _ Ht2) as (ω2 & O2 & Q2).
    exists (EProd ω1 ω2); split; [constructor; auto|].
    apply equiv_sym in Hq.
    assert (L1 := c5d4_lcn_ty _ _ _ _ _ HΣ Ht1). assert (L2 := c5d4_lcn_ty _ _ _ _ _ HΣ Ht2).
    eapply (c5d4_trans' _ _ (EProd τ1 τ2)); [exact HΣ | split; assumption | exact Hq |].
    apply c5d4_equiv_prod; [apply gctx_typing_cl; exact HΣ | assumption | assumption
      | apply otval_lcn; assumption | apply otval_lcn; assumption | assumption | assumption].
  - destruct (gen_boxedinj _ _ _ _ _ _ _ HΣ Ht) as [Hov Hq].
    exists ω; split; [assumption|]. apply equiv_sym. exact Hq.
  - destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht) as (l1 & l2 & τ0 & κ & _ & Ht1 & Ht2 & _ & _ & Hq).
    destruct (IHHw1 _ _ _ Ht1) as (ω & O & Q).
    exists ω; split; [assumption|].
    eapply (c5d4_trans' _ _ τ0); [exact HΣ | eapply c5d4_lcn_ty; eauto | apply equiv_sym; exact Hq | exact Q].
Qed.

Lemma c5d4_conv Σ Γ e l T τ : typing Σ Γ e l T → pared_equiv Σ T τ → kinding Σ Γ τ KObliv →
  typing Σ Γ e l τ.
Proof. intros. eapply TConv; eauto. apply lle_refl. Qed.

Lemma c5d4_kinding_osum Σ Γ a b κ :
  kinding Σ Γ (ESum true a b) κ → kinding Σ Γ a KObliv ∧ kinding Σ Γ b KObliv.
Proof.
  intros H. remember (ESum true a b) as T eqn:E.
  induction H; inversion E; subst; eauto.
Qed.

Lemma c5d4_ite_equiv Σ (b : bool) a a' c c' : pared Σ a a' → pared Σ c c' →
  pared Σ (if b then a else c) (if b then a' else c').
Proof. destruct b; auto. Qed.


Lemma srd_TOCase Σ Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ (L1 L2 : aset) :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (ESum true τ1 τ2) → SRtD Σ Γ e0 ⊥ (ESum true τ1 τ2) →
  (∀ x, x ∉ L1 → typing Σ (<[x:=(⊥, τ1)]> Γ) (open (EFVar x) e1) l1 τ) →
  (∀ x, x ∉ L1 → SRtD Σ (<[x:=(⊥, τ1)]> Γ) (open (EFVar x) e1) l1 τ) →
  (∀ x, x ∉ L2 → typing Σ (<[x:=(⊥, τ2)]> Γ) (open (EFVar x) e2) l2 τ) →
  (∀ x, x ∉ L2 → SRtD Σ (<[x:=(⊥, τ2)]> Γ) (open (EFVar x) e2) l2 τ) →
  kinding Σ Γ τ κ → SRkD Σ Γ τ κ →
  SRtD Σ Γ (ECase true e0 e1 e2) ⊤ τ.
Proof.
  intros HΣ Ht0 IH0 Hb1 IHb1 Hb2 IHb2 Hk IHk e' Hp.
  assert (Horig : typing Σ Γ (ECase true e0 e1 e2) ⊤ τ) by (eapply TOCase; eauto).
  assert (Hlτ : lcn 0 τ) by (eapply kinding_lcn; exact Hk).
  inversion Hp; subst.
  - (* ROCase *)
    destruct (gen_boxedinj _ _ _ _ _ _ _ HΣ Ht0) as [Hov Hq].
    destruct (equiv_sum_inv _ _ _ _ _ _ Hq) as [Q1 Q2].
    destruct (typing_regular _ _ _ _ _ HΣ Ht0) as [κ0 Hκ0].
    destruct (c5d4_kinding_osum _ _ _ _ _ Hκ0) as [Hk1 Hk2].
    inversion Hov; subst.
    match goal with Hvt : ovalty v _ |- _ =>
      assert (Tv := ovalty_typing Σ Γ _ _ Hvt) end.
    assert (T1 := ovalty_typing Σ Γ _ _ H3).
    assert (T2 := ovalty_typing Σ Γ _ _ H4).
    assert (T1' := c5d4_conv _ _ _ _ _ _ T1 Q1 Hk1).
    assert (T2' := c5d4_conv _ _ _ _ _ _ T2 Q2 Hk2).
    assert (O1 : ∀ s, typing Σ Γ s ⊥ τ1 → typing Σ Γ (open s e1') l1 τ).
    { intros s Hs. eapply typing_open_subst_nodep with (L := L1 ∪ L0) (lx := ⊥) (A := τ1); [exact HΣ | exact Hlτ | | exact Hs].
      intros x Hx. apply IHb1; [set_solver | apply H6; set_solver]. }
    assert (O2 : ∀ s, typing Σ Γ s ⊥ τ2 → typing Σ Γ (open s e2') l2 τ).
    { intros s Hs. eapply typing_open_subst_nodep with (L := L2 ∪ L3) (lx := ⊥) (A := τ2); [exact HΣ | exact Hlτ | | exact Hs].
      intros x Hx. apply IHb2; [set_solver | apply H7; set_solver]. }
    destruct b; simpl in *.
    + eapply TOIf; [apply TBoxedLit | | | exact Hk].
      * apply O1. eapply c5d4_conv; [exact Tv | exact Q1 | exact Hk1].
      * apply O2. exact T2'.
    + eapply TOIf; [apply TBoxedLit | | | exact Hk].
      * apply O1. exact T1'.
      * apply O2. eapply c5d4_conv; [exact Tv | exact Q2 | exact Hk2].
  - (* RCgrCase *)
    eapply TOCase with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3); [apply IH0; exact H4 | | | exact Hk].
    + intros x Hx. apply IHb1; [set_solver | apply H5; set_solver].
    + intros x Hx. apply IHb2; [set_solver | apply H6; set_solver].
  - exact Horig.
Qed.

Lemma srd_TTape Σ Γ l e τ :
  gctx_typing Σ →
  typing Σ Γ e l τ → SRtD Σ Γ e l τ →
  kinding Σ Γ τ KObliv → SRkD Σ Γ τ KObliv →
  SRtD Σ Γ (ETape e) ⊥ τ.
Proof.
  intros HΣ Ht IH Hk _ e' Hp.
  assert (Horig : typing Σ Γ (ETape e) ⊥ τ) by (eapply TTape; eauto).
  inversion Hp; subst.
  - (* RTapeOIf *)
    
    assert (Hr : typing Σ Γ (EIte true (EBoxedLit b) e1' e2') l τ)
      by (apply IH; apply RCgrIf; [apply RRefl; apply LCBoxedLit | exact H0 | exact H1]).
    destruct (gen_oif _ _ _ _ _ _ _ HΣ Hr) as (l1 & l2 & τ0 & κ & _ & Ht1 & Ht2 & _ & _ & Hq).
    eapply TMux; [apply TBoxedLit | | | exact Hk].
    + eapply TTape; [eapply c5d4_conv; eauto | exact Hk].
    + eapply TTape; [eapply c5d4_conv; eauto | exact Hk].
  - (* RTapePair *)
    assert (Hr : typing Σ Γ (EPair e1' e2') l τ)
      by (apply IH; apply RCgrPair; [exact H0 | exact H1]).
    pose proof (woval_pared _ _ _ H2 H0) as W1.
    pose proof (woval_pared _ _ _ H3 H1) as W2.
    destruct (gen_pair _ _ _ _ _ _ HΣ Hr) as (l1 & l2 & σ1 & σ2 & Ht1 & Ht2 & _ & Hq).
    destruct (c5d4_woval_otval_type _ _ _ _ _ HΣ W1 Ht1) as (ω1 & O1 & Q1).
    destruct (c5d4_woval_otval_type _ _ _ _ _ HΣ W2 Ht2) as (ω2 & O2 & Q2).
    assert (L1 := c5d4_lcn_ty _ _ _ _ _ HΣ Ht1). assert (L2 := c5d4_lcn_ty _ _ _ _ _ HΣ Ht2).
    assert (TT1 : typing Σ Γ (ETape e1') ⊥ ω1).
    { eapply TTape; [eapply c5d4_conv; [exact Ht1 | exact Q1 | apply otval_kinding; exact O1] | apply otval_kinding; exact O1]. }
    assert (TT2 : typing Σ Γ (ETape e2') ⊥ ω2).
    { eapply TTape; [eapply c5d4_conv; [exact Ht2 | exact Q2 | apply otval_kinding; exact O2] | apply otval_kinding; exact O2]. }
    eapply c5d4_conv; [eapply TPair; [exact TT1 | exact TT2 | reflexivity] | | exact Hk].
    eapply (c5d4_trans' _ _ (EProd σ1 σ2)); [exact HΣ | split; assumption | | exact Hq].
    apply c5d4_equiv_prod; [apply gctx_typing_cl; exact HΣ | apply otval_lcn; assumption | apply otval_lcn; assumption
      | assumption | assumption | apply equiv_sym; assumption | apply equiv_sym; assumption].
  - (* RTapeUnitV *)
    eapply c5d4_conv; [apply TUnit | eapply gen_unit; eauto | exact Hk].
  - (* RTapeBoxedLit *)
    eapply c5d4_conv; [apply TBoxedLit | eapply gen_boxedlit; eauto | exact Hk].
  - (* RTapeBoxedInj *)
    destruct (gen_boxedinj _ _ _ _ _ _ _ HΣ Ht) as [Hov Hq].
    eapply c5d4_conv; [apply TBoxedInj; exact Hov | exact Hq | exact Hk].
  - (* RCgrTape *)
    eapply TTape; [apply IH; assumption | exact Hk].
  - exact Horig.
Qed.

Lemma srd_KOADT Σ Γ e' e τ X :
  gctx_typing Σ → Σ !! X = Some (DOADT τ e') →
  typing Σ Γ e ⊥ τ → SRtD Σ Γ e ⊥ τ →
  SRkD Σ Γ (EApp (EGVar X) e) KObliv.
Proof.
  intros HΣ HX Ht IH T' Hp.
  assert (Horig : kinding Σ Γ (EApp (EGVar X) e) KObliv) by (eapply KOADT; eauto).
  inversion Hp; subst.
  - (* ROADT *)
    match goal with H : Σ !! X = Some _ |- _ => rewrite HX in H; inversion H; subst end.
    destruct (gctx_oadt_body _ _ _ _ HΣ HX) as [L Hb].
    eapply kinding_open_subst with (L := L) (lx := ⊥); [exact HΣ | | apply IH; assumption].
    intros x Hx. eapply kinding_weaken; [apply Hb; exact Hx|].
    rewrite <- insert_empty. apply insert_mono. apply map_empty_subseteq.
  - (* RCgrApp *)
    match goal with H : pared _ (EGVar X) _ |- _ => inversion H; subst end.
    + match goal with H : Σ !! X = Some (DFun _ _) |- _ => rewrite HX in H; discriminate end.
    + eapply KOADT; [exact HX | apply IH; assumption].
  - exact Horig.
Qed.

Lemma srd_KIf Σ Γ e0 τ1 τ2 :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (EBool false) → SRtD Σ Γ e0 ⊥ (EBool false) →
  kinding Σ Γ τ1 KObliv → SRkD Σ Γ τ1 KObliv →
  kinding Σ Γ τ2 KObliv → SRkD Σ Γ τ2 KObliv →
  SRkD Σ Γ (EIte false e0 τ1 τ2) KObliv.
Proof.
  intros HΣ Ht0 IH0 Hk1 IH1 Hk2 IH2 e' Hp.
  assert (Horig : kinding Σ Γ (EIte false e0 τ1 τ2) KObliv) by (apply KIf; assumption).
  inversion Hp; subst.
  - (* RIf *) destruct b; simpl; auto.
  - (* ROIfIf *)
    exfalso. destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht0) as (? & ? & ? & ? & _ & _ & _ & _ & E & _).
    discriminate E.
  - (* RCgrIf *) apply KIf; auto.
  - exact Horig.
Qed.

Lemma srd_KCase Σ Γ e0 τ1 τ2 τ1' τ2' (L1 L2 : aset) :
  gctx_typing Σ →
  typing Σ Γ e0 ⊥ (ESum false τ1' τ2') → SRtD Σ Γ e0 ⊥ (ESum false τ1' τ2') →
  (∀ x, x ∉ L1 → kinding Σ (<[x:=(⊥, τ1')]> Γ) (open (EFVar x) τ1) KObliv) →
  (∀ x, x ∉ L1 → SRkD Σ (<[x:=(⊥, τ1')]> Γ) (open (EFVar x) τ1) KObliv) →
  (∀ x, x ∉ L2 → kinding Σ (<[x:=(⊥, τ2')]> Γ) (open (EFVar x) τ2) KObliv) →
  (∀ x, x ∉ L2 → SRkD Σ (<[x:=(⊥, τ2')]> Γ) (open (EFVar x) τ2) KObliv) →
  SRkD Σ Γ (ECase false e0 τ1 τ2) KObliv.
Proof.
  intros HΣ Ht0 IH0 Hk1 IHk1 Hk2 IHk2 T' Hp.
  assert (Horig : kinding Σ Γ (ECase false e0 τ1 τ2) KObliv) by (eapply KCase; eauto).
  inversion Hp; subst.
  - (* RCase *)
    assert (Hi : typing Σ Γ (EInj false b τ e0') ⊥ (ESum false τ1' τ2')).
    { apply IH0. apply RCgrInj; [exact H2 | apply pared_refl; apply lc_lcn; exact H6]. }
    destruct (gen_inj _ _ _ _ _ _ _ HΣ Hi) as (l1 & σ1 & σ2 & κ1 & -> & Hti & _ & Hl1 & Hq).
    destruct (equiv_sum_inv _ _ _ _ _ _ Hq) as [Q1 Q2].
    destruct (typing_regular _ _ _ _ _ HΣ Ht0) as [κ0 Hκ0].
    destruct (kinding_sum_inv _ _ _ _ _ Hκ0) as (κ2 & Hk1' & Hk2').
    assert (Hs : typing Σ Γ e0' ⊥ (if b then τ1' else τ2')).
    { destruct b; (eapply TConv; [exact Hti | | | exact Hl1]); eauto. }
    destruct b; simpl.
    + eapply kinding_open_subst with (L := L1 ∪ L0) (lx := ⊥) (A := τ1'); [exact HΣ | | exact Hs].
      intros x Hx. apply IHk1; [set_solver | apply H3; set_solver].
    + eapply kinding_open_subst with (L := L2 ∪ L3) (lx := ⊥) (A := τ2'); [exact HΣ | | exact Hs].
      intros x Hx. apply IHk2; [set_solver | apply H5; set_solver].
  - (* ROIfCase *)
    exfalso. destruct (gen_oif _ _ _ _ _ _ _ HΣ Ht0) as (? & ? & ? & ? & _ & _ & _ & _ & E & _).
    discriminate E.
  - (* RCgrCase *)
    eapply KCase with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3); [apply IH0; assumption | | ].
    + intros x Hx. apply IHk1; [set_solver | apply H5; set_solver].
    + intros x Hx. apply IHk2; [set_solver | apply H6; set_solver].
  - exact Horig.
Qed.



(* ===== chunk C5e ===== *)

Scheme c5e_typing_ind := Induction for typing Sort Prop
  with c5e_kinding_ind := Induction for kinding Sort Prop.
Combined Scheme c5e_mind from c5e_typing_ind, c5e_kinding_ind.

Lemma srd_main Σ :
  gctx_typing Σ →
  (∀ Γ e l T, typing Σ Γ e l T → SRtD Σ Γ e l T) ∧
  (∀ Γ τ κ, kinding Σ Γ τ κ → SRkD Σ Γ τ κ).
Proof.
  intros HΣ.
  apply (c5e_mind Σ (fun Γ e l T _ => SRtD Σ Γ e l T) (fun Γ τ κ _ => SRkD Σ Γ τ κ)).
  all: intros; subst.
  all: first
    [ (eapply srd_TFVar; eauto) | (eapply srd_TUnit; eauto) | (eapply srd_TLit; eauto) | (eapply srd_TFun; eauto)
    | (eapply srd_TAbs; eauto) | (eapply srd_TLet; eauto) | (eapply srd_TApp; eauto) | (eapply srd_TPair; eauto)
    | (eapply srd_TProj; eauto) | (eapply srd_TInj; eauto) | (eapply srd_TIf; eauto) | (eapply srd_TIfNoDep; eauto)
    | (eapply srd_TCase; eauto) | (eapply srd_TCaseNoDep; eauto) | (eapply srd_TFold; eauto) | (eapply srd_TUnfold; eauto)
    | (eapply srd_TSec; eauto) | (eapply srd_TMux; eauto) | (eapply srd_TOInj; eauto) | (eapply srd_TOIf; eauto)
    | (eapply srd_TOCase; eauto) | (eapply srd_TTape; eauto) | (eapply srd_TBoxedLit; eauto) | (eapply srd_TBoxedInj; eauto)
    | (eapply srd_TConv; eauto) | (eapply srd_KADT; eauto) | (eapply srd_KUnit; eauto) | (eapply srd_KBool; eauto)
    | (eapply srd_KPi; eauto) | (eapply srd_KProd; eauto) | (eapply srd_KSum; eauto) | (eapply srd_KOSum; eauto)
    | (eapply srd_KOADT; eauto) | (eapply srd_KIf; eauto) | (eapply srd_KCase; eauto) | (eapply srd_KLet; eauto)
    | (eapply srd_KSub; eauto) ].
Qed.

Lemma pared_sr_typing Σ Γ e e' l T :
  gctx_typing Σ → typing Σ Γ e l T → pared Σ e e' → typing Σ Γ e' l T.
Proof. intros H1 H2 H3. exact ((proj1 (srd_main Σ H1)) _ _ _ _ H2 _ H3). Qed.

Lemma pared_sr_kinding Σ Γ τ τ' κ :
  gctx_typing Σ → kinding Σ Γ τ κ → pared Σ τ τ' → kinding Σ Γ τ' κ.
Proof. intros H1 H2 H3. exact ((proj2 (srd_main Σ H1)) _ _ _ H2 _ H3). Qed.

Lemma rtc_pared_sr_typing Σ Γ e e' l T :
  gctx_typing Σ → typing Σ Γ e l T → rtc (pared Σ) e e' → typing Σ Γ e' l T.
Proof.
  intros H1 H2 H3; induction H3; auto. apply IHrtc. eapply pared_sr_typing; eauto.
Qed.

Lemma rtc_pared_sr_kinding Σ Γ τ τ' κ :
  gctx_typing Σ → kinding Σ Γ τ κ → rtc (pared Σ) τ τ' → kinding Σ Γ τ' κ.
Proof.
  intros H1 H2 H3; induction H3; auto. apply IHrtc. eapply pared_sr_kinding; eauto.
Qed.

Lemma step_preservation Σ Γ e e' l T :
  gctx_typing Σ → typing Σ Γ e l T → step Σ e e' → typing Σ Γ e' l T.
Proof.
  intros. eapply pared_sr_typing; eauto. apply step_pared; auto. eapply typing_lcn; eauto.
Qed.

Lemma rtc_step_preservation Σ Γ e e' l T :
  gctx_typing Σ → typing Σ Γ e l T → rtc (step Σ) e e' → typing Σ Γ e' l T.
Proof.
  intros H1 H2 H3; induction H3; auto. apply IHrtc. eapply step_preservation; eauto.
Qed.

(* ===== chunk C6a ===== *)

(** Canonical forms *)

Lemma val_wval e : val e → wval e.
Proof. induction 1; constructor; auto. Qed.

Lemma val_not_oif e : val e → ∀ b v1 v2, e ≠ EIte true (EBoxedLit b) v1 v2.
Proof. intros H b v1 v2 ->. inversion H. Qed.

Lemma otval_default ω : otval ω → ∃ v, ovalty v ω.
Proof.
  induction 1 as [ | | ω1 ω2 H1 (v1&IH1) H2 (v2&IH2) | ω1 ω2 H1 (v1&IH1) H2 (v2&IH2)].
  - exists EUnitV. constructor.
  - exists (EBoxedLit false). constructor.
  - exists (EPair v1 v2). constructor; auto.
  - exists (EBoxedInj true (ESum true ω1 ω2) v1). apply (OTOSum true v1 ω1 ω2); simpl; auto.
Qed.

(** Helpers *)

Definition c6a_badh (h : htag) : Prop :=
  match h with HBool false | HPi _ | HSum false | HGVar _ => True | _ => False end.

Scheme c6a_kinding_ind := Induction for kinding Sort Prop.

Lemma c6a_kind_bad Σ Γ d κ :
  kinding Σ Γ d κ → κ ⊑ KObliv → c6a_badh (hd d) → False.
Proof.
  induction 1 using c6a_kinding_ind; intros Hle Hb; simpl in Hb; try contradiction.
  - unfold sqsubseteq, kind_le in Hle; simpl in Hle; discriminate.
  - destruct l; simpl in Hb; try contradiction.
    unfold sqsubseteq, kind_le in Hle; simpl in Hle; discriminate.
  - unfold sqsubseteq, kind_le in Hle; simpl in Hle; discriminate.
  - unfold sqsubseteq, kind_le in Hle. destruct κ; simpl in Hle; discriminate.
  - apply IHkinding; auto. eapply kle_trans; eauto.
Qed.

Lemma c6a_kind_prod_O Σ Γ a b κ :
  kinding Σ Γ (EProd a b) κ → κ ⊑ KObliv → kinding Σ Γ a KObliv ∧ kinding Σ Γ b KObliv.
Proof.
  intros H. remember (EProd a b) as e eqn:He.
  induction H using c6a_kinding_ind; try discriminate; intros Hle.
  - inversion He; subst. split; eapply kinding_subsume; eauto.
  - subst. apply IHkinding; auto. eapply kle_trans; eauto.
Qed.

Lemma c6a_pared_prod Σ a b z :
  pared Σ (EProd a b) z → ∃ a' b', z = EProd a' b' ∧ pared Σ a a' ∧ pared Σ b b'.
Proof.
  intros H. inversion H; subst; try (eexists _, _; split; [reflexivity|]; split; assumption).
  inversion H0; subst. exists a, b. split; [reflexivity|]. split; apply RRefl; auto.
Qed.

Lemma c6a_rtc_prod Σ a b z :
  rtc (pared Σ) (EProd a b) z → ∃ a' b', z = EProd a' b' ∧ rtc (pared Σ) a a' ∧ rtc (pared Σ) b b'.
Proof.
  intros H. remember (EProd a b) as e eqn:He. revert a b He.
  induction H as [|x y z Hxy Hyz IH]; intros a b He; subst.
  - eexists _, _; split; [reflexivity|]; split; apply rtc_refl.
  - destruct (c6a_pared_prod _ _ _ _ Hxy) as (a'&b'&->&H1&H2).
    destruct (IH a' b' eq_refl) as (a''&b''&->&H3&H4).
    eexists _, _; split; [reflexivity|]; split; eapply rtc_l; eauto.
Qed.

Lemma c6a_pared_rigid Σ a z :
  pared Σ a z → rigid Σ a → rigid Σ z ∧ hd z = hd a.
Proof.
  intros H Hr. destruct a; simpl in Hr; try contradiction; inversion H; subst; simpl;
    try (split; [exact I|reflexivity]); try (split; assumption || reflexivity).
  destruct Hr as (τ&Hτ). congruence.
Qed.

Lemma c6a_rtc_rigid Σ a z :
  rtc (pared Σ) a z → rigid Σ a → rigid Σ z ∧ hd z = hd a.
Proof.
  intros H. induction H as [|x y z Hxy Hyz IH]; intros Hr; [auto|].
  destruct (c6a_pared_rigid _ _ _ Hxy Hr) as [H1 H2].
  destruct (IH H1) as [H3 H4]. split; auto. congruence.
Qed.

Lemma c6a_equiv_rigid_hd Σ a b : rigid Σ a → rigid Σ b → pared_equiv Σ a b → hd a = hd b.
Proof.
  intros Ha Hb H. apply equiv_iff in H as (d&H1&H2).
  destruct (c6a_rtc_rigid _ _ _ H1 Ha) as [_ E1].
  destruct (c6a_rtc_rigid _ _ _ H2 Hb) as [_ E2].
  congruence.
Qed.

Lemma c6a_ok_bad Σ R : ok_type Σ R → rigid Σ R → c6a_badh (hd R) → False.
Proof.
  intros (d&κ&Hr&Hk&Hle) Hrig Hb.
  destruct (c6a_rtc_rigid _ _ _ Hr Hrig) as [_ Hh].
  eapply c6a_kind_bad; eauto. rewrite Hh; auto.
Qed.

Lemma c6a_ok_equiv Σ T T' :
  gctx_typing Σ → lcn 0 T → ok_type Σ T → pared_equiv Σ T T' → ok_type Σ T'.
Proof.
  intros HΣ Hlc (d&κ&Hr&Hk&Hle) Hq.
  apply equiv_iff in Hq as (w&H1&H2).
  destruct (pared_confluence Σ T d w (gctx_typing_cl _ HΣ) Hlc Hr H1) as (z&H3&H4).
  exists z, κ. split; [eapply rtc_trans; eauto|]. split; [|exact Hle].
  eapply rtc_pared_sr_kinding; eauto.
Qed.

Lemma c6a_ok_prod Σ a b : ok_type Σ (EProd a b) → ok_type Σ a ∧ ok_type Σ b.
Proof.
  intros (d&κ&Hr&Hk&Hle).
  destruct (c6a_rtc_prod _ _ _ _ Hr) as (a'&b'&->&H1&H2).
  destruct (c6a_kind_prod_O _ _ _ _ _ Hk Hle) as [K1 K2].
  split; [exists a'|exists b']; exists KObliv; repeat split; auto; apply kle_refl.
Qed.

Lemma c6a_otval_rigid Σ ω : otval ω → rigid Σ ω.
Proof. induction 1; simpl; auto. Qed.

Lemma c6a_lcn_ty Σ Γ e l T : gctx_typing Σ → typing Σ Γ e l T → lcn 0 T.
Proof.
  intros HΣ Hty. destruct (typing_regular _ _ _ _ _ HΣ Hty) as [κ Hk]. eapply kinding_lcn; eauto.
Qed.

Lemma c6a_equiv_ty Σ Γ e l T S R :
  gctx_typing Σ → typing Σ Γ e l T → pared_equiv Σ S T → pared_equiv Σ T R → pared_equiv Σ S R.
Proof.
  intros HΣ Hty H1 H2. eapply equiv_trans; [apply gctx_typing_cl; exact HΣ| |exact H1|exact H2].
  eapply c6a_lcn_ty; eauto.
Qed.

Lemma c6a_cls Σ Γ e l T R :
  gctx_typing Σ → wval e → typing Σ Γ e l T → pared_equiv Σ T R → rigid Σ R →
  (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2) ∨
  (e = EUnitV ∧ hd R = HUnit) ∨
  (∃ b, e = ELit b ∧ hd R = HBool false) ∨
  (∃ v1 v2, e = EPair v1 v2 ∧ wval v1 ∧ wval v2 ∧ hd R = HProd) ∨
  (∃ l' τ e0, e = EAbs l' τ e0 ∧ hd R = HPi l') ∨
  (∃ b τ v, e = EInj false b τ v ∧ wval v ∧ hd R = HSum false) ∨
  (∃ X v, e = EFold X v ∧ wval v ∧ hd R = HGVar X) ∨
  (∃ b, e = EBoxedLit b ∧ hd R = HBool true) ∨
  (∃ b ω1 ω2 v, e = EBoxedInj b (ESum true ω1 ω2) v ∧ otval (ESum true ω1 ω2) ∧ oval v ∧
     ovalty e (ESum true ω1 ω2) ∧ hd R = HSum true).
Proof.
  intros HΣ Hw Hty Hq Hr.
  assert (key : ∀ S, rigid Σ S → pared_equiv Σ S T → hd S = hd R).
  { intros S HS HSq. apply (c6a_equiv_rigid_hd Σ); auto. eapply c6a_equiv_ty; eauto. }
  inversion Hw; subst.
  inversion Hw; subst.
  - right; left. split; [reflexivity|]. symmetry.
    exact (key EUnitT I (gen_unit _ _ _ _ HΣ Hty)).
  - right; right; left. eexists; split; [reflexivity|]. symmetry.
    exact (key (EBool false) I (gen_lit _ _ _ _ _ HΣ Hty)).
  - right; right; right; left.
    destruct (gen_pair _ _ _ _ _ _ HΣ Hty) as (l1&l2&τ1&τ2&_&_&_&Hq').
    eexists _, _; repeat split; auto. symmetry. exact (key (EProd τ1 τ2) I Hq').
  - right; right; right; right; left.
    destruct (gen_abs _ _ _ _ _ _ _ HΣ Hty) as (l1&τ1&κ&L&_&_&Hq'&_).
    eexists _, _, _; split; [reflexivity|]. symmetry. exact (key (EPi l0 τ τ1) I Hq').
  - right; right; right; right; right; left.
    destruct (gen_inj _ _ _ _ _ _ _ HΣ Hty) as (l1&τ1&τ2&κ&->&_&_&_&Hq').
    eexists _, _, _; repeat split; auto. symmetry. exact (key (ESum false τ1 τ2) I Hq').
  - right; right; right; right; right; right; left.
    destruct (gen_fold _ _ _ _ _ _ HΣ Hty) as (l1&τ&HX&_&_&Hq').
    eexists _, _; repeat split; auto. symmetry. exact (key (EGVar _) (ex_intro _ τ HX) Hq').
  - right; right; right; right; right; right; right; left.
    eexists; split; [reflexivity|]. symmetry.
    exact (key (EBool true) I (gen_boxedlit _ _ _ _ _ HΣ Hty)).
  - right; right; right; right; right; right; right; right.
    destruct (gen_boxedinj _ _ _ _ _ _ _ HΣ Hty) as (Hov&Hq').
    assert (Hov' := Hov).
    inversion Hov; subst.
    eexists _, _, _, _; repeat split; try eassumption.
    symmetry. exact (key (ESum true _ _) (c6a_otval_rigid Σ _ H) Hq').
  - left. exists b, v1, v2. auto.
Qed.

Ltac c6a_cases t :=
  destruct t as [(?&?&?&?&?&?) | [(?&?) | [(?&?&?) | [(?&?&?&?&?&?) | [(?&?&?&?&?) | [(?&?&?&?&?&?) | [(?&?&?&?&?) | [(?&?&?) | (?&?&?&?&?&?&?&?&?)]]]]]]]];
  subst; simpl in *; try discriminate.

Ltac c6a_fin := first [ (left; eauto 12; fail) | (right; eauto 12; fail) ].

Lemma cf_bool Σ Γ e l T :
  gctx_typing Σ → wval e → typing Σ Γ e l T → pared_equiv Σ T (EBool false) →
  (∃ b, e = ELit b) ∨ (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2).
Proof.
  intros HΣ Hw Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ Hw Hty Hq I); c6a_fin.
Qed.

Lemma cf_obool Σ Γ e l T :
  gctx_typing Σ → wval e → typing Σ Γ e l T → pared_equiv Σ T (EBool true) →
  (∃ b, e = EBoxedLit b) ∨ (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2).
Proof.
  intros HΣ Hw Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ Hw Hty Hq I); c6a_fin.
Qed.

Lemma cf_pi Σ Γ e l T l2 τ2 τ1 :
  gctx_typing Σ → wval e → typing Σ Γ e l T → pared_equiv Σ T (EPi l2 τ2 τ1) →
  (∃ l' τ e0, e = EAbs l' τ e0) ∨ (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2).
Proof.
  intros HΣ Hw Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ Hw Hty Hq I); c6a_fin.
Qed.

Lemma cf_prod Σ Γ e l T τ1 τ2 :
  gctx_typing Σ → wval e → typing Σ Γ e l T → pared_equiv Σ T (EProd τ1 τ2) →
  (∃ v1 v2, e = EPair v1 v2 ∧ wval v1 ∧ wval v2) ∨
  (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2).
Proof.
  intros HΣ Hw Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ Hw Hty Hq I); c6a_fin.
Qed.

Lemma cf_sum Σ Γ e l T τ1 τ2 :
  gctx_typing Σ → wval e → typing Σ Γ e l T → pared_equiv Σ T (ESum false τ1 τ2) →
  (∃ b τ v, e = EInj false b τ v ∧ wval v) ∨
  (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2).
Proof.
  intros HΣ Hw Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ Hw Hty Hq I); c6a_fin.
Qed.

Lemma cf_adt Σ Γ e l T X τ :
  gctx_typing Σ → Σ !! X = Some (DADT τ) → wval e → typing Σ Γ e l T → pared_equiv Σ T (EGVar X) →
  (∃ X' v, e = EFold X' v ∧ wval v) ∨
  (∃ b v1 v2, e = EIte true (EBoxedLit b) v1 v2 ∧ wval v1 ∧ wval v2).
Proof.
  intros HΣ HX Hw Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ Hw Hty Hq (ex_intro _ τ HX)); c6a_fin.
Qed.

Lemma cf_osum Σ Γ e l T τ1 τ2 :
  gctx_typing Σ → val e → typing Σ Γ e l T → pared_equiv Σ T (ESum true τ1 τ2) →
  ∃ b ω1 ω2 v, e = EBoxedInj b (ESum true ω1 ω2) v ∧ oval v ∧
    ovalty v (if b then ω1 else ω2) ∧ otval ω1 ∧ otval ω2.
Proof.
  intros HΣ Hv Hty Hq.
  c6a_cases (c6a_cls _ _ _ _ _ _ HΣ (val_wval _ Hv) Hty Hq I).
  - inversion Hv.
  - match goal with H : ovalty (EBoxedInj _ _ _) _ |- _ => inversion H; subst end.
    match goal with H : otval (ESum true _ _) |- _ => inversion H; subst end.
    eexists _, _, _, _; repeat split; eauto.
Qed.

Lemma cf_oval Σ Γ e l T ω :
  gctx_typing Σ → otval ω → val e → typing Σ Γ e l T → pared_equiv Σ T ω → oval e.
Proof.
  intros HΣ Hω. revert Γ e l T.
  induction Hω as [ | | ω1 ω2 H1 IH1 H2 IH2 | ω1 ω2 H1 IH1 H2 IH2 ]; intros Γ e l T Hv Hty Hq.
  - c6a_cases (c6a_cls _ _ _ _ _ _ HΣ (val_wval _ Hv) Hty Hq I); try (inversion Hv; fail).
    constructor.
  - c6a_cases (c6a_cls _ _ _ _ _ _ HΣ (val_wval _ Hv) Hty Hq I); try (inversion Hv; fail).
    constructor.
  - c6a_cases (c6a_cls _ _ _ _ _ _ HΣ (val_wval _ Hv) Hty Hq I); try (inversion Hv; fail).
    inversion Hv; subst.
    destruct (gen_pair _ _ _ _ _ _ HΣ Hty) as (l1&l2&τ1&τ2&Ht1&Ht2&_&Hq').
    destruct (equiv_prod_inv _ _ _ _ _ (c6a_equiv_ty _ _ _ _ _ _ _ HΣ Hty Hq' Hq)) as [E1 E2].
    constructor; [eapply IH1|eapply IH2]; eauto.
  - c6a_cases (c6a_cls _ _ _ _ _ _ HΣ (val_wval _ Hv) Hty Hq I); try (inversion Hv; fail).
    inversion Hv; subst. constructor; auto.
Qed.

Lemma cf_woval Σ e l T :
  gctx_typing Σ → wval e → typing Σ ∅ e l T → ok_type Σ T → woval e.
Proof.
  intros HΣ Hw. revert l T.
  induction Hw as [ | b | v1 v2 Hw1 IH1 Hw2 IH2 | l0 τ e0 | b τ v Hw IH | X v Hw IH | b | b ω v Hω Hov | b v1 v2 Hw1 IH1 Hw2 IH2 ];
    intros l T Hty Hok.
  - constructor.
  - exfalso. pose proof (gen_lit _ _ _ _ _ HΣ Hty) as Hq.
    assert (Hlc := c6a_lcn_ty _ _ _ _ _ HΣ Hty).
    eapply (c6a_ok_bad Σ (EBool false)); [|exact I|exact I].
    eapply c6a_ok_equiv; eauto. apply equiv_sym; auto.
  - destruct (gen_pair _ _ _ _ _ _ HΣ Hty) as (l1&l2&τ1&τ2&Ht1&Ht2&_&Hq).
    assert (Hlc := c6a_lcn_ty _ _ _ _ _ HΣ Hty).
    destruct (c6a_ok_prod _ _ _ (c6a_ok_equiv _ _ _ HΣ Hlc Hok (equiv_sym _ _ _ Hq))) as [O1 O2].
    constructor; [eapply IH1|eapply IH2]; eauto.
  - exfalso. destruct (gen_abs _ _ _ _ _ _ _ HΣ Hty) as (l1&τ1&κ&L&_&_&Hq&_).
    assert (Hlc := c6a_lcn_ty _ _ _ _ _ HΣ Hty).
    eapply (c6a_ok_bad Σ (EPi l0 τ τ1)); [|exact I|exact I].
    eapply c6a_ok_equiv; eauto. apply equiv_sym; auto.
  - exfalso. destruct (gen_inj _ _ _ _ _ _ _ HΣ Hty) as (l1&τ1&τ2&κ&->&_&_&_&Hq).
    assert (Hlc := c6a_lcn_ty _ _ _ _ _ HΣ Hty).
    eapply (c6a_ok_bad Σ (ESum false τ1 τ2)); [|exact I|exact I].
    eapply c6a_ok_equiv; eauto. apply equiv_sym; auto.
  - exfalso. destruct (gen_fold _ _ _ _ _ _ HΣ Hty) as (l1&τ&HX&_&_&Hq).
    assert (Hlc := c6a_lcn_ty _ _ _ _ _ HΣ Hty).
    eapply (c6a_ok_bad Σ (EGVar X)); [|exact (ex_intro _ τ HX)|exact I].
    eapply c6a_ok_equiv; eauto. apply equiv_sym; auto.
  - constructor.
  - constructor; auto.
  - destruct (gen_oif _ _ _ _ _ _ _ HΣ Hty) as (l1&l2&τ&κ&_&Ht1&Ht2&_&_&Hq).
    assert (Hlc := c6a_lcn_ty _ _ _ _ _ HΣ Hty).
    assert (Hokτ := c6a_ok_equiv _ _ _ HΣ Hlc Hok (equiv_sym _ _ _ Hq)).
    constructor; [eapply IH1|eapply IH2]; eauto.
Qed.

(* ===== chunk C6b ===== *)


Scheme c6b_typing_ind := Induction for typing Sort Prop
  with c6b_kinding_ind := Induction for kinding Sort Prop.
Combined Scheme c6b_mind from c6b_typing_ind, c6b_kinding_ind.

Lemma c6b_join_false (l1 l2 : bool) : l1 ⊔ l2 = false → l1 = false ∧ l2 = false.
Proof. destruct l1, l2; simpl; intros H; first [discriminate | done]. Qed.

Lemma c6b_kpub : ¬ KPublic ⊑ KObliv.
Proof. intros H. unfold sqsubseteq, kind_le in H. simpl in H. discriminate. Qed.

Lemma c6b_kmix : ¬ KMixed ⊑ KObliv.
Proof. intros H. unfold sqsubseteq, kind_le in H. simpl in H. discriminate. Qed.

Lemma c6b_ksum κ : ¬ (κ ⊔ KPublic) ⊑ KObliv.
Proof. intros H. destruct κ; unfold sqsubseteq, kind_le in H; simpl in H; discriminate. Qed.

Ltac c6b_ctx f := eexists; eapply (SCtx _ f); [ econstructor; eauto | eassumption ].
Ltac c6b_oif f := eexists; apply (SOIf _ _ _ _ f); [ econstructor; eauto | assumption | assumption ].

Lemma progress_main Σ :
  gctx_typing Σ →
  (∀ Γ e l T, typing Σ Γ e l T → Γ = ∅ →
     (wval e ∧ (l = false → val e)) ∨ ∃ e', step Σ e e') ∧
  (∀ Γ τ κ, kinding Σ Γ τ κ → Γ = ∅ → κ ⊑ KObliv →
     otval τ ∨ ∃ τ', step Σ τ τ').
Proof.
  intros HΣ.
  apply (c6b_mind Σ
    (fun Γ e l T _ => Γ = ∅ → (wval e ∧ (l = false → val e)) ∨ ∃ e', step Σ e e')
    (fun Γ τ κ _ => Γ = ∅ → κ ⊑ KObliv → otval τ ∨ ∃ τ', step Σ τ τ')).
  - (* TFVar *)
    intros Γ x l τ κ H Hk IHk HΓ. subst. rewrite lookup_empty in H. discriminate.
  - (* TUnit *)
    intros. left. split; [constructor | intros _; constructor].
  - (* TLit *)
    intros. left. split; [constructor | intros _; constructor].
  - (* TFun *)
    intros Γ x l τ e H HΓ. right. eexists. eapply SFun. exact H.
  - (* TAbs *)
    intros. left. split; [constructor | intros _; constructor].
  - (* TLet *)
    intros Γ l1 l2 l e1 e2 τ1 τ2 L H1 IH1 H2 IH2 Hl HΓ.
    right. destruct (IH1 HΓ) as [[W1 V1]|[e1' S1]].
    + eexists. apply SLet. exact W1.
    + c6b_ctx (fun x => ELet x e2).
  - (* TApp *)
    intros Γ l1 l2 e1 e2 τ1 τ2 H1 IH1 H2 IH2 HΓ.
    right. destruct (IH2 HΓ) as [[W2 V2]|[e2' S2]].
    + destruct (IH1 HΓ) as [[W1 V1]|[e1' S1]].
      * destruct (cf_pi _ _ _ _ _ _ _ _ HΣ W1 H1 (QRRefl _ _)) as
          [(l' & τ & e0 & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
        -- eexists. apply SApp. exact W2.
        -- c6b_oif (fun x => EApp x e2).
      * c6b_ctx (fun x => EApp x e2).
    + c6b_ctx (fun x => EApp e1 x).
  - (* TPair *)
    intros Γ l1 l2 l e1 e2 τ1 τ2 H1 IH1 H2 IH2 Hl HΓ.
    destruct (IH1 HΓ) as [[W1 V1]|[e1' S1]].
    + destruct (IH2 HΓ) as [[W2 V2]|[e2' S2]].
      * left. split; [constructor; assumption|].
        intros Hl'. subst l. apply c6b_join_false in Hl' as [h1 h2].
        constructor; auto.
      * right. c6b_ctx (fun x => EPair e1 x).
    + right. c6b_ctx (fun x => EPair x e2).
  - (* TProj *)
    intros Γ l b e τ1 τ2 H IH HΓ.
    right. destruct (IH HΓ) as [[W V]|[e' S]].
    + destruct (cf_prod _ _ _ _ _ _ _ HΣ W H (QRRefl _ _)) as
        [(v1 & v2 & -> & Wv1 & Wv2)|(b' & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SProj; assumption.
      * c6b_oif (fun x => EProj b x).
    + c6b_ctx (fun x => EProj b x).
  - (* TInj *)
    intros Γ l b e τ1 τ2 κ H IH Hk IHk HΓ.
    destruct (IH HΓ) as [[W V]|[e' S]].
    + left. split; [constructor; assumption|].
      intros Hl. constructor. auto.
    + right. c6b_ctx (fun x => EInj false b (ESum false τ1 τ2) x).
  - (* TIf *)
    intros Γ l1 l2 l e0 e1 e2 τ κ H0 IH0 H1 IH1 H2 IH2 Hk IHk Hl HΓ.
    right. destruct (IH0 HΓ) as [[W V]|[e' S]].
    + destruct (cf_bool _ _ _ _ _ HΣ W H0 (QRRefl _ _)) as
        [(b & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SIf.
      * c6b_oif (fun x => EIte false x e1 e2).
    + c6b_ctx (fun x => EIte false x e1 e2).
  - (* TIfNoDep *)
    intros Γ l0 l1 l2 l e0 e1 e2 τ H0 IH0 H1 IH1 H2 IH2 Hl HΓ.
    right. destruct (IH0 HΓ) as [[W V]|[e' S]].
    + destruct (cf_bool _ _ _ _ _ HΣ W H0 (QRRefl _ _)) as
        [(b & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SIf.
      * c6b_oif (fun x => EIte false x e1 e2).
    + c6b_ctx (fun x => EIte false x e1 e2).
  - (* TCase *)
    intros Γ l1 l2 l e0 e1 e2 τ1 τ2 τ κ L1 L2 H0 IH0 H1 IH1 H2 IH2 Hk IHk Hl HΓ.
    right. destruct (IH0 HΓ) as [[W V]|[e' S]].
    + destruct (cf_sum _ _ _ _ _ _ _ HΣ W H0 (QRRefl _ _)) as
        [(b & τ' & v & -> & Wv)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SCase. exact Wv.
      * c6b_oif (fun x => ECase false x e1 e2).
    + c6b_ctx (fun x => ECase false x e1 e2).
  - (* TCaseNoDep *)
    intros Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ κ L1 L2 H0 IH0 H1 IH1 H2 IH2 Hk IHk Hl HΓ.
    right. destruct (IH0 HΓ) as [[W V]|[e' S]].
    + destruct (cf_sum _ _ _ _ _ _ _ HΣ W H0 (QRRefl _ _)) as
        [(b & τ' & v & -> & Wv)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SCase. exact Wv.
      * c6b_oif (fun x => ECase false x e1 e2).
    + c6b_ctx (fun x => ECase false x e1 e2).
  - (* TFold *)
    intros Γ l X e τ Hs H IH HΓ.
    destruct (IH HΓ) as [[W V]|[e' S]].
    + left. split; [constructor; assumption|].
      intros Hl. constructor. auto.
    + right. c6b_ctx (fun x => EFold X x).
  - (* TUnfold *)
    intros Γ l X e τ Hs H IH HΓ.
    right. destruct (IH HΓ) as [[W V]|[e' S]].
    + destruct (cf_adt _ _ _ _ _ _ _ HΣ Hs W H (QRRefl _ _)) as
        [(X' & v & -> & Wv)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SUnfold. exact Wv.
      * c6b_oif (fun x => EUnfold X x).
    + c6b_ctx (fun x => EUnfold X x).
  - (* TSec *)
    intros Γ l e H IH HΓ.
    right. destruct (IH HΓ) as [[W V]|[e' S]].
    + destruct (cf_bool _ _ _ _ _ HΣ W H (QRRefl _ _)) as
        [(b & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SSec.
      * c6b_oif (fun x => ESec x).
    + c6b_ctx (fun x => ESec x).
  - (* TMux *)
    intros Γ e0 e1 e2 τ H0 IH0 H1 IH1 H2 IH2 Hk IHk HΓ.
    right. destruct (IH0 HΓ) as [[W0 V0]|[e0' S0]].
    + destruct (IH1 HΓ) as [[W1 V1]|[e1' S1]].
      * destruct (IH2 HΓ) as [[W2 V2]|[e2' S2]].
        -- specialize (V0 eq_refl).
           destruct (cf_obool _ _ _ _ _ HΣ W0 H0 (QRRefl _ _)) as
             [(b & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
           ++ eexists. apply SMux; assumption.
           ++ exfalso. eapply val_not_oif; [exact V0|reflexivity].
        -- c6b_ctx (fun x => EMux e0 e1 x).
      * c6b_ctx (fun x => EMux e0 x e2).
    + c6b_ctx (fun x => EMux x e1 e2).
  - (* TOInj *)
    intros Γ b e τ1 τ2 H IH Hk IHk HΓ.
    right. destruct (IHk HΓ (kle_refl _)) as [Ho|[τ' S]].
    + inversion Ho as [| | |ω1 ω2 O1 O2].
      destruct (IH HΓ) as [[W V]|[e' S]].
      * specialize (V eq_refl).
        assert (Hoe : oval e).
        { eapply (cf_oval _ _ _ _ _ (if b then τ1 else τ2)); [exact HΣ| |exact V|exact H|apply QRRefl].
          destruct b; assumption. }
        eexists. apply SOInj; assumption.
      * c6b_ctx (fun x => EInj true b (ESum true τ1 τ2) x).
    + c6b_ctx (fun x => EInj true b x e).
  - (* TOIf *)
    intros Γ l1 l2 e0 e1 e2 τ κ H0 IH0 H1 IH1 H2 IH2 Hk IHk HΓ.
    destruct (IH0 HΓ) as [[W0 V0]|[e0' S0]].
    + specialize (V0 eq_refl).
      destruct (cf_obool _ _ _ _ _ HΣ W0 H0 (QRRefl _ _)) as
        [(b & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * destruct (IH1 HΓ) as [[W1 V1]|[e1' S1]].
        -- destruct (IH2 HΓ) as [[W2 V2]|[e2' S2]].
           ++ left. split; [constructor; assumption|]. intros. discriminate.
           ++ right. c6b_ctx (fun x => EIte true (EBoxedLit b) e1 x).
        -- right. c6b_ctx (fun x => EIte true (EBoxedLit b) x e2).
      * exfalso. eapply val_not_oif; [exact V0|reflexivity].
    + right. c6b_ctx (fun x => EIte true x e1 e2).
  - (* TOCase *)
    intros Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ L1 L2 H0 IH0 H1 IH1 H2 IH2 Hk IHk HΓ.
    right. destruct (IH0 HΓ) as [[W0 V0]|[e0' S0]].
    + specialize (V0 eq_refl).
      destruct (cf_osum _ _ _ _ _ _ _ HΣ V0 H0 (QRRefl _ _)) as
        (b & ω1 & ω2 & v & -> & Hv & Hvt & O1 & O2).
      destruct b; simpl in Hvt.
      * destruct (otval_default _ O2) as [v2 Hv2].
        eexists. eapply SOCase; eassumption.
      * destruct (otval_default _ O1) as [v1 Hv1].
        eexists. eapply SOCase; eassumption.
    + c6b_ctx (fun x => ECase true x e1 e2).
  - (* TTape *)
    intros Γ l e τ H IH Hk IHk HΓ. subst Γ.
    right. destruct (IH eq_refl) as [[W V]|[e' S]].
    + assert (Hw : woval e).
      { eapply (cf_woval _ _ _ _ HΣ W H). exists τ, KObliv.
        split; [apply rtc_refl | split; [exact Hk | apply kle_refl]]. }
      destruct Hw.
      * eexists. apply STapeUnitV.
      * eexists. apply STapeBoxedLit.
      * eexists. apply STapePair; assumption.
      * eexists. apply STapeBoxedInj; assumption.
      * eexists. apply STapeOIf; assumption.
    + c6b_ctx (fun x => ETape x).
  - (* TBoxedLit *)
    intros. left. split; [constructor | intros _; constructor].
  - (* TBoxedInj *)
    intros Γ b v ω H HΓ.
    destruct (ovalty_inv _ _ H) as [Hov Hot].
    inversion Hov as [| | |b0 ω0 v0 Ho0 Hv0]. subst.
    left. split; [constructor; assumption | intros _; constructor; assumption].
  - (* TConv *)
    intros Γ l l' e τ τ' κ H IH Heq Hk IHk Hle HΓ.
    destruct (IH HΓ) as [[W V]|[e' S]].
    + left. split; [exact W|]. intros Hl. subst l. apply V. apply lle_bot_eq. exact Hle.
    + right. eauto.
  (* Kinding *)
  - (* KADT *)
    intros Γ X τ H HΓ Hle. exfalso. eapply c6b_kpub; eassumption.
  - (* KUnit *)
    intros. left. constructor.
  - (* KBool *)
    intros Γ l HΓ Hle. destruct l; simpl in Hle.
    + left. constructor.
    + exfalso. eapply c6b_kpub; eassumption.
  - (* KPi *)
    intros Γ l τ1 τ2 κ1 κ2 L H2 IH2 H1 IH1 HΓ Hle. exfalso. eapply c6b_kmix; eassumption.
  - (* KProd *)
    intros Γ τ1 τ2 κ H1 IH1 H2 IH2 HΓ Hle.
    destruct (IH1 HΓ Hle) as [O1|[τ1' S1]].
    + destruct (IH2 HΓ Hle) as [O2|[τ2' S2]].
      * left. constructor; assumption.
      * right. c6b_ctx (fun x => EProd τ1 x).
    + right. c6b_ctx (fun x => EProd x τ2).
  - (* KSum *)
    intros Γ τ1 τ2 κ H1 IH1 H2 IH2 HΓ Hle. exfalso. eapply c6b_ksum; eassumption.
  - (* KOSum *)
    intros Γ τ1 τ2 H1 IH1 H2 IH2 HΓ Hle.
    destruct (IH1 HΓ Hle) as [O1|[τ1' S1]].
    + destruct (IH2 HΓ Hle) as [O2|[τ2' S2]].
      * left. constructor; assumption.
      * right. c6b_ctx (fun x => ESum true τ1 x).
    + right. c6b_ctx (fun x => ESum true x τ2).
  - (* KOADT *)
    intros Γ e' e τ X Hs H IH HΓ Hle.
    right. destruct (IH HΓ) as [[W V]|[e'' S]].
    + eexists. eapply SOADT; eassumption.
    + c6b_ctx (fun x => EApp (EGVar X) x).
  - (* KIf *)
    intros Γ e0 τ1 τ2 H0 IH0 H1 IH1 H2 IH2 HΓ Hle.
    right. destruct (IH0 HΓ) as [[W V]|[e' S]].
    + destruct (cf_bool _ _ _ _ _ HΣ W H0 (QRRefl _ _)) as
        [(b & ->)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SIf.
      * c6b_oif (fun x => EIte false x τ1 τ2).
    + c6b_ctx (fun x => EIte false x τ1 τ2).
  - (* KCase *)
    intros Γ e0 τ1 τ2 τ1' τ2' L1 L2 H0 IH0 H1 IH1 H2 IH2 HΓ Hle.
    right. destruct (IH0 HΓ) as [[W V]|[e' S]].
    + destruct (cf_sum _ _ _ _ _ _ _ HΣ W H0 (QRRefl _ _)) as
        [(b & τ' & v & -> & Wv)|(b & v1 & v2 & -> & Wv1 & Wv2)].
      * eexists. apply SCase. exact Wv.
      * c6b_oif (fun x => ECase false x τ1 τ2).
    + c6b_ctx (fun x => ECase false x τ1 τ2).
  - (* KLet *)
    intros Γ e τ τ' L H IH Hk IHk HΓ Hle.
    right. destruct (IH HΓ) as [[W V]|[e' S]].
    + eexists. apply SLet. exact W.
    + c6b_ctx (fun x => ELet x τ).
  - (* KSub *)
    intros Γ τ κ κ' H IH Hle' HΓ Hle.
    apply IH; [exact HΓ|]. eapply kle_trans; eassumption.
Qed.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Definition stuck (Σ : gctx) (e : expr) : Prop :=
  nf (@step Σ) e /\ ¬val e.

Theorem soundness e Σ τ e' :
  Σ; e ▷ τ ->
  Σ ⊨ e -->* e' ->
  ¬(stuck Σ e').
Proof.
  intros [HΣ Hty] Hst [Hnf Hnv].
  pose proof (rtc_step_preservation Σ ∅ e e' false τ HΣ Hty Hst) as Hty'.
  destruct ((proj1 (progress_main Σ HΣ)) _ _ _ _ Hty' eq_refl) as [[Hw Hv]|[e'' Hs]].
  - apply Hnv, Hv. reflexivity.
  - eapply Hnf; eauto.
Qed.
