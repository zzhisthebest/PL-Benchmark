Require Import Syntax Algo.
From Stdlib Require Import List Arith Lia.

Ltac inv H := inversion H; subst; clear H.

Lemma Typ_eq_dec : forall (A B : Typ), {A = B} + {A <> B}.
Proof. decide equality; apply Nat.eq_dec. Qed.

Lemma Env_eq_dec : forall (Γ Δ : Env), {Γ = Δ} + {Γ <> Δ}.
Proof. decide equality; apply Typ_eq_dec. Qed.

(* ---------- finite enumerations ---------- *)

Definition Fin {Y : Type} (P : Y -> Prop) : Type := {l : list Y | forall y, P y <-> In y l}.

Lemma fin_ext {Y} (P Q : Y -> Prop) : (forall y, Q y <-> P y) -> Fin P -> Fin Q.
Proof. intros H [l Hl]; exists l; intro y; rewrite H; apply Hl. Qed.

Lemma fin_none {Y} (P : Y -> Prop) : (forall y, ~ P y) -> Fin P.
Proof. intros H; exists nil; intro y; split; [apply H | intros []]. Qed.

Lemma fin_one {Y} (a : Y) : Fin (fun y => a = y).
Proof. exists (a :: nil); intro y; simpl; split; [auto | intros [<-|[]]; auto]. Qed.

Lemma fin_or {Y} (P Q : Y -> Prop) : Fin P -> Fin Q -> Fin (fun y => P y \/ Q y).
Proof.
  intros [l1 H1] [l2 H2]; exists (l1 ++ l2); intro y; rewrite H1, H2, in_app_iff; tauto.
Qed.

Lemma fin_bind {X Y} (P : X -> Prop) (Q : X -> Y -> Prop) :
  Fin P -> (forall x, P x -> Fin (Q x)) -> Fin (fun y => exists x, P x /\ Q x y).
Proof.
  intros [l Hl] F.
  assert (G : forall l0, (forall x, In x l0 -> P x) ->
            {l' | forall y, (exists x, In x l0 /\ Q x y) <-> In y l'}).
  { induction l0 as [|a l0 IH]; intros Hin.
    - exists nil; simpl; intro y; split; [intros [x [[] _]] | intros []].
    - destruct (F a (Hin a (or_introl eq_refl))) as [la Ha].
      destruct IH as [l' Hl']; [intros; apply Hin; simpl; auto|].
      exists (la ++ l'); intro y; rewrite in_app_iff, <- Ha, <- Hl'; simpl.
      split.
      + intros [x [[<-|Hx] Hq]]; [left; auto | right; eauto].
      + intros [Hq|[x [Hx Hq]]]; eauto. }
  destruct (G l) as [l' Hl']; [intros; apply Hl; auto|].
  exists l'; intro y; rewrite <- Hl'; split; intros [x [Hx Hq]]; exists x; split; auto;
    apply Hl; auto.
Qed.

Lemma fin_guard (C : Prop) {Y} (P : Y -> Prop) :
  {C} + {~ C} -> (C -> Fin P) -> Fin (fun y => C /\ P y).
Proof.
  intros [c|c] F.
  - destruct (F c) as [l Hl]; exists l; intro y; rewrite <- Hl; tauto.
  - exists nil; intro y; simpl; tauto.
Qed.

Lemma fin_exists_dec {Y} (P : Y -> Prop) : Fin P -> {exists y, P y} + {~ exists y, P y}.
Proof.
  intros [[|a l] Hl].
  - right; intros [y Hy]; apply Hl in Hy; destruct Hy.
  - left; exists a; apply Hl; simpl; auto.
Qed.

Lemma fin_opt {Y} (o : option Y) : Fin (fun y => o = Some y).
Proof.
  destruct o as [a|].
  - eapply fin_ext; [|apply (fin_one a)]; intro y; split; congruence.
  - apply fin_none; congruence.
Qed.

(* ---------- shifting ---------- *)

Fixpoint unshift (T : Typ) (k : nat) : option Typ :=
  match T with
  | Int => Some Int
  | TVar X => if X =? k then None else if X <? k then Some (TVar X) else Some (TVar (pred X))
  | Arr A B => match unshift A k with
               | Some A' => match unshift B k with Some B' => Some (Arr A' B') | None => None end
               | None => None
               end
  | All A => match unshift A (S k) with Some A' => Some (All A') | None => None end
  end.

Lemma unshift_shift : forall A k, unshift (ty_shift A k) k = Some A.
Proof.
  induction A; intros k; simpl; auto.
  - unfold punchIn. destruct (Nat.leb_spec k n).
    + destruct (Nat.eqb_spec (S n) k); [lia|]. destruct (Nat.ltb_spec (S n) k); [lia|]. auto.
    + destruct (Nat.eqb_spec n k); [lia|]. destruct (Nat.ltb_spec n k); [|lia]. auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
Qed.

Lemma unshift_some : forall T k A, unshift T k = Some A -> ty_shift A k = T.
Proof.
  induction T; intros k A H; simpl in H.
  - inv H; auto.
  - destruct (Nat.eqb_spec n k); [discriminate|].
    destruct (Nat.ltb_spec n k); inv H; simpl; unfold punchIn.
    + destruct (Nat.leb_spec k n); [lia|]; auto.
    + destruct (Nat.leb_spec k (pred n)); [|lia]. f_equal; lia.
  - destruct (unshift T1 k) eqn:E1; [|discriminate].
    destruct (unshift T2 k) eqn:E2; [|discriminate].
    inv H; simpl; rewrite (IHT1 _ _ E1), (IHT2 _ _ E2); auto.
  - destruct (unshift T (S k)) eqn:E; [|discriminate]. inv H; simpl; rewrite (IHT _ _ E); auto.
Qed.

Lemma unshift_iff : forall T k A, unshift T k = Some A <-> ty_shift A k = T.
Proof. split; [apply unshift_some | intros <-; apply unshift_shift]. Qed.

(* ---------- basic deciders ---------- *)

Lemma lookupTy_dec : forall Γ x, {lookupTy Γ x} + {~ lookupTy Γ x}.
Proof.
  induction Γ; intros x.
  - right; intro H; inv H.
  - destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [right; intro H; inv H|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [left; constructor|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [right; intro H; inv H|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
Qed.

Lemma lookupEx_dec : forall Γ x, {lookupEx Γ x} + {~ lookupEx Γ x}.
Proof.
  induction Γ; intros x.
  - right; intro H; inv H.
  - destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [left; constructor|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [right; intro H; inv H|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [right; intro H; inv H|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
Qed.

Lemma lookupExTy'_dec : forall Γ x, {lookupExTy' Γ x} + {~ lookupExTy' Γ x}.
Proof.
  induction Γ; intros x.
  - right; intro H; inv H.
  - destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [right; intro H; inv H|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [right; intro H; inv H|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct x; [left; constructor|].
    destruct (IHΓ x); [left; constructor; auto | right; intro H; inv H; auto].
  - right; intro H; inv H.
Qed.

Fixpoint lookupExTy_f (Γ : Env) (x : nat) : option Typ :=
  match Γ with
  | ExTyCons Γ A =>
      match x with
      | 0 => Some (ty_shift A 0)
      | S x => match lookupExTy_f Γ x with Some A => Some (ty_shift A 0) | None => None end
      end
  | TyCons Γ | ExCons Γ =>
      match x with
      | 0 => None
      | S x => match lookupExTy_f Γ x with Some A => Some (ty_shift A 0) | None => None end
      end
  | TmCons Γ _ => lookupExTy_f Γ x
  | _ => None
  end.

Lemma lookupExTy_f_iff : forall Γ x A, lookupExTy Γ x A <-> lookupExTy_f Γ x = Some A.
Proof.
  split.
  - induction 1; simpl; try rewrite IHlookupExTy; auto.
  - revert x A; induction Γ; intros x A H; destruct x; simpl in H; try discriminate;
      try (destruct (lookupExTy_f Γ x) eqn:E; inv H; constructor; auto; fail);
      try (constructor; auto; fail).
    inv H; constructor.
Qed.

Lemma lookupExTy_dec : forall Γ x A, {lookupExTy Γ x A} + {~ lookupExTy Γ x A}.
Proof.
  intros. destruct (lookupExTy_f Γ x) as [B|] eqn:E.
  - destruct (Typ_eq_dec A B) as [->|n].
    + left; apply lookupExTy_f_iff; auto.
    + right; rewrite lookupExTy_f_iff, E; congruence.
  - right; rewrite lookupExTy_f_iff, E; congruence.
Qed.

Fixpoint lookupTm_f (Γ : Env) (x : nat) : option Typ :=
  match Γ with
  | TmCons Γ A => match x with 0 => Some A | S x => lookupTm_f Γ x end
  | TyCons Γ | ExCons Γ | ExTyCons Γ _ =>
      match lookupTm_f Γ x with Some A => Some (ty_shift A 0) | None => None end
  | _ => None
  end.

Lemma lookupTm_f_iff : forall Γ x A, lookupTm Γ x A <-> lookupTm_f Γ x = Some A.
Proof.
  split.
  - induction 1; simpl; try rewrite IHlookupTm; auto.
  - revert x A; induction Γ; intros x A H; destruct x; simpl in H; try discriminate;
      try (destruct (lookupTm_f Γ _) eqn:E; inv H; constructor; auto; fail);
      try (constructor; auto; fail).
    inv H; constructor.
Qed.

Lemma RegularTyp_dec : forall A Γ, {RegularTyp Γ A} + {~ RegularTyp Γ A}.
Proof.
  induction A; intros Γ.
  - left; constructor.
  - destruct (lookupTy_dec Γ n); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct (IHA1 Γ); [|right; intro H; inv H; auto].
    destruct (IHA2 Γ); [left; constructor; auto|right; intro H; inv H; auto].
  - destruct (IHA (TyCons Γ)); [left; constructor; auto | right; intro H; inv H; auto].
Qed.

Lemma TRegular_dec : forall Γ, {TRegular Γ} + {~ TRegular Γ}.
Proof.
  induction Γ.
  - left; constructor.
  - destruct IHΓ; [|right; intro H; inv H; auto].
    destruct (RegularTyp_dec t Γ); [left; constructor; auto|right; intro H; inv H; auto].
  - destruct IHΓ; [left; constructor; auto|right; intro H; inv H; auto].
  - destruct IHΓ; [left; constructor; auto|right; intro H; inv H; auto].
  - destruct IHΓ; [|right; intro H; inv H; auto].
    destruct (RegularTyp_dec t Γ); [left; constructor; auto|right; intro H; inv H; auto].
  - right; intro H; inv H.
Qed.

Lemma SRegular_dec : forall Γ, {SRegular Γ} + {~ SRegular Γ}.
Proof.
  induction Γ.
  - right; intro H; inv H.
  - right; intro H; inv H.
  - destruct IHΓ; [left; constructor; auto|right; intro H; inv H; auto].
  - destruct IHΓ; [left; constructor; auto|right; intro H; inv H; auto].
  - destruct IHΓ; [|right; intro H; inv H; auto].
    destruct (RegularTyp_dec t Γ); [left; constructor; auto|right; intro H; inv H; auto].
  - destruct (TRegular_dec Γ); [left; constructor; auto|right; intro H; inv H; auto].
Qed.

Fixpoint substEnv_l (A : Typ) (x : nat) (Δ : Env) {struct Δ} : list Env :=
  match unshift A 0 with
  | None => nil
  | Some A0 =>
    match Δ with
    | ExCons Γ =>
        match x with
        | 0 => if RegularTyp_dec A0 Γ then if SRegular_dec Γ then ExTyCons Γ A0 :: nil else nil else nil
        | S k => map ExCons (substEnv_l A0 k Γ)
        end
    | TyCons Γ => match x with 0 => nil | S k => map TyCons (substEnv_l A0 k Γ) end
    | ExTyCons Γ B =>
        match x with
        | 0 => nil
        | S k => if RegularTyp_dec B Γ then map (fun Γ' => ExTyCons Γ' B) (substEnv_l A0 k Γ) else nil
        end
    | _ => nil
    end
  end.

Lemma substEnv_l_iff : forall A x Δ Ψ, substEnv A x Δ Ψ <-> In Ψ (substEnv_l A x Δ).
Proof.
  split.
  - induction 1; subst; simpl; rewrite unshift_shift.
    + destruct (RegularTyp_dec A Γ); [|contradiction].
      destruct (SRegular_dec Γ); [simpl; auto|contradiction].
    + apply in_map; auto.
    + apply in_map; auto.
    + destruct (RegularTyp_dec B Γ); [|contradiction]. apply in_map_iff; eauto.
  - revert A x Ψ; induction Δ; intros A x Ψ H; simpl in H;
      destruct (unshift A 0) eqn:E; try contradiction;
      apply unshift_some in E; subst; destruct x; try contradiction.
    + destruct (RegularTyp_dec t Δ); [|contradiction].
      destruct (SRegular_dec Δ); [|contradiction].
      destruct H as [<-|[]]; constructor; auto.
    + apply in_map_iff in H; destruct H as [Γ' [<- H]]; econstructor; eauto.
    + apply in_map_iff in H; destruct H as [Γ' [<- H]]; econstructor; eauto.
    + destruct (RegularTyp_dec t Δ); [|contradiction].
      apply in_map_iff in H; destruct H as [Γ' [<- H]]; econstructor; eauto.
Qed.

(* ---------- subtyping ---------- *)

Fixpoint tysize (A : Typ) : nat :=
  match A with
  | Int => 1
  | TVar _ => 1
  | Arr A B => S (tysize A + tysize B)
  | All A => S (tysize A)
  end.

Fixpoint sub_f (n : nat) (Δ : Env) (A : Typ) (p : Polar) (B : Typ) {struct n} : list Env :=
  match n with
  | 0 => nil
  | S n =>
    (match A with
     | Int => match B with Int => if SRegular_dec Δ then Δ :: nil else nil | _ => nil end
     | TVar x => match B with
                 | TVar y =>
                   if Nat.eq_dec x y then
                     if SRegular_dec Δ then if lookupTy_dec Δ x then Δ :: nil else nil else nil
                   else nil
                 | _ => nil end
     | _ => nil
     end) ++
    (match A with TVar x => match p with Pos => substEnv_l B x Δ | Neg => nil end | _ => nil end) ++
    (match B with TVar x => match p with Neg => substEnv_l A x Δ | Pos => nil end | _ => nil end) ++
    (match A with
     | TVar x => match p with
                 | Pos => if SRegular_dec Δ then if lookupExTy_dec Δ x B then Δ :: nil else nil else nil
                 | Neg => nil end
     | _ => nil end) ++
    (match B with
     | TVar x => match p with
                 | Neg => if SRegular_dec Δ then if lookupExTy_dec Δ x A then Δ :: nil else nil else nil
                 | Pos => nil end
     | _ => nil end) ++
    (match A with
     | Arr A1 B1 => match B with
                    | Arr C D => flat_map (fun Ω => sub_f n Ω B1 p D) (sub_f n Δ C (neg p) A1)
                    | _ => nil end
     | All A1 => match B with
                 | All B1 =>
                   flat_map (fun Ω => match Ω with TyCons Ψ => Ψ :: nil | _ => nil end)
                            (sub_f n (TyCons Δ) A1 p B1)
                 | _ => nil end
     | _ => nil
     end)
  end.

Ltac solve_if :=
  repeat match goal with
  | H : In _ (if ?c then _ else _) |- _ => destruct c
  | H : In _ nil |- _ => destruct H
  | H : In _ (_ :: nil) |- _ => destruct H as [<- | []]
  end.

Lemma sub_f_sound : forall n Δ A p B Ω, In Ω (sub_f n Δ A p B) -> sub Δ A p B Ω.
Proof.
  induction n; simpl; intros Δ A p B Ω H; [contradiction|].
  repeat rewrite in_app_iff in H.
  destruct H as [H|[H|[H|[H|[H|H]]]]].
  - destruct A, B; try contradiction; solve_if; subst; constructor; auto.
  - destruct A, p; try contradiction; apply s_ex_l; apply substEnv_l_iff; auto.
  - destruct B, p; try contradiction; apply s_ex_r; apply substEnv_l_iff; auto.
  - destruct A, p; try contradiction; solve_if; apply s_exty_l; auto.
  - destruct B, p; try contradiction; solve_if; apply s_exty_r; auto.
  - destruct A, B; try contradiction; apply in_flat_map in H; destruct H as [Ω' [H1 H2]].
    + econstructor; eauto.
    + destruct Ω'; try contradiction H2. destruct H2 as [<-|[]].
      constructor; auto.
Qed.

Lemma sub_f_complete : forall Δ A p B Ω, sub Δ A p B Ω ->
  forall n, tysize A + tysize B < n -> In Ω (sub_f n Δ A p B).
Proof.
  induction 1; intros n Hn; destruct n; try lia; simpl; repeat rewrite in_app_iff.
  - left. destruct (SRegular_dec Δ); [simpl; auto|contradiction].
  - left. destruct (Nat.eq_dec x x); [|congruence].
    destruct (SRegular_dec Δ); [|contradiction].
    destruct (lookupTy_dec Δ x); [simpl; auto|contradiction].
  - right; left. apply substEnv_l_iff; auto.
  - right; right; left. apply substEnv_l_iff; auto.
  - right; right; right; left.
    destruct (SRegular_dec Δ); [|contradiction].
    destruct (lookupExTy_dec Δ x A); [simpl; auto|contradiction].
  - right; right; right; right; left.
    destruct (SRegular_dec Δ); [|contradiction].
    destruct (lookupExTy_dec Δ x A); [simpl; auto|contradiction].
  - repeat match goal with |- _ \/ _ => right end.
    apply in_flat_map; exists Ω; split; [apply IHsub1 | apply IHsub2]; simpl in Hn; lia.
  - repeat match goal with |- _ \/ _ => right end.
    apply in_flat_map; exists (TyCons Ψ); split; [apply IHsub; simpl in Hn; lia | simpl; auto].
Qed.

Lemma sub_fin : forall Δ A p B, Fin (sub Δ A p B).
Proof.
  intros. exists (sub_f (S (tysize A + tysize B)) Δ A p B); intro Ω; split.
  - intro H; apply (sub_f_complete _ _ _ _ _ H); lia.
  - apply sub_f_sound.
Qed.

Theorem dec_sub : forall Δ A p B,
  {Ω | sub Δ A p B Ω} + {~ exists Ω, sub Δ A p B Ω}.
Proof.
  intros. destruct (sub_fin Δ A p B) as [[|Ω l] H].
  - right; intros [Ω HΩ]; apply H in HΩ; destruct HΩ.
  - left; exists Ω; apply H; simpl; auto.
Qed.

(* ---------- more deciders ---------- *)

Lemma and_dec : forall (P Q : Prop), {P} + {~ P} -> {Q} + {~ Q} -> {P /\ Q} + {~ (P /\ Q)}.
Proof. intros P Q [p|p] [q|q]; [left; auto | right | right | right]; tauto. Qed.

Lemma open_dec : forall A Δ, {open Δ A} + {~ open Δ A}.
Proof.
  induction A; intros Δ.
  - right; intro H; inv H.
  - destruct (lookupEx_dec Δ n); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct (IHA1 Δ); [left; apply o_arr_l; auto|].
    destruct (IHA2 Δ); [left; apply o_arr_r; auto| right; intro H; inv H; auto].
  - destruct (IHA (TyCons Δ)); [left; constructor; auto | right; intro H; inv H; auto].
Qed.

Lemma close_dec : forall A Δ, {close Δ A} + {~ close Δ A}.
Proof.
  induction A; intros Δ.
  - left; constructor.
  - destruct (lookupTy_dec Δ n); [left; apply c_var_ty; auto|].
    destruct (lookupExTy'_dec Δ n); [left; apply c_var_exty; auto| right; intro H; inv H; auto].
  - destruct (IHA1 Δ); [|right; intro H; inv H; auto].
    destruct (IHA2 Δ); [left; constructor; auto | right; intro H; inv H; auto].
  - destruct (IHA (TyCons Δ)); [left; constructor; auto | right; intro H; inv H; auto].
Qed.

Lemma grd_fin : forall A Δ, Fin (grd_typ Δ A).
Proof.
  induction A; intros Δ.
  - eapply fin_ext; [|apply (fin_one Int)].
    intro y; split; intro H; [inv H; auto | subst; constructor].
  - eapply fin_ext; [|apply fin_or; [apply (fin_opt (lookupExTy_f Δ n)) |
      eapply (fin_guard (lookupTy Δ n)); [apply lookupTy_dec | intros _; apply (fin_one (TVar n))]]].
    intro y; cbv beta; rewrite <- lookupExTy_f_iff; split; intro H.
    + inv H; auto.
    + destruct H as [H|[H <-]]; [apply grd_var_exty | apply grd_var_ty]; auto.
  - eapply fin_ext; [|eapply (fin_bind _ _ (IHA1 Δ)); intros a _;
      eapply (fin_bind _ _ (IHA2 Δ)); intros b _; apply (fin_one (Arr a b))].
    intro y; split; intro H; [inv H; eauto 6 | destruct H as [a [Ha [b [Hb <-]]]]; constructor; auto].
  - eapply fin_ext; [|eapply (fin_bind _ _ (IHA (TyCons Δ))); intros a _; apply (fin_one (All a))].
    intro y; split; intro H; [inv H; eauto | destruct H as [a [Ha <-]]; constructor; auto].
Qed.

Lemma fin_post {X Y} (P : X -> Prop) (f : X -> option Y) :
  Fin P -> Fin (fun y => exists x, P x /\ f x = Some y).
Proof. intros F; eapply (fin_bind P (fun x y => f x = Some y) F (fun x _ => fin_opt (f x))). Qed.

Definition substEnv_fin (A : Typ) (x : nat) (Δ : Env) : Fin (substEnv A x Δ) :=
  exist _ (substEnv_l A x Δ) (substEnv_l_iff A x Δ).

(* ---------- measures ---------- *)

Fixpoint tsz (e : Trm) : nat :=
  match e with
  | Lit _ => 1
  | Var _ => 1
  | Lam e => S (tsz e)
  | App e1 e2 => 3 + tsz e1 + tsz e2
  | Ann e _ => 2 + tsz e
  | TLam e => S (tsz e)
  | TApp e _ => 2 + tsz e
  end.

Fixpoint csz (Σ : Context) : nat :=
  match Σ with
  | CtxEmpty => 0
  | CtxTyp _ => 1
  | CtxTrm e Σ => 2 + tsz e + csz Σ
  | CtxTApp _ Σ => S (csz Σ)
  end.

Lemma tsz_ty_shift : forall e k, tsz (ty_shift_tm e k) = tsz e.
Proof. induction e; intros k; simpl; rewrite ?IHe, ?IHe1, ?IHe2; auto. Qed.

Lemma tsz_tm_shift : forall e k, tsz (tm_shift e k) = tsz e.
Proof. induction e; intros k; simpl; rewrite ?IHe, ?IHe1, ?IHe2; auto. Qed.

Lemma csz_ty_shift : forall Σ k, csz (ty_shift_ctx Σ k) = csz Σ.
Proof. induction Σ; intros k; simpl; rewrite ?tsz_ty_shift, ?IHΣ; auto. Qed.

Lemma csz_tm_shift : forall Σ k, csz (tm_shift_ctx Σ k) = csz Σ.
Proof. induction Σ; intros k; simpl; rewrite ?tsz_tm_shift, ?IHΣ; auto. Qed.

Lemma tsz_pos : forall e, 1 <= tsz e.
Proof. destruct e; simpl; lia. Qed.

Lemma NonEmpty_csz : forall Σ, NonEmpty Σ -> 1 <= csz Σ.
Proof. intros Σ H; inv H; simpl; lia. Qed.

Definition ext (w : nat -> nat) : nat -> nat := fun x => match x with 0 => 1 | S y => w y end.

Fixpoint tsize (w : nat -> nat) (A : Typ) : nat :=
  match A with
  | Int => 1
  | TVar x => w x
  | Arr A B => S (tsize w A + tsize w B)
  | All A => S (tsize (ext w) A)
  end.

Fixpoint wenv (Δ : Env) : nat -> nat :=
  match Δ with
  | EnvEmpty => fun _ => 1
  | TmCons Δ _ => wenv Δ
  | ExCons Δ => ext (wenv Δ)
  | TyCons Δ => ext (wenv Δ)
  | ExTyCons Δ B => fun x => match x with 0 => S (tsize (wenv Δ) B) | S y => wenv Δ y end
  | SepCons _ => fun _ => 1
  end.

Lemma tsize_shift : forall A k w w', (forall x, w' (punchIn k x) = w x) ->
  tsize w' (ty_shift A k) = tsize w A.
Proof.
  induction A; intros k w w' H; simpl; auto.
  all: try (erewrite IHA1, IHA2; eauto; fail).
  - f_equal. apply IHA. intros [|x]; [reflexivity|].
    specialize (H x); unfold punchIn in *; simpl; destruct (k <=? x); simpl; auto.
Qed.

Lemma lookupExTy_tsize : forall Δ x A, lookupExTy Δ x A -> tsize (wenv Δ) A < wenv Δ x.
Proof.
  induction 1; simpl.
  - rewrite (tsize_shift A 0 (wenv Γ)); [lia | intros y; reflexivity].
  - rewrite (tsize_shift A 0 (wenv Γ)); [exact IHlookupExTy | intros y; reflexivity].
  - rewrite (tsize_shift A 0 (wenv Γ)); [exact IHlookupExTy | intros y; reflexivity].
  - rewrite (tsize_shift A 0 (wenv Γ)); [exact IHlookupExTy | intros y; reflexivity].
  - exact IHlookupExTy.
Qed.

Lemma strong_rect (P : nat -> Type) : (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n.
Proof.
  intros H n. apply H. induction n; intros m Hm; [lia|].
  apply H; intros k Hk; apply IHn; lia.
Qed.

(* ---------- typing ---------- *)

Definition TyD (n : nat) : Type :=
  forall Γ Σ e, tsz e + csz Σ < n -> Fin (ty Γ Σ e).

Definition subp (Δ : Env) (A : Typ) (Σ : Context) (pr : Env * Typ) : Prop :=
  sub_ctx Δ A Σ (fst pr) (snd pr).

Definition SubCtxD (n : nat) : Type :=
  forall Δ A Σ, csz Σ < n -> Fin (subp Δ A Σ).

Lemma infs_fin : forall n, TyD n -> forall Σ Γ, csz Σ <= n -> Fin (infs Γ Σ).
Proof.
  intros n DT; induction Σ as [|T|e Σ IH|T Σ IH]; intros Γ Hn.
  - apply fin_none; intros y H; inv H.
  - eapply fin_ext; [|eapply (fin_guard (TRegular Γ /\ RegularTyp Γ T));
       [apply and_dec; [apply TRegular_dec | apply RegularTyp_dec] | intros _; apply (fin_one T)]].
    intro y; cbv beta; split; intro H; [inv H; auto | destruct H as [[? ?] <-]; constructor; auto].
  - simpl in Hn.
    eapply fin_ext; [|eapply (fin_bind _ _ (DT Γ CtxEmpty e ltac:(simpl; lia))); intros a _;
       eapply (fin_bind _ _ (IH Γ ltac:(lia))); intros b _; apply (fin_one (Arr a b))].
    intro y; cbv beta; split; intro H;
      [inv H; eauto 6 | destruct H as [a [Ha [b [Hb <-]]]]; constructor; auto].
  - apply fin_none; intros y H; inv H.
Qed.

Definition post_alll (pr : Env * Typ) : option (Env * Typ) :=
  match pr with
  | pair Ψ' T =>
    match T with
    | Arr T1 T2 =>
      match unshift T1 0 with
      | Some C => match unshift T2 0 with
                  | Some D => match Ψ' with
                              | ExTyCons Ψ _ => Some (pair Ψ (Arr C D))
                              | ExCons Ψ => Some (pair Ψ (Arr C D))
                              | _ => None end
                  | None => None end
      | None => None end
    | _ => None end
  end.

Definition post_tapp (B : Typ) (pr : Env * Typ) : option (Env * Typ) :=
  match pr with
  | pair Ψ' C => match Ψ' with
                 | ExTyCons Ψ B' => if Typ_eq_dec B' B then Some (pair Ψ (All C)) else None
                 | _ => None end
  end.

Definition post_svar_trm (Δ : Env) (pr : Env * Typ) : option (Env * Typ) :=
  match pr with
  | pair Ψ T => if Env_eq_dec Ψ Δ then match T with Arr _ _ => Some pr | _ => None end else None
  end.

Definition post_svar_tapp (Δ : Env) (pr : Env * Typ) : option (Env * Typ) :=
  match pr with
  | pair Ψ T => if Env_eq_dec Ψ Δ then match T with All _ => Some pr | _ => None end else None
  end.

Definition post_sep (Γ : Env) (pr : Env * Typ) : option Typ :=
  match pr with pair Ψ B => if Env_eq_dec Ψ (SepCons Γ) then Some B else None end.

Lemma subctx_from_ty : forall n, TyD n -> SubCtxD n.
Proof.
  intros n DT.
  assert (MAIN : forall k, k < n -> forall m Σ Δ A, csz Σ = k -> tsize (wenv Δ) A = m ->
                   Fin (subp Δ A Σ)).
  { intros k; induction k as [k IHk] using strong_rect; intros Hkn m.
    induction m as [m IHm] using strong_rect; intros Σ Δ A Hk Hm.
    destruct Σ as [|B|e Σ'|B Σ'].
    - (* empty *)
      eapply fin_ext; [|eapply (fin_guard (SRegular Δ /\ close Δ A));
        [apply and_dec; [apply SRegular_dec|apply close_dec] | intros _];
        eapply (fin_bind _ _ (grd_fin A Δ)); intros A' _; apply (fin_one (pair Δ A'))].
      intros [Ψ D]; unfold subp; simpl; split; intro H.
      + inv H. split; auto. exists D; auto.
      + destruct H as [[Hr Hc] [A' [Hg Heq]]]; inv Heq; constructor; auto.
    - (* CtxTyp *)
      eapply fin_ext; [|eapply (fin_bind _ _ (sub_fin Δ A Pos B)); intros Ψ _;
        apply (fin_one (pair Ψ B))].
      intros [Ψ D]; unfold subp; simpl; split; intro H.
      + inv H; eauto.
      + destruct H as [Ψ0 [Hs Heq]]; inv Heq; constructor; auto.
    - (* CtxTrm *)
      simpl in Hk.
      destruct A as [|x|A1 B1|A0].
      + apply fin_none; intros [Ψ D] H; unfold subp in H; simpl in H; inv H.
      + eapply fin_ext; [|apply fin_or;
          [ eapply (fin_bind _ _ (fin_opt (lookupExTy_f Δ x))); intros A0 HA0;
            apply (fin_post _ (post_svar_trm Δ)
              (IHm (tsize (wenv Δ) A0)
                   ltac:(subst m; simpl; apply lookupExTy_tsize, lookupExTy_f_iff; exact HA0)
                   (CtxTrm e Σ') Δ A0 ltac:(simpl; lia) eq_refl))
          | eapply (fin_bind _ _ (infs_fin n DT (CtxTrm e Σ') Δ ltac:(simpl; lia))); intros A0 _;
            eapply (fin_bind _ _ (substEnv_fin A0 x Δ)); intros Ψ _;
            apply (fin_one (pair Ψ A0)) ]].
        intros [Ψ D]; unfold subp; simpl; split; intro H.
        * inv H.
          -- left. eexists; split; [apply lookupExTy_f_iff; eassumption|].
             eexists (pair _ _); split; [simpl; eassumption|].
             simpl. destruct (Env_eq_dec _ _); congruence.
          -- right. eauto.
        * destruct H as [[A0 [HA0 [[Ψ0 T] [Hs Hp]]]] | [A0 [Hi [Ψ0 [Hse Heq]]]]].
          -- simpl in Hs, Hp. destruct (Env_eq_dec Ψ0 Δ); [subst|discriminate].
             destruct T; inv Hp. eapply s_svar_trm; eauto. apply lookupExTy_f_iff; auto.
          -- inv Heq. eapply s_evar_infers; eauto.
      + eapply fin_ext; [|apply fin_or;
          [ eapply (fin_guard (close Δ A1)); [apply close_dec | intros _];
            eapply (fin_bind _ _ (grd_fin A1 Δ)); intros A' _;
            eapply (fin_guard (exists A'', ty (rm_sep Δ) (CtxTyp A') e A''));
              [apply fin_exists_dec, (DT (rm_sep Δ) (CtxTyp A') e ltac:(simpl; lia)) | intros _];
            eapply (fin_bind _ _ (IHk (csz Σ') ltac:(lia) ltac:(lia) _ Σ' Δ B1 eq_refl eq_refl));
            intros pr _;
            apply (fin_one (pair (fst pr) (Arr A' (snd pr))))
          | eapply (fin_guard (open Δ A1)); [apply open_dec | intros _];
            eapply (fin_bind _ _ (DT (rm_sep Δ) CtxEmpty e ltac:(simpl; lia))); intros C _;
            eapply (fin_bind _ _ (sub_fin Δ C Neg A1)); intros Ω _;
            eapply (fin_bind _ _ (IHk (csz Σ') ltac:(lia) ltac:(lia) _ Σ' Ω B1 eq_refl eq_refl));
            intros pr _;
            apply (fin_one (pair (fst pr) (Arr C (snd pr)))) ]].
        intros [Ψ D]; unfold subp; simpl; split; intro H.
        * inv H.
          -- left; split; auto; eexists; split; [eassumption|]; split; [eauto|].
             eexists (pair _ _); split; [simpl; eassumption | reflexivity].
          -- right; split; auto; eexists; split; [eassumption|].
             eexists; split; [eassumption|].
             eexists (pair _ _); split; [simpl; eassumption | reflexivity].
        * destruct H as [[Hc [A' [Hg [[A'' Ht] [[Ψ0 D0] [Hs Heq]]]]]]
                        | [Ho [C [Ht [Ω [Hsub [[Ψ0 D0] [Hs Heq]]]]]]]];
            simpl in *; inv Heq; [eapply s_trm_c | eapply s_trm_o]; eauto.
      + eapply fin_ext; [|apply (fin_post _ post_alll
            (IHm (tsize (wenv (ExCons Δ)) A0) ltac:(subst m; simpl; lia)
                 (CtxTrm (ty_shift_tm e 0) (ty_shift_ctx Σ' 0)) (ExCons Δ) A0
                 ltac:(simpl; rewrite tsz_ty_shift, csz_ty_shift; lia) eq_refl))].
        intros [Ψ D]; unfold subp; simpl; split; intro H.
        * inv H; eexists (pair _ _); (split; [simpl; eassumption|]);
            simpl; rewrite !unshift_shift; reflexivity.
        * destruct H as [[Ψ' T] [Hs Hp]]; simpl in Hs, Hp.
          destruct T as [| |T1 T2|]; try discriminate.
          destruct (unshift T1 0) eqn:E1; try discriminate.
          destruct (unshift T2 0) eqn:E2; try discriminate.
          apply unshift_some in E1; apply unshift_some in E2; subst.
          destruct Ψ'; inv Hp; first [eapply s_alll; eassumption | eapply s_alll_no; eassumption].
    - (* CtxTApp *)
      simpl in Hk.
      destruct A as [|x|A1 B1|A0].
      + apply fin_none; intros [Ψ D] H; unfold subp in H; simpl in H; inv H.
      + eapply fin_ext; [|eapply (fin_bind _ _ (fin_opt (lookupExTy_f Δ x))); intros A0 HA0;
            apply (fin_post _ (post_svar_tapp Δ)
              (IHm (tsize (wenv Δ) A0)
                   ltac:(subst m; simpl; apply lookupExTy_tsize, lookupExTy_f_iff; exact HA0)
                   (CtxTApp B Σ') Δ A0 ltac:(simpl; lia) eq_refl))].
        intros [Ψ D]; unfold subp; simpl; split; intro H.
        * inv H. eexists; split; [apply lookupExTy_f_iff; eassumption|].
          eexists (pair _ _); split; [simpl; eassumption|].
          simpl. destruct (Env_eq_dec _ _); congruence.
        * destruct H as [A0 [HA0 [[Ψ0 T] [Hs Hp]]]]; simpl in Hs, Hp.
          destruct (Env_eq_dec Ψ0 Δ); [subst|discriminate].
          destruct T; inv Hp. eapply s_svar_tapp; eauto. apply lookupExTy_f_iff; auto.
      + apply fin_none; intros [Ψ D] H; unfold subp in H; simpl in H; inv H.
      + eapply fin_ext; [|apply (fin_post _ (post_tapp B)
            (IHk (csz Σ') ltac:(lia) ltac:(lia) _ (ty_shift_ctx Σ' 0) (ExTyCons Δ B) A0
                 (csz_ty_shift Σ' 0) eq_refl))].
        intros [Ψ D]; unfold subp; simpl; split; intro H.
        * inv H. eexists (pair _ _); split; [simpl; eassumption|].
          simpl. destruct (Typ_eq_dec _ _); congruence.
        * destruct H as [[Ψ' C] [Hs Hp]]; simpl in Hs, Hp.
          destruct Ψ' as [| | | |Ψ1 B1|]; try discriminate.
          destruct (Typ_eq_dec B1 B); [subst|discriminate].
          inv Hp. constructor; auto. }
  intros Δ A Σ H. exact (MAIN (csz Σ) H _ Σ Δ A eq_refl eq_refl).
Qed.

Lemma ty_generic : forall n, TyD n -> SubCtxD n -> forall Γ Σ g, NonEmpty Σ ->
  tsz g + csz Σ < S n ->
  Fin (fun B => exists A, ty Γ CtxEmpty g A /\ sub_ctx (SepCons Γ) A Σ (SepCons Γ) B).
Proof.
  intros n DT DS Γ Σ g Hne Hm.
  pose proof (NonEmpty_csz Σ Hne). pose proof (tsz_pos g).
  eapply fin_ext; [|eapply (fin_bind _ _ (DT Γ CtxEmpty g ltac:(simpl in *; lia))); intros A _;
     apply (fin_post _ (post_sep Γ) (DS (SepCons Γ) A Σ ltac:(lia)))].
  intro B; cbv beta; split.
  - intros [A [Ht Hs]]; exists A; split; auto; exists (pair (SepCons Γ) B); split; [exact Hs|].
    simpl; destruct (Env_eq_dec _ _); congruence.
  - intros [A [Ht [[Ψ B0] [Hs Hp]]]]; exists A; split; auto.
    unfold subp in Hs; simpl in Hs, Hp.
    destruct (Env_eq_dec Ψ (SepCons Γ)); [subst|discriminate]. inv Hp; auto.
Qed.

Ltac gc_contra := match goal with H : GenericConsumer _ |- _ => simpl in H; contradiction end.
Ltac ne_contra := match goal with H : NonEmpty CtxEmpty |- _ => inversion H end.

Ltac gen_only GEN :=
  eapply fin_ext; [|apply GEN; [constructor | simpl in *; lia]];
  let y := fresh "y" in let H := fresh "H" in
  intro y; cbv beta; split; intro H;
  [ solve [inv H; try gc_contra; eauto]
  | let A := fresh "A" in let H1 := fresh "H" in let H2 := fresh "H" in
    destruct H as [A [H1 H2]]; eapply ty_sub; [eassumption | constructor | simpl; auto | eassumption]].

Lemma ty_step : forall n, TyD n -> SubCtxD n -> TyD (S n).
Proof.
  intros n DT DS Γ Σ e Hm.
  pose proof (ty_generic n DT DS Γ Σ e) as GEN.
  destruct e as [k|x|e0|e1 e2|e0 T|e0|e0 T]; simpl in Hm.
  - (* Lit *)
    destruct Σ as [|U|e2 Σ'|U Σ']; try gen_only GEN.
    eapply fin_ext; [|eapply (fin_guard (TRegular Γ));
      [apply TRegular_dec | intros _; apply (fin_one Int)]].
    intro y; cbv beta; split; intro H;
      [inv H; try ne_contra; auto | destruct H as [? <-]; constructor; auto].
  - (* Var *)
    destruct Σ as [|U|e2 Σ'|U Σ']; try gen_only GEN.
    eapply fin_ext; [|eapply (fin_guard (TRegular Γ));
      [apply TRegular_dec | intros _; apply (fin_opt (lookupTm_f Γ x))]].
    intro y; cbv beta; rewrite <- lookupTm_f_iff; split; intro H;
      [inv H; try ne_contra; auto | destruct H; constructor; auto].
  - (* Lam *)
    destruct Σ as [|U|e2 Σ'|U Σ'].
    + apply fin_none; intros y H; inv H; gc_contra.
    + destruct U as [| |T1 T2|]; try (apply fin_none; intros y H; inv H; gc_contra).
      eapply fin_ext; [|eapply (fin_bind _ _ (DT (TmCons Γ T1) (CtxTyp T2) e0 ltac:(simpl in *; lia)));
        intros C _; apply (fin_one (Arr T1 C))].
      intro y; cbv beta; split; intro H;
        [inv H; try gc_contra; eauto | destruct H as [C [H <-]]; constructor; auto].
    + eapply fin_ext; [|eapply (fin_bind _ _ (DT Γ CtxEmpty e2 ltac:(simpl in *; lia))); intros A _;
         eapply (fin_bind _ _ (DT (TmCons Γ A) (tm_shift_ctx Σ' 0) e0
                                ltac:(rewrite csz_tm_shift; simpl in Hm; lia)));
         intros B _; apply (fin_one (Arr A B))].
      intro y; cbv beta; split; intro H;
        [inv H; try gc_contra; eauto 6 | destruct H as [A [HA [B [HB <-]]]]; eapply ty_lam2; eauto].
    + apply fin_none; intros y H; inv H; gc_contra.
  - (* App *)
    eapply fin_ext; [|apply (fin_post _ (fun T => match T with Arr _ B => Some B | _ => None end)
         (DT Γ (CtxTrm e2 Σ) e1 ltac:(simpl in *; lia)))].
    intro y; cbv beta; split; intro H.
    + inv H; try gc_contra. eexists; split; [eassumption | reflexivity].
    + destruct H as [T [HT Hp]]. destruct T; simpl in Hp; try discriminate. inv Hp.
      eapply ty_app; eauto.
  - (* Ann *)
    destruct Σ as [|U|e2 Σ'|U Σ']; try gen_only GEN.
    eapply fin_ext; [|eapply (fin_guard (exists B, ty Γ (CtxTyp T) e0 B));
      [apply fin_exists_dec, (DT Γ (CtxTyp T) e0 ltac:(simpl in *; lia)) | intros _; apply (fin_one T)]].
    intro y; cbv beta; split; intro H;
      [inv H; try ne_contra; eauto | destruct H as [[B HB] <-]; eapply ty_ann; eauto].
  - (* TLam *)
    destruct Σ as [|U|e2 Σ'|U Σ']; try gen_only GEN.
    + eapply fin_ext; [|eapply (fin_bind _ _ (DT (TyCons Γ) CtxEmpty e0 ltac:(simpl in *; lia)));
        intros A _; apply (fin_one (All A))].
      intro y; cbv beta; split; intro H;
        [inv H; try ne_contra; eauto | destruct H as [A [HA <-]]; apply ty_tabs; auto].
    + destruct U as [| | |U0]; try gen_only GEN.
      eapply fin_ext; [|apply fin_or;
        [ eapply (fin_guard (exists B, ty (TyCons Γ) (CtxTyp U0) e0 B));
          [apply fin_exists_dec, (DT (TyCons Γ) (CtxTyp U0) e0 ltac:(simpl in *; lia))
          | intros _; apply (fin_one (All U0))]
        | apply (GEN (ne_τ _) ltac:(simpl in *; lia)) ]].
      intro y; cbv beta; split; intro H.
      * inv H; solve [left; eauto | right; eauto].
      * destruct H as [[[B HB] <-] | [A [H1 H2]]];
          [eapply ty_tabs_ty; eauto
          | eapply ty_sub; [eassumption | constructor | simpl; auto | eassumption]].
  - (* TApp *)
    eapply fin_ext; [|apply (fin_post _ (fun U => match U with All B => Some (subst B 0 T) | _ => None end)
        (DT Γ (CtxTApp T Σ) e0 ltac:(simpl in *; lia)))].
    intro y; cbv beta; split; intro H.
    + inv H; try gc_contra. eexists; split; [eassumption | reflexivity].
    + destruct H as [U [HU Hp]]. destruct U; simpl in Hp; try discriminate. inv Hp.
      eapply ty_tapp; eauto.
Qed.

Lemma ty_dec_all : forall n, TyD n.
Proof.
  induction n.
  - intros Γ Σ e H; exfalso; lia.
  - apply ty_step; [exact IHn | apply subctx_from_ty; exact IHn].
Qed.

Theorem dec_ty : forall Γ Σ e,
  {A | ty Γ Σ e A} + {~ exists A, ty Γ Σ e A}.
Proof.
  intros. destruct (ty_dec_all (S (tsz e + csz Σ)) Γ Σ e ltac:(lia)) as [[|A l] H].
  - right; intros [A HA]; apply H in HA; destruct HA.
  - left; exists A; apply H; simpl; auto.
Qed.
