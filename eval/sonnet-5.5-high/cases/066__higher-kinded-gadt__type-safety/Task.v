Require Import Utf8.

Require Import Lang.FOmegaEq.Types Lang.FOmegaEq.Kinds Lang.FOmegaEq.Syntax Lang.FOmegaEq.OpSemantics Lang.FOmegaEq.Typing.

Import Binding.Intrinsic (Ctx, dom, extC, Build_Ctx, mtC).

Require Import Binding.Lib Binding.Env.

Import kindEqDec.

Require Import Coq.Relations.Relation_Operators Coq.Relations.Operators_Properties.

Local Open Scope syn_scope.

Require Import List.

Require Import Binding.Set.
Require Import Lia.

Local Open Scope bind_scope.

(* ---- part Defs ---- *)


(** * Untyped (erased) type language *)

Inductive utag : Set :=
| G_unit | G_void | G_arr | G_sum | G_prod
| G_all (κ : kind) | G_xist (κ : kind) | G_rec (κ : kind)
| G_carr | G_cprod | G_ceq (κ : kind).

Inductive ut : Set → Type :=
| uv {V : Set} (x : V) : ut V
| ul {V : Set} (t : ut (inc V)) : ut V
| ua {V : Set} (s t : ut V) : ut V
| uk {V : Set} (c : utag) : ut V.

Fixpoint urn {A B : Set} (f : A → B) (t : ut A) {struct t} : ut B :=
  (match t in ut A' return (A' → B) → ut B with
   | uv x => fun f => uv (f x)
   | ul t => fun f => ul (urn (inc_map f) t)
   | ua s t => fun f => ua (urn f s) (urn f t)
   | uk c => fun f => uk c
   end) f.

Definition ulift {A B : Set} (f : A → ut B) : inc A → ut (inc B) :=
  fun x => match x with VZ => uv VZ | VS y => urn VS (f y) end.

Fixpoint ubd {A B : Set} (f : A → ut B) (t : ut A) {struct t} : ut B :=
  (match t in ut A' return (A' → ut B) → ut B with
   | uv x => fun f => f x
   | ul t => fun f => ul (ubd (ulift f) t)
   | ua s t => fun f => ua (ubd f s) (ubd f t)
   | uk c => fun f => uk c
   end) f.

Definition ucons {A : Set} (s : ut A) : inc A → ut A :=
  fun x => match x with VZ => s | VS y => uv y end.

Definition usub {A : Set} (t : ut (inc A)) (s : ut A) : ut A := ubd (ucons s) t.

Definition uapps {V : Set} (h : ut V) (l : list (ut V)) : ut V := fold_left ua l h.

(** βη-conversion *)
Inductive conv : ∀ {V : Set}, ut V → ut V → Prop :=
| cv_refl {V} (t : ut V) : conv t t
| cv_sym {V} (s t : ut V) : conv s t → conv t s
| cv_trans {V} (s t u : ut V) : conv s t → conv t u → conv s u
| cv_lam {V} (s t : ut (inc V)) : conv s t → conv (ul s) (ul t)
| cv_app {V} (s s' t t' : ut V) : conv s s' → conv t t' → conv (ua s t) (ua s' t')
| cv_beta {V} (s : ut (inc V)) (t : ut V) : conv (ua (ul s) t) (usub s t)
| cv_eta {V} (s : ut V) : conv (ul (ua (urn VS s) (uv VZ))) s.

(** * Constraints and semantic entailment *)

Record ucon (V : Set) : Type := mkC { ck : kind; ca : ut V; cb : ut V }.
Arguments mkC {V}.

Definition crn {A B : Set} (f : A → B) (c : ucon A) : ucon B :=
  mkC (ck _ c) (urn f (ca _ c)) (urn f (cb _ c)).
Definition cbd {A B : Set} (f : A → ut B) (c : ucon A) : ucon B :=
  mkC (ck _ c) (ubd f (ca _ c)) (ubd f (cb _ c)).
Definition ctrue {V : Set} (c : ucon V) : Prop := conv (ca _ c) (cb _ c).
Definition cenc {V : Set} (c : ucon V) : ut V :=
  uapps (uk (G_ceq (ck _ c))) (ca _ c :: cb _ c :: nil).
Definition eqc {V : Set} (a b : ut V) : ucon V := mkC ⋆ a b.

Definition ent {V : Set} (Ψ : list (ucon V)) (φ : ucon V) : Prop :=
  ∀ (W : Set) (θ : V → ut W),
    (∀ ψ, In ψ Ψ → ctrue (cbd θ ψ)) → ctrue (cbd θ φ).

(** * Erased type formers *)

Definition tunit {V : Set} : ut V := uk G_unit.
Definition tvoid {V : Set} : ut V := uk G_void.
Definition tarr {V : Set} (a b : ut V) : ut V := uapps (uk G_arr) (a :: b :: nil).
Definition tsum {V : Set} (a b : ut V) : ut V := uapps (uk G_sum) (a :: b :: nil).
Definition tprod {V : Set} (a b : ut V) : ut V := uapps (uk G_prod) (a :: b :: nil).
Definition tall {V : Set} (κ : kind) (a : ut (inc V)) : ut V := uapps (uk (G_all κ)) (ul a :: nil).
Definition txist {V : Set} (κ : kind) (a : ut (inc V)) : ut V := uapps (uk (G_xist κ)) (ul a :: nil).
Definition trec {V : Set} (κ : kind) (a : ut (inc V)) : ut V := uapps (uk (G_rec κ)) (ul a :: nil).
Definition tcarr {V : Set} (φ : ucon V) (a : ut V) : ut V := uapps (uk G_carr) (cenc φ :: a :: nil).
Definition tcprod {V : Set} (φ : ucon V) (a : ut V) : ut V := uapps (uk G_cprod) (cenc φ :: a :: nil).

(** [urel s₁ s₂ t₁ t₂]: t₁ = s₁ a₁ … aₙ and t₂ = s₂ a₁ … aₙ *)
Inductive urel {V : Set} (s₁ s₂ : ut V) : ut V → ut V → Prop :=
| urel_refl : urel s₁ s₂ s₁ s₂
| urel_app a b t : urel s₁ s₂ a b → urel s₁ s₂ (ua a t) (ua b t).

Definition udiscr {V : Set} (φ : ucon V) : Prop :=
  ∃ c₁ c₂ l₁ l₂, ca _ φ = uapps (uk c₁) l₁ ∧ cb _ φ = uapps (uk c₂) l₂ ∧ c₁ ≠ c₂.

(** * Erased typing *)

Inductive texp : ∀ {V W : Set}, list (ucon W) → (V → ut W) → expr V → ut W → Prop :=
| U_val {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ} {v : value V} :
  tval Ψ Γ v τ → texp Ψ Γ (e_val v) τ
| U_bind {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {e₁ : expr V} {e₂} :
  texp Ψ Γ e₁ τ₁ → texp Ψ (extend Γ τ₁) e₂ τ₂ → texp Ψ Γ (e_bind e₁ e₂) τ₂
| U_congE {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ τ'} {e : expr V} :
  ent Ψ (eqc τ τ') → texp Ψ Γ e τ → texp Ψ Γ e τ'
| U_app {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {v₁ v₂ : value V} :
  tval Ψ Γ v₁ (tarr τ₁ τ₂) → tval Ψ Γ v₂ τ₁ → texp Ψ Γ (e_app v₁ v₂) τ₂
| U_tapp {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {κ} {τ : ut (inc W)} {σ} {v : value V} :
  tval Ψ Γ v (tall κ τ) → texp Ψ Γ (e_tapp v) (usub τ σ)
| U_projL {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {v : value V} :
  tval Ψ Γ v (tprod τ₁ τ₂) → texp Ψ Γ (e_proj L v) τ₁
| U_projR {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {v : value V} :
  tval Ψ Γ v (tprod τ₁ τ₂) → texp Ψ Γ (e_proj R v) τ₂
| U_abort {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ} {v : value V} :
  tval Ψ Γ v tvoid → texp Ψ Γ (e_abort v) τ
| U_case {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂ τ} {v : value V} {e₁ e₂} :
  texp Ψ (extend Γ τ₁) e₁ τ → texp Ψ (extend Γ τ₂) e₂ τ →
  tval Ψ Γ v (tsum τ₁ τ₂) → texp Ψ Γ (e_case v e₁ e₂) τ
| U_unpack {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {κ} {τ : ut (inc W)} {τ'} {v : value V} {e} :
  tval Ψ Γ v (txist κ τ) →
  texp (map (crn VS) Ψ) (extend (fun x => urn VS (Γ x)) τ) e (urn VS τ') →
  texp Ψ Γ (e_unpack v e) τ'
| U_unroll {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {κ} {τ : ut (inc W)} {σ₁ σ₂} {v : value V} :
  urel (trec κ τ) (usub τ (trec κ τ)) σ₁ σ₂ →
  tval Ψ Γ v σ₁ → texp Ψ Γ (e_unroll v) σ₂
| U_cabort {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ} {ψ : ucon W} :
  ent Ψ ψ → udiscr ψ → texp Ψ Γ e_cabort τ
| U_capp {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {φ τ} {v : value V} :
  ent Ψ φ → tval Ψ Γ v (tcarr φ τ) → texp Ψ Γ (e_capp v) τ
| U_lwith {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {φ τ σ} {v : value V} {e} :
  tval Ψ Γ v (tcprod φ σ) → texp (φ :: Ψ) (extend Γ σ) e τ →
  texp Ψ Γ (e_lwith v e) τ
with tval : ∀ {V W : Set}, list (ucon W) → (V → ut W) → value V → ut W → Prop :=
| U_var {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {x : V} {τ} (EQ : Γ x = τ) : tval Ψ Γ (v_var x) τ
| U_congV {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ τ'} {v : value V} :
  ent Ψ (eqc τ τ') → tval Ψ Γ v τ → tval Ψ Γ v τ'
| U_unit {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} : tval Ψ Γ v_unit tunit
| U_lam {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {e : expr (inc V)} :
  texp Ψ (extend Γ τ₁) e τ₂ → tval Ψ Γ (v_lam e) (tarr τ₁ τ₂)
| U_pair {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {v₁ v₂ : value V} :
  tval Ψ Γ v₁ τ₁ → tval Ψ Γ v₂ τ₂ → tval Ψ Γ (v_pair v₁ v₂) (tprod τ₁ τ₂)
| U_injl {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {v : value V} :
  tval Ψ Γ v τ₁ → tval Ψ Γ (v_inj L v) (tsum τ₁ τ₂)
| U_injr {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {v : value V} :
  tval Ψ Γ v τ₂ → tval Ψ Γ (v_inj R v) (tsum τ₁ τ₂)
| U_tlam {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {κ} {τ : ut (inc W)} {e : expr V} :
  texp (map (crn VS) Ψ) (fun x => urn VS (Γ x)) e τ →
  tval Ψ Γ (v_tlam e) (tall κ τ)
| U_pack {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {κ} {τ : ut (inc W)} {τ'} {v : value V} :
  tval Ψ Γ v (usub τ τ') → tval Ψ Γ (v_pack v) (txist κ τ)
| U_roll {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {κ} {τ : ut (inc W)} {σ₁ σ₂} {v : value V} :
  urel (trec κ τ) (usub τ (trec κ τ)) σ₁ σ₂ →
  tval Ψ Γ v σ₂ → tval Ψ Γ (v_roll v) σ₁
| U_lamC {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {φ τ} {e : expr V} :
  texp (φ :: Ψ) Γ e τ → tval Ψ Γ (v_lamC e) (tcarr φ τ)
| U_withC {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {φ τ} {v : value V} :
  tval Ψ Γ v τ → ent Ψ φ → tval Ψ Γ (v_withC v) (tcprod φ τ)
| U_rec {V W : Set} {Ψ : list (ucon W)} {Γ : V → ut W} {τ₁ τ₂} {e : expr (inc (inc V))} :
  texp Ψ (extend (extend Γ (tarr τ₁ τ₂)) τ₁) e τ₂ →
  tval Ψ Γ (v_fix e) (tarr τ₁ τ₂).

(* ---- part A ---- *)

Definition A_ul_out {V : Set} (t : ut V) : ut (inc V) → ut (inc V) :=
  match t in ut V1 return ut (inc V1) → ut (inc V1) with ul s => fun _ => s | _ => fun d => d end.
Definition A_ua_l {V : Set} (t : ut V) : ut V → ut V :=
  match t in ut V1 return ut V1 → ut V1 with ua a b => fun _ => a | _ => fun d => d end.
Definition A_ua_r {V : Set} (t : ut V) : ut V → ut V :=
  match t in ut V1 return ut V1 → ut V1 with ua a b => fun _ => b | _ => fun d => d end.
Definition A_uk_out {V : Set} (t : ut V) : utag → utag :=
  match t in ut V1 return utag → utag with uk c => fun _ => c | _ => fun d => d end.
Definition A_uv_out {V : Set} (t : ut V) : V → V :=
  match t in ut V1 return V1 → V1 with uv x => fun _ => x | _ => fun d => d end.

Lemma ul_inj {V : Set} (a b : ut (inc V)) : ul a = ul b → a = b.
Proof. intros H. exact (f_equal (fun t => A_ul_out t a) H). Qed.
Lemma ua_inj {V : Set} (a b a' b' : ut V) : ua a b = ua a' b' → a = a' ∧ b = b'.
Proof. intros H. split; [exact (f_equal (fun t => A_ua_l t a) H) | exact (f_equal (fun t => A_ua_r t b) H)]. Qed.
Lemma uk_inj {V : Set} (c c' : utag) : (uk c : ut V) = uk c' → c = c'.
Proof. intros H. exact (f_equal (fun t => A_uk_out t c) H). Qed.
Lemma uv_inj {V : Set} (x y : V) : uv x = uv y → x = y.
Proof. intros H. exact (f_equal (fun t => A_uv_out t x) H). Qed.

Lemma urn_ext {A B : Set} (f g : A → B) : (∀ x, f x = g x) → ∀ t, urn f t = urn g t.
Proof.
  intros H t. revert B f g H. induction t; intros B' f g H; cbn.
  - rewrite H; reflexivity.
  - f_equal. apply IHt. intros [|x]; cbn; [reflexivity | rewrite H; reflexivity].
  - rewrite (IHt1 _ f g H), (IHt2 _ f g H). reflexivity.
  - reflexivity.
Qed.

Lemma A_ulift_ext {A B : Set} (f g : A → ut B) : (∀ x, f x = g x) → ∀ x, ulift f x = ulift g x.
Proof. intros H [|x]; cbn; [reflexivity | rewrite H; reflexivity]. Qed.

Lemma ubd_ext {A B : Set} (f g : A → ut B) : (∀ x, f x = g x) → ∀ t, ubd f t = ubd g t.
Proof.
  intros H t. revert B f g H. induction t; intros B' f g H; cbn.
  - apply H.
  - f_equal. apply IHt. apply A_ulift_ext, H.
  - rewrite (IHt1 _ f g H), (IHt2 _ f g H). reflexivity.
  - reflexivity.
Qed.

Lemma urn_id {A : Set} (t : ut A) : urn (fun x => x) t = t.
Proof.
  induction t; cbn.
  - reflexivity.
  - f_equal. rewrite (urn_ext _ (fun x => x)); [assumption|]. intros [|x]; reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - reflexivity.
Qed.

Lemma ubd_var {A : Set} (t : ut A) : ubd (fun x => uv x) t = t.
Proof.
  induction t; cbn.
  - reflexivity.
  - f_equal. rewrite (ubd_ext _ (fun x => uv x)); [assumption|]. intros [|x]; reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - reflexivity.
Qed.

Lemma urn_urn {A B C : Set} (f : A → B) (g : B → C) t : urn g (urn f t) = urn (fun x => g (f x)) t.
Proof.
  revert B C f g. induction t; intros B' C f g; cbn.
  - reflexivity.
  - f_equal. rewrite IHt. apply urn_ext. intros [|x]; reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - reflexivity.
Qed.

Lemma ubd_urn {A B C : Set} (f : A → B) (g : B → ut C) t : ubd g (urn f t) = ubd (fun x => g (f x)) t.
Proof.
  revert B C f g. induction t; intros B' C f g; cbn.
  - reflexivity.
  - f_equal. rewrite IHt. apply ubd_ext. intros [|x]; reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - reflexivity.
Qed.

Lemma urn_ubd {A B C : Set} (f : A → ut B) (g : B → C) t : urn g (ubd f t) = ubd (fun x => urn g (f x)) t.
Proof.
  revert B C f g. induction t; intros B' C f g; cbn.
  - reflexivity.
  - f_equal. rewrite IHt. apply ubd_ext. intros [|x]; cbn; [reflexivity|].
    rewrite !urn_urn. reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - reflexivity.
Qed.

Lemma ubd_ubd {A B C : Set} (f : A → ut B) (g : B → ut C) t : ubd g (ubd f t) = ubd (fun x => ubd g (f x)) t.
Proof.
  revert B C f g. induction t; intros B' C f g; cbn.
  - reflexivity.
  - f_equal. rewrite IHt. apply ubd_ext. intros [|x]; cbn; [reflexivity|].
    rewrite ubd_urn, urn_ubd. reflexivity.
  - rewrite IHt1, IHt2; reflexivity.
  - reflexivity.
Qed.

Lemma usub_urn {A : Set} (s : ut A) (t : ut A) : ubd (ucons s) (urn VS t) = t.
Proof.
  rewrite ubd_urn. cbn. apply ubd_var.
Qed.

Lemma ubd_usub {A B : Set} (f : A → ut B) (a : ut (inc A)) (b : ut A) : ubd f (usub a b) = usub (ubd (ulift f) a) (ubd f b).
Proof.
  unfold usub. rewrite !ubd_ubd. apply ubd_ext. intros [|x]; cbn; [reflexivity|].
  rewrite usub_urn. reflexivity.
Qed.

Lemma urn_usub {A B : Set} (f : A → B) (a : ut (inc A)) (b : ut A) : urn f (usub a b) = usub (urn (inc_map f) a) (urn f b).
Proof.
  unfold usub. rewrite urn_ubd, ubd_urn. apply ubd_ext. intros [|x]; reflexivity.
Qed.

Lemma urn_apps {A B : Set} (f : A → B) h l : urn f (uapps h l) = uapps (urn f h) (map (urn f) l).
Proof.
  revert h. induction l; intros h; cbn; [reflexivity|]. apply IHl.
Qed.

Lemma ubd_apps {A B : Set} (f : A → ut B) h l : ubd f (uapps h l) = uapps (ubd f h) (map (ubd f) l).
Proof.
  revert h. induction l; intros h; cbn; [reflexivity|]. apply IHl.
Qed.

Lemma uapps_app {A : Set} (h : ut A) l l' : uapps (uapps h l) l' = uapps h (l ++ l').
Proof.
  unfold uapps. rewrite fold_left_app. reflexivity.
Qed.

(** conv *)
Lemma conv_urn {A B : Set} (f : A → B) (s t : ut A) : conv s t → conv (urn f s) (urn f t).
Proof.
  intros H. revert B f. induction H; intros B' f.
  - apply cv_refl.
  - apply cv_sym. apply IHconv.
  - eapply cv_trans; [apply IHconv1 | apply IHconv2].
  - cbn. apply cv_lam. apply IHconv.
  - cbn. apply cv_app; [apply IHconv1 | apply IHconv2].
  - cbn. rewrite urn_usub. apply cv_beta.
  - cbn. match goal with |- conv ?a _ => replace a with (ul (ua (urn VS (urn f s)) (uv VZ))) end.
    + apply cv_eta.
    + cbn. rewrite !urn_urn. reflexivity.
Qed.

Lemma A_conv_ubd1 {A B : Set} (f : A → ut B) (s t : ut A) : conv s t → conv (ubd f s) (ubd f t).
Proof.
  intros H. revert B f. induction H; intros B' f.
  - apply cv_refl.
  - apply cv_sym. apply IHconv.
  - eapply cv_trans; [apply IHconv1 | apply IHconv2].
  - cbn. apply cv_lam. apply IHconv.
  - cbn. apply cv_app; [apply IHconv1 | apply IHconv2].
  - cbn. rewrite ubd_usub. apply cv_beta.
  - cbn. match goal with |- conv ?a _ => replace a with (ul (ua (urn VS (ubd f s)) (uv VZ))) end.
    + apply cv_eta.
    + cbn. rewrite ubd_urn, urn_ubd. reflexivity.
Qed.

Lemma A_conv_ubd2 {A B : Set} (f g : A → ut B) (t : ut A) :
  (∀ x, conv (f x) (g x)) → conv (ubd f t) (ubd g t).
Proof.
  intros H. revert B f g H. induction t; intros B' f g H; cbn.
  - apply H.
  - apply cv_lam. apply IHt. intros [|x]; cbn; [apply cv_refl | apply conv_urn, H].
  - apply cv_app; [apply IHt1 | apply IHt2]; assumption.
  - apply cv_refl.
Qed.

Lemma conv_ubd {A B : Set} (f g : A → ut B) (s t : ut A) :
  (∀ x, conv (f x) (g x)) → conv s t → conv (ubd f s) (ubd g t).
Proof.
  intros H H1. eapply cv_trans; [apply A_conv_ubd1, H1 | apply A_conv_ubd2, H].
Qed.

Lemma conv_ul_inv {V : Set} (s t : ut (inc V)) : conv (ul s) (ul t) → conv s t.
Proof.
  intros H.
  assert (K : ∀ u : ut (inc V), conv (ua (urn VS (ul u)) (uv VZ)) u).
  { intros u. cbn. eapply cv_trans; [apply cv_beta|]. unfold usub.
    rewrite ubd_urn. rewrite (ubd_ext _ (fun x => uv x)); [|intros [|x]; reflexivity].
    rewrite ubd_var. apply cv_refl. }
  eapply cv_trans; [apply cv_sym, K|]. eapply cv_trans; [|apply K].
  apply cv_app; [apply conv_urn; exact H | apply cv_refl].
Qed.

(** * Generic relation lemmas *)

Inductive A_rt {X : Type} (R : X → X → Prop) : X → X → Prop :=
| A_rt_refl x : A_rt R x x
| A_rt_step x y z : R x y → A_rt R y z → A_rt R x z.

Lemma A_rt_one {X} (R : X → X → Prop) a b : R a b → A_rt R a b.
Proof. intros H. eapply A_rt_step; [exact H | apply A_rt_refl]. Qed.

Lemma A_rt_trans {X} (R : X → X → Prop) a b c : A_rt R a b → A_rt R b c → A_rt R a c.
Proof. intros H; induction H; intros H1; [assumption|]. eapply A_rt_step; [eassumption | auto]. Qed.

Lemma A_rt_map {X Y} (R : X → X → Prop) (S : Y → Y → Prop) (h : X → Y)
  (H : ∀ a b, R a b → S (h a) (h b)) a b : A_rt R a b → A_rt S (h a) (h b).
Proof. intros K; induction K; [apply A_rt_refl|]. eapply A_rt_step; [apply H; eassumption | assumption]. Qed.

Lemma A_rt_mono {X} (R S : X → X → Prop) (H : ∀ a b, R a b → S a b) a b : A_rt R a b → A_rt S a b.
Proof. intros K; induction K; [apply A_rt_refl|]. eapply A_rt_step; [apply H; eassumption | assumption]. Qed.

Definition A_diamond {X} (R : X → X → Prop) := ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d.
Definition A_conflu {X} (R : X → X → Prop) := ∀ a b c, A_rt R a b → A_rt R a c → ∃ d, A_rt R b d ∧ A_rt R c d.

Lemma A_diamond_conflu {X} (R : X → X → Prop) : A_diamond R → A_conflu R.
Proof.
  intros D.
  assert (strip : ∀ a b c, R a b → A_rt R a c → ∃ d, A_rt R b d ∧ A_rt R c d).
  { intros a b c H0 K. revert b H0. induction K as [|a a1 c H1 K IHK]; intros b H0.
    - exists b. split; [apply A_rt_refl | apply A_rt_one; assumption].
    - destruct (D _ _ _ H0 H1) as (e & H2 & H3).
      destruct (IHK _ H3) as (d & K1 & K2).
      exists d. split; [eapply A_rt_step; eassumption | assumption]. }
  intros a b c H. revert c. induction H; intros c K.
  - exists c. split; [assumption | apply A_rt_refl].
  - destruct (strip _ _ _ H K) as (e & K1 & K2).
    destruct (IHA_rt _ K1) as (d & L1 & L2).
    exists d. split; [assumption | eapply A_rt_trans; eassumption].
Qed.

Lemma A_newman {X} (R : X → X → Prop) (m : X → nat)
  (Hdec : ∀ a b, R a b → m b < m a)
  (Hloc : ∀ a b c, R a b → R a c → ∃ d, A_rt R b d ∧ A_rt R c d) : A_conflu R.
Proof.
  assert (main : ∀ n a, m a < n → ∀ b c, A_rt R a b → A_rt R a c → ∃ d, A_rt R b d ∧ A_rt R c d).
  { induction n; intros a Ha b c H K; [lia|].
    destruct H as [|a' a1 b' H1 H3].
    - exists c. split; [assumption | apply A_rt_refl].
    - destruct K as [|a'' a2 c' H2 K'].
      + exists b'. split; [apply A_rt_refl | eapply A_rt_step; eassumption].
      + destruct (Hloc _ _ _ H1 H2) as (e & L1 & L2).
        pose proof (Hdec _ _ H1). pose proof (Hdec _ _ H2).
        destruct (IHn a1 ltac:(lia) b' e H3 L1) as (d1 & M1 & M2).
        destruct (IHn a2 ltac:(lia) c' d1 K' (A_rt_trans _ _ _ _ L2 M2)) as (d & N1 & N2).
        exists d. split; [eapply A_rt_trans; eassumption | assumption]. }
  intros a b c H K. exact (main (S (m a)) a (le_n _) b c H K).
Qed.

(** * Parallel beta reduction *)
Inductive pb : ∀ {V : Set}, ut V → ut V → Prop :=
| pb_var {V : Set} (x : V) : pb (uv x) (uv x)
| pb_k {V : Set} (c : utag) : pb (uk c : ut V) (uk c)
| pb_lam {V : Set} (s s' : ut (inc V)) : pb s s' → pb (ul s) (ul s')
| pb_app {V : Set} (s s' t t' : ut V) : pb s s' → pb t t' → pb (ua s t) (ua s' t')
| pb_beta {V : Set} (s s' : ut (inc V)) (t t' : ut V) :
    pb s s' → pb t t' → pb (ua (ul s) t) (usub s' t').

Lemma pb_refl {V : Set} (t : ut V) : pb t t.
Proof. induction t; constructor; assumption. Qed.

Lemma pb_urn {A : Set} (s t : ut A) : pb s t → ∀ {B : Set} (f : A → B), pb (urn f s) (urn f t).
Proof.
  intros H. induction H; intros B f; cbn.
  - apply pb_var.
  - apply pb_k.
  - apply pb_lam, IHpb.
  - apply pb_app; auto.
  - rewrite urn_usub. apply pb_beta; auto.
Qed.

Lemma pb_ubd {A : Set} (s t : ut A) : pb s t → ∀ {B : Set} (f g : A → ut B),
  (∀ x, pb (f x) (g x)) → pb (ubd f s) (ubd g t).
Proof.
  intros H. induction H; intros B f g Hfg.
  - cbn. apply Hfg.
  - cbn. apply pb_k.
  - cbn. apply pb_lam, IHpb. intros [|x]; cbn; [apply pb_var | apply pb_urn, Hfg].
  - cbn. apply pb_app; auto.
  - change (ubd f (ua (ul s) t)) with (ua (ul (ubd (ulift f) s)) (ubd f t)).
    rewrite ubd_usub. apply pb_beta; auto.
    apply IHpb1. intros [|x]; cbn; [apply pb_var | apply pb_urn, Hfg].
Qed.

Definition A_islam {V : Set} (s : ut V) : bool := match s with ul _ => true | _ => false end.
Definition A_unl {V : Set} (ds dt : ut V) : ut V :=
  (match ds in ut V1 return ut V1 → ut V1 with
   | ul b => fun dt => usub b dt
   | uv x => fun dt => ua (uv x) dt
   | ua a b => fun dt => ua (ua a b) dt
   | uk c => fun dt => ua (uk c) dt
   end) dt.
Definition A_dapp {V : Set} (s ds dt : ut V) : ut V := if A_islam s then A_unl ds dt else ua ds dt.

Fixpoint dev {V : Set} (t : ut V) : ut V :=
  match t in ut V' return ut V' with
  | uv x => uv x
  | ul s => ul (dev s)
  | ua s t => A_dapp s (dev s) (dev t)
  | uk c => uk c
  end.

Definition pb_shape {V : Set} (a b : ut V) : Prop :=
  (match a in ut V1 return ut V1 → Prop with
   | uv x => fun b => b = uv x
   | ul s => fun b => ∃ s', b = ul s' ∧ pb s s'
   | ua s t => fun b =>
       (∃ s' t', b = ua s' t' ∧ pb s s' ∧ pb t t') ∨
       (∃ s0 s0' t', s = ul s0 ∧ pb s0 s0' ∧ pb t t' ∧ b = usub s0' t')
   | uk c => fun b => b = uk c
   end) b.

Lemma pb_invert {V : Set} {a b : ut V} : pb a b → pb_shape a b.
Proof.
  intros H. destruct H; cbn.
  - reflexivity.
  - reflexivity.
  - eexists; split; [reflexivity | assumption].
  - left. do 2 eexists. split; [reflexivity | split; assumption].
  - right. do 3 eexists. split; [reflexivity | split; [eassumption | split; [eassumption | reflexivity]]].
Qed.

Lemma pb_dev {V : Set} (s : ut V) : ∀ s', pb s s' → pb s' (dev s).
Proof.
  induction s; intros s' H; pose proof (pb_invert H) as E; cbn in E.
  - subst. cbn. apply pb_var.
  - destruct E as (s'' & -> & H1). cbn. apply pb_lam. apply IHs. assumption.
  - assert (Ebody : ∀ c c' : ut (inc V), s1 = ul c → pb c c' → pb c' (dev c)).
    { intros c c' -> Hc. pose proof (pb_invert (IHs1 _ (pb_lam _ _ Hc))) as K. cbn in K.
      destruct K as (s'' & K1 & K2). apply ul_inj in K1; subst. assumption. }
    destruct s1 as [x|c0|d1 d2|k];
      destruct E as [(a' & b' & -> & H1 & H2) | (cc & cc' & b' & Ec & H1 & H2 & ->)];
      try discriminate Ec.
    + cbn. apply pb_app; auto.
    + pose proof (pb_invert H1) as K. cbn in K. destruct K as (c' & -> & K).
      cbn. apply pb_beta; [eapply Ebody; [reflexivity | exact K] | auto].
    + apply ul_inj in Ec; subst. cbn. unfold usub. apply pb_ubd; [eapply Ebody; [reflexivity | assumption]|].
      intros [|x]; cbn; [apply IHs2; assumption | apply pb_var].
    + cbn. apply pb_app; auto.
    + cbn. apply pb_app; auto.
  - subst. cbn. apply pb_k.
Qed.

Lemma pb_diamond {V : Set} : A_diamond (@pb V).
Proof.
  intros a b c H1 H2. exists (dev a). split; apply pb_dev; assumption.
Qed.

Inductive eta : ∀ {V : Set}, ut V → ut V → Prop :=
| e_root {V : Set} (t : ut V) : eta (ul (ua (urn VS t) (uv VZ))) t
| e_lam {V : Set} (s s' : ut (inc V)) : eta s s' → eta (ul s) (ul s')
| e_appl {V : Set} (s s' t : ut V) : eta s s' → eta (ua s t) (ua s' t)
| e_appr {V : Set} (s t t' : ut V) : eta t t' → eta (ua s t) (ua s t').

Fixpoint size {V : Set} (t : ut V) : nat :=
  match t in ut V' return nat with
  | uv _ => 1
  | ul s => S (size s)
  | ua s t => S (size s + size t)
  | uk _ => 1
  end.

Lemma size_urn {A B : Set} (f : A → B) (t : ut A) : size (urn f t) = size t.
Proof.
  revert B f. induction t; intros B f; cbn; [reflexivity | rewrite IHt; reflexivity | rewrite IHt1, IHt2; reflexivity | reflexivity].
Qed.

Lemma eta_size {V : Set} (s t : ut V) : eta s t → size t < size s.
Proof.
  intros H; induction H; cbn; try lia.
  rewrite size_urn. lia.
Qed.

Lemma urn_pull {A' : Set} (m1 : ut A') : ∀ (A B B' : Set) (e : A → A') (e' : B → B') (f : A → B) (f' : A' → B') (t : ut B),
  (∀ x y, f' x = e' y → ∃ a, x = e a ∧ f a = y) →
  urn f' m1 = urn e' t → ∃ m0 : ut A, m1 = urn e m0 ∧ urn f m0 = t.
Proof.
  induction m1; intros A B B' e e' f f' t Hc H.
  - destruct t; cbn in H; try discriminate H.
    apply uv_inj in H. destruct (Hc _ _ H) as (a & H1 & H2). subst.
    exists (uv a). split; reflexivity.
  - destruct t; cbn in H; try discriminate H.
    apply ul_inj in H.
    destruct (IHm1 _ _ _ (inc_map e) (inc_map e') (inc_map f) (inc_map f') t) as (m0 & H1 & H2).
    + intros [|x] [|y] K; cbn in K; try discriminate K.
      * exists VZ. split; reflexivity.
      * injection K as K. destruct (Hc _ _ K) as (a & K1 & K2). subst. exists (VS a). split; reflexivity.
    + exact H.
    + exists (ul m0). cbn. rewrite <- H1, H2. split; reflexivity.
  - destruct t; cbn in H; try discriminate H.
    apply ua_inj in H; destruct H as [H3 H4].
    destruct (IHm1_1 _ _ _ e e' f f' t1 Hc H3) as (m0 & H1 & H2).
    destruct (IHm1_2 _ _ _ e e' f f' t2 Hc H4) as (n0 & K1 & K2).
    exists (ua m0 n0). cbn. rewrite <- H1, <- K1, H2, K2. split; reflexivity.
  - destruct t; cbn in H; try discriminate H.
    apply uk_inj in H. subst. exists (uk c0). split; reflexivity.
Qed.

Lemma eta_urn {A : Set} (s t : ut A) : eta s t → ∀ {B : Set} (f : A → B), eta (urn f s) (urn f t).
Proof.
  intros H. induction H; intros B f; cbn.
  - match goal with |- eta ?a _ => replace a with (ul (ua (urn VS (urn f t)) (uv VZ))) end.
    + apply e_root.
    + cbn. rewrite !urn_urn. reflexivity.
  - apply e_lam, IHeta.
  - apply e_appl, IHeta.
  - apply e_appr, IHeta.
Qed.

Lemma A_urnS_inj {A : Set} (t t' : ut A) : urn VS t = urn VS t' → t = t'.
Proof.
  intros H. rewrite <- (usub_urn (uk G_unit) t), H, usub_urn. reflexivity.
Qed.

Lemma pb_urn_inv {V : Set} (a a' : ut V) : pb a a' → ∀ (A : Set) (f : A → V) s, a = urn f s →
  ∃ r9, pb s r9 ∧ a' = urn f r9.
Proof.
  intros H. induction H; intros A f s0 E.
  - destruct s0; cbn in E; try discriminate E. exists (uv x0). split; [apply pb_var | exact E].
  - destruct s0; cbn in E; try discriminate E. exists (uk c0). split; [apply pb_k | exact E].
  - destruct s0; cbn in E; try discriminate E. apply ul_inj in E.
    destruct (IHpb _ _ _ E) as (r9 & H1 & H2). exists (ul r9). cbn. rewrite H2. split; [apply pb_lam; assumption | reflexivity].
  - destruct s0; cbn in E; try discriminate E. apply ua_inj in E; destruct E as [E1 E2].
    destruct (IHpb1 _ _ _ E1) as (s1 & H1 & H2). destruct (IHpb2 _ _ _ E2) as (s2 & K1 & K2).
    exists (ua s1 s2). cbn. rewrite H2, K2. split; [apply pb_app; assumption | reflexivity].
  - destruct s0; cbn in E; try discriminate E. apply ua_inj in E; destruct E as [E1 E2].
    destruct s0_1; cbn in E1; try discriminate E1. apply ul_inj in E1.
    destruct (IHpb1 _ _ _ E1) as (s1 & H1 & H2). destruct (IHpb2 _ _ _ E2) as (s2 & K1 & K2).
    exists (usub s1 s2). rewrite urn_usub, <- H2, <- K2. split; [apply pb_beta; assumption | reflexivity].
Qed.

Lemma A_urn_ua {A B : Set} (g : A → B) (s : ut A) x y : urn g s = ua x y →
  ∃ a b, s = ua a b ∧ urn g a = x ∧ urn g b = y.
Proof.
  intros H. destruct s; cbn in H; try discriminate H. apply ua_inj in H. destruct H as [H1 H2].
  do 2 eexists. split; [reflexivity | split; assumption].
Qed.
Lemma A_urn_uv {A B : Set} (g : A → B) (s : ut A) z : urn g s = uv z → ∃ x, s = uv x ∧ g x = z.
Proof.
  intros H. destruct s; cbn in H; try discriminate H. apply uv_inj in H.
  eexists. split; [reflexivity | assumption].
Qed.

Lemma eta_urn_inv {V : Set} (a a' : ut V) : eta a a' → ∀ (A : Set) (f : A → V) s, a = urn f s →
  ∃ r9, eta s r9 ∧ a' = urn f r9.
Proof.
  intros H. induction H; intros A f s0 E.
  - destruct s0; cbn in E; try discriminate E. apply ul_inj in E. symmetry in E.
    destruct (A_urn_ua _ _ _ _ E) as (a1 & b1 & -> & E1 & E2).
    destruct (A_urn_uv _ _ _ E2) as (y & -> & Ey). destruct y; [|cbn in Ey; discriminate Ey].
    destruct (urn_pull a1 _ V (inc V) VS VS f (inc_map f) t) as (m0 & H1 & H2).
    + intros [|x] y K; cbn in K; try discriminate K. injection K as K. exists x. split; [reflexivity | exact K].
    + exact E1.
    + subst. exists m0. split; [apply e_root | reflexivity].
  - destruct s0; cbn in E; try discriminate E. apply ul_inj in E.
    destruct (IHeta _ _ _ E) as (r9 & H1 & H2). exists (ul r9). cbn. rewrite H2. split; [apply e_lam; assumption | reflexivity].
  - destruct s0; cbn in E; try discriminate E. apply ua_inj in E; destruct E as [E1 E2].
    destruct (IHeta _ _ _ E1) as (r9 & H1 & H2). exists (ua r9 s0_2). cbn. rewrite H2, E2. split; [apply e_appl; assumption | reflexivity].
  - destruct s0; cbn in E; try discriminate E. apply ua_inj in E; destruct E as [E1 E2].
    destruct (IHeta _ _ _ E2) as (r9 & H1 & H2). exists (ua s0_1 r9). cbn. rewrite H2, E1. split; [apply e_appr; assumption | reflexivity].
Qed.


Definition eta_shape {V : Set} (a b : ut V) : Prop :=
  (match a in ut V1 return ut V1 → Prop with
   | uv x => fun b => False
   | ul s => fun b => (∃ t, s = ua (urn VS t) (uv VZ) ∧ b = t) ∨ (∃ r9, b = ul r9 ∧ eta s r9)
   | ua s t => fun b => (∃ r9, b = ua r9 t ∧ eta s r9) ∨ (∃ t', b = ua s t' ∧ eta t t')
   | uk c => fun b => False
   end) b.

Lemma eta_invert {V : Set} {a b : ut V} : eta a b → eta_shape a b.
Proof.
  intros H. destruct H; cbn.
  - left. eexists. split; reflexivity.
  - right. eexists. split; [reflexivity | assumption].
  - left. eexists. split; [reflexivity | assumption].
  - right. eexists. split; [reflexivity | assumption].
Qed.

Lemma eta_root_app {V : Set} (m : ut V) b' : eta (ua (urn VS m) (uv VZ)) b' →
  ∃ m', eta m m' ∧ b' = ua (urn VS m') (uv VZ).
Proof.
  intros H. pose proof (eta_invert H) as E. cbn in E.
  destruct E as [(s' & -> & H1) | (t' & -> & H1)].
  - destruct (eta_urn_inv _ _ H1 V VS m eq_refl) as (m' & H2 & ->). exists m'. split; auto.
  - pose proof (eta_invert H1) as E. cbn in E. destruct E.
Qed.

Lemma etas_lam {V : Set} (a b : ut (inc V)) : A_rt eta a b → A_rt eta (ul a) (ul b).
Proof. apply (A_rt_map eta eta (fun x => ul x)). intros x y H. apply e_lam, H. Qed.
Lemma etas_appl {V : Set} (a b c : ut V) : A_rt eta a b → A_rt eta (ua a c) (ua b c).
Proof. apply (A_rt_map eta eta (fun x => ua x c)). intros x y H. apply e_appl, H. Qed.
Lemma etas_appr {V : Set} (a b c : ut V) : A_rt eta b c → A_rt eta (ua a b) (ua a c).
Proof. apply (A_rt_map eta eta (fun x => ua a x)). intros x y H. apply e_appr, H. Qed.

Lemma eta_loc {V : Set} : ∀ a b c : ut V, eta a b → eta a c → ∃ d, A_rt eta b d ∧ A_rt eta c d.
Proof.
  intros a b c D1. revert c. induction D1; intros u D2; pose proof (eta_invert D2) as E; cbn in E.
  - destruct E as [(t0 & E1 & ->) | (s' & -> & H)].
    + apply ua_inj in E1; destruct E1 as [E1 _]. apply A_urnS_inj in E1. subst. exists t0. split; apply A_rt_refl.
    + destruct (eta_root_app _ _ H) as (m' & H1 & ->).
      exists m'. split; apply A_rt_one; [assumption | apply e_root].
  - destruct E as [(t0 & E1 & ->) | (s'' & -> & H)].
    + subst. destruct (eta_root_app _ _ D1) as (m' & H1 & ->).
      exists m'. split; apply A_rt_one; [apply e_root | assumption].
    + destruct (IHD1 _ H) as (d & K1 & K2). exists (ul d). split; apply etas_lam; assumption.
  - destruct E as [(s'' & -> & H) | (t' & -> & H)].
    + destruct (IHD1 _ H) as (d & K1 & K2). exists (ua d t). split; apply etas_appl; assumption.
    + exists (ua s' t'). split; apply A_rt_one; [apply e_appr | apply e_appl]; assumption.
  - destruct E as [(s'' & -> & H) | (t'' & -> & H)].
    + exists (ua s'' t'). split; apply A_rt_one; [apply e_appl | apply e_appr]; assumption.
    + destruct (IHD1 _ H) as (d & K1 & K2). exists (ua s d). split; apply etas_appr; assumption.
Qed.

Lemma eta_conflu {V : Set} : A_conflu (@eta V).
Proof.
  apply (A_newman _ (@size V)).
  - intros a b H. apply eta_size, H.
  - apply eta_loc.
Qed.

(** * eta/substitution *)
Lemma etas_urn {A B : Set} (f : A → B) (s t : ut A) : A_rt eta s t → A_rt eta (urn f s) (urn f t).
Proof. apply (A_rt_map eta eta (urn f)). intros x y H. apply eta_urn, H. Qed.

Lemma eta_ubd1 {A : Set} (s t : ut A) : eta s t → ∀ {B : Set} (f : A → ut B), eta (ubd f s) (ubd f t).
Proof.
  intros H. induction H; intros B f; cbn.
  - match goal with |- eta ?a _ => replace a with (ul (ua (urn VS (ubd f t)) (uv VZ))) end.
    + apply e_root.
    + cbn. rewrite ubd_urn, urn_ubd. reflexivity.
  - apply e_lam, IHeta.
  - apply e_appl, IHeta.
  - apply e_appr, IHeta.
Qed.

Lemma etas_ubd2 {A : Set} (t : ut A) : ∀ {B : Set} (f g : A → ut B),
  (∀ x, A_rt eta (f x) (g x)) → A_rt eta (ubd f t) (ubd g t).
Proof.
  induction t; intros B f g H; cbn.
  - apply H.
  - apply etas_lam. apply IHt. intros [|x]; cbn; [apply A_rt_refl | apply etas_urn, H].
  - eapply A_rt_trans; [apply etas_appl | apply etas_appr]; [apply IHt1 | apply IHt2]; assumption.
  - apply A_rt_refl.
Qed.

Lemma etas_ubd {A B : Set} (f g : A → ut B) (t t' : ut A) :
  A_rt eta t t' → (∀ x, A_rt eta (f x) (g x)) → A_rt eta (ubd f t) (ubd g t').
Proof.
  intros H K. eapply A_rt_trans; [|apply etas_ubd2, K].
  apply (A_rt_map eta eta (ubd f)); [|exact H]. intros x y Hx. apply eta_ubd1, Hx.
Qed.

(** * Commutation *)
Lemma A_usub_ren {V : Set} (c : ut (inc V)) : usub (urn (inc_map VS) c) (uv VZ) = c.
Proof.
  unfold usub. rewrite ubd_urn. rewrite (ubd_ext _ (fun x => uv x)); [apply ubd_var|].
  intros [|x]; reflexivity.
Qed.

Lemma A_inv_beta_eta {V : Set} (m : ut V) b' : pb (ua (urn VS m) (uv VZ)) b' →
  (∃ m', pb m m' ∧ b' = ua (urn VS m') (uv VZ)) ∨ (∃ c c1, m = ul c ∧ pb c c1 ∧ b' = c1).
Proof.
  intros H. pose proof (pb_invert H) as E. cbn in E.
  destruct E as [(s' & t' & -> & H1 & H2) | (s0 & s0' & t' & E1 & H1 & H2 & ->)].
  - left. destruct (pb_urn_inv _ _ H1 V VS m eq_refl) as (m' & K1 & ->).
    pose proof (pb_invert H2) as E. cbn in E. subst. exists m'. split; reflexivity || assumption.
  - right. pose proof (pb_invert H2) as E. cbn in E. subst t'.
    destruct m; cbn in E1; try discriminate E1. apply ul_inj in E1. subst s0.
    destruct (pb_urn_inv _ _ H1 _ (inc_map VS) m eq_refl) as (c1 & K1 & ->).
    exists m, c1. split; [reflexivity | split; [exact K1 | apply A_usub_ren]].
Qed.

Lemma comm_main : ∀ n (V : Set) (s : ut V), size s < n → ∀ t u, eta s t → pb s u →
  ∃ v, pb t v ∧ A_rt eta u v.
Proof.
  induction n as [|n IH]; intros V s Hs t u D H; [lia|].
  pose proof (eta_invert D) as ED; pose proof (pb_invert H) as EP.
  destruct s as [V1 x|V1 s0|V1 s1 s2|V1 k]; cbn in ED, EP; cbn in Hs.
  - destruct ED.
  - destruct EP as (u' & -> & Hu).
    destruct ED as [(t0 & -> & ->) | (t' & -> & Ht)].
    + destruct (A_inv_beta_eta _ _ Hu) as [(m' & H1 & ->) | (c & c1 & -> & H1 & ->)].
      * exists m'. split; [exact H1 | apply A_rt_one, e_root].
      * exists (ul c1). split; [apply pb_lam; exact H1 | apply A_rt_refl].
    + destruct (IH _ s0 ltac:(lia) _ _ Ht Hu) as (v & K1 & K2).
      exists (ul v). split; [apply pb_lam | apply etas_lam]; assumption.
  - destruct ED as [(s' & -> & Hs') | (t' & -> & Ht')];
      destruct EP as [(u1 & u2 & -> & H1 & H2) | (s0 & s0' & t'' & -> & H1 & H2 & ->)].
    + destruct (IH _ s1 ltac:(lia) _ _ Hs' H1) as (v1 & K1 & K2).
      exists (ua v1 u2). split; [apply pb_app; assumption | apply etas_appl; assumption].
    + pose proof (eta_invert Hs') as E; cbn in E.
      destruct E as [(m & Em & ->) | (s1' & -> & Hs1)].
      * subst s0. destruct (A_inv_beta_eta _ _ H1) as [(m' & Hm & ->) | (c & c1 & -> & Hc & ->)].
        -- exists (ua m' t''). split; [apply pb_app; assumption|].
           replace (usub (ua (urn VS m') (uv VZ)) t'') with (ua m' t'');
             [apply A_rt_refl | unfold usub; cbn; rewrite usub_urn; reflexivity].
        -- exists (usub c1 t''). split; [apply pb_beta; assumption | apply A_rt_refl].
      * destruct (IH _ s0 ltac:(cbn in Hs; lia) _ _ Hs1 H1) as (v1 & K1 & K2).
        exists (usub v1 t''). split; [apply pb_beta; assumption|].
        apply etas_ubd; [exact K2 | intros x; apply A_rt_refl].
    + destruct (IH _ s2 ltac:(lia) _ _ Ht' H2) as (v2 & K1 & K2).
      exists (ua u1 v2). split; [apply pb_app; assumption | apply etas_appr; assumption].
    + destruct (IH _ s2 ltac:(lia) _ _ Ht' H2) as (v2 & K1 & K2).
      exists (usub s0' v2). split; [apply pb_beta; assumption|].
      apply etas_ubd; [apply A_rt_refl | intros [|x]; cbn; [exact K2 | apply A_rt_refl]].
  - destruct ED.
Qed.

Lemma comm_step {V : Set} (s t u : ut V) : eta s t → pb s u → ∃ v, pb t v ∧ A_rt eta u v.
Proof. intros H H0. exact (comm_main (S (size s)) V s (le_n _) t u H H0). Qed.

Lemma comm_ep {V : Set} (s t : ut V) : A_rt eta s t → ∀ u, pb s u → ∃ w, pb t w ∧ A_rt eta u w.
Proof.
  intros H. induction H as [|a a1 b Ha H IHA]; intros u Hu.
  - exists u. split; [assumption | apply A_rt_refl].
  - destruct (comm_step _ _ _ Ha Hu) as (w0 & K1 & K2).
    destruct (IHA _ K1) as (w & L1 & L2). exists w. split; [assumption | eapply A_rt_trans; eassumption].
Qed.

Lemma comm_rt {V : Set} (s t u : ut V) : A_rt eta s t → A_rt pb s u → ∃ v, A_rt pb t v ∧ A_rt eta u v.
Proof.
  intros H K. revert t H. induction K as [|a a1 b Ha K IHK]; intros t H.
  - exists t. split; [apply A_rt_refl | assumption].
  - destruct (comm_ep _ _ H _ Ha) as (w & L1 & L2).
    destruct (IHK _ L2) as (v & M1 & M2). exists v. split; [eapply A_rt_step; eassumption | assumption].
Qed.

(** * Combined reduction *)
Definition cstep {V : Set} (a b : ut V) : Prop := pb a b ∨ eta a b.
Definition red {V : Set} : ut V → ut V → Prop := A_rt cstep.

Lemma red_conflu {V : Set} : A_conflu (@cstep V).
Proof.
  set (Q := fun a b : ut V => A_rt pb a b ∨ A_rt eta a b).
  assert (HD : A_diamond Q).
  { intros a b c [H1|H1] [H2|H2].
    - destruct (A_diamond_conflu _ pb_diamond _ _ _ H1 H2) as (d & K1 & K2). exists d. split; left; assumption.
    - destruct (comm_rt _ _ _ H2 H1) as (d & K1 & K2). exists d. split; [right; assumption | left; assumption].
    - destruct (comm_rt _ _ _ H1 H2) as (d & K1 & K2). exists d. split; [left; assumption | right; assumption].
    - destruct (eta_conflu _ _ _ H1 H2) as (d & K1 & K2). exists d. split; right; assumption. }
  pose proof (A_diamond_conflu _ HD) as HC.
  intros a b c H1 H2.
  assert (up : ∀ x y, A_rt cstep x y → A_rt Q x y).
  { intros x y H. apply (A_rt_mono cstep Q); [|exact H]. intros p q [K|K]; [left | right]; apply A_rt_one, K. }
  assert (down : ∀ x y, A_rt Q x y → A_rt cstep x y).
  { intros x y H. induction H; [apply A_rt_refl|]. eapply A_rt_trans; [|exact IHA_rt].
    destruct H as [K|K]; [apply (A_rt_mono pb cstep); [intros p q Hp; left; exact Hp | exact K] | apply (A_rt_mono eta cstep); [intros p q Hp; right; exact Hp | exact K]]. }
  destruct (HC _ _ _ (up _ _ H1) (up _ _ H2)) as (d & K1 & K2). exists d. split; apply down; assumption.
Qed.

Lemma red_refl {V : Set} (a : ut V) : red a a. Proof. apply A_rt_refl. Qed.
Lemma red_trans {V : Set} (a b c : ut V) : red a b → red b c → red a c. Proof. apply A_rt_trans. Qed.
Lemma red_one {V : Set} (a b : ut V) : cstep a b → red a b. Proof. apply A_rt_one. Qed.

Lemma red_lam {V : Set} (a b : ut (inc V)) : red a b → red (ul a) (ul b).
Proof.
  apply (A_rt_map cstep cstep (fun x => ul x)). intros x y [H|H]; [left; apply pb_lam | right; apply e_lam]; exact H.
Qed.
Lemma red_appl {V : Set} (a b c : ut V) : red a b → red (ua a c) (ua b c).
Proof.
  apply (A_rt_map cstep cstep (fun x => ua x c)). intros x y [H|H]; [left; apply pb_app; [exact H | apply pb_refl] | right; apply e_appl; exact H].
Qed.
Lemma red_appr {V : Set} (a b c : ut V) : red b c → red (ua a b) (ua a c).
Proof.
  apply (A_rt_map cstep cstep (fun x => ua a x)). intros x y [H|H]; [left; apply pb_app; [apply pb_refl | exact H] | right; apply e_appr; exact H].
Qed.

Lemma conv_red {V : Set} (s t : ut V) : conv s t → ∃ v, red s v ∧ red t v.
Proof.
  intros H. induction H.
  - exists t. split; apply red_refl.
  - destruct IHconv as (v & H1 & H2). exists v. split; assumption.
  - destruct IHconv1 as (v1 & H1 & H2). destruct IHconv2 as (v2 & K1 & K2).
    destruct (red_conflu _ _ _ H2 K1) as (w & L1 & L2). exists w. split; eapply red_trans; eassumption.
  - destruct IHconv as (v & H1 & H2). exists (ul v). split; apply red_lam; assumption.
  - destruct IHconv1 as (v1 & H1 & H2). destruct IHconv2 as (v2 & K1 & K2).
    exists (ua v1 v2). split; (eapply red_trans; [apply red_appl; eassumption | apply red_appr; eassumption]).
  - exists (usub s t). split; [|apply red_refl]. apply red_one. left. apply pb_beta; apply pb_refl.
  - exists s. split; [|apply red_refl]. apply red_one. right. apply e_root.
Qed.

Lemma pb_conv {V : Set} (s t : ut V) : pb s t → conv s t.
Proof.
  intros H. induction H.
  - apply cv_refl.
  - apply cv_refl.
  - apply cv_lam, IHpb.
  - apply cv_app; assumption.
  - eapply cv_trans; [|apply cv_beta]. apply cv_app; [apply cv_lam; assumption | assumption].
Qed.

Lemma eta_conv {V : Set} (s t : ut V) : eta s t → conv s t.
Proof.
  intros H. induction H.
  - apply cv_eta.
  - apply cv_lam, IHeta.
  - apply cv_app; [assumption | apply cv_refl].
  - apply cv_app; [apply cv_refl | assumption].
Qed.

Lemma red_conv {V : Set} (s t : ut V) : red s t → conv s t.
Proof.
  intros H. induction H; [apply cv_refl|]. eapply cv_trans; [|exact IHA_rt].
  destruct H as [K|K]; [apply pb_conv | apply eta_conv]; exact K.
Qed.

(** * Shape of reducts of constant-headed spines *)
Lemma uapps_nil {V : Set} (h : ut V) : uapps h nil = h. Proof. reflexivity. Qed.
Lemma uapps_snoc {V : Set} (h : ut V) l x : uapps h (l ++ x :: nil) = ua (uapps h l) x.
Proof. unfold uapps. rewrite fold_left_app. reflexivity. Qed.

Lemma A_rev_cases {X : Type} (l : list X) : l = nil ∨ ∃ l0 x, l = l0 ++ x :: nil.
Proof.
  induction l using rev_ind; [left; reflexivity | right; eexists _, _; reflexivity].
Qed.

Lemma A_apps_not_ul {V : Set} c (l : list (ut V)) (s : ut (inc V)) : uapps (uk c) l = ul s → False.
Proof.
  intros H. destruct (A_rev_cases l) as [-> | (l0 & x & ->)].
  - discriminate H.
  - rewrite uapps_snoc in H. discriminate H.
Qed.

Lemma A_F2_refl {X : Type} (R : X → X → Prop) : (∀ a, R a a) → ∀ l, Forall2 R l l.
Proof. intros H l. induction l; constructor; auto. Qed.
Lemma A_F2_mono {X : Type} (R S : X → X → Prop) : (∀ a b, R a b → S a b) → ∀ l l', Forall2 R l l' → Forall2 S l l'.
Proof. intros H l l' F. induction F; constructor; auto. Qed.
Lemma A_F2_sym {X : Type} (R : X → X → Prop) : (∀ a b, R a b → R b a) → ∀ l l', Forall2 R l l' → Forall2 R l' l.
Proof. intros H l l' F. induction F; constructor; auto. Qed.
Lemma A_F2_trans {X : Type} (R : X → X → Prop) : (∀ a b c, R a b → R b c → R a c) →
  ∀ l l' l'', Forall2 R l l' → Forall2 R l' l'' → Forall2 R l l''.
Proof.
  intros H l l' l'' F. revert l''. induction F; intros l'' G; inversion G; subst; constructor; eauto.
Qed.
Lemma A_F2_app {X : Type} (R : X → X → Prop) l l' m m' : Forall2 R l l' → Forall2 R m m' → Forall2 R (l ++ m) (l' ++ m').
Proof. intros F. induction F; intros G; cbn; [exact G | constructor; auto]. Qed.

Lemma pb_apps {V : Set} c (l : list (ut V)) : ∀ r, pb (uapps (uk c) l) r → ∃ l', r = uapps (uk c) l' ∧ Forall2 pb l l'.
Proof.
  induction l as [|x l IH] using rev_ind; intros r H.
  - pose proof (pb_invert H) as E. cbn in E. subst. exists nil. split; [reflexivity | constructor].
  - rewrite uapps_snoc in H. pose proof (pb_invert H) as E. cbn in E.
    destruct E as [(a & b & -> & H1 & H2) | (s0 & s0' & t' & E1 & _)]; [|exfalso; eapply A_apps_not_ul; exact E1].
    destruct (IH _ H1) as (l' & -> & F). exists (l' ++ b :: nil). rewrite uapps_snoc.
    split; [reflexivity | apply A_F2_app; [exact F | constructor; [exact H2 | constructor]]].
Qed.

Lemma eta_apps {V : Set} c (l : list (ut V)) : ∀ r, eta (uapps (uk c) l) r → ∃ l', r = uapps (uk c) l' ∧ Forall2 (A_rt eta) l l'.
Proof.
  induction l as [|x l IH] using rev_ind; intros r H.
  - pose proof (eta_invert H) as E. cbn in E. destruct E.
  - rewrite uapps_snoc in H. pose proof (eta_invert H) as E. cbn in E.
    destruct E as [(a & -> & H1) | (t' & -> & H1)].
    + destruct (IH _ H1) as (l' & -> & F). exists (l' ++ x :: nil). rewrite uapps_snoc.
      split; [reflexivity | apply A_F2_app; [exact F | constructor; [apply A_rt_refl | constructor]]].
    + exists (l ++ t' :: nil). rewrite uapps_snoc.
      split; [reflexivity | apply A_F2_app; [apply A_F2_refl; intros; apply A_rt_refl | constructor; [apply A_rt_one; exact H1 | constructor]]].
Qed.

Lemma cstep_apps {V : Set} c (l : list (ut V)) r : cstep (uapps (uk c) l) r → ∃ l', r = uapps (uk c) l' ∧ Forall2 red l l'.
Proof.
  intros [H|H].
  - destruct (pb_apps _ _ _ H) as (l' & E & F). exists l'. split; [exact E|].
    eapply A_F2_mono; [|exact F]. intros a b K. apply red_one. left. exact K.
  - destruct (eta_apps _ _ _ H) as (l' & E & F). exists l'. split; [exact E|].
    eapply A_F2_mono; [|exact F]. intros a b K. eapply A_rt_mono; [|exact K]. intros p q Hp. right. exact Hp.
Qed.

Lemma red_apps {V : Set} c (a r : ut V) : red a r → ∀ l, a = uapps (uk c) l → ∃ l', r = uapps (uk c) l' ∧ Forall2 red l l'.
Proof.
  intros H. induction H as [|a a1 b Ha H IHA]; intros l E.
  - exists l. split; [exact E | apply A_F2_refl; intros; apply red_refl].
  - subst. destruct (cstep_apps _ _ _ Ha) as (l1 & E1 & F1). destruct (IHA l1 E1) as (l2 & E2 & F2).
    exists l2. split; [exact E2 | eapply A_F2_trans; [exact red_trans | exact F1 | exact F2]].
Qed.

Lemma uapps_inj {V : Set} c c' (l l' : list (ut V)) : uapps (uk c) l = uapps (uk c') l' → c = c' ∧ l = l'.
Proof.
  revert l'. induction l as [|x l IH] using rev_ind; intros l' E.
  - destruct (A_rev_cases l') as [-> | (l0 & y & ->)].
    + rewrite !uapps_nil in E. apply uk_inj in E. subst. split; reflexivity.
    + rewrite uapps_nil, uapps_snoc in E. discriminate E.
  - rewrite uapps_snoc in E. destruct (A_rev_cases l') as [-> | (l0 & y & ->)].
    + rewrite uapps_nil in E. discriminate E.
    + rewrite uapps_snoc in E. apply ua_inj in E. destruct E as [E1 E2].
      destruct (IH _ E1) as (-> & ->). subst. split; reflexivity.
Qed.

Lemma conv_apps_inj {V : Set} c c' (l l' : list (ut V)) :
  conv (uapps (uk c) l) (uapps (uk c') l') → c = c' ∧ Forall2 conv l l'.
Proof.
  intros H. destruct (conv_red _ _ H) as (v & H1 & H2).
  destruct (red_apps _ _ _ H1 _ eq_refl) as (l1 & E1 & F1).
  destruct (red_apps _ _ _ H2 _ eq_refl) as (l2 & E2 & F2).
  rewrite E1 in E2. destruct (uapps_inj _ _ _ _ E2) as (-> & ->).
  split; [reflexivity|].
  eapply A_F2_trans; [exact (fun a b c => cv_trans a b c) | | ].
  - eapply A_F2_mono; [|exact F1]. intros a b K. apply red_conv, K.
  - apply A_F2_sym; [intros a b K; apply cv_sym, K|].
    eapply A_F2_mono; [|exact F2]. intros a b K. apply red_conv, K.
Qed.


(* ---- part C1 ---- *)

Definition tctag {κ} (c : tctor κ) : utag :=
  match c with
  | tc_unit => G_unit | tc_void => G_void | tc_arr => G_arr | tc_sum => G_sum
  | tc_prod => G_prod | tc_all κ => G_all κ | tc_xist κ => G_xist κ | tc_rec κ => G_rec κ
  end.

Fixpoint er {κ} {Δ : Ctx kind} (τ : typ κ Δ) {struct τ} : ut (dom Δ) :=
  match τ with
  | t_var κ x EQ => uv x
  | t_lam τ => ul (er τ)
  | t_app σ τ => ua (er σ) (er τ)
  | t_ctor c => uk (tctag c)
  | t_carr ψ τ => uapps (uk G_carr) (cenc (erc ψ) :: er τ :: nil)
  | t_cprod ψ τ => uapps (uk G_cprod) (cenc (erc ψ) :: er τ :: nil)
  end
with erc {Δ : Ctx kind} (φ : constr Δ) {struct φ} : ucon (dom Δ) :=
  match φ with
  | c_eq κ τ₁ τ₂ => mkC κ (er τ₁) (er τ₂)
  end.

Scheme type_ind2 := Induction for type Sort Prop
with constr_ind2 := Induction for constr Sort Prop.
Combined Scheme type_constr_ind from type_ind2, constr_ind2.

Lemma urn_cenc {A B : Set} (f : A → B) (c : ucon A) : urn f (cenc c) = cenc (crn f c).
Proof. unfold cenc; rewrite urn_apps; reflexivity. Qed.

Lemma ubd_cenc {A B : Set} (f : A → ut B) (c : ucon A) : ubd f (cenc c) = cenc (cbd f c).
Proof. unfold cenc; rewrite ubd_apps; reflexivity. Qed.

Lemma er_tmap_all : ∀ Δ₁,
  (∀ κ (τ : typ κ Δ₁) Δ₂ (δ : Binding.Intrinsic.Arr Δ₁ Δ₂),
      er (tmap δ τ) = urn (Binding.Intrinsic.apply_arr δ) (er τ)) ∧
  (∀ (φ : constr Δ₁) Δ₂ (δ : Binding.Intrinsic.Arr Δ₁ Δ₂),
      erc (cmap δ φ) = crn (Binding.Intrinsic.apply_arr δ) (erc φ)).
Proof.
  intros Δ₁.
  refine (type_constr_ind
    (fun Δ κ τ => ∀ Δ₂ (δ : Binding.Intrinsic.Arr Δ Δ₂), er (tmap δ τ) = urn (Binding.Intrinsic.apply_arr δ) (er τ))
    (fun Δ φ => ∀ Δ₂ (δ : Binding.Intrinsic.Arr Δ Δ₂), erc (cmap δ φ) = crn (Binding.Intrinsic.apply_arr δ) (erc φ))
    _ _ _ _ _ _ _ Δ₁).
  - intros; reflexivity.
  - intros Δ κₐ κᵣ τ IH Δ₂ δ. cbn [tmap er urn]. f_equal. exact (IH _ (δ ↑)).
  - intros Δ κₐ κᵣ σ IHσ τ IHτ Δ₂ δ. cbn [tmap er]. cbn [urn]. f_equal; auto.
  - intros; reflexivity.
  - intros Δ ψ IHψ τ IHτ Δ₂ δ. cbn [tmap er]. rewrite urn_apps. cbn [map]. rewrite urn_cenc, IHψ, IHτ. reflexivity.
  - intros Δ ψ IHψ τ IHτ Δ₂ δ. cbn [tmap er]. rewrite urn_apps. cbn [map]. rewrite urn_cenc, IHψ, IHτ. reflexivity.
  - intros Δ κ τ₁ IH₁ τ₂ IH₂ Δ₂ δ. cbn [cmap erc crn]. cbn. rewrite IH₁, IH₂. reflexivity.
Qed.

Notation Sb Δ₁ Δ₂ := (@Binding.Intrinsic.Sub kind (@typ) IPC_typ Δ₁ Δ₂).

Definition evar {Δ₁ Δ₂ : Ctx kind} (ρ : Sb Δ₁ Δ₂) : dom Δ₁ → ut (dom Δ₂) :=
  fun x => er (Binding.Intrinsic.apply_sub ρ (Binding.Intrinsic.arr Δ₁ x) x eq_refl).

Lemma er_shift {Δ : Ctx kind} {κ v} (τ : typ κ Δ) :
  er (shift (Arr := Binding.Intrinsic.Arr) (Inc := extC v) τ) = urn VS (er τ).
Proof.
  unfold shift. cbn [fmap FMap_typ].
  exact (proj1 (er_tmap_all Δ) κ τ _ _).
Qed.

Lemma evar_lift {Δ₁ Δ₂ : Ctx kind} (κ : kind) (ρ : Sb Δ₁ Δ₂) (x : dom (extC κ Δ₁)) :
  evar (lift (Arr := @Binding.Intrinsic.Sub kind (@typ) IPC_typ) (G := extC κ) ρ) x = ulift (evar ρ) x.
Proof.
  destruct x as [|y]; [reflexivity|].
  unfold evar. cbn [ulift]. simpl. 
  apply er_shift.
Qed.

Lemma er_tbind_all : ∀ Δ₁,
  (∀ κ (τ : typ κ Δ₁) Δ₂ (ρ : Sb Δ₁ Δ₂), er (tbind ρ τ) = ubd (evar ρ) (er τ)) ∧
  (∀ (φ : constr Δ₁) Δ₂ (ρ : Sb Δ₁ Δ₂), erc (cbind ρ φ) = cbd (evar ρ) (erc φ)).
Proof.
  intros Δ₁.
  refine (type_constr_ind
    (fun Δ κ τ => ∀ Δ₂ (ρ : Sb Δ Δ₂), er (tbind ρ τ) = ubd (evar ρ) (er τ))
    (fun Δ φ => ∀ Δ₂ (ρ : Sb Δ Δ₂), erc (cbind ρ φ) = cbd (evar ρ) (erc φ))
    _ _ _ _ _ _ _ Δ₁).
  - intros Δ κ x EQ Δ₂ ρ. cbn [tbind er ubd]. subst κ. reflexivity.
  - intros Δ κₐ κᵣ τ IH Δ₂ ρ. cbn [tbind er ubd]. f_equal.
    rewrite (IH _ (lift (Arr := @Binding.Intrinsic.Sub kind (@typ) IPC_typ) (G := extC κₐ) ρ)).
    apply ubd_ext. intros x. apply evar_lift.
  - intros Δ κₐ κᵣ σ IHσ τ IHτ Δ₂ ρ. cbn [tbind er ubd]. f_equal; auto.
  - intros; reflexivity.
  - intros Δ ψ IHψ τ IHτ Δ₂ ρ. cbn [tbind er]. rewrite ubd_apps. cbn [map]. rewrite ubd_cenc, IHψ, IHτ. reflexivity.
  - intros Δ ψ IHψ τ IHτ Δ₂ ρ. cbn [tbind er]. rewrite ubd_apps. cbn [map]. rewrite ubd_cenc, IHψ, IHτ. reflexivity.
  - intros Δ κ τ₁ IH₁ τ₂ IH₂ Δ₂ ρ. cbn [cbind erc cbd]. rewrite IH₁, IH₂. reflexivity.
Qed.

Lemma er_subst {Δ : Ctx kind} {κₐ κᵣ} (τ : typ κᵣ (extC κₐ Δ)) (σ : typ κₐ Δ) :
  er (subst τ σ) = usub (er τ) (er σ).
Proof.
  unfold subst, usub. change (er (tbind (mk_subst σ) τ) = ubd (ucons (er σ)) (er τ)).
  rewrite (proj1 (er_tbind_all _) _ τ _ _).
  apply ubd_ext. intros [|y]; reflexivity.
Qed.

Lemma er_cmap_shift {Δ : Ctx kind} {v} (ψ : constr Δ) :
  erc (shift (Arr := Binding.Intrinsic.Arr) (Inc := extC v) ψ) = crn VS (erc ψ).
Proof.
  unfold shift. cbn [fmap FMap_constr].
  exact (proj2 (er_tmap_all Δ) ψ _ _).
Qed.

Lemma map_erc_shift {Δ : Ctx kind} {v} (Ψ : list (constr Δ)) :
  map erc (map (shift (Arr := Binding.Intrinsic.Arr) (Inc := extC v)) Ψ) = map (crn VS) (map erc Ψ).
Proof.
  induction Ψ as [|ψ Ψ IH]; [reflexivity|].
  cbn [map]. rewrite er_cmap_shift, IH. reflexivity.
Qed.

Lemma er_tctd {Δ : Ctx kind} {κ κ'} (τ : typ κ Δ) (c : tctor κ') :
  tctd τ c → ∃ l, er τ = uapps (uk (tctag c)) l.
Proof.
  intros H; induction H.
  - exists nil. reflexivity.
  - match goal with IH : ∃ l, _ |- _ => destruct IH as [l IHe] end.
    exists (l ++ er τ :: nil).
    cbn [er]. rewrite IHe. unfold uapps. rewrite fold_left_app. reflexivity.
Qed.

Lemma tctag_kind {κ₁ κ₂} (c₁ : tctor κ₁) (c₂ : tctor κ₂) : tctag c₁ = tctag c₂ → κ₁ = κ₂.
Proof.
  destruct c₁, c₂; cbn [tctag]; intros H; try discriminate; try reflexivity;
    injection H as H; subst; reflexivity.
Qed.

Lemma cdiscrK_tag {κ₁ κ₂} (c₁ : tctor κ₁) (c₂ : tctor κ₂) : cdiscrK c₁ c₂ → tctag c₁ ≠ tctag c₂.
Proof.
  intros HD Heq. unfold cdiscrK in HD.
  destruct (kindEqDec.eq_dec κ₁ κ₂) as [EQ|NEQ].
  - subst. cbn in HD. destruct HD; discriminate.
  - apply NEQ. eapply tctag_kind; eauto.
Qed.

Lemma urel_of_rel_app {Δ : Ctx kind} κ₁ (σ₁ σ₂ : typ κ₁ Δ) κ₂ (τ₁ τ₂ : typ κ₂ Δ) :
  rel_app κ₁ σ₁ σ₂ κ₂ τ₁ τ₂ → urel (er σ₁) (er σ₂) (er τ₁) (er τ₂).
Proof.
  intros H; induction H.
  - constructor.
  - cbn [er]. constructor. assumption.
Qed.

Lemma er_rec_type {Δ : Ctx kind} κ (τ : typ κ (extC κ Δ)) :
  er (rec_type Δ κ τ) = trec κ (er τ).
Proof. reflexivity. Qed.

Lemma udiscr_of_tdiscr {Δ : Ctx kind} (ψ : constr Δ) : tdiscr ψ → udiscr (erc ψ).
Proof.
  intros H; destruct H; cbn [erc]; unfold udiscr; cbn [ca cb].
  - destruct (er_tctd _ _ HI₁) as [l₁ E₁], (er_tctd _ _ HI₂) as [l₂ E₂].
    exists (tctag c₁), (tctag c₂), l₁, l₂. split; [exact E₁|]. split; [exact E₂|]. eapply cdiscrK_tag; eauto.
  - destruct (er_tctd _ _ HI) as [l E].
    exists G_carr, (tctag c), (cenc (erc ψ) :: er τ :: nil), l. cbn [er]. split; [reflexivity|]. split; [exact E|]. destruct c; discriminate.
  - destruct (er_tctd _ _ HI) as [l E].
    exists (tctag c), G_carr, l, (cenc (erc ψ) :: er τ :: nil). cbn [er]. split; [exact E|]. split; [reflexivity|]. destruct c; discriminate.
  - destruct (er_tctd _ _ HI) as [l E].
    exists G_cprod, (tctag c), (cenc (erc ψ) :: er τ :: nil), l. cbn [er]. split; [reflexivity|]. split; [exact E|]. destruct c; discriminate.
  - destruct (er_tctd _ _ HI) as [l E].
    exists (tctag c), G_cprod, l, (cenc (erc ψ) :: er τ :: nil). cbn [er]. split; [exact E|]. split; [reflexivity|]. destruct c; discriminate.
  - exists G_carr, G_cprod, (cenc (erc ψ₁) :: er τ₁ :: nil), (cenc (erc ψ₂) :: er τ₂ :: nil). cbn [er]. repeat split; [discriminate].
  - exists G_cprod, G_carr, (cenc (erc ψ₂) :: er τ₂ :: nil), (cenc (erc ψ₁) :: er τ₁ :: nil). cbn [er]. repeat split; [discriminate].
Qed.

(* ---- part C2 ---- *)

Lemma Forall2_last {A B} (R : A → B → Prop) (l : list A) (l' : list B) a b :
  Forall2 R (l ++ a :: nil) (l' ++ b :: nil) → Forall2 R l l' ∧ R a b.
Proof.
  intros H. apply Forall2_app_inv_l in H. destruct H as (l21 & l22 & H1 & H2 & E).
  inversion H2; subst. match goal with H : Forall2 _ nil _ |- _ => inversion H; subst end.
  apply app_inj_tail in E. destruct E as [<- <-]. split; assumption.
Qed.

Lemma conv_apps_cong {V : Set} (h h' : ut V) l l' :
  conv h h' → Forall2 conv l l' → conv (uapps h l) (uapps h' l').
Proof.
  intros Hh Hl. revert h h' Hh. induction Hl as [|x y l l' Hxy Hl IH]; intros h h' Hh; cbn [uapps fold_left]; [exact Hh|].
  apply IH. apply cv_app; assumption.
Qed.

Lemma ubd_apps_k {A B : Set} (θ : A → ut B) c l : ubd θ (uapps (uk c) l) = uapps (uk c) (map (ubd θ) l).
Proof. rewrite ubd_apps. reflexivity. Qed.

Lemma ent_c_refl {V : Set} (Ψ : list (ucon V)) κ (a : ut V) : ent Ψ (mkC κ a a).
Proof. intros W θ _. unfold ctrue. cbn. apply cv_refl. Qed.

Lemma ent_c_symm {V : Set} (Ψ : list (ucon V)) κ κ' (a b : ut V) : ent Ψ (mkC κ a b) → ent Ψ (mkC κ' b a).
Proof. intros H W θ Hs. specialize (H W θ Hs). unfold ctrue in *. cbn in *. apply cv_sym; assumption. Qed.

Lemma ent_c_trans {V : Set} (Ψ : list (ucon V)) κ κ' κ'' (a b c : ut V) :
  ent Ψ (mkC κ a b) → ent Ψ (mkC κ' b c) → ent Ψ (mkC κ'' a c).
Proof.
  intros H1 H2 W θ Hs. specialize (H1 W θ Hs); specialize (H2 W θ Hs). unfold ctrue in *. cbn in *.
  eapply cv_trans; eauto.
Qed.

Lemma ent_c_app {V : Set} (Ψ : list (ucon V)) κ₁ κ₂ κ₃ (a b a' b' : ut V) :
  ent Ψ (mkC κ₁ a b) → ent Ψ (mkC κ₂ a' b') → ent Ψ (mkC κ₃ (ua a a') (ua b b')).
Proof.
  intros H1 H2 W θ Hs. specialize (H1 W θ Hs); specialize (H2 W θ Hs). unfold ctrue in *. cbn in *.
  apply cv_app; assumption.
Qed.

Lemma ent_c_lam {V : Set} (Ψ : list (ucon V)) κ κ' (a b : ut (inc V)) :
  ent (map (crn VS) Ψ) (mkC κ a b) → ent Ψ (mkC κ' (ul a) (ul b)).
Proof.
  intros H W θ Hs. unfold ctrue. cbn [cbd ca cb]. cbn [ubd].
  apply cv_lam.
  assert (H' := H (inc W) (ulift θ)). unfold ctrue in H'. cbn in H'. apply H'.
  intros ψ' Hin. apply in_map_iff in Hin. destruct Hin as [ψ [<- Hin]].
  specialize (Hs ψ Hin). unfold ctrue in *. destruct ψ as [k x y]. cbn in *.
  rewrite !ubd_urn.
  assert (E : ∀ z : ut V, ubd (fun x0 => ulift θ (VS x0)) z = urn VS (ubd θ z)).
  { intros z. rewrite urn_ubd. apply ubd_ext. intros x0; reflexivity. }
  rewrite E, E. apply conv_urn. exact Hs.
Qed.

Lemma ent_c_eta {V : Set} (Ψ : list (ucon V)) κ (a : ut V) :
  ent Ψ (mkC κ a (ul (ua (urn VS a) (uv VZ)))).
Proof.
  intros W θ Hs. unfold ctrue. cbn [cbd ca cb]. cbn [ubd].
  apply cv_sym. 
  assert (E : ubd (ulift θ) (urn VS a) = urn VS (ubd θ a)).
  { rewrite ubd_urn, urn_ubd. apply ubd_ext. intros x; reflexivity. }
  cbn [ubd ulift]. rewrite E. apply cv_eta.
Qed.

Lemma ent_c_beta {V : Set} (Ψ : list (ucon V)) κ (a : ut (inc V)) (b : ut V) :
  ent Ψ (mkC κ (ua (ul a) b) (usub a b)).
Proof.
  intros W θ Hs. unfold ctrue. cbn [cbd ca cb]. cbn [ubd].
  rewrite ubd_usub. apply cv_beta.
Qed.

Lemma apps_last_inv {V : Set} c c' (l₁ l₂ : list (ut V)) a b :
  conv (uapps (uk c) (l₁ ++ a :: nil)) (uapps (uk c') (l₂ ++ b :: nil)) →
  conv a b ∧ conv (uapps (uk c) l₁) (uapps (uk c) l₂).
Proof.
  intros H. destruct (conv_apps_inj _ _ _ _ H) as [Hc HF]. subst c'.
  destruct (Forall2_last _ _ _ _ _ HF) as [HF' Hab].
  split; [exact Hab|]. apply conv_apps_cong; [apply cv_refl|exact HF'].
Qed.

Lemma ent_apps_last {V : Set} (Ψ : list (ucon V)) κ c (l₁ l₂ : list (ut V)) a b :
  ent Ψ (mkC κ (uapps (uk c) (l₁ ++ a :: nil)) (uapps (uk c) (l₂ ++ b :: nil))) →
  ∀ κ', ent Ψ (mkC κ' a b) ∧ ent Ψ (mkC κ' (uapps (uk c) l₁) (uapps (uk c) l₂)).
Proof.
  intros H κ'. split.
  - intros W θ Hs. specialize (H W θ Hs). unfold ctrue in *. cbn [cbd ca cb] in *.
    rewrite !ubd_apps_k, !map_app in H. cbn [map] in H.
    exact (proj1 (apps_last_inv _ _ _ _ _ _ H)).
  - intros W θ Hs. specialize (H W θ Hs). unfold ctrue in *. cbn [cbd ca cb] in *.
    rewrite !ubd_apps_k, !map_app in H. cbn [map] in H.
    rewrite !ubd_apps_k.
    exact (proj2 (apps_last_inv _ _ _ _ _ _ H)).
Qed.

Lemma c2_uapps_snoc {V : Set} (h : ut V) l a : ua (uapps h l) a = uapps h (l ++ a :: nil).
Proof. unfold uapps. rewrite fold_left_app. reflexivity. Qed.

Lemma ent_apps_head {V : Set} (Ψ : list (ucon V)) κ c (a b x y : ut V) :
  ent Ψ (mkC κ (uapps (uk c) (a :: x :: nil)) (uapps (uk c) (b :: y :: nil))) →
  ∀ κ', ent Ψ (mkC κ' a b).
Proof.
  intros H κ' W θ Hs. specialize (H W θ Hs). unfold ctrue in *. cbn [cbd ca cb] in *.
  rewrite !ubd_apps_k in H. cbn [map] in H.
  destruct (conv_apps_inj _ _ _ _ H) as [_ HF]. inversion HF; subst; assumption.
Qed.

Lemma ent_cenc_inj {V : Set} (Ψ : list (ucon V)) (φ₁ φ₂ : ucon V) :
  ent Ψ (mkC ⋆ (cenc φ₁) (cenc φ₂)) → ent Ψ φ₁ → ent Ψ φ₂.
Proof.
  intros H1 H2 W θ Hs. specialize (H1 W θ Hs); specialize (H2 W θ Hs).
  unfold ctrue in *. cbn [cbd ca cb] in *.
  rewrite !ubd_cenc in H1. destruct φ₁ as [k₁ a₁ b₁], φ₂ as [k₂ a₂ b₂]. cbn [cbd ca cb ck cenc] in *.
  destruct (conv_apps_inj _ _ _ _ H1) as [E HF]. inversion HF; subst.
  match goal with H : Forall2 _ (_ :: nil) _ |- _ => inversion H; subst end.
  eapply cv_trans; [apply cv_sym; eassumption|]. eapply cv_trans; [exact H2|]. assumption.
Qed.

Theorem er_proves : ∀ Δ (Ψ : list (constr Δ)) (φ : constr Δ),
  tproves_i Ψ φ → ent (map erc Ψ) (erc φ).
Proof.
  intros Δ Ψ φ H. induction H; cbn [erc er] in *.
  - intros W θ Hs. apply Hs. apply in_map. assumption.
  - apply ent_c_refl.
  - eapply ent_c_lam. rewrite <- (map_erc_shift (v := κₐ)). assumption.
  - eapply ent_c_app; eassumption.
  - apply ent_c_refl.
  - intros W θ Hs. specialize (IHtproves_i W θ Hs). unfold ctrue in *. cbn [cbd ca cb] in *.
    rewrite !ubd_apps_k. cbn [map]. apply conv_apps_cong; [apply cv_refl|].
    constructor; [apply cv_refl|]. constructor; [exact IHtproves_i|constructor].
  - intros W θ Hs. specialize (IHtproves_i W θ Hs). unfold ctrue in *. cbn [cbd ca cb] in *.
    rewrite !ubd_apps_k. cbn [map]. apply conv_apps_cong; [apply cv_refl|].
    constructor; [apply cv_refl|]. constructor; [exact IHtproves_i|constructor].
  - eapply ent_c_symm; eassumption.
  - eapply ent_c_trans; eassumption.
  - match goal with |- context [er (shift ?t)] => rewrite (er_shift t) end. apply ent_c_eta.
  - rewrite er_subst. apply ent_c_beta.
  - destruct (er_tctd _ _ HI₁) as [l₁ E₁], (er_tctd _ _ HI₂) as [l₂ E₂].
    rewrite E₁, E₂, !c2_uapps_snoc in IHtproves_i.
    exact (proj1 (ent_apps_last _ _ _ _ _ _ _ IHtproves_i _)).
  - destruct (er_tctd _ _ HI₁) as [l₁ E₁], (er_tctd _ _ HI₂) as [l₂ E₂].
    rewrite E₁, E₂, !c2_uapps_snoc in IHtproves_i.
    rewrite E₁, E₂. exact (proj2 (ent_apps_last _ _ _ _ _ _ _ IHtproves_i _)).
  - exact (proj1 (ent_apps_last _ _ G_carr (cenc (erc ψ₁) :: nil) (cenc (erc ψ₂) :: nil) _ _ IHtproves_i ⋆)).
  - exact (proj1 (ent_apps_last _ _ G_cprod (cenc (erc ψ₁) :: nil) (cenc (erc ψ₂) :: nil) _ _ IHtproves_i ⋆)).
  - apply (ent_cenc_inj _ (erc ψ₁) (erc ψ₂)); [|exact IHtproves_i2].
    exact (ent_apps_head _ _ _ _ _ _ _ IHtproves_i1 ⋆).
  - apply (ent_cenc_inj _ (erc ψ₁) (erc ψ₂)); [|exact IHtproves_i2].
    exact (ent_apps_head _ _ _ _ _ _ _ IHtproves_i1 ⋆).
Unshelve. exact ⋆.
Qed.

(* ---- part B1 ---- *)

Lemma ent_in {V : Set} (Ψ : list (ucon V)) ψ : In ψ Ψ → ent Ψ ψ.
Proof. intros H W θ H1. apply H1, H. Qed.
Lemma ent_eqc_refl {V : Set} (Ψ : list (ucon V)) (a : ut V) : ent Ψ (eqc a a).
Proof. intros W θ _. unfold ctrue, cbd, eqc; simpl. apply cv_refl. Qed.
Lemma ent_eqc_sym {V : Set} (Ψ : list (ucon V)) (a b : ut V) : ent Ψ (eqc a b) → ent Ψ (eqc b a).
Proof. intros H W θ H1. specialize (H W θ H1). unfold ctrue, cbd, eqc in *; simpl in *. apply cv_sym; auto. Qed.
Lemma ent_eqc_trans {V : Set} (Ψ : list (ucon V)) (a b c : ut V) :
  ent Ψ (eqc a b) → ent Ψ (eqc b c) → ent Ψ (eqc a c).
Proof. intros H H' W θ H1. specialize (H W θ H1). specialize (H' W θ H1).
  unfold ctrue, cbd, eqc in *; simpl in *. eapply cv_trans; eauto. Qed.
Lemma ent_cut {V : Set} (Ψ₁ Ψ₂ : list (ucon V)) φ :
  (∀ ψ, In ψ Ψ₁ → ent Ψ₂ ψ) → ent Ψ₁ φ → ent Ψ₂ φ.
Proof. intros H H' W θ H1. apply H'. intros ψ Hin. apply H; auto. Qed.

Lemma b1_ubd_var_f {A B : Set} (f : A → B) t : ubd (fun x => uv (f x)) t = urn f t.
Proof. pose proof (ubd_urn f (fun x => uv x) t) as E. rewrite ubd_var in E. symmetry. exact E. Qed.

Lemma b1_cbd_cbd {A B C : Set} (ρ : A → ut B) (θ : B → ut C) (ψ : ucon A) :
  cbd θ (cbd ρ ψ) = cbd (fun x => ubd θ (ρ x)) ψ.
Proof. destruct ψ as [k a b]. unfold cbd; simpl. rewrite !ubd_ubd. reflexivity. Qed.

Lemma b1_cbd_var {A : Set} (ψ : ucon A) : cbd (fun x => uv x) ψ = ψ.
Proof. destruct ψ as [k a b]. unfold cbd; simpl. rewrite !ubd_var. reflexivity. Qed.

Lemma b1_cbd_f {A B : Set} (f : A → B) (ψ : ucon A) : cbd (fun x => uv (f x)) ψ = crn f ψ.
Proof. destruct ψ as [k a b]. unfold cbd, crn; simpl. rewrite !b1_ubd_var_f. reflexivity. Qed.

Lemma ent_subst {A B : Set} (ρ : A → ut B) (Ψ₁ : list (ucon A)) (Ψ₂ : list (ucon B)) φ :
  (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) → ent Ψ₁ φ → ent Ψ₂ (cbd ρ φ).
Proof.
  intros H1 H2 W θ H. rewrite b1_cbd_cbd. apply (H2 W (fun x => ubd θ (ρ x))).
  intros ψ Hin. rewrite <- b1_cbd_cbd. apply H1; auto.
Qed.

Lemma b1_ent_rn {A B : Set} (f : A → B) (Ψ : list (ucon A)) φ :
  ent Ψ φ → ent (map (crn f) Ψ) (crn f φ).
Proof.
  intros H. rewrite <- b1_cbd_f. apply (ent_subst (fun x => uv (f x)) Ψ); auto.
  intros ψ Hin. rewrite b1_cbd_f. apply ent_in. apply in_map; auto.
Qed.

Lemma b1_ent_weak {V : Set} (a : ucon V) (Ψ : list (ucon V)) φ : ent Ψ φ → ent (a :: Ψ) φ.
Proof. intros H. eapply ent_cut; [|exact H]. intros ψ Hin. apply ent_in. right; auto. Qed.

Lemma b1_ulift_urn {A B : Set} (ρ : A → ut B) (a : ut A) :
  ubd (ulift ρ) (urn VS a) = urn VS (ubd ρ a).
Proof.
  rewrite ubd_urn. rewrite urn_ubd. apply ubd_ext. intros x. reflexivity.
Qed.

Lemma b1_cbd_crn {A B : Set} (ρ : A → ut B) (ψ : ucon A) :
  cbd (ulift ρ) (crn VS ψ) = crn VS (cbd ρ ψ).
Proof. destruct ψ as [k a b]. unfold cbd, crn; simpl. rewrite !b1_ulift_urn. reflexivity. Qed.

Lemma b1_lift_hyps {A B : Set} (ρ : A → ut B) (Ψ₁ : list (ucon A)) (Ψ₂ : list (ucon B)) :
  (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
  ∀ ψ, In ψ (map (crn VS) Ψ₁) → ent (map (crn VS) Ψ₂) (cbd (ulift ρ) ψ).
Proof.
  intros H ψ Hin. apply in_map_iff in Hin. destruct Hin as [ψ0 [<- Hin]].
  rewrite b1_cbd_crn. apply b1_ent_rn. apply H; auto.
Qed.

Lemma b1_lift_gam {V A B : Set} (ρ : A → ut B) (Γ₁ : V → ut A) (Γ₂ : V → ut B) :
  (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
  ∀ x, urn VS (Γ₂ x) = ubd (ulift ρ) (urn VS (Γ₁ x)).
Proof. intros H x. rewrite b1_ulift_urn, H. reflexivity. Qed.

Lemma b1_ext {V A B : Set} (ρ : A → ut B) (Γ₁ : V → ut A) (Γ₂ : V → ut B) τ :
  (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
  ∀ x, extend Γ₂ (ubd ρ τ) x = ubd ρ (extend Γ₁ τ x).
Proof. intros H [|x]; simpl; auto. Qed.

Lemma b1_urel_ubd {A B : Set} (ρ : A → ut B) κ (τ : ut (inc A)) σ₁ σ₂ :
  urel (trec κ τ) (usub τ (trec κ τ)) σ₁ σ₂ →
  urel (trec κ (ubd (ulift ρ) τ)) (usub (ubd (ulift ρ) τ) (trec κ (ubd (ulift ρ) τ))) (ubd ρ σ₁) (ubd ρ σ₂).
Proof.
  intros H. induction H.
  - assert (E : ubd ρ (usub τ (trec κ τ)) = usub (ubd (ulift ρ) τ) (trec κ (ubd (ulift ρ) τ))).
    { rewrite ubd_usub. reflexivity. }
    change (urel (trec κ (ubd (ulift ρ) τ)) (usub (ubd (ulift ρ) τ) (trec κ (ubd (ulift ρ) τ)))
      (trec κ (ubd (ulift ρ) τ)) (ubd ρ (usub τ (trec κ τ)))).
    rewrite E. apply urel_refl.
  - simpl. apply urel_app; auto.
Qed.

Lemma b1_udiscr {A B : Set} (ρ : A → ut B) (ψ : ucon A) : udiscr ψ → udiscr (cbd ρ ψ).
Proof.
  intros (c₁ & c₂ & l₁ & l₂ & H1 & H2 & H3). exists c₁, c₂, (map (ubd ρ) l₁), (map (ubd ρ) l₂).
  unfold cbd; simpl. rewrite H1, H2, !ubd_apps. simpl. auto.
Qed.

Scheme texp_mut := Induction for texp Sort Prop
with tval_mut := Induction for tval Sort Prop.
Combined Scheme texp_tval_mut_ind from texp_mut, tval_mut.


Lemma b1_tysub :
  (∀ (V W₁ : Set) (Ψ₁ : list (ucon W₁)) (Γ₁ : V → ut W₁) (e : expr V) τ,
    texp Ψ₁ Γ₁ e τ →
    ∀ (W₂ : Set) (ρ : W₁ → ut W₂) (Ψ₂ : list (ucon W₂)) (Γ₂ : V → ut W₂),
      (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
      (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
      texp Ψ₂ Γ₂ e (ubd ρ τ)) ∧
  (∀ (V W₁ : Set) (Ψ₁ : list (ucon W₁)) (Γ₁ : V → ut W₁) (v : value V) τ,
    tval Ψ₁ Γ₁ v τ →
    ∀ (W₂ : Set) (ρ : W₁ → ut W₂) (Ψ₂ : list (ucon W₂)) (Γ₂ : V → ut W₂),
      (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
      (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
      tval Ψ₂ Γ₂ v (ubd ρ τ)).
Proof.
  apply texp_tval_mut_ind with
    (P := fun (V W₁ : Set) Ψ₁ Γ₁ e τ _ => ∀ (W₂ : Set) (ρ : W₁ → ut W₂) (Ψ₂ : list (ucon W₂)) (Γ₂ : V → ut W₂),
      (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
      (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
      texp Ψ₂ Γ₂ e (ubd ρ τ))
    (P0 := fun (V W₁ : Set) Ψ₁ Γ₁ v τ _ => ∀ (W₂ : Set) (ρ : W₁ → ut W₂) (Ψ₂ : list (ucon W₂)) (Γ₂ : V → ut W₂),
      (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
      (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
      tval Ψ₂ Γ₂ v (ubd ρ τ)).
  - (* U_val *) intros V W Ψ Γ τ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2. exact (U_val (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_bind *) intros V W Ψ Γ τ₁ τ₂ e₁ e₂ t IH1 t0 IH2 W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_bind (IH1 _ ρ Ψ₂ Γ₂ H1 H2) (IH2 _ ρ Ψ₂ _ H1 (b1_ext ρ Γ Γ₂ τ₁ H2))).
  - (* U_congE *) intros V W Ψ Γ τ τ' e e0 t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    refine (U_congE _ (IH _ ρ Ψ₂ Γ₂ H1 H2)).
    exact (ent_subst ρ Ψ Ψ₂ (eqc τ τ') H1 e0).
  - (* U_app *) intros V W Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_app (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂) (IH1 _ ρ Ψ₂ Γ₂ H1 H2) (IH2 _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_tapp *) intros V W Ψ Γ κ τ σ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    rewrite ubd_usub.
    exact (U_tapp (κ := κ) (τ := ubd (ulift ρ) τ) (σ := ubd ρ σ) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_projL *) intros V W Ψ Γ τ₁ τ₂ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_projL (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_projR *) intros V W Ψ Γ τ₁ τ₂ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_projR (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_abort *) intros V W Ψ Γ τ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_abort (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_case *) intros V W Ψ Γ τ₁ τ₂ τ v e₁ e₂ t IH1 t0 IH2 t1 IH3 W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_case (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂)
      (IH1 _ ρ Ψ₂ _ H1 (b1_ext ρ Γ Γ₂ τ₁ H2))
      (IH2 _ ρ Ψ₂ _ H1 (b1_ext ρ Γ Γ₂ τ₂ H2))
      (IH3 _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_unpack *) intros V W Ψ Γ κ τ τ' v e t IH1 t0 IH2 W₂ ρ Ψ₂ Γ₂ H1 H2.
    assert (E := IH2 _ (ulift ρ) (map (crn VS) Ψ₂) (extend (fun x => urn VS (Γ₂ x)) (ubd (ulift ρ) τ))
      (b1_lift_hyps ρ Ψ Ψ₂ H1)).
    rewrite b1_ulift_urn in E.
    refine (U_unpack (κ := κ) (τ := ubd (ulift ρ) τ) (IH1 _ ρ Ψ₂ Γ₂ H1 H2) (E _)).
    intros [|x]; simpl; [reflexivity|].
    rewrite b1_ulift_urn, H2. reflexivity.
  - (* U_unroll *) intros V W Ψ Γ κ τ σ₁ σ₂ v u t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_unroll (b1_urel_ubd ρ κ τ σ₁ σ₂ u) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_cabort *) intros V W Ψ Γ τ ψ e0 d W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_cabort (ψ := cbd ρ ψ) (ent_subst ρ Ψ Ψ₂ ψ H1 e0) (b1_udiscr ρ ψ d)).
  - (* U_capp *) intros V W Ψ Γ φ τ v e0 t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_capp (φ := cbd ρ φ) (τ := ubd ρ τ) (ent_subst ρ Ψ Ψ₂ φ H1 e0) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_lwith *) intros V W Ψ Γ φ τ σ v e t IH1 t0 IH2 W₂ ρ Ψ₂ Γ₂ H1 H2.
    refine (U_lwith (φ := cbd ρ φ) (σ := ubd ρ σ) (IH1 _ ρ Ψ₂ Γ₂ H1 H2) (IH2 _ ρ (cbd ρ φ :: Ψ₂) _ _ (b1_ext ρ Γ Γ₂ σ H2))).
    intros ψ [<-|Hin].
    + apply ent_in. left; reflexivity.
    + apply b1_ent_weak, H1; auto.
  - (* U_var *) intros V W Ψ Γ x τ EQ W₂ ρ Ψ₂ Γ₂ H1 H2.
    apply U_var. rewrite H2, EQ. reflexivity.
  - (* U_congV *) intros V W Ψ Γ τ τ' v e0 t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    refine (U_congV _ (IH _ ρ Ψ₂ Γ₂ H1 H2)).
    exact (ent_subst ρ Ψ Ψ₂ (eqc τ τ') H1 e0).
  - (* U_unit *) intros. exact U_unit.
  - (* U_lam *) intros V W Ψ Γ τ₁ τ₂ e t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_lam (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂) (IH _ ρ Ψ₂ _ H1 (b1_ext ρ Γ Γ₂ τ₁ H2))).
  - (* U_pair *) intros V W Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_pair (IH1 _ ρ Ψ₂ Γ₂ H1 H2) (IH2 _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_injl *) intros V W Ψ Γ τ₁ τ₂ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_injl (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_injr *) intros V W Ψ Γ τ₁ τ₂ v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_injr (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_tlam *) intros V W Ψ Γ κ τ e t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    refine (U_tlam (κ := κ) (τ := ubd (ulift ρ) τ) (IH _ (ulift ρ) (map (crn VS) Ψ₂) (fun x => urn VS (Γ₂ x)) (b1_lift_hyps ρ Ψ Ψ₂ H1) _)).
    intros x. rewrite b1_ulift_urn, H2. reflexivity.
  - (* U_pack *) intros V W Ψ Γ κ τ τ' v t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    assert (E := IH _ ρ Ψ₂ Γ₂ H1 H2). rewrite ubd_usub in E.
    exact (U_pack (κ := κ) (τ := ubd (ulift ρ) τ) (τ' := ubd ρ τ') E).
  - (* U_roll *) intros V W Ψ Γ κ τ σ₁ σ₂ v u t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_roll (b1_urel_ubd ρ κ τ σ₁ σ₂ u) (IH _ ρ Ψ₂ Γ₂ H1 H2)).
  - (* U_lamC *) intros V W Ψ Γ φ τ e t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    refine (U_lamC (φ := cbd ρ φ) (τ := ubd ρ τ) (IH _ ρ (cbd ρ φ :: Ψ₂) Γ₂ _ H2)).
    intros ψ [<-|Hin].
    + apply ent_in. left; reflexivity.
    + apply b1_ent_weak, H1; auto.
  - (* U_withC *) intros V W Ψ Γ φ τ v t IH e0 W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_withC (φ := cbd ρ φ) (τ := ubd ρ τ) (IH _ ρ Ψ₂ Γ₂ H1 H2) (ent_subst ρ Ψ Ψ₂ φ H1 e0)).
  - (* U_rec *) intros V W Ψ Γ τ₁ τ₂ e t IH W₂ ρ Ψ₂ Γ₂ H1 H2.
    exact (U_rec (τ₁ := ubd ρ τ₁) (τ₂ := ubd ρ τ₂)
      (IH _ ρ Ψ₂ _ H1 (b1_ext ρ _ _ τ₁ (b1_ext ρ Γ Γ₂ (tarr τ₁ τ₂) H2)))).
Qed.

Lemma texp_tysub {V : Set} {W₁ : Set} (Ψ₁ : list (ucon W₁)) (Γ₁ : V → ut W₁) (e : expr V) τ :
  texp Ψ₁ Γ₁ e τ →
  ∀ (W₂ : Set) (ρ : W₁ → ut W₂) (Ψ₂ : list (ucon W₂)) (Γ₂ : V → ut W₂),
    (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
    (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
    texp Ψ₂ Γ₂ e (ubd ρ τ).
Proof. intros H. exact (proj1 b1_tysub V W₁ Ψ₁ Γ₁ e τ H). Qed.
Lemma tval_tysub {V : Set} {W₁ : Set} (Ψ₁ : list (ucon W₁)) (Γ₁ : V → ut W₁) (v : value V) τ :
  tval Ψ₁ Γ₁ v τ →
  ∀ (W₂ : Set) (ρ : W₁ → ut W₂) (Ψ₂ : list (ucon W₂)) (Γ₂ : V → ut W₂),
    (∀ ψ, In ψ Ψ₁ → ent Ψ₂ (cbd ρ ψ)) →
    (∀ x, Γ₂ x = ubd ρ (Γ₁ x)) →
    tval Ψ₂ Γ₂ v (ubd ρ τ).
Proof. intros H. exact (proj2 b1_tysub V W₁ Ψ₁ Γ₁ v τ H). Qed.

Lemma texp_cut {V W : Set} (Ψ : list (ucon W)) φ (Γ : V → ut W) (e : expr V) τ :
  ent Ψ φ → texp (φ :: Ψ) Γ e τ → texp Ψ Γ e τ.
Proof.
  intros H1 H2.
  assert (E := texp_tysub _ _ _ _ H2 W (fun x => uv x) Ψ Γ).
  rewrite ubd_var in E. apply E.
  - intros ψ [<-|Hin]; rewrite b1_cbd_var; [exact H1 | apply ent_in; auto].
  - intros x. rewrite ubd_var. reflexivity.
Qed.

Lemma b1_weak_ent_tval {V W : Set} (φ : ucon W) (Ψ : list (ucon W)) (Γ : V → ut W) v τ :
  tval Ψ Γ v τ → tval (φ :: Ψ) Γ v τ.
Proof.
  intros H. assert (E := tval_tysub _ _ _ _ H W (fun x => uv x) (φ :: Ψ) Γ).
  rewrite ubd_var in E. apply E.
  - intros ψ Hin. rewrite b1_cbd_var. apply ent_in. right; auto.
  - intros x. rewrite ubd_var. reflexivity.
Qed.

Lemma b1_weak_ty_tval {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ :
  tval Ψ Γ v τ → tval (map (crn VS) Ψ) (fun x => urn VS (Γ x)) v (urn VS τ).
Proof.
  intros H. assert (E := tval_tysub _ _ _ _ H (inc W) (fun x => uv (VS x)) (map (crn VS) Ψ) (fun x => urn VS (Γ x))).
  rewrite b1_ubd_var_f in E. apply E.
  - intros ψ Hin. rewrite b1_cbd_f. apply ent_in. apply in_map; auto.
  - intros x. rewrite b1_ubd_var_f. reflexivity.
Qed.

(** renaming of terms *)
Lemma b1_lift_ren {V V' W : Set} (f : V [→] V') (Γ : V → ut W) (Γ' : V' → ut W) τ :
  (∀ x, Γ' (f x) = Γ x) → ∀ x : inc V, extend Γ' τ ((f ↑) x) = extend Γ τ x.
Proof. intros H [|x]; simpl; auto. Qed.

Lemma b1_rename :
  (∀ (V W : Set) (Ψ : list (ucon W)) (Γ : V → ut W) (e : expr V) τ,
    texp Ψ Γ e τ →
    ∀ (V' : Set) (f : V [→] V') (Γ' : V' → ut W),
      (∀ x, Γ' (f x) = Γ x) → texp Ψ Γ' (emap f e) τ) ∧
  (∀ (V W : Set) (Ψ : list (ucon W)) (Γ : V → ut W) (v : value V) τ,
    tval Ψ Γ v τ →
    ∀ (V' : Set) (f : V [→] V') (Γ' : V' → ut W),
      (∀ x, Γ' (f x) = Γ x) → tval Ψ Γ' (vmap f v) τ).
Proof.
  apply texp_tval_mut_ind with
    (P := fun (V W : Set) Ψ Γ e τ _ => ∀ (V' : Set) (f : V [→] V') (Γ' : V' → ut W),
      (∀ x, Γ' (f x) = Γ x) → texp Ψ Γ' (emap f e) τ)
    (P0 := fun (V W : Set) Ψ Γ v τ _ => ∀ (V' : Set) (f : V [→] V') (Γ' : V' → ut W),
      (∀ x, Γ' (f x) = Γ x) → tval Ψ Γ' (vmap f v) τ).
  - intros V W Ψ Γ τ v t IH V' f Γ' H. exact (U_val (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ e₁ e₂ t IH1 t0 IH2 V' f Γ' H.
    exact (U_bind (IH1 _ f Γ' H) (IH2 _ (f ↑) _ (b1_lift_ren f Γ Γ' τ₁ H))).
  - intros V W Ψ Γ τ τ' e e0 t IH V' f Γ' H. exact (U_congE e0 (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 V' f Γ' H.
    exact (U_app (IH1 _ f Γ' H) (IH2 _ f Γ' H)).
  - intros V W Ψ Γ κ τ σ v t IH V' f Γ' H. exact (U_tapp (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_projL (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_projR (IH _ f Γ' H)).
  - intros V W Ψ Γ τ v t IH V' f Γ' H. exact (U_abort (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ τ v e₁ e₂ t IH1 t0 IH2 t1 IH3 V' f Γ' H.
    exact (U_case (IH1 _ (f ↑) _ (b1_lift_ren f Γ Γ' τ₁ H)) (IH2 _ (f ↑) _ (b1_lift_ren f Γ Γ' τ₂ H)) (IH3 _ f Γ' H)).
  - intros V W Ψ Γ κ τ τ' v e t IH1 t0 IH2 V' f Γ' H.
    refine (U_unpack (IH1 _ f Γ' H) (IH2 _ (f ↑) (extend (fun x => urn VS (Γ' x)) τ) _)).
    apply b1_lift_ren. intros x. rewrite H. reflexivity.
  - intros V W Ψ Γ κ τ σ₁ σ₂ v u t IH V' f Γ' H. exact (U_unroll u (IH _ f Γ' H)).
  - intros V W Ψ Γ τ ψ e0 d V' f Γ' H. exact (U_cabort e0 d).
  - intros V W Ψ Γ φ τ v e0 t IH V' f Γ' H. exact (U_capp e0 (IH _ f Γ' H)).
  - intros V W Ψ Γ φ τ σ v e t IH1 t0 IH2 V' f Γ' H.
    exact (U_lwith (IH1 _ f Γ' H) (IH2 _ (f ↑) _ (b1_lift_ren f Γ Γ' σ H))).
  - intros V W Ψ Γ x τ EQ V' f Γ' H. apply U_var. rewrite H. exact EQ.
  - intros V W Ψ Γ τ τ' v e0 t IH V' f Γ' H. exact (U_congV e0 (IH _ f Γ' H)).
  - intros. exact U_unit.
  - intros V W Ψ Γ τ₁ τ₂ e t IH V' f Γ' H.
    exact (U_lam (IH _ (f ↑) _ (b1_lift_ren f Γ Γ' τ₁ H))).
  - intros V W Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 V' f Γ' H. exact (U_pair (IH1 _ f Γ' H) (IH2 _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_injl (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_injr (IH _ f Γ' H)).
  - intros V W Ψ Γ κ τ e t IH V' f Γ' H.
    refine (U_tlam (IH _ f (fun x => urn VS (Γ' x)) _)).
    intros x. rewrite H. reflexivity.
  - intros V W Ψ Γ κ τ τ' v t IH V' f Γ' H. exact (U_pack (IH _ f Γ' H)).
  - intros V W Ψ Γ κ τ σ₁ σ₂ v u t IH V' f Γ' H. exact (U_roll u (IH _ f Γ' H)).
  - intros V W Ψ Γ φ τ e t IH V' f Γ' H. exact (U_lamC (IH _ f Γ' H)).
  - intros V W Ψ Γ φ τ v t IH e0 V' f Γ' H. exact (U_withC (IH _ f Γ' H) e0).
  - intros V W Ψ Γ τ₁ τ₂ e t IH V' f Γ' H.
    exact (U_rec (IH _ ((f ↑) ↑) _ (b1_lift_ren (f ↑) _ _ τ₁ (b1_lift_ren f Γ Γ' (tarr τ₁ τ₂) H)))).
Qed.

(** substitution *)
Lemma b1_lift_sub {V V' W : Set} (Ψ : list (ucon W)) (f : @Sub value _ V V') (Γ : V → ut W) (Γ' : V' → ut W) τ :
  (∀ x, tval Ψ Γ' (f x) (Γ x)) → ∀ x : inc V, tval Ψ (extend Γ' τ) ((f ↑) x) (extend Γ τ x).
Proof.
  intros H [|x].
  - simpl. apply U_var. reflexivity.
  - simpl. change (tval Ψ (extend Γ' τ) (vmap (mk_shift) (f x)) (Γ x)).
    refine (proj2 b1_rename _ _ _ _ _ _ (H x) _ (mk_shift) _ _). intros y. reflexivity.
Qed.

Lemma b1_subst :
  (∀ (V W : Set) (Ψ : list (ucon W)) (Γ : V → ut W) (e : expr V) τ,
    texp Ψ Γ e τ →
    ∀ (V' : Set) (f : @Sub value _ V V') (Γ' : V' → ut W),
      (∀ x, tval Ψ Γ' (f x) (Γ x)) → texp Ψ Γ' (ebind f e) τ) ∧
  (∀ (V W : Set) (Ψ : list (ucon W)) (Γ : V → ut W) (v : value V) τ,
    tval Ψ Γ v τ →
    ∀ (V' : Set) (f : @Sub value _ V V') (Γ' : V' → ut W),
      (∀ x, tval Ψ Γ' (f x) (Γ x)) → tval Ψ Γ' (vbind f v) τ).
Proof.
  apply texp_tval_mut_ind with
    (P := fun (V W : Set) Ψ Γ e τ _ => ∀ (V' : Set) (f : @Sub value _ V V') (Γ' : V' → ut W),
      (∀ x, tval Ψ Γ' (f x) (Γ x)) → texp Ψ Γ' (ebind f e) τ)
    (P0 := fun (V W : Set) Ψ Γ v τ _ => ∀ (V' : Set) (f : @Sub value _ V V') (Γ' : V' → ut W),
      (∀ x, tval Ψ Γ' (f x) (Γ x)) → tval Ψ Γ' (vbind f v) τ).
  - intros V W Ψ Γ τ v t IH V' f Γ' H. exact (U_val (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ e₁ e₂ t IH1 t0 IH2 V' f Γ' H.
    exact (U_bind (IH1 _ f Γ' H) (IH2 _ (f ↑) _ (b1_lift_sub Ψ f Γ Γ' τ₁ H))).
  - intros V W Ψ Γ τ τ' e e0 t IH V' f Γ' H. exact (U_congE e0 (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 V' f Γ' H.
    exact (U_app (IH1 _ f Γ' H) (IH2 _ f Γ' H)).
  - intros V W Ψ Γ κ τ σ v t IH V' f Γ' H. exact (U_tapp (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_projL (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_projR (IH _ f Γ' H)).
  - intros V W Ψ Γ τ v t IH V' f Γ' H. exact (U_abort (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ τ v e₁ e₂ t IH1 t0 IH2 t1 IH3 V' f Γ' H.
    exact (U_case (IH1 _ (f ↑) _ (b1_lift_sub Ψ f Γ Γ' τ₁ H)) (IH2 _ (f ↑) _ (b1_lift_sub Ψ f Γ Γ' τ₂ H)) (IH3 _ f Γ' H)).
  - intros V W Ψ Γ κ τ τ' v e t IH1 t0 IH2 V' f Γ' H.
    refine (U_unpack (IH1 _ f Γ' H) (IH2 _ (f ↑) (extend (fun x => urn VS (Γ' x)) τ) _)).
    apply (b1_lift_sub (map (crn VS) Ψ) f (fun x => urn VS (Γ x)) (fun x => urn VS (Γ' x)) τ).
    intros x. apply b1_weak_ty_tval, H.
  - intros V W Ψ Γ κ τ σ₁ σ₂ v u t IH V' f Γ' H. exact (U_unroll u (IH _ f Γ' H)).
  - intros V W Ψ Γ τ ψ e0 d V' f Γ' H. exact (U_cabort e0 d).
  - intros V W Ψ Γ φ τ v e0 t IH V' f Γ' H. exact (U_capp e0 (IH _ f Γ' H)).
  - intros V W Ψ Γ φ τ σ v e t IH1 t0 IH2 V' f Γ' H.
    refine (U_lwith (IH1 _ f Γ' H) (IH2 _ (f ↑) _ (b1_lift_sub (φ :: Ψ) f Γ Γ' σ _))).
    intros x. apply b1_weak_ent_tval, H.
  - intros V W Ψ Γ x τ EQ V' f Γ' H. rewrite <- EQ. exact (H x).
  - intros V W Ψ Γ τ τ' v e0 t IH V' f Γ' H. exact (U_congV e0 (IH _ f Γ' H)).
  - intros. exact U_unit.
  - intros V W Ψ Γ τ₁ τ₂ e t IH V' f Γ' H.
    exact (U_lam (IH _ (f ↑) _ (b1_lift_sub Ψ f Γ Γ' τ₁ H))).
  - intros V W Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 V' f Γ' H. exact (U_pair (IH1 _ f Γ' H) (IH2 _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_injl (IH _ f Γ' H)).
  - intros V W Ψ Γ τ₁ τ₂ v t IH V' f Γ' H. exact (U_injr (IH _ f Γ' H)).
  - intros V W Ψ Γ κ τ e t IH V' f Γ' H.
    refine (U_tlam (IH _ f (fun x => urn VS (Γ' x)) _)).
    intros x. apply b1_weak_ty_tval, H.
  - intros V W Ψ Γ κ τ τ' v t IH V' f Γ' H. exact (U_pack (IH _ f Γ' H)).
  - intros V W Ψ Γ κ τ σ₁ σ₂ v u t IH V' f Γ' H. exact (U_roll u (IH _ f Γ' H)).
  - intros V W Ψ Γ φ τ e t IH V' f Γ' H.
    refine (U_lamC (IH _ f Γ' _)). intros x. apply b1_weak_ent_tval, H.
  - intros V W Ψ Γ φ τ v t IH e0 V' f Γ' H. exact (U_withC (IH _ f Γ' H) e0).
  - intros V W Ψ Γ τ₁ τ₂ e t IH V' f Γ' H.
    exact (U_rec (IH _ ((f ↑) ↑) _ (b1_lift_sub Ψ (f ↑) _ _ τ₁ (b1_lift_sub Ψ f Γ Γ' (tarr τ₁ τ₂) H)))).
Qed.

Lemma texp_subst1 {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) (e : expr (inc V)) (v : value V) σ τ :
  texp Ψ (extend Γ σ) e τ → tval Ψ Γ v σ → texp Ψ Γ (subst (Inc := inc) e v) τ.
Proof.
  intros H1 H2. refine (proj1 b1_subst _ _ _ _ _ _ H1 _ (mk_subst v) Γ _).
  intros [|x]; simpl; [exact H2 | apply U_var; reflexivity].
Qed.

Lemma texp_subst_rec {W : Set} (Ψ : list (ucon W)) (Γ : ∅ → ut W) (e : expr (inc (inc ∅))) (v : value ∅) τ₁ τ₂ :
  texp Ψ (extend (extend Γ (tarr τ₁ τ₂)) τ₁) e τ₂ → tval Ψ Γ v τ₁ →
  texp Ψ Γ (subst (Inc := inc) ((subst (Inc := inc) e) (shift v)) (v_fix e)) τ₂.
Proof.
  intros H1 H2.
  assert (Hv : tval Ψ (extend Γ (tarr τ₁ τ₂)) (shift v) τ₁).
  { change (tval Ψ (extend Γ (tarr τ₁ τ₂)) (vmap mk_shift v) τ₁).
    refine (proj2 b1_rename _ _ _ _ _ _ H2 _ mk_shift _ _). intros y. reflexivity. }
  refine (texp_subst1 Ψ Γ _ (v_fix e) (tarr τ₁ τ₂) τ₂ (texp_subst1 _ _ _ _ _ _ H1 Hv) (U_rec H1)).
Qed.

Lemma b1_cbd_crn_ucons {W : Set} (σ : ut W) (ψ : ucon W) : cbd (ucons σ) (crn VS ψ) = ψ.
Proof. destruct ψ as [k a b]. unfold cbd, crn; simpl. rewrite !usub_urn. reflexivity. Qed.

Lemma texp_tapp_subst {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) (e : expr V) (τ : ut (inc W)) (σ : ut W) :
  texp (map (crn VS) Ψ) (fun x => urn VS (Γ x)) e τ → texp Ψ Γ e (usub τ σ).
Proof.
  intros H. refine (texp_tysub _ _ _ _ H W (ucons σ) Ψ Γ _ _).
  - intros ψ Hin. apply in_map_iff in Hin. destruct Hin as [ψ0 [<- Hin]].
    rewrite b1_cbd_crn_ucons. apply ent_in; auto.
  - intros x. rewrite usub_urn. reflexivity.
Qed.

Lemma texp_unpack_subst {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) (e : expr (inc V)) (v : value V)
  (τ : ut (inc W)) (τ' : ut W) (σ : ut W) :
  texp (map (crn VS) Ψ) (extend (fun x => urn VS (Γ x)) τ) e (urn VS τ') →
  tval Ψ Γ v (usub τ σ) → texp Ψ Γ (subst (Inc := inc) e v) τ'.
Proof.
  intros H1 H2.
  assert (E := texp_tysub _ _ _ _ H1 W (ucons σ) Ψ (extend Γ (usub τ σ))).
  rewrite usub_urn in E.
  refine (texp_subst1 Ψ Γ _ v _ _ (E _ _) H2).
  - intros ψ Hin. apply in_map_iff in Hin. destruct Hin as [ψ0 [<- Hin]].
    rewrite b1_cbd_crn_ucons. apply ent_in; auto.
  - intros [|x]; simpl; [reflexivity|]. rewrite usub_urn. reflexivity.
Qed.

Print Assumptions texp_unpack_subst.
Print Assumptions texp_subst_rec.

(* ---- part B2 ---- *)

Definition b2_tr {V : Set} (Ψ : list (ucon V)) {W : Set} (θ : V → ut W) : Prop :=
  ∀ ψ, In ψ Ψ → ctrue (cbd θ ψ).

Lemma b2_inj_gen {V : Set} (Ψ : list (ucon V)) c c' (l l' : list (ut V)) :
  ent Ψ (eqc (uapps (uk c) l) (uapps (uk c') l')) →
  ∀ W (θ : V → ut W), b2_tr Ψ θ →
   c = c' ∧ Forall2 conv (map (ubd θ) l) (map (ubd θ) l').
Proof.
  intros H W θ Hθ. pose proof (H W θ Hθ) as H0.
  unfold ctrue, cbd, eqc in H0; simpl in H0.
  rewrite !ubd_apps in H0. simpl in H0.
  exact (conv_apps_inj _ _ _ _ H0).
Qed.

Lemma b2_inj2 {V : Set} (Ψ : list (ucon V)) c c' (a b a' b' : ut V) :
  ent Ψ (eqc (uapps (uk c) (a :: b :: nil)) (uapps (uk c') (a' :: b' :: nil))) →
  ent Ψ (eqc a a') ∧ ent Ψ (eqc b b').
Proof.
  intros H. split; intros W θ Hθ; 
  destruct (b2_inj_gen _ _ _ _ _ H W θ Hθ) as [_ F]; simpl in F;
  inversion F as [|? ? ? ? H1 F2]; subst; inversion F2 as [|? ? ? ? H2 F3]; subst; assumption.
Qed.

Lemma b2_inj1 {V : Set} (Ψ : list (ucon V)) c c' (a a' : ut V) :
  ent Ψ (eqc (uapps (uk c) (a :: nil)) (uapps (uk c') (a' :: nil))) →
  ent Ψ (eqc a a').
Proof.
  intros H. intros W θ Hθ.
  destruct (b2_inj_gen _ _ _ _ _ H W θ Hθ) as [_ F]; simpl in F.
  inversion F as [|? ? ? ? H1 F2]; subst; assumption.
Qed.

Lemma b2_disc {V : Set} c c' (l l' : list (ut V)) :
  ent nil (eqc (uapps (uk c) l) (uapps (uk c') l')) → c = c'.
Proof.
  intros H. destruct (b2_inj_gen _ _ _ _ _ H V (fun x => uv x)) as [E _].
  - intros ψ [].
  - exact E.
Qed.

Lemma b2_cabort {V : Set} (ψ : ucon V) : ent nil ψ → udiscr ψ → False.
Proof.
  intros H (c1 & c2 & l1 & l2 & E1 & E2 & NE).
  destruct ψ as [k a b]. simpl in E1, E2. subst a b.
  apply NE. apply (b2_disc c1 c2 l1 l2). exact H.
Qed.

Lemma b2_ul_inv {V : Set} (Ψ : list (ucon V)) (a b : ut (inc V)) :
  ent Ψ (eqc (ul a) (ul b)) → ent (map (crn VS) Ψ) (eqc a b).
Proof.
  intros H W θ' Hθ'.
  assert (Hθ : b2_tr Ψ (fun x => θ' (VS x))).
  { intros ψ Hψ. specialize (Hθ' (crn VS ψ) (in_map _ _ _ Hψ)).
    unfold ctrue, cbd, crn in Hθ' |- *. destruct ψ as [k x y]; simpl in *.
    rewrite !ubd_urn in Hθ'. exact Hθ'. }
  pose proof (H W _ Hθ) as H0. unfold ctrue, cbd, eqc in H0 |- *; simpl in H0 |- *.
  apply conv_ul_inv in H0.
  pose proof (conv_ubd (ucons (θ' VZ)) (ucons (θ' VZ)) _ _ (fun x => cv_refl _) H0) as H1.
  assert (E : ∀ t : ut (inc V), ubd (ucons (θ' VZ)) (ubd (ulift (fun x => θ' (VS x))) t) = ubd θ' t).
  { intros t. rewrite ubd_ubd. apply ubd_ext. intros [|x]; simpl.
    - reflexivity.
    - apply usub_urn. }
  rewrite !E in H1. exact H1.
Qed.

Lemma b2_cenc {V : Set} (Ψ : list (ucon V)) (φ₀ φ : ucon V) :
  ent Ψ (eqc (cenc φ₀) (cenc φ)) → ent Ψ φ₀ → ent Ψ φ.
Proof.
  intros H H0 W θ Hθ.
  destruct (b2_inj_gen _ _ _ _ _ H W θ Hθ) as [_ F]; simpl in F.
  inversion F as [|? ? ? ? H1 F2]; subst; inversion F2 as [|? ? ? ? H2 F3]; subst.
  pose proof (H0 W θ Hθ) as H3. unfold ctrue in *.
  eapply cv_trans. { apply cv_sym. exact H1. }
  eapply cv_trans. { exact H3. } exact H2.
Qed.

Lemma b2_cenc' {V : Set} (Ψ : list (ucon V)) (φ₀ φ : ucon V) :
  ent Ψ (eqc (cenc φ₀) (cenc φ)) → ent Ψ φ → ent Ψ φ₀.
Proof. intros H. apply b2_cenc. apply ent_eqc_sym. exact H. Qed.

Lemma b2_cbd_crn {V : Set} (s : ut V) (c : ucon V) : cbd (ucons s) (crn VS c) = c.
Proof.
  destruct c as [k a b]; unfold cbd, crn; simpl. rewrite !usub_urn. reflexivity.
Qed.

Lemma b2_ent_usub {V : Set} (Ψ : list (ucon V)) (a b : ut (inc V)) (σ : ut V) :
  ent (map (crn VS) Ψ) (eqc a b) → ent Ψ (eqc (usub a σ) (usub b σ)).
Proof.
  intros H.
  pose proof (ent_subst (ucons σ) (map (crn VS) Ψ) Ψ (eqc a b)) as H1.
  apply H1; [|exact H].
  intros ψ Hψ. apply in_map_iff in Hψ. destruct Hψ as [ψ0 [<- Hψ0]].
  rewrite b2_cbd_crn. apply ent_in. exact Hψ0.
Qed.

(** urel lemmas *)
Lemma b2_urel_shape {V : Set} (s₁ s₂ t₁ t₂ : ut V) :
  urel s₁ s₂ t₁ t₂ → ∃ l, t₁ = uapps s₁ l ∧ t₂ = uapps s₂ l.
Proof.
  intros H. induction H.
  - exists nil. split; reflexivity.
  - destruct IHurel as [l [E1 E2]]. exists (l ++ t :: nil). subst.
    split; unfold uapps; rewrite fold_left_app; reflexivity.
Qed.

Lemma b2_conv_uapps {V : Set} (h h' : ut V) (l l' : list (ut V)) :
  conv h h' → Forall2 conv l l' → conv (uapps h l) (uapps h' l').
Proof.
  intros Hh F. revert h h' Hh. induction F as [|x y l l' Hxy F IH]; intros h h' Hh.
  - exact Hh.
  - simpl. apply IH. apply cv_app; assumption.
Qed.

Lemma b2_urel_ent {V : Set} (Ψ : list (ucon V)) κ₀ κ (τ₀ τ : ut (inc V)) σ₁' σ₂' σ₁ σ₂ :
  urel (trec κ₀ τ₀) (usub τ₀ (trec κ₀ τ₀)) σ₁' σ₂' →
  urel (trec κ τ) (usub τ (trec κ τ)) σ₁ σ₂ →
  ent Ψ (eqc σ₁' σ₁) → ent Ψ (eqc σ₂' σ₂).
Proof.
  intros U0 U H.
  destruct (b2_urel_shape _ _ _ _ U0) as [l0 [E1 E2]].
  destruct (b2_urel_shape _ _ _ _ U) as [l [E3 E4]].
  subst σ₁' σ₂' σ₁ σ₂.
  intros W θ Hθ.
  unfold trec in H. rewrite !uapps_app in H.
  destruct (b2_inj_gen _ _ _ (ul τ₀ :: l0) (ul τ :: l) H W θ Hθ) as [Ec F]. simpl in F.
  inversion F as [|? ? ? ? H1 F2]; subst.
  unfold ctrue, cbd, eqc; simpl. rewrite !ubd_apps.
  apply b2_conv_uapps; [|exact F2].
  rewrite !ubd_usub.
  injection Ec as <-.
  assert (HB : conv (ubd θ (trec κ₀ τ₀)) (ubd θ (trec κ₀ τ))).
  { unfold trec. rewrite !ubd_apps. simpl. apply cv_app; [apply cv_refl | exact H1]. }
  apply (conv_ubd (ucons _) (ucons _)).
  - intros [|x]; simpl; [exact HB | apply cv_refl].
  - exact (conv_ul_inv _ _ H1).
Qed.

(** * Inversion lemmas *)

Ltac b2_tr_ent := eapply ent_eqc_trans; eassumption.

Lemma b2_inv_val : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v, e = e_val v → tval Ψ Γ v τ.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros v0 E; try discriminate.
  - injection E as <-. assumption.
  - eapply U_congV; [eassumption | apply IHtexp; exact E].
Qed.

Lemma b2_inv_bind : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ e1 e2, e = e_bind e1 e2 →
  ∃ τ1 τ0, ent Ψ (eqc τ0 τ) ∧ texp Ψ Γ e1 τ1 ∧ texp Ψ (extend Γ τ1) e2 τ0.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros e1' e2' E; try discriminate.
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | split; eassumption].
  - destruct (IHtexp _ _ E) as (τ1 & τ0 & H1 & H2 & H3).
    exists τ1, τ0. split; [b2_tr_ent | split; assumption].
Qed.

Lemma b2_inv_app : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v1 v2, e = e_app v1 v2 →
  ∃ τ1 τ2, ent Ψ (eqc τ2 τ) ∧ tval Ψ Γ v1 (tarr τ1 τ2) ∧ tval Ψ Γ v2 τ1.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a b E; try discriminate. all: cycle 1.
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | split; eassumption].
  - destruct (IHtexp _ _ E) as (τ1 & τ0 & H1 & H2 & H3).
    exists τ1, τ0. split; [b2_tr_ent | split; assumption].
Qed.

Lemma b2_inv_tapp : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v, e = e_tapp v →
  ∃ κ τ0 σ, ent Ψ (eqc (usub τ0 σ) τ) ∧ tval Ψ Γ v (tall κ τ0).
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a E; try discriminate. all: cycle 1.
  - injection E as <-. eexists _, _, _. split; [apply ent_eqc_refl | eassumption].
  - destruct (IHtexp _ E) as (κ & τ0 & σ & H1 & H2).
    exists κ, τ0, σ. split; [b2_tr_ent | assumption].
Qed.

Lemma b2_inv_proj : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ a v, e = e_proj a v →
  ∃ τ1 τ2, ent Ψ (eqc (match a with L => τ1 | R => τ2 end) τ) ∧ tval Ψ Γ v (tprod τ1 τ2).
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a0 b E; try discriminate. all: cycle 1.
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
  - destruct (IHtexp _ _ E) as (τ1 & τ2 & H1 & H2).
    exists τ1, τ2. split; [b2_tr_ent | assumption].
Qed.

Lemma b2_inv_abort : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v, e = e_abort v → tval Ψ Γ v tvoid.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a E; try discriminate. all: cycle 1.
  - injection E as <-. assumption.
  - apply IHtexp; exact E.
Qed.

Lemma b2_inv_case : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v e1 e2, e = e_case v e1 e2 →
  ∃ τ1 τ2 τ0, ent Ψ (eqc τ0 τ) ∧ texp Ψ (extend Γ τ1) e1 τ0 ∧ texp Ψ (extend Γ τ2) e2 τ0
    ∧ tval Ψ Γ v (tsum τ1 τ2).
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a b c E; try discriminate. all: cycle 1.
  - injection E as <- <- <-. eexists _, _, _. split; [apply ent_eqc_refl | repeat split; eassumption].
  - destruct (IHtexp _ _ _ E) as (τ1 & τ2 & τ0 & H1 & H2 & H3 & H4).
    exists τ1, τ2, τ0. split; [b2_tr_ent | repeat split; assumption].
Qed.

Lemma b2_inv_unpack : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v e0, e = e_unpack v e0 →
  ∃ κ τ0 τ', ent Ψ (eqc τ' τ) ∧ tval Ψ Γ v (txist κ τ0) ∧
    texp (map (crn VS) Ψ) (extend (fun x => urn VS (Γ x)) τ0) e0 (urn VS τ').
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a b E; try discriminate. all: cycle 1.
  - injection E as <- <-. eexists _, _, _. split; [apply ent_eqc_refl | split; eassumption].
  - destruct (IHtexp _ _ E) as (κ & τ0 & τ9 & H1 & H2 & H3).
    exists κ, τ0, τ9. split; [b2_tr_ent | split; assumption].
Qed.

Lemma b2_inv_unroll : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v, e = e_unroll v →
  ∃ κ τ0 σ1 σ2, ent Ψ (eqc σ2 τ) ∧ urel (trec κ τ0) (usub τ0 (trec κ τ0)) σ1 σ2 ∧
    tval Ψ Γ v σ1.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a E; try discriminate. all: cycle 1.
  - injection E as <-. eexists _, _, _, _. split; [apply ent_eqc_refl | split; eassumption].
  - destruct (IHtexp _ E) as (κ & τ0 & σ1 & σ2 & H1 & H2 & H3).
    exists κ, τ0, σ1, σ2. split; [b2_tr_ent | split; assumption].
Qed.

Lemma b2_inv_cabort : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  e = e_cabort → ∃ ψ, ent Ψ ψ ∧ udiscr ψ.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros E; try discriminate. all: cycle 1.
  - eexists; split; eassumption.
  - apply IHtexp; exact E.
Qed.

Lemma b2_inv_capp : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v, e = e_capp v →
  ∃ φ τ0, ent Ψ (eqc τ0 τ) ∧ ent Ψ φ ∧ tval Ψ Γ v (tcarr φ τ0).
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a E; try discriminate. all: cycle 1.
  - injection E as <-. eexists _, _. split; [apply ent_eqc_refl | split; eassumption].
  - destruct (IHtexp _ E) as (φ & τ0 & H1 & H2 & H3).
    exists φ, τ0. split; [b2_tr_ent | split; assumption].
Qed.

Lemma b2_inv_lwith : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) e τ, texp Ψ Γ e τ →
  ∀ v e0, e = e_lwith v e0 →
  ∃ φ τ0 σ, ent Ψ (eqc τ0 τ) ∧ tval Ψ Γ v (tcprod φ σ) ∧ texp (φ :: Ψ) (extend Γ σ) e0 τ0.
Proof.
  intros V W Ψ Γ e τ H. induction H; intros a b E; try discriminate. all: cycle 1.
  - injection E as <- <-. eexists _, _, _. split; [apply ent_eqc_refl | split; eassumption].
  - destruct (IHtexp _ _ E) as (φ & τ0 & σ & H1 & H2 & H3).
    exists φ, τ0, σ. split; [b2_tr_ent | split; assumption].
Qed.

(** values *)

Lemma b2_inv_var : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ x, v = v_var x → ent Ψ (eqc (Γ x) τ).
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - injection E as <-. rewrite EQ. apply ent_eqc_refl.
  - eapply ent_eqc_trans; [apply IHtval; exact E | eassumption].
Qed.

Lemma b2_inv_unit : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  v = v_unit → ent Ψ (eqc tunit τ).
Proof.
  intros V W Ψ Γ v τ H. induction H; intros E; try discriminate.
  - eapply ent_eqc_trans; [apply IHtval; exact E | eassumption].
  - apply ent_eqc_refl.
Qed.

Lemma b2_inv_lam : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ e, v = v_lam e →
  ∃ τ1 τ2, ent Ψ (eqc (tarr τ1 τ2) τ) ∧ texp Ψ (extend Γ τ1) e τ2.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (τ1 & τ2 & H1 & H2).
    exists τ1, τ2. split; [b2_tr_ent | assumption].
  - injection E as <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
Qed.

Lemma b2_inv_fix : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ e, v = v_fix e →
  ∃ τ1 τ2, ent Ψ (eqc (tarr τ1 τ2) τ) ∧ texp Ψ (extend (extend Γ (tarr τ1 τ2)) τ1) e τ2.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (τ1 & τ2 & H1 & H2).
    exists τ1, τ2. split; [b2_tr_ent | assumption].
  - injection E as <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
Qed.

Lemma b2_inv_pair : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ v1 v2, v = v_pair v1 v2 →
  ∃ τ1 τ2, ent Ψ (eqc (tprod τ1 τ2) τ) ∧ tval Ψ Γ v1 τ1 ∧ tval Ψ Γ v2 τ2.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a b E; try discriminate.
  - destruct (IHtval _ _ E) as (τ1 & τ2 & H1 & H2 & H3).
    exists τ1, τ2. split; [b2_tr_ent | split; assumption].
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | split; eassumption].
Qed.

Lemma b2_inv_inj : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ a v0, v = v_inj a v0 →
  ∃ τ1 τ2, ent Ψ (eqc (tsum τ1 τ2) τ) ∧ tval Ψ Γ v0 (match a with L => τ1 | R => τ2 end).
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a b E; try discriminate.
  - destruct (IHtval _ _ E) as (τ1 & τ2 & H1 & H2).
    exists τ1, τ2. split; [b2_tr_ent | assumption].
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
  - injection E as <- <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
Qed.

Lemma b2_inv_tlam : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ e, v = v_tlam e →
  ∃ κ τ0, ent Ψ (eqc (tall κ τ0) τ) ∧ texp (map (crn VS) Ψ) (fun x => urn VS (Γ x)) e τ0.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (κ & τ0 & H1 & H2).
    exists κ, τ0. split; [b2_tr_ent | assumption].
  - injection E as <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
Qed.

Lemma b2_inv_pack : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ v0, v = v_pack v0 →
  ∃ κ τ0 τ', ent Ψ (eqc (txist κ τ0) τ) ∧ tval Ψ Γ v0 (usub τ0 τ').
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (κ & τ0 & τ9 & H1 & H2).
    exists κ, τ0, τ9. split; [b2_tr_ent | assumption].
  - injection E as <-. eexists _, _, _. split; [apply ent_eqc_refl | eassumption].
Qed.

Lemma b2_inv_roll : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ v0, v = v_roll v0 →
  ∃ κ τ0 σ1 σ2, ent Ψ (eqc σ1 τ) ∧ urel (trec κ τ0) (usub τ0 (trec κ τ0)) σ1 σ2 ∧
    tval Ψ Γ v0 σ2.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (κ & τ0 & σ1 & σ2 & H1 & H2 & H3).
    exists κ, τ0, σ1, σ2. split; [b2_tr_ent | split; assumption].
  - injection E as <-. eexists _, _, _, _. split; [apply ent_eqc_refl | split; eassumption].
Qed.

Lemma b2_inv_lamC : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ e, v = v_lamC e →
  ∃ φ τ0, ent Ψ (eqc (tcarr φ τ0) τ) ∧ texp (φ :: Ψ) Γ e τ0.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (φ & τ0 & H1 & H2).
    exists φ, τ0. split; [b2_tr_ent | assumption].
  - injection E as <-. eexists _, _. split; [apply ent_eqc_refl | eassumption].
Qed.

Lemma b2_inv_withC : ∀ {V W : Set} (Ψ : list (ucon W)) (Γ : V → ut W) v τ, tval Ψ Γ v τ →
  ∀ v0, v = v_withC v0 →
  ∃ φ τ0, ent Ψ (eqc (tcprod φ τ0) τ) ∧ tval Ψ Γ v0 τ0 ∧ ent Ψ φ.
Proof.
  intros V W Ψ Γ v τ H. induction H; intros a E; try discriminate.
  - destruct (IHtval _ E) as (φ & τ0 & H1 & H2 & H3).
    exists φ, τ0. split; [b2_tr_ent | split; assumption].
  - injection E as <-. eexists _, _. split; [apply ent_eqc_refl | split; eassumption].
Qed.

(** * Preservation *)

Lemma b2_preserve (e e' : expr ∅) : e ↦ e' →
  ∀ (W : Set) (Ψ : list (ucon W)) (Γ : ∅ → ut W) τ, texp Ψ Γ e τ → texp Ψ Γ e' τ.
Proof.
  intros Hs. induction Hs; intros W Ψ Γ τ Hty.
  - (* LamBetaRec *)
    destruct (b2_inv_app _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ2 & E1 & H1 & H2).
    destruct (b2_inv_fix _ _ _ _ H1 _ eq_refl) as (a & b & E2 & H3).
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ea Eb].
    pose proof (U_congV (ent_eqc_sym _ _ _ Ea) H2) as H2'.
    pose proof (texp_subst_rec _ _ _ _ _ _ H3 H2') as H4.
    exact (U_congE (ent_eqc_trans _ _ _ _ Eb E1) H4).
  - (* LamBetaE *)
    destruct (b2_inv_app _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ2 & E1 & H1 & H2).
    destruct (b2_inv_lam _ _ _ _ H1 _ eq_refl) as (a & b & E2 & H3).
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ea Eb].
    pose proof (U_congV (ent_eqc_sym _ _ _ Ea) H2) as H2'.
    pose proof (texp_subst1 _ _ _ _ _ _ H3 H2') as H4.
    exact (U_congE (ent_eqc_trans _ _ _ _ Eb E1) H4).
  - (* LamBetaT *)
    destruct (b2_inv_tapp _ _ _ _ Hty _ eq_refl) as (κ & τ0 & σ & E1 & H1).
    destruct (b2_inv_tlam _ _ _ _ H1 _ eq_refl) as (κ' & τ1 & E2 & H2).
    pose proof (b2_ul_inv _ _ _ (b2_inj1 _ _ _ _ _ E2)) as E3.
    pose proof (U_congE E3 H2) as H3.
    exact (U_congE E1 (texp_tapp_subst _ _ _ _ σ H3)).
  - (* LamBetaC *)
    destruct (b2_inv_capp _ _ _ _ Hty _ eq_refl) as (φ & τ0 & E1 & Hφ & H1).
    destruct (b2_inv_lamC _ _ _ _ H1 _ eq_refl) as (φ' & τ' & E2 & H2).
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ec Eτ].
    pose proof (b2_cenc' _ _ _ Ec Hφ) as Hφ'.
    exact (U_congE (ent_eqc_trans _ _ _ _ Eτ E1) (texp_cut _ _ _ _ _ Hφ' H2)).
  - (* ProjLE *)
    destruct (b2_inv_proj _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ2 & E1 & H1). simpl in E1.
    destruct (b2_inv_pair _ _ _ _ H1 _ _ eq_refl) as (a & b & E2 & H2 & H3).
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ea Eb].
    exact (U_congE (ent_eqc_trans _ _ _ _ Ea E1) (U_val H2)).
  - (* ProjRE *)
    destruct (b2_inv_proj _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ2 & E1 & H1). simpl in E1.
    destruct (b2_inv_pair _ _ _ _ H1 _ _ eq_refl) as (a & b & E2 & H2 & H3).
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ea Eb].
    exact (U_congE (ent_eqc_trans _ _ _ _ Eb E1) (U_val H3)).
  - (* CaseLE *)
    destruct (b2_inv_case _ _ _ _ Hty _ _ _ eq_refl) as (τ1 & τ2 & τ0 & E1 & H1 & H2 & H3).
    destruct (b2_inv_inj _ _ _ _ H3 _ _ eq_refl) as (a & b & E2 & H4). simpl in H4.
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ea Eb].
    pose proof (U_congV Ea H4) as H5.
    exact (U_congE E1 (texp_subst1 _ _ _ _ _ _ H1 H5)).
  - (* CaseRE *)
    destruct (b2_inv_case _ _ _ _ Hty _ _ _ eq_refl) as (τ1 & τ2 & τ0 & E1 & H1 & H2 & H3).
    destruct (b2_inv_inj _ _ _ _ H3 _ _ eq_refl) as (a & b & E2 & H4). simpl in H4.
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ea Eb].
    pose proof (U_congV Eb H4) as H5.
    exact (U_congE E1 (texp_subst1 _ _ _ _ _ _ H2 H5)).
  - (* UnpackE *)
    destruct (b2_inv_unpack _ _ _ _ Hty _ _ eq_refl) as (κ & τ0 & τ' & E1 & H1 & H2).
    destruct (b2_inv_pack _ _ _ _ H1 _ eq_refl) as (κ' & τ1 & σ & E2 & H3).
    pose proof (b2_ul_inv _ _ _ (b2_inj1 _ _ _ _ _ E2)) as E3.
    pose proof (U_congV (b2_ent_usub _ _ _ σ E3) H3) as H4.
    exact (U_congE E1 (texp_unpack_subst _ _ _ _ _ _ σ H2 H4)).
  - (* UnrollE *)
    destruct (b2_inv_unroll _ _ _ _ Hty _ eq_refl) as (κ & τ0 & σ1 & σ2 & E1 & Hu & H1).
    destruct (b2_inv_roll _ _ _ _ H1 _ eq_refl) as (κ' & τ1 & σ1' & σ2' & E2 & Hu' & H2).
    pose proof (b2_urel_ent _ _ _ _ _ _ _ _ _ Hu' Hu E2) as E3.
    exact (U_congE (ent_eqc_trans _ _ _ _ E3 E1) (U_val H2)).
  - (* WithE *)
    destruct (b2_inv_lwith _ _ _ _ Hty _ _ eq_refl) as (φ & τ0 & σ & E1 & H1 & H2).
    destruct (b2_inv_withC _ _ _ _ H1 _ eq_refl) as (φ' & σ' & E2 & H3 & H4).
    destruct (b2_inj2 _ _ _ _ _ _ _ E2) as [Ec Es].
    pose proof (b2_cenc _ _ _ Ec H4) as Hφ.
    pose proof (U_congV Es H3) as H5.
    exact (U_congE E1 (texp_subst1 _ _ _ _ _ _ (texp_cut _ _ _ _ _ Hφ H2) H5)).
  - (* BindE *)
    destruct (b2_inv_bind _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ0 & E1 & H1 & H2).
    pose proof (b2_inv_val _ _ _ _ H1 _ eq_refl) as H3.
    exact (U_congE E1 (texp_subst1 _ _ _ _ _ _ H2 H3)).
  - (* BindE' *)
    destruct (b2_inv_bind _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ0 & E1 & H1 & H2).
    exact (U_congE E1 (U_bind (IHHs _ _ _ _ H1) H2)).
Qed.

(** * Progress *)

Definition b2_vok (c : utag) (v : value ∅) : Prop :=
  match v with
  | v_var _ => False
  | v_unit => c = G_unit
  | v_lam _ => c = G_arr
  | v_pair _ _ => c = G_prod
  | v_inj _ _ => c = G_sum
  | v_tlam _ => ∃ κ, c = G_all κ
  | v_pack _ => ∃ κ, c = G_xist κ
  | v_roll _ => ∃ κ, c = G_rec κ
  | v_lamC _ => c = G_carr
  | v_withC _ => c = G_cprod
  | v_fix _ => c = G_arr
  end.

Lemma b2_canon (Γ : ∅ → ut ∅) (v : value ∅) τ :
  tval nil Γ v τ → ∀ c l, ent nil (eqc τ (uapps (uk c) l)) → b2_vok c v.
Proof.
  intros H c l E. destruct v; simpl.
  - destruct x.
  - symmetry. exact (b2_disc G_unit c nil l (ent_eqc_trans _ _ _ _ (b2_inv_unit _ _ _ _ H eq_refl) E)).
  - destruct (b2_inv_lam _ _ _ _ H _ eq_refl) as (x1 & x2 & E1 & _).
    symmetry. exact (b2_disc G_arr c (x1 :: x2 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_pair _ _ _ _ H _ _ eq_refl) as (x1 & x2 & E1 & _).
    symmetry. exact (b2_disc G_prod c (x1 :: x2 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_inj _ _ _ _ H _ _ eq_refl) as (x1 & x2 & E1 & _).
    symmetry. exact (b2_disc G_sum c (x1 :: x2 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_tlam _ _ _ _ H _ eq_refl) as (κ & x1 & E1 & _).
    exists κ. symmetry. exact (b2_disc (G_all κ) c (ul x1 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_pack _ _ _ _ H _ eq_refl) as (κ & x1 & x2 & E1 & _).
    exists κ. symmetry. exact (b2_disc (G_xist κ) c (ul x1 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_roll _ _ _ _ H _ eq_refl) as (κ & x1 & σ1 & σ2 & E1 & Hu & _).
    destruct (b2_urel_shape _ _ _ _ Hu) as [l0 [E2 E3]]. subst σ1.
    exists κ. unfold trec in E1. rewrite uapps_app in E1.
    symmetry. exact (b2_disc (G_rec κ) c ((ul x1 :: nil) ++ l0) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_lamC _ _ _ _ H _ eq_refl) as (x1 & x2 & E1 & _).
    symmetry. exact (b2_disc G_carr c (cenc x1 :: x2 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_withC _ _ _ _ H _ eq_refl) as (x1 & x2 & E1 & _).
    symmetry. exact (b2_disc G_cprod c (cenc x1 :: x2 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
  - destruct (b2_inv_fix _ _ _ _ H _ eq_refl) as (x1 & x2 & E1 & _).
    symmetry. exact (b2_disc G_arr c (x1 :: x2 :: nil) l (ent_eqc_trans _ _ _ _ E1 E)).
Qed.

Fixpoint b2_bsize {V : Set} (e : expr V) : nat :=
  match e with
  | e_bind e₁ _ => S (b2_bsize e₁)
  | _ => 0
  end.

Ltac b2_ko Hok := first [contradiction | discriminate Hok | (match type of Hok with ex _ => let k := fresh "k" in let h := fresh "h" in destruct Hok as [k h]; discriminate h end)].

Lemma b2_progress_n : ∀ n (e : expr ∅) (Γ : ∅ → ut ∅) τ, b2_bsize e < n →
  texp nil Γ e τ → (∃ v, e = e_val v) ∨ ∃ e', e ↦ e'.
Proof.
  induction n as [|n IH]; intros e Γ τ Hn Hty. { inversion Hn. }
  destruct e as [v|e1 e2|v1 v2|v|a v|v|v e1 e2|v e|v| |v|v e].
  - left. eauto.
  - right. destruct (b2_inv_bind _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ0 & E1 & H1 & H2).
    simpl in Hn.
    destruct (IH e1 Γ τ1) as [[v Hv]|[e'' Hs]]; [lia | exact H1 | | ].
    + subst. eexists. apply BindE.
    + eexists. apply BindE'. exact Hs.
  - right. destruct (b2_inv_app _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ2 & E1 & H1 & H2).
    pose proof (b2_canon _ _ _ H1 G_arr (τ1 :: τ2 :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v1; simpl in Hok; try b2_ko Hok.
    + eexists. apply LamBetaE.
    + eexists. apply LamBetaRec.
  - right. destruct (b2_inv_tapp _ _ _ _ Hty _ eq_refl) as (κ & τ0 & σ & E1 & H1).
    pose proof (b2_canon _ _ _ H1 (G_all κ) (ul τ0 :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    eexists. apply LamBetaT.
  - right. destruct (b2_inv_proj _ _ _ _ Hty _ _ eq_refl) as (τ1 & τ2 & E1 & H1).
    pose proof (b2_canon _ _ _ H1 G_prod (τ1 :: τ2 :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    destruct a; eexists; [apply ProjLE | apply ProjRE].
  - right. pose proof (b2_inv_abort _ _ _ _ Hty _ eq_refl) as H1.
    pose proof (b2_canon _ _ _ H1 G_void nil (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; b2_ko Hok.
  - right. destruct (b2_inv_case _ _ _ _ Hty _ _ _ eq_refl) as (τ1 & τ2 & τ0 & E1 & H1 & H2 & H3).
    pose proof (b2_canon _ _ _ H3 G_sum (τ1 :: τ2 :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    destruct a; eexists; [apply CaseLE | apply CaseRE].
  - right. destruct (b2_inv_unpack _ _ _ _ Hty _ _ eq_refl) as (κ & τ0 & τ' & E1 & H1 & H2).
    pose proof (b2_canon _ _ _ H1 (G_xist κ) (ul τ0 :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    eexists. apply UnpackE.
  - right. destruct (b2_inv_unroll _ _ _ _ Hty _ eq_refl) as (κ & τ0 & σ1 & σ2 & E1 & Hu & H1).
    destruct (b2_urel_shape _ _ _ _ Hu) as [l0 [E2 E3]]. subst σ1.
    unfold trec in H1. rewrite uapps_app in H1.
    pose proof (b2_canon _ _ _ H1 (G_rec κ) _ (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    eexists. apply UnrollE.
  - exfalso. destruct (b2_inv_cabort _ _ _ _ Hty eq_refl) as (ψ & H1 & H2).
    exact (b2_cabort _ H1 H2).
  - right. destruct (b2_inv_capp _ _ _ _ Hty _ eq_refl) as (φ & τ0 & E1 & Hφ & H1).
    pose proof (b2_canon _ _ _ H1 G_carr (cenc φ :: τ0 :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    eexists. apply LamBetaC.
  - right. destruct (b2_inv_lwith _ _ _ _ Hty _ _ eq_refl) as (φ & τ0 & σ & E1 & H1 & H2).
    pose proof (b2_canon _ _ _ H1 G_cprod (cenc φ :: σ :: nil) (ent_eqc_refl _ _)) as Hok.
    destruct v; simpl in Hok; try b2_ko Hok.
    eexists. apply WithE.
Qed.

Lemma b2_steps (e e' : expr ∅) : e ↦* e' →
  ∀ (Γ : ∅ → ut ∅) τ, texp nil Γ e τ → texp nil Γ e' τ.
Proof.
  intros Hs. induction Hs as [|x y z Hxy Hs IH]; intros Γ τ H.
  - exact H.
  - apply IH. exact (b2_preserve _ _ Hxy _ _ _ _ H).
Qed.

Theorem texp_safe (e : expr ∅) (τ : ut ∅) (Γ : ∅ → ut ∅) :
  texp (V:=∅) (W:=∅) nil Γ e τ → safe e.
Proof.
  intros H e' Hs.
  pose proof (b2_steps _ _ Hs _ _ H) as H'.
  destruct (b2_progress_n (S (b2_bsize e')) e' Γ τ) as [[v Hv]|[e'' Hs']]; auto.
  - left. eauto.
  - right. eauto.
Qed.

Print Assumptions texp_safe.

(* ---- part C3 ---- *)

Scheme typing_expr_ind2 := Induction for typing_expr Sort Prop
with typing_val_ind2 := Induction for typing_val Sort Prop.
Combined Scheme typing_ind from typing_expr_ind2, typing_val_ind2.

Lemma ext_ok {V : Set} {Δ : Ctx kind} (Γ : V → typ ⋆ Δ) (Γ' : V → ut (dom Δ)) (σ : typ ⋆ Δ) :
  (∀ x, Γ' x = er (Γ x)) → ∀ x : inc V, extend Γ' (er σ) x = er (extend Γ σ x).
Proof. intros H [|x]; [reflexivity|apply H]. Qed.

Lemma shift_ok {V : Set} {Δ : Ctx kind} {κ} (Γ : V → typ ⋆ Δ) (Γ' : V → ut (dom Δ)) :
  (∀ x, Γ' x = er (Γ x)) →
  ∀ x, urn VS (Γ' x) = er ((shift (Arr := Binding.Intrinsic.Arr) (Inc := extC κ)) (Γ x)).
Proof. intros H x. rewrite H. rewrite er_shift. reflexivity. Qed.

Theorem translate_all : ∀ (V : Set) Δ Ψ (Γ : V → typ ⋆ Δ),
  (∀ e τ, typing_expr Δ Ψ Γ e τ →
     ∀ Γ' : V → ut (dom Δ), (∀ x, Γ' x = er (Γ x)) → texp (map erc Ψ) Γ' e (er τ)) ∧
  (∀ v τ, typing_val Δ Ψ Γ v τ →
     ∀ Γ' : V → ut (dom Δ), (∀ x, Γ' x = er (Γ x)) → tval (map erc Ψ) Γ' v (er τ)).
Proof.
  refine (typing_ind
      (fun V Δ Ψ Γ e τ _ => ∀ Γ' : V → ut (dom Δ), (∀ x, Γ' x = er (Γ x)) → texp (map erc Ψ) Γ' e (er τ))
      (fun V Δ Ψ Γ v τ _ => ∀ Γ' : V → ut (dom Δ), (∀ x, Γ' x = er (Γ x)) → tval (map erc Ψ) Γ' v (er τ))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  (* expressions *)
  - intros V Δ Ψ Γ τ v t IH Γ' HΓ. exact (U_val (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ e₁ e₂ t IH1 t0 IH2 Γ' HΓ.
    exact (U_bind (IH1 Γ' HΓ) (IH2 _ (ext_ok Γ Γ' τ₁ HΓ))).
  - intros V Δ Ψ Γ τ τ' e t t0 IH Γ' HΓ.
    exact (U_congE (er_proves _ _ _ t) (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 Γ' HΓ.
    exact (U_app (IH1 Γ' HΓ) (IH2 Γ' HΓ)).
  - intros V Δ Ψ Γ κ τ σ v t IH Γ' HΓ.
    rewrite er_subst. exact (U_tapp (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ v t IH Γ' HΓ. exact (U_projL (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ v t IH Γ' HΓ. exact (U_projR (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ v t IH Γ' HΓ. exact (U_abort (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ τ v e₁ e₂ t IH1 t0 IH2 t1 IH3 Γ' HΓ.
    exact (U_case (IH1 _ (ext_ok Γ Γ' τ₁ HΓ)) (IH2 _ (ext_ok Γ Γ' τ₂ HΓ)) (IH3 Γ' HΓ)).
  - intros V Δ Ψ Γ κ τ τ' v e t IH1 t0 IH2 Γ' HΓ.
    assert (IH := IH2 (extend (fun x => urn VS (Γ' x)) (er τ)) ltac:(
      intros [|x]; [reflexivity | cbn; exact (shift_ok Γ Γ' HΓ x)])).
    rewrite map_erc_shift, er_shift in IH.
    exact (U_unpack (IH1 Γ' HΓ) IH).
  - intros V Δ Ψ Γ κ τ σ₁ σ₂ HF v t IH Γ' HΓ.
    pose proof (urel_of_rel_app _ _ _ _ _ _ HF) as U. rewrite er_subst in U.
    exact (U_unroll U (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ ψ t t0 Γ' HΓ.
    exact (U_cabort (er_proves _ _ _ t) (udiscr_of_tdiscr _ t0)).
  - intros V Δ Ψ Γ φ τ v t t0 IH Γ' HΓ.
    exact (U_capp (er_proves _ _ _ t) (IH Γ' HΓ)).
  - intros V Δ Ψ Γ φ τ σ v e t IH1 t0 IH2 Γ' HΓ.
    exact (U_lwith (IH1 Γ' HΓ) (IH2 _ (ext_ok Γ Γ' σ HΓ))).
  (* values *)
  - intros V Δ Ψ Γ x τ EQ Γ' HΓ. apply U_var. rewrite HΓ, EQ. reflexivity.
  - intros V Δ Ψ Γ v τ τ' t t0 IH Γ' HΓ.
    exact (U_congV (er_proves _ _ _ t) (IH Γ' HΓ)).
  - intros V Δ Ψ Γ Γ' HΓ. exact U_unit.
  - intros V Δ Ψ Γ τ₁ τ₂ e t IH Γ' HΓ. exact (U_lam (IH _ (ext_ok Γ Γ' τ₁ HΓ))).
  - intros V Δ Ψ Γ τ₁ τ₂ v₁ v₂ t IH1 t0 IH2 Γ' HΓ. exact (U_pair (IH1 Γ' HΓ) (IH2 Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ v t IH Γ' HΓ. exact (U_injl (IH Γ' HΓ)).
  - intros V Δ Ψ Γ τ₁ τ₂ v t IH Γ' HΓ. exact (U_injr (IH Γ' HΓ)).
  - intros V Δ Ψ Γ κ τ e t IH Γ' HΓ.
    assert (IH' := IH (fun x => urn VS (Γ' x)) (shift_ok Γ Γ' HΓ)).
    rewrite map_erc_shift in IH'. exact (U_tlam IH').
  - intros V Δ Ψ Γ κ τ τ' v t IH Γ' HΓ.
    pose proof (IH Γ' HΓ) as IH'. rewrite er_subst in IH'. exact (U_pack IH').
  - intros V Δ Ψ Γ κ τ σ₁ σ₂ HF v t IH Γ' HΓ.
    pose proof (urel_of_rel_app _ _ _ _ _ _ HF) as U. rewrite er_subst in U.
    exact (U_roll U (IH Γ' HΓ)).
  - intros V Δ Ψ Γ φ τ e t IH Γ' HΓ. exact (U_lamC (IH Γ' HΓ)).
  - intros V Δ Ψ Γ φ τ v t IH t0 Γ' HΓ. exact (U_withC (IH Γ' HΓ) (er_proves _ _ _ t0)).
  - intros V Δ Ψ Γ τ₁ τ₂ e t IH Γ' HΓ.
    exact (U_rec (IH _ (ext_ok _ _ τ₁ (ext_ok Γ Γ' (τ₁ →ᵗ τ₂)%typ HΓ)))).
Qed.


Close Scope bind_scope.

Theorem soundness e τ (HT : mtC ∣ nil ∣ □ ⊢ₑ e : τ) :
  safe e.
Proof.
  refine (texp_safe e (er τ) (fun x => match x with end) _).
  exact (proj1 (translate_all ∅ mtC nil □) e τ HT (fun x => match x with end) (fun x => match x with end)).
Qed.
