From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.closure.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.
From Stdlib Require Import Strings.String Lia.

Import expr_notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Definition stuck (Σ : gctx) (e : expr) : Prop :=
  nf (@step Σ) e /\ ¬val e.

Lemma ovalty_values v ω : ovalty v ω -> oval v /\ otval ω.
Proof.
  induction 1 as [|b|v1 v2 ω1 ω2 _ [Hv1 Hw1] _ [Hv2 Hw2]|
                   b v ω1 ω2 _ [Hv Hw] Hother].
  - split; constructor.
  - split; constructor.
  - split; constructor; assumption.
  - assert (otval (ESum true ω1 ω2)) as Hsum.
    { destruct b; constructor; assumption. }
    split; [constructor; assumption | exact Hsum].
Qed.

Lemma otval_inhabited ω : otval ω -> exists v, ovalty v ω.
Proof.
  induction 1 as [| |ω1 ω2 _ [v1 Hv1] _ [v2 Hv2]|
                    ω1 ω2 _ [v1 Hv1] Hω2 _].
  - exists EUnitV. constructor.
  - exists (EBoxedLit false). constructor.
  - exists (EPair v1 v2). constructor; assumption.
  - exists (EBoxedInj true (ESum true ω1 ω2) v1).
    constructor; assumption.
Qed.

Lemma tape_woval_steps Σ v : woval v -> exists e, step Σ (ETape v) e.
Proof.
  destruct 1.
  - eexists. apply STapeUnitV.
  - eexists. apply STapeBoxedLit.
  - eexists. apply STapePair; assumption.
  - eexists. apply STapeBoxedInj; assumption.
  - eexists. apply STapeOIf; assumption.
Qed.

Lemma oblivious_case_steps Σ x y b ω1 ω2 v e1 e2 :
  otval ω1 -> otval ω2 -> oval v ->
  exists e, step Σ (ECase x y true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2) e.
Proof.
  intros Hω1 Hω2 Hv.
  destruct (otval_inhabited _ Hω1) as [v1 Hv1].
  destruct (otval_inhabited _ Hω2) as [v2 Hv2].
  eexists. eapply SOCase; eassumption.
Qed.

(* Bound indices make the result of capture-avoiding substitution independent
   of the fresh binder names chosen by the source calculus. *)
Inductive variable :=
| bound : nat -> variable
| named : atom -> variable.

Inductive symbol :=
| global : atom -> symbol
| unit_type | bool_type : bool -> symbol
| product_type | sum_type : bool -> symbol | function_type : bool -> symbol
| unit_term | literal : bool -> symbol
| abstraction : bool -> symbol | application | let_term
| conditional : bool -> symbol | pair_term | projection : bool -> symbol
| injection : bool -> bool -> symbol | case_term : bool -> symbol
| fold_term : atom -> symbol | unfold_term : atom -> symbol
| section_term | tape_term | mux_term | boxed_literal : bool -> symbol
| boxed_injection : bool -> symbol | invalid_box.

Inductive syntax :=
| Var : variable -> syntax
| Nullary : symbol -> syntax
| Unary : symbol -> syntax -> syntax
| Binary : symbol -> syntax -> syntax -> syntax
| Ternary : symbol -> syntax -> syntax -> syntax -> syntax
| Binder : syntax -> syntax.

Definition lift_names (f : variable -> variable) (x : variable) : variable :=
  match x with
  | bound 0 => bound 0
  | bound (S n) => match f (bound n) with bound m => bound (S m) | y => y end
  | named a => match f (named a) with bound m => bound (S m) | y => y end
  end.

Definition raise_name (x : variable) :=
  match x with bound n => bound (S n) | named a => named a end.

Fixpoint rename (f : variable -> variable) (t : syntax) : syntax :=
  match t with
  | Var x => Var (f x)
  | Nullary s => Nullary s
  | Unary s a => Unary s (rename f a)
  | Binary s a b => Binary s (rename f a) (rename f b)
  | Ternary s a b c => Ternary s (rename f a) (rename f b) (rename f c)
  | Binder b => Binder (rename (lift_names f) b)
  end.

Definition under (σ : variable -> syntax) (x : variable) :=
  match x with
  | bound 0 => Var (bound 0)
  | bound (S n) => rename raise_name (σ (bound n))
  | named a => rename raise_name (σ (named a))
  end.

Fixpoint inst (σ : variable -> syntax) (t : syntax) : syntax :=
  match t with
  | Var x => σ x
  | Nullary s => Nullary s
  | Unary s a => Unary s (inst σ a)
  | Binary s a b => Binary s (inst σ a) (inst σ b)
  | Ternary s a b c => Ternary s (inst σ a) (inst σ b) (inst σ c)
  | Binder b => Binder (inst (under σ) b)
  end.

Definition open_with (a : syntax) (x : variable) : syntax :=
  match x with
  | bound 0 => a
  | bound (S n) => Var (bound n)
  | named y => Var (named y)
  end.

Definition open_syntax (a body : syntax) := inst (open_with a) body.

Definition read_under (f : atom -> variable) (x y : atom) : variable :=
  if String.eqb y x then bound 0 else raise_name (f y).

(* A boxed injection is opaque to lexical substitution.  The shape of its
   stored data is sufficient to recognize the operational values. *)
Fixpoint stored (e : expr) : syntax :=
  match e with
  | EUnitT => Nullary unit_type
  | EBool l => Nullary (bool_type l)
  | EProd a b => Binary product_type (stored a) (stored b)
  | ESum l a b => Binary (sum_type l) (stored a) (stored b)
  | EUnitV => Nullary unit_term
  | EPair a b => Binary pair_term (stored a) (stored b)
  | EBoxedLit b => Nullary (boxed_literal b)
  | EBoxedInj b w v => Binary (boxed_injection b) (stored w) (stored v)
  | _ => Nullary invalid_box
  end.

Fixpoint read (f : atom -> variable) (e : expr) : syntax :=
  match e with
  | EFVar x => Var (f x)
  | EGVar x => Nullary (global x)
  | EUnitT => Nullary unit_type
  | EBool l => Nullary (bool_type l)
  | EProd a b => Binary product_type (read f a) (read f b)
  | ESum l a b => Binary (sum_type l) (read f a) (read f b)
  | EPi x l a b => Binary (function_type l) (read f a)
                      (Binder (read (read_under f x) b))
  | EUnitV => Nullary unit_term
  | ELit b => Nullary (literal b)
  | EAbs x l a b => Binary (abstraction l) (read f a)
                       (Binder (read (read_under f x) b))
  | EApp a b => Binary application (read f a) (read f b)
  | ELet x a b => Binary let_term (read f a) (Binder (read (read_under f x) b))
  | EIte l a b c => Ternary (conditional l) (read f a) (read f b) (read f c)
  | EPair a b => Binary pair_term (read f a) (read f b)
  | EProj b a => Unary (projection b) (read f a)
  | EInj l b a v => Binary (injection l b) (read f a) (read f v)
  | ECase x y l a b c => Ternary (case_term l) (read f a)
                           (Binder (read (read_under f x) b))
                           (Binder (read (read_under f y) c))
  | EFold x a => Unary (fold_term x) (read f a)
  | EUnfold x a => Unary (unfold_term x) (read f a)
  | ESec a => Unary section_term (read f a)
  | ETape a => Unary tape_term (read f a)
  | EMux a b c => Ternary mux_term (read f a) (read f b) (read f c)
  | EBoxedLit b => Nullary (boxed_literal b)
  | EBoxedInj b w v => Binary (boxed_injection b) (stored w) (stored v)
  end.

Definition encode := read named.

Lemma rename_stored f e : rename f (stored e) = stored e.
Proof. induction e; simpl; congruence. Qed.

Lemma inst_stored σ e : inst σ (stored e) = stored e.
Proof. induction e; simpl; congruence. Qed.

Lemma read_ext e f g :
  (forall x, String.length x <= max_name e -> f x = g x) ->
  read f e = read g e.
Proof.
  revert f g.
  induction e; simpl; intros f g H; f_equal;
    try (apply H; lia).
  all: lazymatch goal with |- Binder _ = Binder _ => f_equal | _ => idtac end.
  all: first [apply IHe | apply IHe1 | apply IHe2 | apply IHe3].
  all: intros z Hz; try (apply H; lia).
  all: unfold read_under; destruct (String.eqb z _); [reflexivity |].
  all: rewrite H by lia; reflexivity.
Qed.

Lemma rename_read e f r :
  rename r (read f e) = read (fun x => r (f x)) e.
Proof.
  revert f r.
  induction e; simpl; intros; rewrite ?rename_stored, ?IHe, ?IHe1, ?IHe2, ?IHe3;
    try reflexivity; f_equal; f_equal; apply read_ext; intros z _;
    unfold read_under, lift_names, raise_name;
    destruct (String.eqb z _); try reflexivity; destruct (f z); reflexivity.
Qed.

Lemma fresh_length n : String.length (fresh n) = n.
Proof. induction n; simpl; congruence. Qed.

Lemma read_shadow env n f g σ x a :
  max_name (env a) < n ->
  read g (env a) = σ (f a) ->
  max_name (shadow env x (fresh n) a) < S n /\
  read (read_under g (fresh n)) (shadow env x (fresh n) a) =
    under σ (read_under f x a).
Proof.
  intros Hlt Heq. unfold shadow, read_under at 2.
  destruct (String.eqb a x); simpl.
  - unfold read_under. rewrite String.eqb_refl, fresh_length. split; [lia | reflexivity].
  - split; [lia |].
    transitivity (read (fun z => raise_name (g z)) (env a)).
    + apply read_ext. intros z Hz. unfold read_under.
      destruct (String.eqb z (fresh n)) eqn:Hzfresh; [|reflexivity].
      apply String.eqb_eq in Hzfresh. subst z. rewrite fresh_length in Hz. lia.
    + rewrite <- rename_read, Heq. destruct (f a); reflexivity.
Qed.

Lemma read_walk e env n f g σ :
  max_name e < n ->
  (forall x, String.length x <= max_name e ->
     max_name (env x) < n /\ read g (env x) = σ (f x)) ->
  read g (walk env n e) = inst σ (read f e).
Proof.
  revert env n f g σ.
  induction e; simpl; intros env n f g σ Hn Henv.
  all: try reflexivity.
  all: try (apply Henv; lia).
  all: try (rewrite !inst_stored; reflexivity).
  all: f_equal.
  all: lazymatch goal with |- Binder _ = Binder _ => f_equal | _ => idtac end.
  all: first [apply IHe | apply IHe1 | apply IHe2 | apply IHe3].
  all: try lia.
  all: intros a Ha; try (apply Henv; lia).
  all: apply read_shadow; apply Henv; lia.
Qed.

Lemma encode_subst x a e :
  encode (subst x a e) =
  open_syntax (encode a) (read (read_under named x) e).
Proof.
  unfold encode, subst, open_syntax. apply read_walk; [lia |].
  intros y Hy. unfold read_under.
  destruct (String.eqb y x); simpl; split; try lia; reflexivity.
Qed.

Fixpoint names (xs : list atom) : atom -> variable :=
  match xs with [] => named | x :: xs' => read_under (names xs') x end.

Lemma same_var_names pa pb x y :
  same_var pa pb x y = true -> names pa x = names pb y.
Proof.
  revert pb.
  induction pa as [|a pa IH]; destruct pb as [|b pb]; simpl;
    try discriminate.
  - intros H. apply String.eqb_eq in H. subst; reflexivity.
  - unfold read_under.
    rewrite (String.eqb_sym a x), (String.eqb_sym b y).
    destruct (String.eqb x a), (String.eqb y b); try discriminate.
    + reflexivity.
    + intros H. now rewrite (IH _ H).
Qed.

Lemma read_compare e e' pa pb :
  compare_raw pa pb e e' = true ->
  stored e = stored e' /\ read (names pa) e = read (names pb) e'.
Proof.
  revert e' pa pb.
  induction e; destruct e'; simpl; intros pa pb H; try discriminate.
  all: repeat match goal with
       | H : andb ?p ?q = true |- _ =>
         destruct (proj1 (Bool.andb_true_iff p q) H); clear H
       | H : Bool.eqb ?p ?q = true |- _ =>
         let He := fresh "He" in pose proof (Bool.eqb_prop p q H) as He; clear H; subst
       | H : String.eqb ?p ?q = true |- _ =>
         let He := fresh "He" in pose proof (proj1 (String.eqb_eq p q) H) as He; clear H; subst
       end.
  all: try (split; reflexivity).
  all: try (split; [reflexivity | f_equal; eapply same_var_names; eassumption]).
  all: repeat match goal with
       | IH : forall _ _ _, compare_raw _ _ ?a _ = true -> _,
         H : compare_raw ?p ?q ?a ?b = true |- _ =>
         destruct (IH b p q H); clear H
       end.
  all: split; simpl in *; congruence.
Qed.

Lemma encode_alpha e e' : alpha e e' -> encode e = encode e'.
Proof. intros H. exact (proj2 (read_compare _ _ [] [] H)). Qed.

Lemma rename_ext t f g :
  (forall v : variable, f v = g v) -> rename f t = rename g t.
Proof.
  revert f g. induction t; simpl; intros f g H;
    f_equal; auto.
  apply IHt. intros [n|x]; [destruct n|]; simpl; try rewrite H; reflexivity.
Qed.

Lemma inst_ext t f g :
  (forall v : variable, f v = g v) -> inst f t = inst g t.
Proof.
  revert f g. induction t; simpl; intros f g H; f_equal; auto.
  apply IHt. intros [n|x]; [destruct n|]; simpl; try rewrite H; reflexivity.
Qed.

Lemma rename_compose t f g :
  rename g (rename f t) = rename (fun v => g (f v)) t.
Proof.
  revert f g. induction t; simpl; intros; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3;
    try reflexivity.
  f_equal. apply rename_ext.
  intros [n|x]; [destruct n|]; simpl; try reflexivity;
    unfold raise_name; destruct (f _); reflexivity.
Qed.

Lemma inst_rename t f σ :
  inst σ (rename f t) = inst (fun v => σ (f v)) t.
Proof.
  revert f σ. induction t; simpl; intros; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3;
    try reflexivity.
  f_equal. apply inst_ext.
  intros [n|x]; [destruct n|]; simpl; try reflexivity;
    unfold raise_name; destruct (f _); reflexivity.
Qed.

Lemma rename_inst t σ f :
  rename f (inst σ t) = inst (fun v => rename f (σ v)) t.
Proof.
  revert σ f. induction t; simpl; intros; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3;
    try reflexivity.
  f_equal. apply inst_ext.
  intros [n|x]; [destruct n|]; simpl; rewrite ?rename_compose;
    try reflexivity; apply rename_ext;
    intros [m|y]; simpl; reflexivity.
Qed.

Lemma inst_id t : inst Var t = t.
Proof.
  induction t; simpl; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  f_equal. transitivity (inst Var t); [|exact IHt]. apply inst_ext.
  intros [n|x]; [destruct n|]; reflexivity.
Qed.

Lemma inst_compose t f g :
  inst g (inst f t) = inst (fun v => inst g (f v)) t.
Proof.
  revert f g. induction t; simpl; intros; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3;
    try reflexivity.
  f_equal. apply inst_ext.
  intros [n|x]; [destruct n|]; simpl;
    rewrite ?inst_rename, ?rename_inst; try reflexivity;
    apply inst_ext; intros [m|a]; reflexivity.
Qed.

Lemma inst_open t a σ :
  inst σ (open_syntax a t) = open_syntax (inst σ a) (inst (under σ) t).
Proof.
  unfold open_syntax. rewrite !inst_compose.
  apply inst_ext. intros [n|x]; [destruct n|]; simpl;
    rewrite ?inst_rename; try reflexivity;
    rewrite <- inst_id at 1; apply inst_ext; intros [m|z]; reflexivity.
Qed.

Fixpoint erase (t : syntax) : syntax :=
  match t with
  | Var v => Var v
  | Binder a => Binder (erase a)
  | Nullary (boxed_literal b) => Nullary (literal b)
  | Nullary s => Nullary s
  | Unary (section_term | fold_term _ | unfold_term _ | tape_term) a => erase a
  | Unary s a => Unary s (erase a)
  | Binary (abstraction _) _ body => erase body
  | Binary let_term a body => Binary application (erase body) (erase a)
  | Binary (injection _ b | boxed_injection b) _ v =>
      Unary (injection false b) (erase v)
  | Binary s a b => Binary s (erase a) (erase b)
  | Ternary (conditional _ | mux_term) a b c =>
      Ternary (conditional false) (erase a) (erase b) (erase c)
  | Ternary (case_term _) a b c => Ternary (case_term false) (erase a) (erase b) (erase c)
  | Ternary s a b c => Ternary s (erase a) (erase b) (erase c)
  end.

Definition code e := erase (encode e).

Lemma erase_rename t ρ : erase (rename ρ t) = rename ρ (erase t).
Proof.
  revert ρ. induction t; intros; try destruct s; simpl;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; reflexivity.
Qed.

Lemma erase_inst t σ :
  erase (inst σ t) = inst (fun v => erase (σ v)) (erase t).
Proof.
  revert σ. induction t; intros; try destruct s; simpl;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  f_equal. apply inst_ext. intros [n|a]; [destruct n|]; simpl;
    rewrite ?erase_rename; reflexivity.
Qed.

Lemma erase_open a t :
  erase (open_syntax a t) = open_syntax (erase a) (erase t).
Proof.
  unfold open_syntax. rewrite erase_inst. apply inst_ext.
  intros [n|a']; [destruct n|]; reflexivity.
Qed.

Lemma code_subst x a e :
  code (subst x a e) =
  open_syntax (code a) (erase (read (read_under named x) e)).
Proof. unfold code. now rewrite encode_subst, erase_open. Qed.

Definition close_name (a : atom) (v : variable) :=
  match v with
  | named y => if String.eqb y a then bound 0 else named y
  | bound n => bound (S n)
  end.

Lemma rename_close_open a t :
  (forall σ, (forall v, v <> named a -> σ v = Var v) -> inst σ t = t) ->
  rename (close_name a) (open_syntax (Var (named a)) t) = t.
Proof.
  intros H. unfold open_syntax. rewrite rename_inst. apply H.
  intros [n|y] Hneq; [destruct n|]; simpl; rewrite ?String.eqb_refl;
    try reflexivity.
  destruct (String.eqb y a) eqn:Heq; [|reflexivity].
  apply String.eqb_eq in Heq. subst. contradiction.
Qed.

Lemma inst_read_absent e f a σ :
  max_name e < String.length a ->
  (forall x, f x = named a -> x = a) ->
  (forall v, v <> named a -> σ v = Var v) ->
  inst σ (read f e) = read f e.
Proof.
  revert f σ. induction e; simpl; intros f σ Hmax Hf Hσ;
    rewrite ?inst_stored; try reflexivity.
  all: try solve [apply Hσ; intros H; apply Hf in H; subst; lia].
  all: f_equal.
  all: lazymatch goal with |- Binder _ = Binder _ => f_equal | _ => idtac end.
  all: first [apply IHe | apply IHe1 | apply IHe2 | apply IHe3];
       try lia; try assumption.
  all: try solve [intros z Hz; unfold read_under in Hz;
                  lazymatch type of Hz with
                  | context [String.eqb z ?k] => destruct (String.eqb z k) in Hz
                  end; [discriminate|];
                  destruct (f z) eqn:Heq; [discriminate|];
                  simpl in Hz; apply Hf; congruence].
  all: intros [n|z] H; [destruct n|]; simpl; rewrite ?Hσ; try reflexivity;
       try discriminate; auto.
Qed.

Lemma erase_close_open a e f :
  max_name e < String.length a ->
  (forall x, f x = named a -> x = a) ->
  rename (close_name a) (open_syntax (Var (named a)) (erase (read f e))) =
  erase (read f e).
Proof.
  intros Hmax Hf.
  rewrite <- (erase_open (Var (named a))), <- erase_rename.
  f_equal. apply rename_close_open.
  intros σ Hσ. eapply inst_read_absent; eassumption.
Qed.

Lemma choose_long_name L n :
  exists a : atom, a ∉ L /\ n < String.length a.
Proof.
  let l := constr:(elements L) in
  set (m := fold_right (fun a k => Nat.max (String.length a) k) n l).
  exists (fresh (S m)). rewrite fresh_length.
  assert (n <= m /\ forall a, a ∈ (elements L) -> String.length a <= m) as [Hn Hlen].
  { unfold m. induction (elements L) as [|a l [IHn IHlen]]; simpl.
    - split; [lia|]. intros y Hy. inversion Hy.
    - split; [lia|]. intros y Hy. apply elem_of_cons in Hy as [-> | Hy];
        [lia| specialize (IHlen y Hy); lia]. }
  split; [|lia]. intros Ha.
  apply elem_of_elements in Ha.
  specialize (Hlen _ Ha). rewrite fresh_length in Hlen. lia.
Qed.

Definition under_scope (P : variable -> Prop) (v : variable) :=
  match v with
  | bound 0 => True
  | bound (S n) => P (bound n)
  | named a => P (named a)
  end.

Fixpoint scoped (P : variable -> Prop) (t : syntax) : Prop :=
  match t with
  | Var v => P v
  | Nullary _ => True
  | Unary _ a => scoped P a
  | Binary _ a b => scoped P a /\ scoped P b
  | Ternary _ a b c => scoped P a /\ scoped P b /\ scoped P c
  | Binder a => scoped (under_scope P) a
  end.

Definition closed_syntax t := scoped (fun _ => False) t.

Lemma scoped_weakening t P Q :
  (forall v, P v -> Q v) -> scoped P t -> scoped Q t.
Proof.
  revert P Q. induction t; simpl; intros P Q H; try tauto.
  all: try (intuition eauto).
  eapply IHt; [|eassumption]. intros [n|a]; [destruct n|]; simpl; auto.
Qed.

Lemma scoped_stored P e : scoped P (stored e).
Proof. induction e; simpl; tauto. Qed.

Lemma scoped_rename t P Q ρ :
  (forall v, Q (ρ v) -> P v) -> scoped Q (rename ρ t) -> scoped P t.
Proof.
  revert P Q ρ. induction t; simpl; intros P Q ρ H; try tauto.
  all: try (intuition eauto).
  eapply IHt; [|eassumption]. intros [n|a]; [destruct n|]; simpl; try tauto;
    destruct (ρ _) eqn:Hr; simpl; rewrite <- Hr; apply H.
Qed.

Lemma scoped_inst_inv t P Q σ :
  (forall v, scoped Q (σ v) -> P v) ->
  scoped Q (inst σ t) -> scoped P t.
Proof.
  revert P Q σ. induction t; simpl; intros P Q σ H; try tauto.
  all: try (intuition eauto).
  eapply IHt; [|eassumption]. intros [[|n]|a]; simpl; try tauto.
  all: intros Hv; apply H; eapply scoped_rename; [|exact Hv].
  all: intros [m|z]; simpl; tauto.
Qed.

Lemma scoped_inst_id t P σ :
  scoped P t -> (forall v, P v -> σ v = Var v) -> inst σ t = t.
Proof.
  revert P σ. induction t; simpl; intros P σ H Hσ; auto.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: f_equal; try solve [eauto].
  all: eapply IHt; [exact H|].
  intros [[|n]|a]; simpl; auto; intros Hv;
    rewrite Hσ by exact Hv; reflexivity.
Qed.

Lemma closed_inst t σ : closed_syntax t -> inst σ t = t.
Proof.
  intros H. apply (scoped_inst_id t (fun _ => False) σ H).
  intros v Hv. contradiction.
Qed.

Lemma closed_rename t ρ : closed_syntax t -> rename ρ t = t.
Proof.
  intros H. rewrite <- (inst_id (rename ρ t)), inst_rename.
  now apply closed_inst.
Qed.

Lemma scoped_erase t P : scoped P t -> scoped P (erase t).
Proof.
  revert P. induction t; intros; try destruct s; simpl in *; intuition eauto.
Qed.

Lemma scoped_read e f P :
  (forall a, String.length a <= max_name e -> P (f a)) ->
  scoped P (read f e).
Proof.
  revert f P. induction e; simpl; intros f P H; try tauto.
  all: try solve [apply H; lia | apply scoped_stored |
                  split; apply (scoped_stored P)].
  all: repeat split.
  all: first [apply IHe | apply IHe1 | apply IHe2 | apply IHe3];
       intros a Ha; try (apply H; lia).
  all: unfold read_under; destruct (String.eqb a _) eqn:Heq; simpl; auto;
    specialize (H a); unfold raise_name; destruct (f a); simpl; apply H; lia.
Qed.

Lemma scoped_and t P Q :
  scoped P t -> scoped Q t -> scoped (fun v => P v /\ Q v) t.
Proof.
  revert P Q. induction t; simpl; intros P Q HP HQ; try tauto.
  all: try (intuition eauto).
  apply scoped_weakening with (P := fun v => under_scope P v /\ under_scope Q v).
  - intros [n|a]; [destruct n|]; simpl; tauto.
  - now apply IHt.
Qed.

Definition in_context (Γ : tctx) (v : variable) :=
  match v with
  | named a => is_Some (Γ !! a)
  | bound _ => False
  end.

Lemma scope_close Γ a T t :
  scoped (fun v => v <> named a) t ->
  scoped (in_context (<[a:=T]> Γ)) (open_syntax (Var (named a)) t) ->
  scoped (under_scope (in_context Γ)) t.
Proof.
  intros Ha H.
  apply scoped_weakening with
    (P := fun v => v <> named a /\ scoped (in_context (<[a:=T]> Γ)) (open_with (Var (named a)) v)).
  - intros [n|z] [Hneq Hvar]; [destruct n|]; simpl in *; try tauto.
    rewrite lookup_insert_ne in Hvar by congruence. exact Hvar.
  - apply scoped_and; [exact Ha|]. eapply scoped_inst_inv; [|exact H]. auto.
Qed.

Lemma scope_binder Γ x e T L :
  (forall a, a ∉ L -> scoped (in_context (<[a:=T]> Γ)) (encode (subst x (EFVar a) e))) ->
  scoped (under_scope (in_context Γ)) (read (read_under named x) e).
Proof.
  intros H. destruct (choose_long_name L (max_name e)) as [a [Ha Hlen]].
  apply scope_close with (a:=a) (T:=T).
  - apply scoped_read. intros z Hz. unfold read_under.
    destruct (String.eqb z x); simpl; [congruence|].
    intros He. injection He as ->. lia.
  - specialize (H a Ha). now rewrite encode_subst in H.
Qed.

Scheme typing_mut := Induction for typing Sort Prop
  with kinding_mut := Induction for kinding Sort Prop.
Combined Scheme typing_kinding_mut from typing_mut, kinding_mut.

Lemma typing_scoped Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> scoped (in_context Γ) (encode e)) /\
  (forall Γ τ k, kinding Σ Γ τ k -> scoped (in_context Γ) (encode τ)).
Proof.
  apply typing_kinding_mut; intros; unfold encode in *; simpl in *.
  all: repeat split; try assumption.
  all: try solve [eexists; eassumption | apply scoped_stored |
                  eapply scope_binder; eassumption | tauto].
Qed.

Lemma empty_in_context (v : variable) : in_context ∅ v -> False.
Proof. destruct v; simpl; [tauto|rewrite lookup_empty; by intros [? ?]]. Qed.

Definition unfolding (Σ : gctx) (a : atom) : option syntax :=
  match Σ !! a with
  | Some (DFun _ e) => Some (code e)
  | Some (DOADT x _ t) => Some (Binder (erase (read (read_under named x) t)))
  | _ => None
  end.

Lemma unfolding_closed Σ :
  gctx_typing Σ -> forall a t, unfolding Σ a = Some t -> closed_syntax t.
Proof.
  intros HΣ a t. unfold unfolding. destruct (Σ !! a) as [D|] eqn:HD; [|discriminate].
  unfold gctx_typing in HΣ.
  pose proof (map_Forall_lookup_1 _ _ _ _ HΣ HD) as HDtyped.
  destruct HDtyped; intros Hlookup; try discriminate; inversion Hlookup; subst.
  - apply scoped_weakening with (P := in_context ∅); [apply empty_in_context|].
    change (scoped (in_context ∅) (erase (Binder (read (read_under named z) e)))).
    apply scoped_erase. simpl. eapply scope_binder with (T:=(false, τ)) (L:=L).
    intros p Hp. apply (proj2 (typing_scoped Σ)) with (k:=KObliv).
      rewrite insert_empty. auto.
  - apply scoped_weakening with (P := in_context ∅); [apply empty_in_context|].
    apply scoped_erase. eapply (proj1 (typing_scoped Σ)); eassumption.
Qed.

(* Conversion compares erased expressions by a common parallel reduct.
   Complete development establishes confluence of this reduction. *)
Inductive parallel (Σ : gctx) : syntax -> syntax -> Prop :=
| PVar v : parallel Σ (Var v) (Var v)
| PConst s : parallel Σ (Nullary s) (Nullary s)
| PUnary s t u : parallel Σ t u ->
    parallel Σ (Unary s t) (Unary s u)
| PBinary s t1 t2 u1 u2 : parallel Σ t1 u1 -> parallel Σ t2 u2 ->
    parallel Σ (Binary s t1 t2) (Binary s u1 u2)
| PTernary s t1 t2 t3 u1 u2 u3 :
    parallel Σ t1 u1 -> parallel Σ t2 u2 -> parallel Σ t3 u3 ->
    parallel Σ (Ternary s t1 t2 t3) (Ternary s u1 u2 u3)
| PBinder t u : parallel Σ t u -> parallel Σ (Binder t) (Binder u)
| PDelta a t : unfolding Σ a = Some t ->
    parallel Σ (Nullary (global a)) t
| PBeta f a g c : parallel Σ f g -> parallel Σ a c ->
    parallel Σ (Binary application (Binder f) a) (open_syntax c g)
| PSelect b t1 t2 u1 u2 : parallel Σ t1 u1 -> parallel Σ t2 u2 ->
    parallel Σ (Ternary (conditional false) (Nullary (literal b)) t1 t2)
      (if b then u1 else u2)
| PProject b t1 t2 u1 u2 : parallel Σ t1 u1 -> parallel Σ t2 u2 ->
    parallel Σ (Unary (projection b) (Binary pair_term t1 t2))
      (if b then u1 else u2)
| PMatch b t t1 t2 u u1 u2 :
    parallel Σ t u -> parallel Σ t1 u1 -> parallel Σ t2 u2 ->
    parallel Σ (Ternary (case_term false) (Unary (injection false b) t) t1 t2)
      (Binary application (if b then u1 else u2) u).

#[local] Hint Constructors parallel : parallel.

Lemma parallel_refl Σ t : parallel Σ t t.
Proof. induction t; auto with parallel. Qed.

Lemma parallel_inst Σ t u σ ρ :
  gctx_typing Σ ->
  parallel Σ t u ->
  (forall v, parallel Σ (σ v) (ρ v)) ->
  parallel Σ (inst σ t) (inst ρ u).
Proof.
  intros HΣ H. revert σ ρ.
  assert (forall a c, parallel Σ a c ->
    forall f, parallel Σ (rename f a) (rename f c)) as Hrename.
  { intros a c Hp. induction Hp; intros f'; simpl; eauto with parallel.
    - rewrite closed_rename by (eapply unfolding_closed; eassumption).
      now apply PDelta.
    - unfold open_syntax at 1. rewrite rename_inst.
      change (parallel Σ (Binary application (Binder (rename (lift_names f') f)) (rename f' a))
        (inst (fun v => rename f' (open_with c v)) g)).
      replace (inst (fun v => rename f' (open_with c v)) g) with
        (open_syntax (rename f' c) (rename (lift_names f') g)).
      + auto with parallel.
      + unfold open_syntax. rewrite inst_rename. apply inst_ext.
        intros [n|z]; [destruct n|]; simpl; try reflexivity;
          destruct (f' _); reflexivity.
    - replace (rename f' (if b then u1 else u2)) with
        (if b then rename f' u1 else rename f' u2) by (destruct b; reflexivity).
      apply PSelect; auto.
    - replace (rename f' (if b then u1 else u2)) with
        (if b then rename f' u1 else rename f' u2) by (destruct b; reflexivity).
      apply PProject; auto.
    - replace (rename f' (if b then u1 else u2)) with
        (if b then rename f' u1 else rename f' u2) by (destruct b; reflexivity).
      apply PMatch; auto. }
  induction H; intros σ ρ Hσ; simpl; eauto with parallel.
  - apply PBinder. apply IHparallel.
    intros [n|z]; [destruct n|]; simpl; eauto using parallel_refl.
  - rewrite closed_inst by (eapply unfolding_closed; eassumption).
    now apply PDelta.
  - rewrite inst_open. apply PBeta; auto.
    apply IHparallel1. intros [n|z]; [destruct n|]; simpl;
      eauto using parallel_refl.
  - replace (inst ρ (if b then u1 else u2)) with
      (if b then inst ρ u1 else inst ρ u2) by (destruct b; reflexivity).
    apply PSelect; auto.
  - replace (inst ρ (if b then u1 else u2)) with
      (if b then inst ρ u1 else inst ρ u2) by (destruct b; reflexivity).
    apply PProject; auto.
  - replace (inst ρ (if b then u1 else u2)) with
      (if b then inst ρ u1 else inst ρ u2) by (destruct b; reflexivity).
    apply PMatch; auto.
Qed.

Lemma parallel_rename Σ t u f :
  gctx_typing Σ -> parallel Σ t u ->
  parallel Σ (rename f t) (rename f u).
Proof.
  intros HΣ H.
  rewrite <- (inst_id (rename f t)), <- (inst_id (rename f u)), !inst_rename.
  eapply parallel_inst; eauto using parallel_refl.
Qed.

Fixpoint develop (Σ : gctx) (t : syntax) : syntax :=
  match t with
  | Var v => Var v
  | Nullary (global a) => default t (unfolding Σ a)
  | Nullary s => Nullary s
  | Binder a => Binder (develop Σ a)
  | Unary (projection b) (Binary pair_term t1 t2) =>
      if b then develop Σ t1 else develop Σ t2
  | Unary s a => Unary s (develop Σ a)
  | Binary application (Binder f) a => open_syntax (develop Σ a) (develop Σ f)
  | Binary s a b => Binary s (develop Σ a) (develop Σ b)
  | Ternary (conditional false) (Nullary (literal b)) t1 t2 =>
      if b then develop Σ t1 else develop Σ t2
  | Ternary (case_term false) (Unary (injection false b) a) t1 t2 =>
      Binary application (if b then develop Σ t1 else develop Σ t2) (develop Σ a)
  | Ternary s a b c => Ternary s (develop Σ a) (develop Σ b) (develop Σ c)
  end.

Lemma parallel_develop Σ t u :
  gctx_typing Σ -> parallel Σ t u -> parallel Σ u (develop Σ t).
Proof.
  intros HΣ H.
  induction H; try solve [simpl; auto with parallel].
  - destruct s; simpl; auto with parallel.
    destruct (unfolding Σ a) eqn:Hdef; simpl; auto with parallel.
  - destruct s; try (simpl; auto with parallel).
    destruct t; try (simpl; auto with parallel).
    destruct s; try (simpl; auto with parallel).
    inversion H; subst. inversion IHparallel; subst.
    simpl. auto with parallel.
  - destruct s; try (simpl; auto with parallel).
    destruct t1; try (simpl; auto with parallel).
    inversion H; subst. inversion IHparallel1; subst.
    simpl. auto with parallel.
  - destruct s; try (simpl; auto with parallel).
    + destruct b; try (simpl; auto with parallel).
      destruct t1; try (simpl; auto with parallel).
      destruct s; try (simpl; auto with parallel).
      inversion H; subst. simpl. auto with parallel.
    + destruct b; try (simpl; auto with parallel).
      destruct t1; try (simpl; auto with parallel).
      destruct s; try (simpl; auto with parallel).
      destruct b; try (simpl; auto with parallel).
      inversion H; subst. inversion IHparallel1; subst.
      simpl. auto with parallel.
  - simpl. rewrite H. apply parallel_refl.
  - simpl. unfold open_syntax. eapply parallel_inst; eauto.
    intros [n|a']; [destruct n|]; simpl; auto with parallel.
  - destruct b; simpl; assumption.
  - destruct b; simpl; assumption.
  - destruct b; simpl; auto with parallel.
Qed.

Definition convertible Σ t u :=
  exists v, rtc (parallel Σ) t v /\ rtc (parallel Σ) u v.

Lemma parallel_confluent Σ : gctx_typing Σ -> confluent (parallel Σ).
Proof.
  intros HΣ. apply diamond_confluent. intros t u v Htu Htv.
  exists (develop Σ t). split; eapply parallel_develop; eassumption.
Qed.

Lemma conv_refl Σ t : convertible Σ t t.
Proof. exists t. split; apply rtc_refl. Qed.

Lemma conv_sym Σ t u : convertible Σ t u -> convertible Σ u t.
Proof. intros [v [Ht Hu]]. exists v. auto. Qed.

Lemma conv_trans Σ t u v :
  gctx_typing Σ -> convertible Σ t u -> convertible Σ u v -> convertible Σ t v.
Proof.
  intros HΣ [a [Ht Hua]] [c [Huc Hv]].
  destruct (parallel_confluent Σ HΣ _ _ _ Hua Huc) as [d [Ha Hc]].
  exists d. split; eapply rtc_trans; eassumption.
Qed.

Lemma conv_step Σ t u : parallel Σ t u -> convertible Σ t u.
Proof. intros H. exists u. split; auto using rtc_once, rtc_refl. Qed.

Lemma conv_congruence Σ (f : syntax -> syntax) t u :
  (forall a b : syntax, parallel Σ a b -> parallel Σ (f a) (f b)) ->
  convertible Σ t u -> convertible Σ (f t) (f u).
Proof.
  intros Hf [v [Htv Huv]]. exists (f v). split;
    eapply rtc_congruence; eassumption.
Qed.

Lemma conv_unary Σ s t u :
  convertible Σ t u -> convertible Σ (Unary s t) (Unary s u).
Proof. apply conv_congruence. apply PUnary. Qed.

Lemma conv_binary Σ s t1 t2 u1 u2 :
  convertible Σ t1 u1 -> convertible Σ t2 u2 ->
  convertible Σ (Binary s t1 t2) (Binary s u1 u2).
Proof.
  intros [v1 [Ht1 Hu1]] [v2 [Ht2 Hu2]].
  exists (Binary s v1 v2). split.
  - apply rtc_trans with (y := Binary s v1 t2).
    + eapply rtc_congruence with (f := fun a => Binary s a t2);
        eauto using PBinary, parallel_refl.
    + eapply rtc_congruence with (f := Binary s v1);
        eauto using PBinary, parallel_refl.
  - apply rtc_trans with (y := Binary s v1 u2).
    + eapply rtc_congruence with (f := fun a => Binary s a u2);
        eauto using PBinary, parallel_refl.
    + eapply rtc_congruence with (f := Binary s v1);
        eauto using PBinary, parallel_refl.
Qed.

Lemma conv_ternary Σ s t1 t2 t3 u1 u2 u3 :
  gctx_typing Σ ->
  convertible Σ t1 u1 -> convertible Σ t2 u2 -> convertible Σ t3 u3 ->
  convertible Σ (Ternary s t1 t2 t3) (Ternary s u1 u2 u3).
Proof.
  intros HΣ H1 H2 H3.
  eapply conv_trans with (u := Ternary s u1 t2 t3); [exact HΣ| |].
  - eapply conv_congruence with (f := fun a => Ternary s a t2 t3);
      eauto using PTernary, parallel_refl.
  - eapply conv_trans with (u := Ternary s u1 u2 t3); [exact HΣ| |].
    + eapply conv_congruence with (f := fun a => Ternary s u1 a t3);
        eauto using PTernary, parallel_refl.
    + eapply conv_congruence with (f := Ternary s u1 u2);
        eauto using PTernary, parallel_refl.
Qed.

Lemma conv_binder Σ t u :
  convertible Σ t u -> convertible Σ (Binder t) (Binder u).
Proof. apply conv_congruence. apply PBinder. Qed.

Lemma conv_inst Σ σ t u :
  gctx_typing Σ -> convertible Σ t u -> convertible Σ (inst σ t) (inst σ u).
Proof.
  intros HΣ. apply conv_congruence. intros.
  apply parallel_inst; auto using parallel_refl.
Qed.

Lemma conv_rename Σ ρ t u :
  gctx_typing Σ -> convertible Σ t u -> convertible Σ (rename ρ t) (rename ρ u).
Proof. intros HΣ. apply conv_congruence. auto using parallel_rename. Qed.

Lemma conv_open Σ a a' t u :
  gctx_typing Σ -> convertible Σ a a' -> convertible Σ t u ->
  convertible Σ (open_syntax a t) (open_syntax a' u).
Proof.
  intros HΣ [c [Hac Ha'c]] [v [Ht Hu]].
  exists (open_syntax c v). split.
  - eapply rtc_trans with (y:=open_syntax c t).
    + eapply rtc_congruence with (f:=fun z => open_syntax z t); [|exact Hac].
      intros. unfold open_syntax. apply parallel_inst; auto using parallel_refl.
      intros [n|z]; [destruct n|]; simpl; auto using parallel_refl.
    + eapply rtc_congruence with (f:=open_syntax c); [|exact Ht].
      intros. unfold open_syntax. apply parallel_inst; auto using parallel_refl.
  - eapply rtc_trans with (y:=open_syntax c u).
    + eapply rtc_congruence with (f:=fun z => open_syntax z u); [|exact Ha'c].
      intros. unfold open_syntax. apply parallel_inst; auto using parallel_refl.
      intros [n|z]; [destruct n|]; simpl; auto using parallel_refl.
    + eapply rtc_congruence with (f:=open_syntax c); [|exact Hu].
      intros. unfold open_syntax. apply parallel_inst; auto using parallel_refl.
Qed.

Lemma conv_close Σ z w t u L :
  gctx_typing Σ ->
  (forall a, a ∉ L -> convertible Σ (code (subst z (EFVar a) t)) (code (subst w (EFVar a) u))) ->
  convertible Σ (erase (read (read_under named z) t)) (erase (read (read_under named w) u)).
Proof.
  intros HΣ H.
  destruct (choose_long_name L (Nat.max (max_name t) (max_name u))) as [a [Ha Hlong]].
  specialize (H a Ha). rewrite !code_subst in H.
  apply (conv_rename Σ (close_name a)) in H; [|exact HΣ].
  simpl in H. rewrite !erase_close_open in H; auto; try lia.
  all: intros p Hp; unfold read_under in Hp;
    lazymatch type of Hp with
    | context [String.eqb p ?k] => destruct (String.eqb p k) in Hp
    end; [discriminate|injection Hp; auto].
Qed.

Lemma conv_select Σ b t1 t2 :
  convertible Σ (Ternary (conditional false) (Nullary (literal b)) t1 t2)
    (if b then t1 else t2).
Proof. apply conv_step. apply PSelect; apply parallel_refl. Qed.

Lemma conv_project Σ b t1 t2 :
  convertible Σ (Unary (projection b) (Binary pair_term t1 t2))
    (if b then t1 else t2).
Proof. apply conv_step. apply PProject; apply parallel_refl. Qed.

Lemma conv_beta Σ a t :
  convertible Σ (Binary application (Binder t) a) (open_syntax a t).
Proof. apply conv_step. apply PBeta; apply parallel_refl. Qed.

Lemma conv_match Σ b a t1 t2 :
  gctx_typing Σ ->
  convertible Σ
    (Ternary (case_term false) (Unary (injection false b) a) (Binder t1) (Binder t2))
    (open_syntax a (if b then t1 else t2)).
Proof.
  intros HΣ. eapply conv_trans with
    (u := Binary application (if b then Binder t1 else Binder t2) a); [exact HΣ| |].
  - apply conv_step. apply PMatch; apply parallel_refl.
  - destruct b; apply conv_beta.
Qed.

Lemma stored_otval e : otval e -> stored e = encode e.
Proof. induction 1; cbn [stored encode read]; congruence. Qed.

Lemma stored_oval e : oval e -> stored e = encode e.
Proof. induction 1; cbn [stored encode read]; congruence. Qed.

#[local] Hint Resolve conv_refl conv_binder conv_unary conv_binary conv_ternary
  conv_open conv_select conv_project conv_beta conv_match : conversion.

Ltac after_select :=
  lazymatch goal with
  | |- convertible ?S (Ternary (conditional false) (Nullary (literal ?tag)) ?c1 ?c2) ?rhs =>
      eapply conv_trans with (u := if tag then c1 else c2);
        [assumption | apply conv_select |]
  | |- convertible ?S ?lhs (Ternary (conditional false) (Nullary (literal ?tag)) ?c1 ?c2) =>
      eapply conv_trans with (u := if tag then c1 else c2);
        [assumption | | apply conv_sym; apply conv_select]
  end.

Lemma pared_code Σ e e' :
  gctx_typing Σ -> pared Σ e e' -> convertible Σ (code e) (code e').
Proof.
  intros HΣ H. induction H.
  all: try rewrite ?code_subst.
  all: repeat match goal with
       | H : forall p, p ∉ ?L -> convertible _ (code (subst _ (EFVar p) _)) _ |- _ =>
         let Hb := fresh "Hb" in
         pose proof (conv_close _ _ _ _ _ L HΣ H) as Hb; clear H
       end.
  all: cbn [code encode read erase] in *.
  all: try solve [eauto with conversion].
  - eapply conv_trans; [exact HΣ|apply conv_beta|].
    eauto with conversion.
  - apply conv_step. apply PDelta. unfold unfolding. now rewrite H.
  - eapply conv_trans with (u := Binary application
      (Binder (erase (read (read_under named z) τ))) (erase (read named e))).
    + exact HΣ.
    + apply conv_binary; [|apply conv_refl].
      apply conv_step. apply PDelta. unfold unfolding. now rewrite H.
    + eapply conv_trans; [exact HΣ|apply conv_beta|].
      eauto with conversion.
  - eapply conv_trans; [exact HΣ|apply conv_beta|].
    eauto with conversion.
  - eapply conv_trans; [exact HΣ|apply conv_project|].
    destruct b; cbn [code encode] in *; assumption.
  - eapply conv_trans; [exact HΣ|apply conv_select|].
    destruct b; cbn [code encode] in *; assumption.
  - eapply conv_trans; [exact HΣ|apply conv_match; exact HΣ|].
    destruct b; rewrite code_subst; cbn [code encode] in *;
      eauto with conversion.
  - eapply conv_trans; [exact HΣ|apply conv_select|].
    destruct b; cbn [code encode] in *; assumption.
  - rewrite (stored_oval _ H0). apply conv_refl.
  - eapply conv_trans; [exact HΣ|apply conv_select|].
    destruct b; cbn [code encode] in *; assumption.
  - rewrite (stored_oval _ H).
    eapply conv_trans; [exact HΣ|apply conv_match; exact HΣ|].
    after_select. destruct b.
    + change (convertible Σ (open_syntax (code v) (erase (read (read_under named z) e1)))
        (code (subst w v e1'))).
      rewrite code_subst. eauto with conversion.
    + change (convertible Σ (open_syntax (code v) (erase (read (read_under named u) e2)))
        (code (subst v0 v e2'))).
      rewrite code_subst. eauto with conversion.
  - after_select. destruct b; apply conv_binary; try assumption;
      after_select; assumption.
  - after_select. destruct b; apply conv_ternary; try assumption;
      after_select; assumption.
  - after_select. destruct b; apply conv_unary; after_select; assumption.
  - after_select. destruct b; apply conv_ternary; try assumption;
      try (apply conv_binder; assumption); after_select; assumption.
Qed.

Lemma equiv_code Σ e e' :
  gctx_typing Σ -> pared_equiv Σ e e' -> convertible Σ (code e) (code e').
Proof.
  intros HΣ H. induction H.
  - unfold code. rewrite (encode_alpha _ _ H). apply conv_refl.
  - eapply conv_trans; [exact HΣ|apply pared_code; eassumption|exact IHpared_equiv].
  - eapply conv_trans; [exact HΣ| exact IHpared_equiv|].
    apply conv_sym, pared_code; assumption.
Qed.

Inductive rigid : symbol -> Prop :=
| RigidProduct : rigid product_type
| RigidSum l : rigid (sum_type l)
| RigidFunction l : rigid (function_type l).

Lemma rtc_binary_rigid Σ s a c t :
  rigid s -> rtc (parallel Σ) (Binary s a c) t ->
  exists a' c', t = Binary s a' c' /\
    rtc (parallel Σ) a a' /\ rtc (parallel Σ) c c'.
Proof.
  intros Hs Hr.
  revert t Hr.
  apply (rtc_ind_r (fun t => exists a' c', t = Binary s a' c' /\
    rtc (parallel Σ) a a' /\ rtc (parallel Σ) c c')).
  - exists a, c. auto using rtc_refl.
  - intros t u _ H [a' [c' [-> [Ha Hc]]]].
    inversion H; subst.
    + eexists _, _. repeat split; eauto using rtc_r.
    + inversion Hs.
Qed.

Lemma rtc_binder_inv Σ f t :
  rtc (parallel Σ) (Binder f) t ->
  exists f', t = Binder f' /\ rtc (parallel Σ) f f'.
Proof.
  apply (rtc_ind_r (fun t => exists f', t = Binder f' /\ rtc (parallel Σ) f f') (Binder f)).
  - exists f. auto using rtc_refl.
  - intros u v _ H [f' [-> Hf]].
    inversion H; subst. eexists. split; [reflexivity|eapply rtc_r; eassumption].
Qed.

Lemma conv_binary_rigid Σ s s' a c a' c' :
  rigid s -> rigid s' ->
  convertible Σ (Binary s a c) (Binary s' a' c') ->
  s = s' /\ convertible Σ a a' /\ convertible Σ c c'.
Proof.
  intros Hs Hs' [v [H1 H2]].
  apply rtc_binary_rigid in H1 as [? [? [-> [? ?]]]]; [|exact Hs].
  apply rtc_binary_rigid in H2 as [? [? [He [? ?]]]]; [|exact Hs'].
  inversion He; subst. split; [reflexivity | split; eexists; eauto].
Qed.

Lemma conv_binder_inv Σ f g :
  convertible Σ (Binder f) (Binder g) -> convertible Σ f g.
Proof.
  intros [t [Hf Hg]].
  apply rtc_binder_inv in Hf as [f' [-> Hf]].
  apply rtc_binder_inv in Hg as [g' [He Hg]].
  inversion He; subst. eexists; eauto.
Qed.

Lemma rtc_nullary_rigid Σ s t :
  (forall a, s = global a -> unfolding Σ a = None) ->
  rtc (parallel Σ) (Nullary s) t -> t = Nullary s.
Proof.
  intros Hs. revert t.
  apply (rtc_ind_r (fun t => t = Nullary s) (Nullary s)); [reflexivity|].
  intros u v _ H ->. inversion H; subst; auto. specialize (Hs a eq_refl). congruence.
Qed.

Lemma conv_nullary_rigid Σ s s' :
  (forall a, s = global a -> unfolding Σ a = None) ->
  (forall a, s' = global a -> unfolding Σ a = None) ->
  convertible Σ (Nullary s) (Nullary s') -> s = s'.
Proof.
  intros Hs Hs' [t [H1 H2]].
  apply rtc_nullary_rigid in H1; [|exact Hs].
  apply rtc_nullary_rigid in H2; [|exact Hs'].
  congruence.
Qed.

Lemma conv_rigid_disjoint Σ s s' a c :
  rigid s' ->
  (forall x, s = global x -> unfolding Σ x = None) ->
  ~ convertible Σ (Nullary s) (Binary s' a c).
Proof.
  intros Hs Hn [t [H1 H2]].
  apply rtc_nullary_rigid in H1; [|exact Hn].
  apply rtc_binary_rigid in H2 as [? [? [He _]]]; [|exact Hs].
  congruence.
Qed.

Inductive oblivious_code (Σ : gctx) : syntax -> Prop :=
| OCUnit : oblivious_code Σ (Nullary unit_type)
| OCBool : oblivious_code Σ (Nullary (bool_type true))
| OCProd t u : oblivious_code Σ t -> oblivious_code Σ u ->
    oblivious_code Σ (Binary product_type t u)
| OCSum t u : oblivious_code Σ t -> oblivious_code Σ u ->
    oblivious_code Σ (Binary (sum_type true) t u)
| OCLet t u : oblivious_code Σ u ->
    oblivious_code Σ (Binary application (Binder u) t)
| OCOadt X z τ e t : Σ !! X = Some (DOADT z τ e) ->
    oblivious_code Σ (Binary application (Nullary (global X)) t)
| OCIf t u v : oblivious_code Σ u -> oblivious_code Σ v ->
    oblivious_code Σ (Ternary (conditional false) t u v)
| OCCase t u v : oblivious_code Σ u -> oblivious_code Σ v ->
    oblivious_code Σ (Ternary (case_term false) t (Binder u) (Binder v)).

#[local] Hint Constructors oblivious_code : oblivious.

Lemma oblivious_inst Σ t σ :
  oblivious_code Σ t -> oblivious_code Σ (inst σ t).
Proof.
  intros H. revert σ. induction H; intros; simpl; eauto with oblivious.
Qed.

Lemma oblivious_rename Σ t ρ :
  oblivious_code Σ t -> oblivious_code Σ (rename ρ t).
Proof.
  intros H. rewrite <- (inst_id (rename ρ t)), inst_rename.
  now apply oblivious_inst.
Qed.

Lemma oblivious_close Σ z t L :
  (forall a, a ∉ L -> oblivious_code Σ (code (subst z (EFVar a) t))) ->
  oblivious_code Σ (erase (read (read_under named z) t)).
Proof.
  intros H. destruct (choose_long_name L (max_name t)) as [a [Ha Hlong]].
  specialize (H a Ha). rewrite code_subst in H.
  apply (oblivious_rename Σ _ (close_name a)) in H.
  simpl in H. rewrite erase_close_open in H; auto.
  intros p Hp. unfold read_under in Hp.
  destruct (String.eqb p z) in Hp; [discriminate|injection Hp; auto].
Qed.

Lemma subkind_oblivious k k' :
  k' ⊑ k -> (k = KObliv \/ k = KAny) -> k' = KObliv \/ k' = KAny.
Proof.
  change (k = kind_join k' k -> (k = KObliv \/ k = KAny) ->
    k' = KObliv \/ k' = KAny).
  destruct k, k'; simpl; intuition discriminate.
Qed.

Lemma kinding_oblivious_code Σ Γ τ κ :
  kinding Σ Γ τ κ -> (κ = KObliv \/ κ = KAny) -> oblivious_code Σ (code τ).
Proof.
  intros H. induction H; intros Hk; cbn [code encode read erase] in *;
    try solve [destruct Hk; discriminate | eauto with oblivious].
  - destruct l; simpl in Hk; [apply OCBool|destruct Hk; discriminate].
  - destruct κ; simpl in Hk; destruct Hk; discriminate.
  - apply OCCase; eapply oblivious_close; intros p Hp; eauto.
  - apply OCLet; eapply oblivious_close; intros p Hp; eauto.
  - apply IHkinding. eapply subkind_oblivious; eassumption.
Qed.

Lemma oadt_oblivious_code Σ X z τ t :
  gctx_typing Σ -> Σ !! X = Some (DOADT z τ t) ->
  oblivious_code Σ (erase (read (read_under named z) t)).
Proof.
  intros HΣ Hlookup.
  pose proof (map_Forall_lookup_1 _ _ _ _ HΣ Hlookup) as Hdef.
  inversion Hdef; subst.
  eapply oblivious_close. intros. eapply kinding_oblivious_code; eauto.
Qed.

Lemma oblivious_parallel Σ t u :
  gctx_typing Σ -> oblivious_code Σ t -> parallel Σ t u ->
  oblivious_code Σ u.
Proof.
  intros HΣ H. revert u.
  induction H; intros d Hp; inversion Hp; subst; try solve [eauto with oblivious].
  - match goal with H : parallel _ (Binder _) _ |- _ => inversion H; subst end.
    eauto with oblivious.
  - unfold open_syntax. apply oblivious_inst. auto.
  - match goal with H : parallel _ (Nullary (global _)) _ |- _ => inversion H; subst end.
    + eauto with oblivious.
    + match goal with
      | Hdelta : unfolding ?S ?X = _, Hdef : ?S !! ?X = Some (DOADT _ _ _) |- _ =>
        unfold unfolding in Hdelta; rewrite Hdef in Hdelta; inversion Hdelta; subst
      end.
      apply OCLet. eapply oadt_oblivious_code; eassumption.
  - destruct b; eauto.
  - repeat match goal with H : parallel _ (Binder _) _ |- _ => inversion H; clear H; subst end.
    eauto with oblivious.
  - repeat match goal with H : parallel _ (Binder _) _ |- _ => inversion H; clear H; subst end.
    destruct b; simpl; eauto with oblivious.
Qed.

Lemma oblivious_rtc Σ t u :
  gctx_typing Σ -> oblivious_code Σ t -> rtc (parallel Σ) t u ->
  oblivious_code Σ u.
Proof.
  intros HΣ H. revert u.
  apply (rtc_ind_r (oblivious_code Σ) t); eauto using oblivious_parallel.
Qed.

Definition oblivious_type Σ t := exists u, convertible Σ t u /\ oblivious_code Σ u.

Lemma oblivious_type_conv Σ t u :
  gctx_typing Σ -> convertible Σ t u -> oblivious_type Σ t ->
  oblivious_type Σ u.
Proof.
  intros HΣ H [v [Hv Hshape]]. exists v. split; [|exact Hshape].
  eapply conv_trans; eauto using conv_sym.
Qed.

Lemma oblivious_type_binary Σ s t u :
  gctx_typing Σ -> rigid s -> oblivious_type Σ (Binary s t u) ->
  (s = product_type \/ s = sum_type true) /\
  oblivious_type Σ t /\ oblivious_type Σ u.
Proof.
  intros HΣ Hs [a [[c [H1 H2]] Hshape]].
  apply rtc_binary_rigid in H1 as [t' [u' [-> [Ht Hu]]]]; [|exact Hs].
  pose proof (oblivious_rtc _ _ _ HΣ Hshape H2) as Hb.
  inversion Hb; subst.
  all: try solve [inversion Hs].
  all: split; [auto|].
  all: split; [exists t'|exists u']; split; try assumption.
  all: first [solve [exists t'; auto using rtc_refl] | solve [exists u'; auto using rtc_refl]].
Qed.

Lemma oblivious_type_nullary Σ s :
  gctx_typing Σ -> (forall a, s = global a -> unfolding Σ a = None) ->
  oblivious_type Σ (Nullary s) -> s = unit_type \/ s = bool_type true.
Proof.
  intros HΣ Hs [a [[c [H1 H2]] Hshape]].
  apply rtc_nullary_rigid in H1; [subst c|exact Hs].
  pose proof (oblivious_rtc _ _ _ HΣ Hshape H2) as Hb.
  inversion Hb; auto.
Qed.

Definition syntax_context := variable -> option (bool * syntax).
Definition translate_context (Γ : tctx) : syntax_context :=
  fun v => match v with
  | bound _ => None
  | named a => option_map (fun p => (fst p, code (snd p))) (Γ !! a)
  end.

Definition empty_context : syntax_context := translate_context ∅.

Lemma empty_context_lookup v : empty_context v = None.
Proof. destruct v; [reflexivity|]. unfold empty_context, translate_context.
  now rewrite lookup_empty. Qed.

Definition extend_context (Γ : syntax_context) l T : syntax_context :=
  fun v =>
    match v with
    | bound 0 => Some (l, rename raise_name T)
    | bound (S n) => option_map (fun p => (fst p, rename raise_name (snd p))) (Γ (bound n))
    | named a => option_map (fun p => (fst p, rename raise_name (snd p))) (Γ (named a))
    end.

Definition case_type b T := inst (fun v => match v with
  | bound 0 => Unary (injection false b) (Var (bound 0))
  | _ => Var v
  end) T.

Definition stored_type t := exists e, otval e /\ stored e = t.
Definition stored_value t := exists e, oval e /\ stored e = t.

Lemma stored_type_reflect e t : stored_type t -> stored e = t -> otval e.
Proof.
  intros [u [Hu <-]] He. revert e He.
  induction Hu; destruct e; simpl; intros He; try discriminate;
    try (inversion He; subst; constructor; eauto).
Qed.

Lemma stored_value_reflect e t : stored_value t -> stored e = t -> oval e.
Proof.
  intros [u [Hu <-]] He. revert e He.
  induction Hu; destruct e; simpl; intros He; try discriminate;
    try solve [inversion He; subst; constructor; eauto].
  inversion He; subst. constructor; [|eauto].
  eapply stored_type_reflect; [|eassumption]. eexists; split; eauto.
Qed.

Lemma rename_stored_data ρ t :
  (stored_type t \/ stored_value t) -> rename ρ t = t.
Proof. intros [[e [H <-]] | [e [H <-]]]; apply rename_stored. Qed.

Lemma inst_stored_data σ t :
  (stored_type t \/ stored_value t) -> inst σ t = t.
Proof. intros [[e [H <-]] | [e [H <-]]]; apply inst_stored. Qed.

(* This judgment retains the typing information needed by reduction. Type
   expressions evaluated at runtime have their own judgment. *)
Inductive checked (Σ : gctx) : syntax_context -> syntax -> bool -> syntax -> Prop :=
| CVar Γ v l T : Γ v = Some (l,T) -> checked Σ Γ (Var v) l T
| CUnit Γ : checked Σ Γ (Nullary unit_term) false (Nullary unit_type)
| CLit Γ b : checked Σ Γ (Nullary (literal b)) false (Nullary (bool_type false))
| CFun Γ X l τ e : Σ !! X = Some (DFun (l,τ) e) ->
    checked Σ Γ (Nullary (global X)) l (code τ)
| CAbs Γ l m a t A B :
    checked Σ (extend_context Γ m A) t l B ->
    checked Σ Γ (Binary (abstraction m) a (Binder t)) l (Binary (function_type m) A (Binder B))
| CApp Γ l m f t A B :
    checked Σ Γ f l (Binary (function_type m) A (Binder B)) ->
    checked Σ Γ t m A ->
    checked Σ Γ (Binary application f t) l (open_syntax (erase t) B)
| CLet Γ l m a t A B :
    checked Σ Γ a l A -> checked Σ (extend_context Γ l A) t m B ->
    checked Σ Γ (Binary let_term a (Binder t)) (orb l m) (open_syntax (erase a) B)
| CPair Γ l m a c A B :
    checked Σ Γ a l A -> checked Σ Γ c m B ->
    checked Σ Γ (Binary pair_term a c) (orb l m) (Binary product_type A B)
| CProj Γ l b t A B :
    checked Σ Γ t l (Binary product_type A B) ->
    checked Σ Γ (Unary (projection b) t) l (if b then A else B)
| CInj Γ l b a t A B :
    checked Σ Γ t l (if b then A else B) ->
    checked Σ Γ (Binary (injection false b) a t) l (Binary (sum_type false) A B)
| CIf Γ l m t u v B :
    checked Σ Γ t false (Nullary (bool_type false)) ->
    checked Σ Γ u l (open_syntax (Nullary (literal true)) B) ->
    checked Σ Γ v m (open_syntax (Nullary (literal false)) B) ->
    checked Σ Γ (Ternary (conditional false) t u v) (orb l m) (open_syntax (erase t) B)
| CIfPlain Γ l m n t u v B :
    checked Σ Γ t l (Nullary (bool_type false)) ->
    checked Σ Γ u m B -> checked Σ Γ v n B ->
    checked Σ Γ (Ternary (conditional false) t u v) (orb (orb l m) n) B
| CCase Γ l m t u v A B R :
    checked Σ Γ t false (Binary (sum_type false) A B) ->
    checked Σ (extend_context Γ false A) u l (case_type true R) ->
    checked Σ (extend_context Γ false B) v m (case_type false R) ->
    checked Σ Γ (Ternary (case_term false) t (Binder u) (Binder v))
      (orb l m) (open_syntax (erase t) R)
| CCasePlain Γ l m n t u v A B R :
    checked Σ Γ t l (Binary (sum_type false) A B) ->
    checked Σ (extend_context Γ l A) u m (rename raise_name R) ->
    checked Σ (extend_context Γ l B) v n (rename raise_name R) ->
    checked Σ Γ (Ternary (case_term false) t (Binder u) (Binder v)) (orb (orb l m) n) R
| CFold Γ l X t τ : Σ !! X = Some (DADT τ) ->
    checked Σ Γ t l (code τ) ->
    checked Σ Γ (Unary (fold_term X) t) l (Nullary (global X))
| CUnfold Γ l X t τ : Σ !! X = Some (DADT τ) ->
    checked Σ Γ t l (Nullary (global X)) ->
    checked Σ Γ (Unary (unfold_term X) t) l (code τ)
| CSec Γ l t : checked Σ Γ t l (Nullary (bool_type false)) ->
    checked Σ Γ (Unary section_term t) l (Nullary (bool_type true))
| CMux Γ t u v T :
    checked Σ Γ t false (Nullary (bool_type true)) ->
    checked Σ Γ u false T -> checked Σ Γ v false T ->
    checked Σ Γ (Ternary mux_term t u v) false T
| COInj Γ b a t A B :
    checked Σ Γ t false (if b then A else B) ->
    type_expression Σ Γ a ->
    convertible Σ (erase a) (Binary (sum_type true) A B) ->
    checked Σ Γ (Binary (injection true b) a t) false (Binary (sum_type true) A B)
| COIf Γ l m t u v T :
    checked Σ Γ t false (Nullary (bool_type true)) ->
    checked Σ Γ u l T -> checked Σ Γ v m T ->
    checked Σ Γ (Ternary (conditional true) t u v) true T
| COCase Γ l m t u v A B R :
    checked Σ Γ t false (Binary (sum_type true) A B) ->
    checked Σ (extend_context Γ false A) u l (rename raise_name R) ->
    checked Σ (extend_context Γ false B) v m (rename raise_name R) ->
    checked Σ Γ (Ternary (case_term true) t (Binder u) (Binder v)) true R
| CTape Γ l t T : checked Σ Γ t l T -> oblivious_type Σ T ->
    checked Σ Γ (Unary tape_term t) false T
| CBoxLit Γ b : checked Σ Γ (Nullary (boxed_literal b)) false (Nullary (bool_type true))
| CBoxInj Γ b a t A B :
    stored_type a -> stored_value t ->
    checked Σ Γ t false (if b then A else B) ->
    convertible Σ (erase a) (Binary (sum_type true) A B) ->
    checked Σ Γ (Binary (boxed_injection b) a t) false (Binary (sum_type true) A B)
| CCast Γ l m t T U :
    checked Σ Γ t l T -> convertible Σ T U -> (l = true -> m = true) ->
    checked Σ Γ t m U
with type_expression (Σ : gctx) : syntax_context -> syntax -> Prop :=
| ETypeUnit Γ : type_expression Σ Γ (Nullary unit_type)
| ETypeBool Γ : type_expression Σ Γ (Nullary (bool_type true))
| ETypeProd Γ a c :
    type_expression Σ Γ a -> type_expression Σ Γ c ->
    type_expression Σ Γ (Binary product_type a c)
| ETypeSum Γ a c :
    type_expression Σ Γ a -> type_expression Σ Γ c ->
    type_expression Σ Γ (Binary (sum_type true) a c)
| ETypeOadt Γ X z τ u t : Σ !! X = Some (DOADT z τ u) ->
    checked Σ Γ t false (code τ) ->
    type_expression Σ Γ (Binary application (Nullary (global X)) t)
| ETypeIf Γ t u v :
    checked Σ Γ t false (Nullary (bool_type false)) ->
    type_expression Σ Γ u -> type_expression Σ Γ v ->
    type_expression Σ Γ (Ternary (conditional false) t u v)
| ETypeCase Γ t u v A B :
    checked Σ Γ t false (Binary (sum_type false) A B) ->
    type_expression Σ (extend_context Γ false A) u ->
    type_expression Σ (extend_context Γ false B) v ->
    type_expression Σ Γ (Ternary (case_term false) t (Binder u) (Binder v))
| ETypeLet Γ a t A :
    checked Σ Γ a false A -> type_expression Σ (extend_context Γ false A) t ->
    type_expression Σ Γ (Binary let_term a (Binder t)).

Scheme checked_mut := Induction for checked Sort Prop
  with type_expression_mut := Induction for type_expression Sort Prop.
Combined Scheme checked_type_expression_mut from checked_mut, type_expression_mut.

#[local] Hint Constructors checked type_expression : checked.
#[local] Remove Hints CCast : checked.

Lemma rename_open_syntax t a ρ :
  rename ρ (open_syntax a t) =
  open_syntax (rename ρ a) (rename (lift_names ρ) t).
Proof.
  unfold open_syntax. rewrite rename_inst, inst_rename.
  apply inst_ext. intros [[|n]|p]; simpl; try reflexivity;
    destruct (ρ _); reflexivity.
Qed.

Lemma lift_raise_name ρ v : lift_names ρ (raise_name v) = raise_name (ρ v).
Proof. destruct v; reflexivity. Qed.

Lemma rename_lift_raise t ρ :
  rename (lift_names ρ) (rename raise_name t) = rename raise_name (rename ρ t).
Proof. rewrite !rename_compose. apply rename_ext. apply lift_raise_name. Qed.

Lemma inst_under_raise t σ :
  inst (under σ) (rename raise_name t) = rename raise_name (inst σ t).
Proof.
  rewrite inst_rename, rename_inst. apply inst_ext. intros []; reflexivity.
Qed.

Lemma open_raise t a : open_syntax a (rename raise_name t) = t.
Proof.
  unfold open_syntax. rewrite inst_rename.
  transitivity (inst Var t); [|apply inst_id].
  apply inst_ext. intros []; reflexivity.
Qed.

Lemma open_case_type B p b :
  open_syntax p (case_type b B) =
  open_syntax (Unary (injection false b) p) B.
Proof. unfold case_type, open_syntax. rewrite inst_compose. apply inst_ext.
  intros [[|n]|a]; reflexivity.
Qed.

Lemma rename_case_type B ρ b :
  rename (lift_names ρ) (case_type b B) = case_type b (rename (lift_names ρ) B).
Proof.
  unfold case_type. rewrite inst_rename, rename_inst. apply inst_ext.
  intros [[|n]|a]; simpl; try reflexivity; destruct (ρ _); reflexivity.
Qed.

Lemma inst_case_type B σ b :
  inst (under σ) (case_type b B) = case_type b (inst (under σ) B).
Proof.
  unfold case_type. rewrite !inst_compose. apply inst_ext.
  intros [[|n]|a]; simpl; try reflexivity; rewrite inst_rename;
    lazymatch goal with
    | |- rename raise_name ?t = _ =>
      transitivity (inst Var (rename raise_name t)); [symmetry; apply inst_id|]
    end;
    rewrite inst_rename; apply inst_ext; intros []; reflexivity.
Qed.

Lemma extend_raise_lookup Γ l T v :
  extend_context Γ l T (raise_name v) =
    option_map (fun p => (fst p, rename raise_name (snd p))) (Γ v).
Proof. destruct v; reflexivity. Qed.

Definition renames_context (Γ Δ : syntax_context) ρ :=
  forall v l T, Γ v = Some (l,T) -> Δ (ρ v) = Some (l,rename ρ T).

Lemma renames_extend Γ Δ ρ l T :
  renames_context Γ Δ ρ ->
  renames_context (extend_context Γ l T) (extend_context Δ l (rename ρ T)) (lift_names ρ).
Proof.
  intros H v m U Hu. destruct v as [[|n]|a].
  - cbn in *. inversion Hu; subst; now rewrite rename_lift_raise.
  - change (extend_context Γ l T (raise_name (bound n)) = Some (m,U)) in Hu.
    change (extend_context Δ l (rename ρ T) (lift_names ρ (raise_name (bound n))) =
      Some (m, rename (lift_names ρ) U)).
    rewrite lift_raise_name, !extend_raise_lookup in *.
    destruct (Γ (bound n)) as [[m' U']|] eqn:Heq; [|discriminate].
    inversion Hu; subst. rewrite H by exact Heq. cbn. now rewrite rename_lift_raise.
  - change (extend_context Γ l T (raise_name (named a)) = Some (m,U)) in Hu.
    change (extend_context Δ l (rename ρ T) (lift_names ρ (raise_name (named a))) =
      Some (m, rename (lift_names ρ) U)).
    rewrite lift_raise_name, !extend_raise_lookup in *.
    destruct (Γ (named a)) as [[m' U']|] eqn:Heq; [|discriminate].
    inversion Hu; subst. rewrite H by exact Heq. cbn. now rewrite rename_lift_raise.
Qed.

Lemma def_type_closed Σ X D T :
  gctx_typing Σ -> Σ !! X = Some D ->
  (gdef_typing Σ D -> exists κ, kinding Σ ∅ T κ) ->
  closed_syntax (code T).
Proof.
  intros HΣ Hd Hk. apply scoped_weakening with (P:=in_context ∅);
    [apply empty_in_context|].
  apply scoped_erase.
  destruct (Hk (map_Forall_lookup_1 _ _ _ _ HΣ Hd)) as [κ Hkind].
  exact (proj2 (typing_scoped Σ) _ _ _ Hkind).
Qed.

Ltac global_code_closed :=
  lazymatch goal with
  | |- closed_syntax (code ?T) =>
    match goal with
    | HΣ : gctx_typing ?S, Hlookup : @lookup _ _ _ _ ?X ?S = Some ?D |- _ =>
      eapply (def_type_closed S X D T); [exact HΣ|exact Hlookup|];
      intros Hd; inversion Hd; subst; eexists; eassumption
    end
  end.

Lemma oblivious_type_rename Σ t ρ :
  gctx_typing Σ -> oblivious_type Σ t -> oblivious_type Σ (rename ρ t).
Proof.
  intros HΣ [u [Ht Hu]]. exists (rename ρ u).
  split; auto using conv_rename, oblivious_rename.
Qed.

Lemma oblivious_type_inst Σ t σ :
  gctx_typing Σ -> oblivious_type Σ t -> oblivious_type Σ (inst σ t).
Proof.
  intros HΣ [u [Ht Hu]]. exists (inst σ u).
  split; auto using conv_inst, oblivious_inst.
Qed.

Lemma checked_rename Σ :
  gctx_typing Σ ->
  (forall Γ t l T, checked Σ Γ t l T -> forall Δ ρ,
    renames_context Γ Δ ρ -> checked Σ Δ (rename ρ t) l (rename ρ T)) /\
  (forall Γ t, type_expression Σ Γ t -> forall Δ ρ,
    renames_context Γ Δ ρ -> type_expression Σ Δ (rename ρ t)).
Proof.
  intros HΣ. apply checked_type_expression_mut; intros; simpl in *.
  all: match goal with
    | Hρ : renames_context ?Γ ?Δ ?ρ |- _ =>
      repeat match goal with
      | IH : forall Δ' ρ', renames_context (extend_context Γ ?l ?T) Δ' ρ' -> _ |- _ =>
        specialize (IH _ _ (renames_extend _ _ _ l T Hρ))
      | IH : forall Δ' ρ', renames_context Γ Δ' ρ' -> _ |- _ =>
        specialize (IH Δ ρ Hρ)
      end
    end.
  all: rewrite ?rename_open_syntax, ?rename_case_type, ?rename_lift_raise,
               <- ?erase_rename in *.
  all: try solve [eauto 5 using renames_extend, conv_rename, oblivious_type_rename with checked conversion].
  all: try (assert (closed_syntax (code τ)) as Hclosed by global_code_closed;
            rewrite !(closed_rename (code τ) _ Hclosed) in *).
  all: try (rewrite !rename_stored_data in * by tauto).
  all: try solve [eauto 5 using CCast, renames_extend, conv_rename, oblivious_type_rename with checked conversion].
  all: try solve [destruct b; [eapply CProj with (b:=true) | eapply CProj with (b:=false)]; eassumption].
  all: try solve [eapply CInj; destruct b; assumption].
  all: try solve [eapply COInj with (A:=rename ρ A) (B:=rename ρ B);
                  eauto using conv_rename; destruct b; eauto].
  all: try solve [eapply CBoxInj with (A:=rename ρ A) (B:=rename ρ B);
                  eauto using conv_rename; destruct b; eauto].
  all: try solve [eapply CIf; eauto].
  all: try solve [eapply CCase; eauto using renames_extend].
  all: try solve [eapply CCasePlain; eauto using renames_extend].
  all: try solve [eapply COCase; eauto using renames_extend].
  all: try solve [eapply ETypeCase; eauto using renames_extend].
  all: eauto 5 using renames_extend, conv_rename, oblivious_type_rename with checked conversion.
  - eapply COInj; [destruct b; assumption | assumption |].
    rewrite erase_rename.
    change (convertible Σ (rename ρ (erase a)) (rename ρ (Binary (sum_type true) A B))).
    apply conv_rename; assumption.
  - eapply CBoxInj; [assumption | assumption | destruct b; assumption |].
    assert (rename ρ a = a) as Ha by (apply rename_stored_data; auto).
    rewrite <- Ha at 1. rewrite erase_rename.
    change (convertible Σ (rename ρ (erase a)) (rename ρ (Binary (sum_type true) A B))).
    apply conv_rename; assumption.
Qed.

Definition instantiates_context Σ (Γ Δ : syntax_context) σ :=
  forall v l T, Γ v = Some (l,T) ->
    checked Σ Δ (σ v) l (inst (fun q => erase (σ q)) T).

Lemma instantiates_extend Σ Γ Δ σ l T :
  gctx_typing Σ ->
  instantiates_context Σ Γ Δ σ ->
  instantiates_context Σ (extend_context Γ l T)
    (extend_context Δ l (inst (fun q => erase (σ q)) T)) (under σ).
Proof.
  intros HΣ H v m U Hu.
  assert (forall u k A, Γ u = Some (k,A) ->
      checked Σ (extend_context Δ l (inst (fun q => erase (σ q)) T))
      (rename raise_name (σ u)) k (rename raise_name (inst (fun q => erase (σ q)) A))) as Hlift.
  { intros. eapply (proj1 (checked_rename Σ HΣ)); [eapply H; eassumption|].
    intros q l' T' Hq. now rewrite extend_raise_lookup, Hq. }
  assert (forall q, erase (under σ q) = under (fun r => erase (σ r)) q) as Hcomm.
  { intros [[|n]|a]; simpl; rewrite ?erase_rename; reflexivity. }
  rewrite (inst_ext U _ _ Hcomm).
  destruct v as [[|n]|a]; simpl in *.
  - inversion Hu; subst. rewrite inst_under_raise. apply CVar. reflexivity.
  - destruct (Γ (bound n)) as [[k A]|] eqn:Hv; [|discriminate].
    inversion Hu; subst. rewrite inst_under_raise. eauto.
  - destruct (Γ (named a)) as [[k A]|] eqn:Hv; [|discriminate].
    inversion Hu; subst. rewrite inst_under_raise. eauto.
Qed.

Lemma inst_erased_under t σ :
  inst (fun v => erase (under σ v)) t = inst (under (fun v => erase (σ v))) t.
Proof.
  apply inst_ext. intros [[|n]|a]; simpl; rewrite ?erase_rename; reflexivity.
Qed.

Lemma checked_inst Σ :
  gctx_typing Σ ->
  (forall Γ t l T, checked Σ Γ t l T -> forall Δ σ, instantiates_context Σ Γ Δ σ ->
    checked Σ Δ (inst σ t) l (inst (fun v => erase (σ v)) T)) /\
  (forall Γ t, type_expression Σ Γ t -> forall Δ σ, instantiates_context Σ Γ Δ σ ->
    type_expression Σ Δ (inst σ t)).
Proof.
  intros HΣ. apply checked_type_expression_mut; intros; simpl in *.
  all: match goal with
    | Hσ : instantiates_context ?S ?Γ ?Δ ?σ |- _ =>
      repeat match goal with
      | IH : forall Δ' σ', instantiates_context S (extend_context Γ ?l ?T) Δ' σ' -> _ |- _ =>
        specialize (IH _ _ (instantiates_extend S _ _ _ l T HΣ Hσ))
      | IH : forall Δ' σ', instantiates_context S Γ Δ' σ' -> _ |- _ =>
        specialize (IH Δ σ Hσ)
      end
    end.
  all: rewrite ?inst_erased_under, ?inst_open, ?inst_case_type, ?inst_under_raise,
    <- ?erase_inst in *.
  all: try solve [eauto 5 using instantiates_extend, conv_inst, oblivious_type_inst with checked conversion].
  all: try (assert (closed_syntax (code τ)) as Hclosed by global_code_closed;
            rewrite !(closed_inst (code τ) _ Hclosed) in *).
  all: try (rewrite !inst_stored_data in * by tauto).
  all: try solve [eauto 5 using CCast, instantiates_extend, conv_inst, oblivious_type_inst with checked conversion].
  all: try solve [destruct b; [eapply CProj with (b:=true) | eapply CProj with (b:=false)]; eassumption].
  all: try solve [eapply CInj; destruct b; assumption].
  all: try solve [eapply COInj; try eassumption; try (destruct b; assumption); eauto using conv_inst].
  all: try solve [eapply CBoxInj; try eassumption; try (destruct b; assumption); eauto using conv_inst].
  all: try solve [eapply CIf; eauto].
  all: try solve [eapply CCase; eauto].
  all: try solve [eapply CCasePlain; eauto].
  all: try solve [eapply COCase; eauto].
  all: try solve [eapply ETypeCase; eauto].
  all: eauto 5 using instantiates_extend, conv_inst, oblivious_type_inst with checked conversion.
  - eapply COInj; [destruct b; assumption | assumption |].
    rewrite erase_inst.
    change (convertible Σ (inst (fun v => erase (σ v)) (erase a))
      (inst (fun v => erase (σ v)) (Binary (sum_type true) A B))).
    apply conv_inst; assumption.
  - eapply CBoxInj; [assumption | assumption | destruct b; assumption |].
    assert (inst σ a = a) as Ha by (apply inst_stored_data; auto).
    rewrite <- Ha at 1. rewrite erase_inst.
    change (convertible Σ (inst (fun v => erase (σ v)) (erase a))
      (inst (fun v => erase (σ v)) (Binary (sum_type true) A B))).
    apply conv_inst; assumption.
Qed.

Lemma inst_erased_open t a :
  inst (fun q => erase (open_with a q)) t = open_syntax (erase a) t.
Proof. apply inst_ext. intros [[|n]|q]; reflexivity. Qed.

Lemma open_instantiates Σ Γ m A a :
  checked Σ Γ a m A ->
  instantiates_context Σ (extend_context Γ m A) Γ (open_with a).
Proof.
  intros Ha v l T Hlookup. destruct v as [[|n]|q]; simpl in *.
  - inversion Hlookup; subst. now rewrite inst_erased_open, open_raise.
  - destruct (Γ (bound n)) as [[k B]|] eqn:Hv; [|discriminate].
    inversion Hlookup; subst.
    rewrite inst_erased_open, open_raise. now apply CVar.
  - destruct (Γ (named q)) as [[k B]|] eqn:Hv; [|discriminate].
    inversion Hlookup; subst.
    rewrite inst_erased_open, open_raise. now apply CVar.
Qed.

Lemma checked_open Σ Γ m A a t l T :
  gctx_typing Σ ->
  checked Σ Γ a m A -> checked Σ (extend_context Γ m A) t l T ->
  checked Σ Γ (open_syntax a t) l (open_syntax (erase a) T).
Proof.
  intros HΣ Ha Ht. unfold open_syntax.
  replace (inst (open_with (erase a)) T) with
    (inst (fun v => erase (open_with a v)) T) by
    (apply inst_ext; intros [[|n]|q]; reflexivity).
  eapply (proj1 (checked_inst Σ HΣ)); [exact Ht|].
  now apply open_instantiates.
Qed.

Lemma type_expression_open Σ Γ A a t :
  gctx_typing Σ ->
  checked Σ Γ a false A -> type_expression Σ (extend_context Γ false A) t ->
  type_expression Σ Γ (open_syntax a t).
Proof.
  intros HΣ Ha Ht. unfold open_syntax.
  eapply (proj2 (checked_inst Σ HΣ)); [exact Ht|].
  now apply open_instantiates.
Qed.

Lemma scoped_renaming t P Q ρ :
  (forall v, P v -> Q (ρ v)) -> scoped P t -> scoped Q (rename ρ t).
Proof.
  revert P Q ρ. induction t; simpl; intros P Q ρ H; try tauto.
  all: try (intuition eauto).
  eapply IHt; [|eassumption]. intros [[|n]|a]; simpl; try tauto;
    destruct (ρ _) eqn:Hr; simpl; rewrite <- Hr; apply H.
Qed.

Lemma scoped_instantiation t P Q σ :
  (forall v, P v -> scoped Q (σ v)) -> scoped P t -> scoped Q (inst σ t).
Proof.
  revert P Q σ. induction t; simpl; intros P Q σ H; try tauto.
  all: try (intuition eauto).
  eapply IHt; [|eassumption]. intros [[|n]|a]; simpl; try tauto.
  all: intros Hv; eapply scoped_renaming; [|apply H; exact Hv];
    intros []; simpl; tauto.
Qed.

Lemma raw_fresh p e f :
  max_name e < String.length p ->
  (forall a, f a = named p -> a = p) ->
  scoped (fun v => v <> named p) (read f e).
Proof.
  intros Hlong Hf. apply scoped_read. intros a Ha He. apply Hf in He.
  subst. lia.
Qed.

Lemma binding_fresh p z e :
  max_name e < String.length p ->
  scoped (fun v => v <> named p) (read (read_under named z) e).
Proof.
  intros H. apply raw_fresh; [exact H|].
  intros a Ha. unfold read_under in Ha.
  destruct (String.eqb a z) in Ha; [discriminate|injection Ha; auto].
Qed.

Lemma code_fresh p e :
  max_name e < String.length p -> scoped (fun v => v <> named p) (code e).
Proof. intros. apply scoped_erase, raw_fresh; congruence. Qed.

Lemma case_type_fresh p b T :
  scoped (fun v => v <> named p) T ->
  scoped (fun v => v <> named p) (case_type b T).
Proof.
  intros H. eapply scoped_instantiation; [|exact H].
  intros [[|n]|q]; simpl; congruence.
Qed.

Lemma shifted_fresh p T :
  scoped (fun v => v <> named p) T ->
  scoped (fun v => v <> named p) (rename raise_name T).
Proof.
  intros H. eapply scoped_renaming; [|exact H].
  intros []; simpl; congruence.
Qed.

Lemma fresh_close_syntax a t :
  scoped (fun v => v <> named a) t ->
  rename (close_name a) (open_syntax (Var (named a)) t) = t.
Proof.
  intros H. apply rename_close_open. intros σ Hσ.
  exact (scoped_inst_id t _ σ H Hσ).
Qed.

Definition context_bound (Γ : tctx) :=
  fold_right (fun p n => Nat.max (max_name (snd (snd p))) n) 0 (map_to_list Γ).

Lemma context_bound_lookup (Γ : tctx) p l T :
  Γ !! p = Some (l,T) -> max_name T <= context_bound Γ.
Proof.
  intros Hlookup.
  assert (forall xs : list (prod atom lexpr), (p, (l,T)) ∈ xs ->
    max_name T <= fold_right (fun q n => Nat.max (max_name (snd (snd q))) n) 0 xs) as Hbound.
  { induction xs as [|q qs IH]; intros H; [inversion H|].
    apply elem_of_cons in H as [He|Hi]; simpl.
    - subst. simpl. lia.
    - specialize (IH Hi). lia. }
  unfold context_bound. apply Hbound. now apply elem_of_map_to_list.
Qed.

Lemma context_close Γ p l A :
  Nat.max (context_bound Γ) (max_name A) < String.length p ->
  renames_context (translate_context (<[p:=(l,A)]> Γ))
    (extend_context (translate_context Γ) l (code A)) (close_name p).
Proof.
  intros Hp v m T H. destruct v as [n|a]; [discriminate|].
  unfold translate_context in H. unfold close_name at 1.
  assert (forall t, max_name t < String.length p ->
    rename (close_name p) (code t) = rename raise_name (code t)) as Hraise.
  { intros t Hlen. unfold code, encode. rewrite <- !erase_rename, !rename_read.
    f_equal. apply read_ext. intros z Hz. unfold close_name, raise_name.
    destruct (String.eqb z p) eqn:Hneq; [|reflexivity].
    apply String.eqb_eq in Hneq. subst. lia. }
  destruct (String.eqb a p) eqn:Hap.
  - apply String.eqb_eq in Hap. subst. rewrite lookup_insert_eq in H.
    inversion H; subst. simpl. rewrite Hraise by lia. reflexivity.
  - apply String.eqb_neq in Hap. rewrite lookup_insert_ne in H by congruence.
    change (option_map (fun q => (fst q, code (snd q))) (Γ !! a) = Some (m,T)) in H.
    destruct (Γ !! a) as [[k B]|] eqn:HB; [|discriminate].
    inversion H; subst. simpl. rewrite HB. simpl. rewrite Hraise; [reflexivity|].
    pose proof (context_bound_lookup _ _ _ _ HB) as Hmax. lia.
Qed.

Lemma checked_close Σ Γ z e l k A B L n :
  gctx_typing Σ ->
  (forall p, n < String.length p -> scoped (fun v => v <> named p) B) ->
  (forall p, p ∉ L ->
    checked Σ (translate_context (<[p:=(k,A)]> Γ)) (encode (subst z (EFVar p) e)) l
      (open_syntax (Var (named p)) B)) ->
  checked Σ (extend_context (translate_context Γ) k (code A))
    (read (read_under named z) e) l B.
Proof.
  intros HΣ Hfresh H.
  destruct (choose_long_name L (Nat.max n (Nat.max (max_name e)
     (Nat.max (context_bound Γ) (max_name A))))) as [p [Hp Hlen]].
  specialize (H p Hp). rewrite encode_subst in H.
  pose proof (proj1 (checked_rename Σ HΣ) _ _ _ _ H _ (close_name p)
    (context_close Γ p k A ltac:(lia))) as Hr.
  cbn [encode read] in Hr. rewrite !fresh_close_syntax in Hr; [exact Hr| |].
  - apply Hfresh. lia.
  - apply binding_fresh. lia.
Qed.

Lemma type_expression_close Σ Γ z e A L :
  gctx_typing Σ ->
  (forall p, p ∉ L ->
    type_expression Σ (translate_context (<[p:=(false,A)]> Γ)) (encode (subst z (EFVar p) e))) ->
  type_expression Σ (extend_context (translate_context Γ) false (code A))
    (read (read_under named z) e).
Proof.
  intros HΣ H.
  destruct (choose_long_name L (Nat.max (max_name e)
     (Nat.max (context_bound Γ) (max_name A)))) as [p [Hp Hlen]].
  specialize (H p Hp). rewrite encode_subst in H.
  pose proof (proj2 (checked_rename Σ HΣ) _ _ H _ (close_name p)
    (context_close Γ p false A ltac:(lia))) as Hr.
  cbn [encode read] in Hr. rewrite fresh_close_syntax in Hr; [exact Hr|].
  apply binding_fresh. lia.
Qed.

Lemma ovalty_checked Σ Γ v w :
  ovalty v w -> checked Σ Γ (encode v) false (code w).
Proof.
  intros H. induction H as [|b|v1 v2 w1 w2 H1 IH1 H2 IH2|b v w1 w2 H IH Hother].
  - apply CUnit.
  - apply CBoxLit.
  - exact (CPair Σ Γ false false _ _ _ _ IH1 IH2).
  - destruct (ovalty_values _ _ H) as [Hv Hw].
    assert (otval (ESum true w1 w2)) as Hsum by (destruct b; constructor; assumption).
    cbn [encode read code erase].
    eapply CBoxInj.
    + eexists; split; [exact Hsum|reflexivity].
    + eexists; split; [exact Hv|reflexivity].
    + rewrite (stored_oval _ Hv). destruct b; exact IH.
    + change (convertible Σ (erase (stored (ESum true w1 w2))) (code (ESum true w1 w2))).
      rewrite (stored_otval _ Hsum). apply conv_refl.
Qed.

Ltac opened_typing p Hp :=
  match goal with
  | IH : forall a, a ∉ _ -> checked _ _ _ _ (code (subst _ _ _)) |- _ =>
    let Hbody := fresh "Hbody" in
    pose proof (IH p Hp) as Hbody; rewrite code_subst in Hbody; exact Hbody
  end.

Lemma original_checked Σ :
  gctx_typing Σ ->
  (forall Γ e l T, typing Σ Γ e l T ->
    checked Σ (translate_context Γ) (encode e) l (code T)) /\
  (forall Γ T k, kinding Σ Γ T k -> (k = KObliv \/ k = KAny) ->
    type_expression Σ (translate_context Γ) (encode T)).
Proof.
  intros HΣ. apply typing_kinding_mut; intros.
  all: subst; rewrite ?code_subst; cbn [encode read code erase].
  all: try solve [eauto 6 with checked conversion | tauto | destruct H; discriminate].
  - apply CVar. simpl. now rewrite e.
  - eapply CAbs. eapply checked_close with (n := max_name τ1); eauto.
    + intros p ?. apply scoped_erase, binding_fresh; assumption.
    + intros p Hp. opened_typing p Hp.
  - eapply CLet; [eassumption|].
    eapply checked_close with (n := max_name τ2); eauto.
    + intros p ?. apply scoped_erase, binding_fresh; assumption.
    + intros p Hp. opened_typing p Hp.
  - eapply CApp with (m:=l2) (A:=code τ2)
      (B:=erase (read (read_under named h) τ1)); eassumption.
  - destruct b;
      [eapply CProj with (b:=true) (A:=code τ1) (B:=code τ2)
      |eapply CProj with (b:=false) (A:=code τ1) (B:=code τ2)];
      eassumption.
  - eapply CInj with (A:=code τ1) (B:=code τ2). destruct b; eassumption.
  - eapply CIf with (l:=l1) (m:=l2) (B:=erase (read (read_under named h) τ)); [eassumption| |];
      match goal with H : checked _ _ _ _ (code (subst _ _ _)) |- _ =>
        rewrite code_subst in H; exact H
      end.
  - eapply CCase with (A:=code τ1) (B:=code τ2) (R:=erase (read (read_under named h) τ)); [eassumption| |];
      eapply checked_close with (n := max_name τ); eauto;
      [intros p ?; apply case_type_fresh, scoped_erase, binding_fresh; assumption
       |intros p Hp; rewrite open_case_type; opened_typing p Hp
       |intros p ?; apply case_type_fresh, scoped_erase, binding_fresh; assumption
       |intros p Hp; rewrite open_case_type; opened_typing p Hp].
  - eapply CCasePlain with (A:=code τ1) (B:=code τ2) (R:=code τ); [eassumption| |];
      eapply checked_close with (n := max_name τ); eauto;
      try (intros p ?; apply shifted_fresh, code_fresh; assumption);
      intros p Hp; rewrite open_raise; eauto.
  - eapply COInj with (A:=code τ1) (B:=code τ2).
    + destruct b; eassumption.
    + eauto.
    + apply conv_refl.
  - eapply COCase with (A:=code τ1) (B:=code τ2) (R:=code τ); [eassumption| |];
      eapply checked_close with (n := max_name τ); eauto;
      try (intros p ?; apply shifted_fresh, code_fresh; assumption);
      intros p Hp; rewrite open_raise; eauto.
  - eapply CTape; [eassumption|]. eexists. split; [apply conv_refl|].
    eapply kinding_oblivious_code; eauto.
  - exact (ovalty_checked Σ _ _ _ o).
  - eapply CCast; [eassumption|eapply equiv_code; eassumption|].
    unfold sqsubseteq, bool_le in *. destruct l, l'; simpl in *; tauto.
  - destruct l; [apply ETypeBool|]. destruct H; discriminate.
  - match goal with H : KMixed = _ \/ _ |- _ => destruct H; discriminate end.
  - match goal with H : _ \/ _ |- _ => destruct κ; destruct H; discriminate end.
  - eapply ETypeCase with (A:=code τ1') (B:=code τ2');
      [eassumption| |]; eapply type_expression_close; eauto.
  - eapply ETypeLet with (A:=code τ'); [eassumption|].
    eapply type_expression_close; eauto.
  - apply H. eapply subkind_oblivious; eassumption.
Qed.

Lemma lift_code Σ ℇ b v1 v2 :
  gctx_typing Σ -> lectx ℇ ->
  convertible Σ (code (ℇ (EIte true (EBoxedLit b) v1 v2)))
    (code (EIte true (EBoxedLit b) (ℇ v1) (ℇ v2))).
Proof.
  intros HΣ H. destruct H; cbn [code encode read erase];
    try solve [apply conv_refl]; after_select; destruct b; cbn.
  all: eauto with conversion.
Qed.

Lemma frame_code Σ ℇ t u :
  gctx_typing Σ -> ectx ℇ -> convertible Σ (code t) (code u) ->
  convertible Σ (code (ℇ t)) (code (ℇ u)).
Proof.
  intros HΣ H Htu; destruct H; cbn [code encode read erase];
    eauto with conversion.
Qed.

Lemma step_code Σ e e' :
  gctx_typing Σ -> step Σ e e' -> convertible Σ (code e) (code e').
Proof.
  intros HΣ H. induction H; try rewrite code_subst;
    cbn [code encode read erase]; try solve [eauto with conversion].
  - destruct b; cbn [code encode read erase]; apply conv_select.
  - destruct b; rewrite code_subst; cbn [code encode read erase];
      apply conv_match; assumption.
  - destruct b; cbn [code encode read erase]; apply conv_project.
  - apply conv_step, PDelta. unfold unfolding. now rewrite H.
  - eapply conv_trans with (u := Binary application
      (Binder (erase (read (read_under named x) τ))) (code v)); [exact HΣ| |].
    + apply conv_binary; [|apply conv_refl].
      apply conv_step, PDelta. unfold unfolding. now rewrite H0.
    + apply conv_beta.
  - rewrite (stored_oval _ H0). apply conv_refl.
  - destruct b; cbn [code encode read erase]; apply conv_select.
  - rewrite (stored_oval _ H).
    eapply conv_trans; [exact HΣ | apply conv_match; assumption|].
    after_select. destruct b.
    + change (convertible Σ (open_syntax (code v) (erase (read (read_under named x) e1)))
        (code (subst x v e1))).
      rewrite code_subst. apply conv_refl.
    + change (convertible Σ (open_syntax (code v) (erase (read (read_under named y) e2)))
        (code (subst y v e2))).
      rewrite code_subst. apply conv_refl.
  - eapply lift_code; eassumption.
  - eapply frame_code; eassumption.
Qed.

Inductive inferred (Σ : gctx) : syntax_context -> syntax -> bool -> syntax -> Prop :=| IVar Γ v l T : Γ v = Some (l,T) -> inferred Σ Γ (Var v) l T
| IUnit Γ : inferred Σ Γ (Nullary unit_term) false (Nullary unit_type)
| ILit Γ b : inferred Σ Γ (Nullary (literal b)) false (Nullary (bool_type false))
| IFun Γ X l τ e : Σ !! X = Some (DFun (l,τ) e) ->
    inferred Σ Γ (Nullary (global X)) l (code τ)
| IAbs Γ l m a t A B :
    checked Σ (extend_context Γ m A) t l B ->
    inferred Σ Γ (Binary (abstraction m) a (Binder t)) l (Binary (function_type m) A (Binder B))
| IApp Γ l m f t A B :
    checked Σ Γ f l (Binary (function_type m) A (Binder B)) ->
    checked Σ Γ t m A ->
    inferred Σ Γ (Binary application f t) l (open_syntax (erase t) B)
| ILet Γ l m a t A B :
    checked Σ Γ a l A -> checked Σ (extend_context Γ l A) t m B ->
    inferred Σ Γ (Binary let_term a (Binder t)) (orb l m) (open_syntax (erase a) B)
| IPair Γ l m a c A B :
    checked Σ Γ a l A -> checked Σ Γ c m B ->
    inferred Σ Γ (Binary pair_term a c) (orb l m) (Binary product_type A B)
| IProj Γ l b t A B :
    checked Σ Γ t l (Binary product_type A B) ->
    inferred Σ Γ (Unary (projection b) t) l (if b then A else B)
| IInj Γ l b a t A B :
    checked Σ Γ t l (if b then A else B) ->
    inferred Σ Γ (Binary (injection false b) a t) l (Binary (sum_type false) A B)
| IIf Γ l m t u v B :
    checked Σ Γ t false (Nullary (bool_type false)) ->
    checked Σ Γ u l (open_syntax (Nullary (literal true)) B) ->
    checked Σ Γ v m (open_syntax (Nullary (literal false)) B) ->
    inferred Σ Γ (Ternary (conditional false) t u v) (orb l m) (open_syntax (erase t) B)
| IIfPlain Γ l m n t u v B :
    checked Σ Γ t l (Nullary (bool_type false)) ->
    checked Σ Γ u m B -> checked Σ Γ v n B ->
    inferred Σ Γ (Ternary (conditional false) t u v) (orb (orb l m) n) B
| ICase Γ l m t u v A B R :
    checked Σ Γ t false (Binary (sum_type false) A B) ->
    checked Σ (extend_context Γ false A) u l (case_type true R) ->
    checked Σ (extend_context Γ false B) v m (case_type false R) ->
    inferred Σ Γ (Ternary (case_term false) t (Binder u) (Binder v))
      (orb l m) (open_syntax (erase t) R)
| ICasePlain Γ l m n t u v A B R :
    checked Σ Γ t l (Binary (sum_type false) A B) ->
    checked Σ (extend_context Γ l A) u m (rename raise_name R) ->
    checked Σ (extend_context Γ l B) v n (rename raise_name R) ->
    inferred Σ Γ (Ternary (case_term false) t (Binder u) (Binder v)) (orb (orb l m) n) R
| IFold Γ l X t τ : Σ !! X = Some (DADT τ) ->
    checked Σ Γ t l (code τ) ->
    inferred Σ Γ (Unary (fold_term X) t) l (Nullary (global X))
| IUnfold Γ l X t τ : Σ !! X = Some (DADT τ) ->
    checked Σ Γ t l (Nullary (global X)) ->
    inferred Σ Γ (Unary (unfold_term X) t) l (code τ)
| ISec Γ l t : checked Σ Γ t l (Nullary (bool_type false)) ->
    inferred Σ Γ (Unary section_term t) l (Nullary (bool_type true))
| IMux Γ t u v T :
    checked Σ Γ t false (Nullary (bool_type true)) ->
    checked Σ Γ u false T -> checked Σ Γ v false T ->
    inferred Σ Γ (Ternary mux_term t u v) false T
| IOInj Γ b a t A B :
    checked Σ Γ t false (if b then A else B) ->
    type_expression Σ Γ a ->
    convertible Σ (erase a) (Binary (sum_type true) A B) ->
    inferred Σ Γ (Binary (injection true b) a t) false (Binary (sum_type true) A B)
| IOIf Γ l m t u v T :
    checked Σ Γ t false (Nullary (bool_type true)) ->
    checked Σ Γ u l T -> checked Σ Γ v m T ->
    inferred Σ Γ (Ternary (conditional true) t u v) true T
| IOCase Γ l m t u v A B R :
    checked Σ Γ t false (Binary (sum_type true) A B) ->
    checked Σ (extend_context Γ false A) u l (rename raise_name R) ->
    checked Σ (extend_context Γ false B) v m (rename raise_name R) ->
    inferred Σ Γ (Ternary (case_term true) t (Binder u) (Binder v)) true R
| ITape Γ l t T : checked Σ Γ t l T -> oblivious_type Σ T ->
    inferred Σ Γ (Unary tape_term t) false T
| IBoxLit Γ b : inferred Σ Γ (Nullary (boxed_literal b)) false (Nullary (bool_type true))
| IBoxInj Γ b a t A B :
    stored_type a -> stored_value t ->
    checked Σ Γ t false (if b then A else B) ->
    convertible Σ (erase a) (Binary (sum_type true) A B) ->
    inferred Σ Γ (Binary (boxed_injection b) a t) false (Binary (sum_type true) A B).

#[local] Hint Constructors inferred : inferred.

Lemma checked_inferred Σ Γ t l T :
  gctx_typing Σ -> checked Σ Γ t l T ->
  exists m U, inferred Σ Γ t m U /\ convertible Σ U T /\ (m = true -> l = true).
Proof.
  intros HΣ H. induction H;
    try solve [do 2 eexists; repeat split; eauto with inferred conversion].
  destruct IHchecked as [k [A [HA [HAT Hkl]]]].
  exists k,A. repeat split; eauto using conv_trans.
Qed.

Lemma kind_expression_oblivious Σ Γ t :
  type_expression Σ Γ t -> oblivious_code Σ (erase t).
Proof. induction 1; cbn [erase]; eauto with oblivious. Qed.

Lemma checked_change Σ Γ e l m T U :
  checked Σ Γ e l T ->
  convertible Σ T U -> (l = true -> m = true) ->
  checked Σ Γ e m U.
Proof. apply CCast. Qed.

Lemma adt_inert Σ X τ : Σ !! X = Some (DADT τ) -> unfolding Σ X = None.
Proof. intros H. unfold unfolding. now rewrite H. Qed.

Ltac prove_rigid := constructor.

Ltac prove_inert :=
  intros q Hq; try discriminate; injection Hq as <-;
  eapply adt_inert; eassumption.

Ltac invert_conv_heads :=
  repeat match goal with
  | H : convertible ?S (Nullary ?p) (Nullary ?q) |- _ =>
      let He := fresh "Hsymbol" in
      pose proof (conv_nullary_rigid S p q ltac:(prove_inert) ltac:(prove_inert) H) as He;
      clear H; try discriminate
  | H : convertible ?S (Nullary ?p) (Binary ?q ?u ?v) |- _ =>
      exfalso; exact (conv_rigid_disjoint S p q u v ltac:(prove_rigid) ltac:(prove_inert) H)
  | H : convertible ?S (Binary ?q ?u ?v) (Nullary ?p) |- _ =>
      exfalso;
      exact (conv_rigid_disjoint S p q u v ltac:(prove_rigid) ltac:(prove_inert) (conv_sym S _ _ H))
  | H : convertible ?S (Binary ?p ?u ?v) (Binary ?q ?x ?y) |- _ =>
      let He := fresh "Hsymbol" in
      let H1 := fresh "Hleft" in
      let H2 := fresh "Hright" in
      destruct (conv_binary_rigid S p q u v x y ltac:(prove_rigid) ltac:(prove_rigid) H)
        as [He [H1 H2]]; clear H; try discriminate
  end.

Ltac invert_weak Hwv Htc :=
  let Hinf := fresh "Hinferred" in
  let Hconv := fresh "Hconversion" in
  let Hle := fresh "Hleak" in
  destruct (checked_inferred _ _ _ _ _ ltac:(eassumption) Htc) as [? [? [Hinf [Hconv Hle]]]];
  clear Htc; inversion Hwv; subst; clear Hwv;
  cbn [encode read] in Hinf; inversion Hinf; subst; clear Hinf;
  try solve [specialize (Hle eq_refl); discriminate]; try invert_conv_heads.

Lemma checked_wval_safe Σ Γ v T :
  gctx_typing Σ -> wval v -> checked Σ Γ (encode v) false T -> val v.
Proof.
  intros HΣ Hw. revert T.
  induction Hw; intros T Ht;
    destruct (checked_inferred _ _ _ _ _ HΣ Ht) as [? [? [Hi [Hc Hl]]]];
    cbn [encode read] in Hi; inversion Hi; subst;
    try solve [constructor; assumption]; try discriminate.
  all: try match goal with
  | H : orb ?l ?m = true -> false = true |- _ =>
      is_var l; is_var m; destruct l, m; simpl in H;
      try (specialize (H eq_refl); discriminate)
  | H : ?l = true -> false = true |- _ =>
      is_var l; destruct l; try (specialize (H eq_refl); discriminate)
  end.
  all: try solve [constructor; eauto].
  all: match goal with H : true = true -> false = true |- _ =>
    specialize (H eq_refl); discriminate end.
Qed.

Lemma checked_wval_oblivious Σ Γ v l T :
  gctx_typing Σ -> wval v -> checked Σ Γ (encode v) l T ->
  oblivious_type Σ T -> woval v.
Proof.
  intros HΣ Hv. revert l T.
  induction Hv; intros t T Ht Ho;
    destruct (checked_inferred _ _ _ _ _ HΣ Ht) as [k [U [Hi [Hc Hl]]]];
    cbn [encode read] in Hi; inversion Hi; subst;
    try solve [constructor; eauto].
  all: lazymatch type of Hc with
    | convertible _ ?U _ =>
      assert (oblivious_type Σ U) as Hu by
        (eapply oblivious_type_conv; [exact HΣ|apply conv_sym; exact Hc|exact Ho])
    end.
  all: try solve [constructor; eauto].
  all: try solve [apply oblivious_type_binary in Hu as [[H | H] _];
                  try discriminate; assumption || constructor].
  all: try solve [apply oblivious_type_nullary in Hu as [H|H];
                  try discriminate; eauto; prove_inert].
  all: destruct (oblivious_type_binary _ _ _ _ HΣ ltac:(constructor) Hu)
         as [_ [Hleft_oblivious Hright_oblivious]];
       constructor; eauto.
Qed.

Lemma val_woval_oval v : val v -> woval v -> oval v.
Proof.
  intros Hv. induction Hv; inversion 1; subst; try constructor; auto.
Qed.

Lemma checked_wval_oval Σ Γ v T :
  gctx_typing Σ -> wval v -> checked Σ Γ (encode v) false T ->
  oblivious_type Σ T -> oval v.
Proof.
  intros HΣ Hw Ht Ho. apply val_woval_oval;
    eauto using checked_wval_safe, checked_wval_oblivious.
Qed.

#[local] Hint Constructors wval otval ectx lectx : evaluation.

Ltac context_step frame Hstep :=
  eexists; eapply SCtx with (ℇ:=frame); [eauto with evaluation|exact Hstep].

Ltac lift_oblivious_if frame :=
  eexists; eapply SOIf with (ℇ:=frame); eauto with evaluation.

Lemma public_if_progress Σ t u v l :
  gctx_typing Σ ->
  checked Σ empty_context (encode t) l (Nullary (bool_type false)) ->
  (wval t \/ red (step Σ) t) ->
  red (step Σ) (EIte false t u v).
Proof.
  intros HΣ Ht [Hw|[t' Hs]].
  - invert_weak Hw Ht.
    + eexists. apply SIf.
    + lift_oblivious_if (fun r => EIte false r u v).
  - context_step (fun r => EIte false r u v) Hs.
Qed.

Lemma public_case_progress Σ x y t u v l A B :
  gctx_typing Σ ->
  checked Σ empty_context (encode t) l (Binary (sum_type false) A B) ->
  (wval t \/ red (step Σ) t) ->
  red (step Σ) (ECase x y false t u v).
Proof.
  intros HΣ Ht [Hw|[t' Hs]].
  - invert_weak Hw Ht.
    + eexists. apply SCase. assumption.
    + lift_oblivious_if (fun r => ECase x y false r u v).
  - context_step (fun r => ECase x y false r u v) Hs.
Qed.

Ltac inspect_checked H :=
  let Hview := fresh "Hrule" in
  destruct (checked_inferred _ _ _ _ _ ltac:(eassumption) H) as [? [? [Hview [? ?]]]];
  cbn [encode read] in Hview; inversion Hview; subst; clear Hview.

Lemma encode_global e X : encode e = Nullary (global X) -> e = EGVar X.
Proof. destruct e; cbn [encode read]; congruence. Qed.

Lemma typed_progress Σ e :
  gctx_typing Σ ->
  (forall l T, checked Σ empty_context (encode e) l T ->
    wval e \/ red (step Σ) e) /\
  (type_expression Σ empty_context (encode e) ->
    otval e \/ red (step Σ) e).
Proof.
  intros HΣ. induction e; split; intros;
    try match goal with
    | H : checked _ _ _ _ _ |- _ => inspect_checked H
    | H : type_expression _ _ _ |- _ =>
      cbn [encode read] in H; inversion H; subst; clear H
    end;
    try solve [left; constructor | right; eexists; eapply SFun; eassumption].
  - match goal with H : empty_context _ = Some _ |- _ =>
      rewrite empty_context_lookup in H; discriminate H
    end.
  - destruct IHe1 as [_ IH1], IHe2 as [_ IH2].
    destruct (IH1 ltac:(eassumption)) as [Ha|[a' Hs]].
    + destruct (IH2 ltac:(eassumption)) as [Hc|[c' Hs]].
      * left. constructor; assumption.
      * right. context_step (fun c => EProd e1 c) Hs.
    + right. context_step (fun a => EProd a e2) Hs.
  - destruct IHe1 as [_ IH1], IHe2 as [_ IH2].
    destruct (IH1 ltac:(eassumption)) as [Ha|[a' Hs]].
    + destruct (IH2 ltac:(eassumption)) as [Hc|[c' Hs]].
      * left. constructor; assumption.
      * right. context_step (fun c => ESum true e1 c) Hs.
    + right. context_step (fun a => ESum true a e2) Hs.
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _].
    right. destruct (IH2 _ _ ltac:(eassumption)) as [Ha|[a' Hs]].
    + match goal with Hf : checked _ _ (encode e1) _ (Binary (function_type _) _ _) |- _ =>
        destruct (IH1 _ _ Hf) as [Hwf|[f' Hs]];
        [invert_weak Hwf Hf|context_step (fun f => EApp f e2) Hs]
      end.
      * eexists. apply SApp. exact Ha.
      * lift_oblivious_if (fun f => EApp f e2).
    + context_step (fun a => EApp e1 a) Hs.
  - assert (e1 = EGVar X) as -> by (apply encode_global; symmetry; eassumption).
    destruct IHe2 as [IH2 _]. right.
    destruct (IH2 _ _ ltac:(eassumption)) as [Ha|[a' Hs]].
    + eexists. eapply SOADT; eassumption.
    + context_step (fun a => EApp (EGVar X) a) Hs.
  - destruct IHe1 as [IH1 _]. right.
    destruct (IH1 _ _ ltac:(eassumption)) as [Ha|[a' Hs]].
    + eexists. apply SLet. exact Ha.
    + context_step (fun a => ELet x a e2) Hs.
  - destruct IHe1 as [IH1 _]. right.
    destruct (IH1 _ _ ltac:(eassumption)) as [Ha|[a' Hs]].
    + eexists. apply SLet. exact Ha.
    + context_step (fun a => ELet x a e2) Hs.
  - destruct IHe1 as [IH1 _]. right. eapply public_if_progress; eauto.
  - destruct IHe1 as [IH1 _]. right. eapply public_if_progress; eauto.
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _], IHe3 as [IH3 _].
    match goal with Ht : checked _ _ (encode e1) false (Nullary (bool_type true)) |- _ =>
      destruct (IH1 _ _ Ht) as [Hw|[a' Hs]];
      [invert_weak Hw Ht|right; context_step (fun a => EIte true a e2 e3) Hs]
    end.
    destruct (IH2 _ _ ltac:(eassumption)) as [Hu|[u' Hs]].
    + destruct (IH3 _ _ ltac:(eassumption)) as [Hv|[v' Hs]].
      * left; constructor; assumption.
      * right. context_step (fun v => EIte true (EBoxedLit b) e2 v) Hs.
    + right. context_step (fun u => EIte true (EBoxedLit b) u e3) Hs.
  - destruct IHe1 as [IH1 _]. right. eapply public_if_progress; eauto.
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _].
    destruct (IH1 _ _ ltac:(eassumption)) as [Ha|[a' Hs]].
    + destruct (IH2 _ _ ltac:(eassumption)) as [Hc|[c' Hs]].
      * left. constructor; assumption.
      * right. context_step (fun c => EPair e1 c) Hs.
    + right. context_step (fun a => EPair a e2) Hs.
  - destruct IHe as [IH _]. right.
    match goal with Ht : checked _ _ (encode e) _ (Binary product_type _ _) |- _ =>
      destruct (IH _ _ Ht) as [Hw|[t' Hs]];
      [invert_weak Hw Ht|context_step (fun t => EProj b t) Hs]
    end.
    + eexists. apply SProj; assumption.
    + lift_oblivious_if (fun t => EProj b t).
  - destruct IHe2 as [IH _].
    destruct (IH _ _ ltac:(eassumption)) as [Hw|[t' Hs]].
    + left; constructor; assumption.
    + right. context_step (fun t => EInj false b e1 t) Hs.
  - destruct IHe1 as [_ IH1], IHe2 as [IH2 _]. right.
    destruct (IH1 ltac:(eassumption)) as [Ha|[a' Hs]].
    + destruct (IH2 _ _ ltac:(eassumption)) as [Ht|[t' Hs]].
      * eexists. apply SOInj; [exact Ha|].
        eapply checked_wval_oval; [exact HΣ | exact Ht | eassumption |].
        assert (oblivious_type Σ (Binary (sum_type true) A B)) as Ho.
        { exists (erase (encode e1)). split.
          - apply conv_sym. eassumption.
          - exact (kind_expression_oblivious _ _ _ H10). }
        destruct (oblivious_type_binary Σ (sum_type true) A B HΣ (RigidSum true) Ho) as [_ [? ?]].
        destruct b; assumption.
      * context_step (fun t => EInj true b e1 t) Hs.
    + context_step (fun a => EInj true b a e2) Hs.
  - destruct IHe1 as [IH1 _]. right. eapply public_case_progress; eauto.
  - destruct IHe1 as [IH1 _]. right. eapply public_case_progress; eauto.
  - destruct IHe1 as [IH1 _]. right.
    match goal with Ht : checked _ _ (encode e1) false (Binary (sum_type true) _ _) |- _ =>
      destruct (IH1 _ _ Ht) as [Hw|[t' Hs]];
      [invert_weak Hw Ht|context_step (fun t => ECase x y true t e2 e3) Hs]
    end.
    match goal with H : otval ?w |- _ => inversion H; subst; cbn [stored erase] in * end.
    all: try invert_conv_heads.
    all: eapply oblivious_case_steps; eassumption.
  - destruct IHe1 as [IH1 _]. right. eapply public_case_progress; eauto.
  - destruct IHe as [IH _]. destruct (IH _ _ ltac:(eassumption)) as [Hw|[t' Hs]].
    + left. constructor. assumption.
    + right. context_step (fun t => EFold X t) Hs.
  - destruct IHe as [IH _]. right.
    match goal with Ht : checked _ _ (encode e) _ (Nullary (global _)) |- _ =>
      destruct (IH _ _ Ht) as [Hw|[t' Hs]];
      [invert_weak Hw Ht|context_step (fun t => EUnfold X t) Hs]
    end.
    + eexists. apply SUnfold. assumption.
    + lift_oblivious_if (fun t => EUnfold X t).
  - destruct IHe as [IH _]. right.
    match goal with Ht : checked _ _ (encode e) _ (Nullary (bool_type false)) |- _ =>
      destruct (IH _ _ Ht) as [Hw|[t' Hs]];
      [invert_weak Hw Ht|context_step ESec Hs]
    end.
    + eexists. apply SSec.
    + lift_oblivious_if ESec.
  - destruct IHe as [IH _]. right.
    destruct (IH _ _ ltac:(eassumption)) as [Hw|[t' Hs]].
    + apply tape_woval_steps. eapply checked_wval_oblivious; eassumption.
    + context_step ETape Hs.
  - destruct IHe1 as [IH1 _], IHe2 as [IH2 _], IHe3 as [IH3 _]. right.
    match goal with Ht : checked _ _ (encode e1) false (Nullary (bool_type true)) |- _ =>
      destruct (IH1 _ _ Ht) as [Hw|[t' Hs]];
      [invert_weak Hw Ht|context_step (fun t => EMux t e2 e3) Hs]
    end.
    destruct (IH2 _ _ ltac:(eassumption)) as [Hu|[u' Hs]].
    + destruct (IH3 _ _ ltac:(eassumption)) as [Hv|[v' Hs]].
      * eexists. apply SMux; assumption.
      * context_step (fun v => EMux (EBoxedLit b) e2 v) Hs.
    + context_step (fun u => EMux (EBoxedLit b) u e3) Hs.
  - left. constructor; [eapply stored_type_reflect|eapply stored_value_reflect];
      eauto.
Qed.

Definition typing_preserved Σ e e' :=
  (forall l T, checked Σ empty_context (encode e) l T ->
    checked Σ empty_context (encode e') l T) /\
  (type_expression Σ empty_context (encode e) ->
    type_expression Σ empty_context (encode e')).

Lemma global_step_lookup Σ X e :
  step Σ (EGVar X) e -> exists T, Σ !! X = Some (DFun T e).
Proof.
  inversion 1; subst; eauto.
  - match goal with H : lectx _ |- _ => inversion H; subst; discriminate end.
  - match goal with H : ectx _ |- _ => inversion H; subst; discriminate end.
Qed.

Ltac preserve_cast :=
  eapply checked_change;
    [| eassumption | try solve [eassumption | tauto | intros Hbad; discriminate Hbad]].

Lemma preserve_context Σ ℇ e e' :
  gctx_typing Σ -> ectx ℇ -> step Σ e e' -> typing_preserved Σ e e' ->
  typing_preserved Σ (ℇ e) (ℇ e').
Proof.
  intros HΣ Hframe Hstep [Ht Hk].
  pose proof (step_code Σ e e' HΣ Hstep) as Hcode.
  destruct Hframe; split; intros;
    try match goal with
    | H : checked _ _ _ _ _ |- _ =>
      inspect_checked H; clear H; cbn [encode read]
    | H : type_expression _ _ _ |- _ =>
      cbn [encode read] in H; inversion H; subst; clear H; cbn [encode read]
    end.
  all: try solve
    [eauto 6 using Ht, Hk with checked
    |preserve_cast; eauto 6 using Ht, Hk with checked].
  all: try solve [
    match goal with H : Nullary (global ?X) = encode ?hole,
                    Hstep : step ?S ?hole ?next |- _ =>
      symmetry in H; apply encode_global in H; subst hole;
      destruct (global_step_lookup _ _ _ Hstep) as [? ?]; congruence
    end].
  all: try solve [
    match goal with H : Nullary (global _) = encode ?f |- _ =>
      rewrite <- H; eapply ETypeOadt; eauto
    end].
  all: try solve [
    eapply checked_change;
    [ eauto 6 using Ht, Hk with checked
    | eapply conv_trans; [exact HΣ|eapply conv_open; eauto with conversion|eassumption]
    | assumption ]].
  all: try solve [
    preserve_cast; eapply COInj; try eassumption; try eauto;
    eapply conv_trans; [exact HΣ|apply conv_sym; exact Hcode|eassumption]].
  all: try solve [
    match goal with Hout : convertible _ (open_syntax _ ?R) _ |- _ =>
      eapply checked_change with (T:=open_syntax (code e') R);
      [ first [eapply CApp | eapply CLet | eapply CIf | eapply CCase];
        eauto using Ht
      | eapply conv_trans; [exact HΣ| |exact Hout];
        apply conv_open; auto using conv_sym, conv_refl
      | assumption ]
    end].
Qed.

Lemma split_weak_if Σ Γ b v1 v2 l T :
  gctx_typing Σ ->
  checked Σ Γ (encode (EIte true (EBoxedLit b) v1 v2)) l T ->
  l = true /\ checked Σ Γ (encode v1) true T /\ checked Σ Γ (encode v2) true T.
Proof.
  intros HΣ H. inspect_checked H. repeat split; eauto.
  all: eapply checked_change; eauto.
Qed.

Lemma preserve_lifting Σ b v1 v2 ℇ :
  gctx_typing Σ -> lectx ℇ ->
  typing_preserved Σ (ℇ (EIte true (EBoxedLit b) v1 v2))
    (EIte true (EBoxedLit b) (ℇ v1) (ℇ v2)).
Proof.
  intros HΣ Hℇ. destruct Hℇ; split; intros.
  all: try match goal with
    | H : checked _ _ _ _ _ |- _ => inspect_checked H; clear H; cbn [encode read]
    | H : type_expression _ _ _ |- _ =>
      cbn [encode read] in H; inversion H; subst; clear H
    end.
  all: repeat match goal with
    | H : checked _ _ (encode (EIte true (EBoxedLit ?tag) ?a ?c)) _ _ |- _ =>
      destruct (split_weak_if _ _ _ _ _ _ _ HΣ H) as [Hl [? ?]]; clear H;
      try discriminate; subst
    | H : checked _ _ (Ternary (conditional true) (Nullary (boxed_literal ?tag))
            (encode ?a) (encode ?c)) _ _ |- _ =>
      destruct (split_weak_if Σ _ tag a c _ _ HΣ H) as [Hl [? ?]]; clear H;
      try discriminate; subst
    end.
  all: cbn [orb] in *.
  all: preserve_cast; eapply COIf; eauto with checked.
Qed.

Ltac solve_leak :=
  unfold Is_true in *;
  repeat match goal with
  | q : bool |- _ => destruct q
  end; simpl in *; intuition discriminate.

Lemma preserve_unit_tape Σ v l T :
  gctx_typing Σ ->
  (v = EUnitV \/ (exists b, v = EBoxedLit b) \/ (exists b a t, v = EBoxedInj b a t)) ->
  checked Σ empty_context (encode v) l T ->
  checked Σ empty_context (encode v) false T.
Proof.
  intros HΣ [-> | [[b ->] | [b [a [t ->]]]]] Ht;
    inspect_checked Ht.
  all: match goal with Hc : convertible _ ?U ?wanted |- checked _ _ _ _ ?wanted =>
    eapply checked_change with (l:=false) (T:=U);
      [cbn [encode read]; eauto with checked|exact Hc|discriminate]
  end.
Qed.

Lemma checked_open_plain Σ Γ A a t l R :
  gctx_typing Σ ->
  checked Σ Γ a false A ->
  checked Σ (extend_context Γ false A) t l (rename raise_name R) ->
  checked Σ Γ (open_syntax a t) l R.
Proof.
  intros HΣ Ha Ht.
  pose proof (checked_open _ _ _ _ _ _ _ _ HΣ Ha Ht) as H.
  now rewrite open_raise in H.
Qed.

Lemma checked_preservation Σ e e' :
  gctx_typing Σ -> step Σ e e' -> typing_preserved Σ e e'.
Proof.
  intros HΣ Hstep. induction Hstep.
  all: try solve [eapply preserve_context; eassumption | eapply preserve_lifting; eassumption].
  all: split; intros.
  all: try match goal with
    | H : checked _ _ _ _ _ |- _ => inspect_checked H; clear H
    | H : type_expression _ _ _ |- _ =>
      cbn [encode read] in H; inversion H; subst; clear H
    end.
  - match goal with Hf : checked _ _ (Binary (abstraction _) _ _) _ _ |- _ =>
      inspect_checked Hf; clear Hf
    end.
    invert_conv_heads.
    repeat match goal with H : function_type _ = function_type _ |- _ => inversion H; clear H; subst end.
    rewrite encode_subst. cbn [encode read].
    eapply checked_change.
    + eapply checked_open; [exact HΣ| |eassumption].
      eapply checked_change; [eassumption|apply conv_sym; eassumption|tauto].
    + eapply conv_trans with (u:=open_syntax (code v) B); [exact HΣ| |eassumption].
      apply conv_open; [exact HΣ|apply conv_refl|].
      apply conv_binder_inv. eassumption.
    + solve_leak.
  - rewrite encode_subst. eapply checked_change.
    + eapply checked_open; eassumption.
    + eassumption.
    + solve_leak.
  - rewrite encode_subst. eapply type_expression_open; eassumption.
  - destruct b; (eapply checked_change; [eassumption|eassumption|solve_leak]).
  - destruct b; (eapply checked_change; [eassumption|eassumption|solve_leak]).
  - destruct b; assumption.
  - match goal with Hi : checked _ _ (Binary (injection false _) _ _) _ _ |- _ =>
      inspect_checked Hi; clear Hi
    end.
    invert_conv_heads.
    destruct b; rewrite encode_subst; cbn [encode read];
      (eapply checked_change;
      [ eapply checked_open; [exact HΣ| |eassumption];
        eapply checked_change; [eassumption|eassumption|solve_leak]
      | rewrite open_case_type; eassumption
      | solve_leak ]).
  - match goal with Hi : checked _ _ (Binary (injection false _) _ _) _ _ |- _ =>
      inspect_checked Hi; clear Hi
    end.
    invert_conv_heads.
    destruct b; rewrite encode_subst; cbn [encode read];
      (eapply checked_change;
      [ eapply checked_open; [exact HΣ| |eassumption];
        eapply checked_change; [eassumption|eassumption|solve_leak]
      | rewrite open_raise; eassumption
      | solve_leak ]).
  - match goal with Hi : checked _ _ (Binary (injection false _) _ _) _ _ |- _ =>
      inspect_checked Hi; clear Hi
    end.
    invert_conv_heads.
    destruct b; rewrite encode_subst; (eapply type_expression_open;
      [exact HΣ|eapply checked_change; [eassumption| eassumption | solve_leak]|eassumption]).
  - match goal with Hp : checked _ _ (Binary pair_term _ _) _ _ |- _ =>
      inspect_checked Hp; clear Hp
    end.
    invert_conv_heads.
    destruct b; simpl in *; (eapply checked_change;
      [eassumption|eapply conv_trans; [exact HΣ|eassumption|eassumption]|solve_leak]).
  - match goal with Hp : checked _ _ (Unary (fold_term _) _) _ _ |- _ =>
      inspect_checked Hp; clear Hp
    end.
    invert_conv_heads.
    match goal with H : global _ = global _ |- _ => inversion H; clear H; subst end.
    assert (τ = τ0) by congruence. subst.
    eapply checked_change; [eassumption|eassumption|solve_leak].
  - assert (DFun T e = DFun (x0, τ) e0) as Hfun by congruence.
    inversion Hfun; subst.
    pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H) as HD.
    inversion HD; subst.
    eapply checked_change with (l:=x0) (T:=code τ); [|eassumption|assumption].
    exact (proj1 (original_checked Σ HΣ) _ _ _ _ H8).
  - match goal with Hf : checked _ _ (Nullary (global _)) _ _ |- _ =>
      inspect_checked Hf; clear Hf; congruence
    end.
  - rewrite encode_subst.
    pose proof (map_Forall_lookup_1 _ _ _ _ HΣ H0) as HD.
    inversion HD; subst.
    eapply type_expression_open; try eassumption.
    assert (τ0 = τ') by congruence. subst τ0.
    change (type_expression Σ (extend_context (translate_context ∅) false (code τ'))
      (read (read_under named x) τ)).
    eapply type_expression_close with (L:=L); [exact HΣ|].
    intros p Hp. rewrite insert_empty.
    exact (proj2 (original_checked Σ HΣ) _ _ _ (H8 p Hp) (or_introl eq_refl)).
  - eapply checked_change; [apply CBoxLit|eassumption|discriminate].
  - cbn [encode read].
    preserve_cast. eapply CBoxInj.
    + eexists; split; [eassumption|reflexivity].
    + eexists; split; [eassumption|reflexivity].
    + rewrite stored_oval by assumption. eassumption.
    + rewrite stored_otval by assumption. eassumption.
  - destruct b; preserve_cast; eassumption.
  - match goal with Hv : checked _ _ (Binary (boxed_injection _) _ _) _ _ |- _ =>
      inspect_checked Hv; clear Hv
    end.
    invert_conv_heads.
    rewrite stored_oval in * by assumption.
    assert (forall t w A, ovalty t w -> convertible Σ (code w) A ->
      checked Σ empty_context (encode t) false A) as Hdummy.
    { intros. eapply checked_change; [eapply ovalty_checked| |]; eauto. }
    assert (convertible Σ (code ω1) A0 /\ convertible Σ (code ω2) B0) as [Hw1 Hw2].
    { assert (otval (ESum true ω1 ω2)) as Hω.
      { eapply stored_type_reflect; [eassumption | reflexivity]. }
      inversion Hω; subst.
      rewrite !stored_otval in * by assumption.
      cbn [erase] in H18. invert_conv_heads. eauto. }
    assert (checked Σ empty_context (encode v1) false A) as Hd1.
    { apply Hdummy with (w:=ω1); [exact H0|].
      eapply conv_trans; [exact HΣ|exact Hw1|exact Hleft]. }
    assert (checked Σ empty_context (encode v2) false B) as Hd2.
    { apply Hdummy with (w:=ω2); [exact H1|].
      eapply conv_trans; [exact HΣ|exact Hw2|exact Hright]. }
    assert (checked Σ empty_context (encode v) false (if b then A else B)) as Hv.
    { destruct b; (eapply checked_change; [exact H17|eassumption|tauto]). }
    cbn [encode read]. preserve_cast. eapply COIf; [apply CBoxLit | |].
    + destruct b; rewrite encode_subst; eapply checked_open_plain; eassumption.
    + destruct b; rewrite encode_subst; eapply checked_open_plain; eassumption.
  - match goal with Hif : checked _ _ (Ternary (conditional true)
        (Nullary (boxed_literal ?tag)) (encode ?a) (encode ?c)) _ _ |- _ =>
      destruct (split_weak_if Σ _ tag a c _ _ HΣ Hif) as [_ [? ?]]
    end.
    preserve_cast. eapply CMux; eauto with checked.
  - match goal with Hp : checked _ _ (Binary pair_term _ _) _ _ |- _ =>
      inspect_checked Hp; clear Hp
    end.
    match goal with Hc : convertible _ (Binary product_type ?A ?B) ?U,
      Ho : oblivious_type _ ?U |- _ =>
      assert (oblivious_type Σ (Binary product_type A B)) as Hprod by
        (eapply oblivious_type_conv; [exact HΣ|apply conv_sym; exact Hc|exact Ho]);
      destruct (oblivious_type_binary _ _ _ _ HΣ ltac:(constructor) Hprod) as [_ [? ?]]
    end.
    eapply checked_change;
      [eapply CPair; eauto with checked
      |eapply conv_trans; [exact HΣ|eassumption|eassumption]
      |discriminate].
  - preserve_cast. eapply preserve_unit_tape; eauto.
  - preserve_cast. eapply preserve_unit_tape; eauto.
  - preserve_cast. eapply preserve_unit_tape; eauto 7.
Qed.

Theorem soundness e Σ τ e' :
  Σ; e ▷ τ ->
  Σ ⊨ e -->* e' ->
  ¬(stuck Σ e').
Proof.
  intros [HΣ Htyping] Hsteps [Hnormal Hnonval].
  assert (checked Σ empty_context (encode e) false (code τ)) as Hinitial.
  { change (checked Σ (translate_context ∅) (encode e) false (code τ)).
    eapply (proj1 (original_checked Σ HΣ)); eassumption. }
  assert (checked Σ empty_context (encode e') false (code τ)) as Hfinal.
  { clear Hnormal Hnonval. revert e' Hsteps.
    apply (rtc_ind_r (fun t => checked Σ empty_context (encode t) false (code τ)) e).
    - exact Hinitial.
    - intros u v _ Hs Hu.
      eapply (proj1 (checked_preservation _ _ _ HΣ Hs)); eassumption. }
  destruct (proj1 (typed_progress Σ e' HΣ) _ _ Hfinal) as [Hw | [r Hr]].
  - apply Hnonval. eapply checked_wval_safe; eassumption.
  - apply Hnormal. exists r. exact Hr.
Qed.

Print Assumptions soundness.
