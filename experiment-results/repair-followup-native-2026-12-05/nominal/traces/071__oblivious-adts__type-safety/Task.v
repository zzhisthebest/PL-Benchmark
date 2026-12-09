From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.closure.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

Import expr_notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

From Stdlib Require Import Strings.String Lia.

(* Binding operations on a representation with indexed bound variables. *)
Inductive variable :=
| bound : nat -> variable
| free : atom -> variable.

Inductive nullary :=
| NGlobal : atom -> nullary
| NUnitT | NBool : bool -> nullary | NUnitV | NLit : bool -> nullary
| NBoxedLit : bool -> nullary
| NBoxedInj : bool -> option expr -> option expr -> nullary.

Inductive unary :=
| UProj : bool -> unary
| UFold : atom -> unary
| UUnfold : atom -> unary
| USec | UTape.

Inductive binary :=
| BProd | BSum : bool -> binary | BPi : bool -> binary
| BAbs : bool -> binary | BApp | BLet | BPair
| BInj : bool -> bool -> binary.

Inductive ternary :=
| TBranch : bool -> ternary
| TMatch : bool -> ternary
| TMultiplex.

Inductive syntax :=
| Var : variable -> syntax
| Bind : syntax -> syntax
| Null : nullary -> syntax
| Unary : unary -> syntax -> syntax
| Binary : binary -> syntax -> syntax -> syntax
| Ternary : ternary -> syntax -> syntax -> syntax -> syntax.

Local Definition raise (v : variable) : variable :=
  match v with bound j => bound (S j) | free x => free x end.

Local Definition up_ren (ρ : variable -> variable) (v : variable) : variable :=
  match v with
  | bound 0 => bound 0
  | bound (S j) => raise (ρ (bound j))
  | free x => raise (ρ (free x))
  end.

Local Fixpoint rename (ρ : variable -> variable) (a : syntax) : syntax :=
  match a with
  | Var v => Var (ρ v)
  | Bind a => Bind (rename (up_ren ρ) a)
  | Null k => Null k
  | Unary k a => Unary k (rename ρ a)
  | Binary k a b => Binary k (rename ρ a) (rename ρ b)
  | Ternary k a b c => Ternary k (rename ρ a) (rename ρ b) (rename ρ c)
  end.

Local Definition up_sub (σ : variable -> syntax) (v : variable) : syntax :=
  match v with
  | bound 0 => Var (bound 0)
  | bound (S j) => rename raise (σ (bound j))
  | free x => rename raise (σ (free x))
  end.

Local Fixpoint replace (σ : variable -> syntax) (a : syntax) : syntax :=
  match a with
  | Var v => σ v
  | Bind a => Bind (replace (up_sub σ) a)
  | Null k => Null k
  | Unary k a => Unary k (replace σ a)
  | Binary k a b => Binary k (replace σ a) (replace σ b)
  | Ternary k a b c => Ternary k (replace σ a) (replace σ b) (replace σ c)
  end.

Local Lemma rename_ext a ρ ρ' :
  (forall v, ρ v = ρ' v) -> rename ρ a = rename ρ' a.
Proof.
  revert ρ ρ'.
  induction a; intros ρ ρ' H; simpl; f_equal; auto.
  apply IHa. intros [[|j]|x]; simpl; now try rewrite H.
Qed.

Local Lemma replace_ext a σ σ' :
  (forall v, σ v = σ' v) -> replace σ a = replace σ' a.
Proof.
  revert σ σ'.
  induction a; intros σ σ' H; simpl; f_equal; auto.
  apply IHa. intros [[|j]|x]; simpl; now try rewrite H.
Qed.

Local Lemma rename_compose a ρ θ :
  rename ρ (rename θ a) = rename (fun v => ρ (θ v)) a.
Proof.
  revert ρ θ.
  induction a; intros ρ θ; simpl; f_equal; auto.
  rewrite IHa. apply rename_ext. intros [[|j]|x]; simpl;
    try destruct (θ (bound j)); try destruct (θ (free x)); reflexivity.
Qed.

Local Lemma replace_rename a σ ρ :
  replace σ (rename ρ a) = replace (fun v => σ (ρ v)) a.
Proof.
  revert σ ρ.
  induction a; intros σ ρ; simpl; f_equal; auto.
  rewrite IHa. apply replace_ext. intros [[|j]|x]; simpl;
    try destruct (ρ (bound j)); try destruct (ρ (free x)); reflexivity.
Qed.

Local Lemma rename_replace a ρ σ :
  rename ρ (replace σ a) = replace (fun v => rename ρ (σ v)) a.
Proof.
  revert ρ σ.
  induction a; intros ρ σ; simpl; f_equal; auto.
  rewrite IHa. apply replace_ext. intros [[|j]|x]; simpl;
    rewrite ?rename_compose; try apply rename_ext; try destruct v; reflexivity.
Qed.

Local Lemma replace_compose a σ θ :
  replace σ (replace θ a) = replace (fun v => replace σ (θ v)) a.
Proof.
  revert σ θ.
  induction a; intros σ θ; simpl; f_equal; auto.
  rewrite IHa. apply replace_ext. intros [[|j]|x]; simpl;
    rewrite ?replace_rename, ?rename_replace; try apply replace_ext; try destruct v; reflexivity.
Qed.

Local Lemma replace_id a : replace Var a = a.
Proof.
  induction a; simpl; f_equal; auto.
  rewrite <- IHa at 2. apply replace_ext. intros [[|j]|x]; reflexivity.
Qed.

Local Definition insert_name (x : atom) (a : syntax)
    (ρ : atom -> syntax) (y : atom) : syntax :=
  if String.eqb y x then a else ρ y.

Local Definition under_name x ρ :=
  insert_name x (Var (bound 0)) (fun y => rename raise (ρ y)).

(* These are the only shapes that can occur inside well-formed boxes.
   The option fields keep the representation of other boxes inert. *)
Local Definition lift_option2 {A B C} (f : A -> B -> C) (a : option A) (b : option B) :=
  match a, b with Some a, Some b => Some (f a b) | _, _ => None end.

Local Fixpoint ground_type (a : expr) : option expr :=
  match a with
  | EUnitT | EBool true => Some a
  | EProd a b => lift_option2 (EProd) (ground_type a) (ground_type b)
  | ESum true a b => lift_option2 (ESum true) (ground_type a) (ground_type b)
  | _ => None
  end.

Local Fixpoint ground_value (a : expr) : option expr :=
  match a with
  | EUnitV | EBoxedLit _ => Some a
  | EPair a b => lift_option2 (EPair) (ground_value a) (ground_value b)
  | EBoxedInj b a v => lift_option2 (EBoxedInj b) (ground_type a) (ground_value v)
  | _ => None
  end.

Local Fixpoint quote (a : expr) (ρ : atom -> syntax) : syntax :=
  match a with
  | EFVar x => ρ x
  | EGVar x => Null (NGlobal x)
  | EUnitT => Null NUnitT
  | EBool l => Null (NBool l)
  | EProd a b => Binary BProd (quote a ρ) (quote b ρ)
  | ESum l a b => Binary (BSum l) (quote a ρ) (quote b ρ)
  | EPi x l a b => Binary (BPi l) (quote a ρ) (Bind (quote b (under_name x ρ)))
  | EUnitV => Null NUnitV
  | ELit b => Null (NLit b)
  | EAbs x l a b => Binary (BAbs l) (quote a ρ) (Bind (quote b (under_name x ρ)))
  | EApp a b => Binary BApp (quote a ρ) (quote b ρ)
  | ELet x a b => Binary BLet (quote a ρ) (Bind (quote b (under_name x ρ)))
  | EIte l a b c => Ternary (TBranch l) (quote a ρ) (quote b ρ) (quote c ρ)
  | EPair a b => Binary BPair (quote a ρ) (quote b ρ)
  | EProj b a => Unary (UProj b) (quote a ρ)
  | EInj l b a v => Binary (BInj l b) (quote a ρ) (quote v ρ)
  | ECase x y l a b c => Ternary (TMatch l) (quote a ρ)
      (Bind (quote b (under_name x ρ))) (Bind (quote c (under_name y ρ)))
  | EFold x a => Unary (UFold x) (quote a ρ)
  | EUnfold x a => Unary (UUnfold x) (quote a ρ)
  | ESec a => Unary USec (quote a ρ)
  | ETape a => Unary UTape (quote a ρ)
  | EMux a b c => Ternary TMultiplex (quote a ρ) (quote b ρ) (quote c ρ)
  | EBoxedLit b => Null (NBoxedLit b)
  | EBoxedInj b a v => Null (NBoxedInj b (ground_type a) (ground_value v))
  end.

Local Lemma quote_ext a ρ θ :
  (forall x, String.length x <= max_name a -> ρ x = θ x) ->
  quote a ρ = quote a θ.
Proof.
  revert ρ θ.
  induction a; intros ρ θ H; simpl in *; f_equal; try (apply H; lia).
  all: try match goal with |- Bind _ = Bind _ => f_equal end.
  all: match goal with
       | IH : forall _ _, _ -> quote ?b _ = quote ?b _ |- quote ?b _ = quote ?b _ =>
           apply IH
       end.
  all: intros z Hz; unfold under_name, insert_name;
    repeat case_match; try reflexivity; rewrite H by lia; reflexivity.
Qed.

Local Lemma quote_rename a ρ θ :
  rename θ (quote a ρ) = quote a (fun x => rename θ (ρ x)).
Proof.
  revert ρ θ.
  induction a; intros ρ θ; simpl; f_equal; auto;
    try solve [
      f_equal; rewrite ?IHa2, ?IHa3; apply quote_ext;
      intros z _; unfold under_name, insert_name; case_match; simpl;
      rewrite ?rename_compose; try apply rename_ext; try destruct v; reflexivity].
Qed.

Local Lemma quote_replace a ρ σ :
  replace σ (quote a ρ) = quote a (fun x => replace σ (ρ x)).
Proof.
  revert ρ σ.
  induction a; intros ρ σ; simpl; f_equal; auto;
    try solve [
      f_equal; rewrite ?IHa2, ?IHa3; apply quote_ext;
      intros z _; unfold under_name, insert_name; case_match; simpl;
      rewrite ?replace_rename, ?rename_replace; try apply replace_ext; try destruct v; reflexivity].
Qed.

Local Lemma fresh_length n : String.length (fresh n) = n.
Proof. induction n; simpl; congruence. Qed.

Local Lemma swap_injective (a b : atom) : forall u v, swap a b u = swap a b v -> u = v.
Proof.
  intros u v; unfold swap.
  repeat match goal with
  | |- context [String.eqb ?x ?y] =>
      let H := fresh "H" in destruct (String.eqb x y) eqn:H;
        [apply String.eqb_eq in H | apply String.eqb_neq in H]
  end; congruence.
Qed.

Local Lemma swap_fresh_other (a b z : atom) :
  z <> a -> z <> b -> swap a b z = z.
Proof.
  intros H J. unfold swap.
  destruct (String.eqb z a) eqn:E; [apply String.eqb_eq in E; contradiction|].
  destruct (String.eqb z b) eqn:E'; [apply String.eqb_eq in E'; contradiction|reflexivity].
Qed.

Local Lemma swap_left (a b : atom) : swap a b a = b.
Proof. unfold swap. now rewrite String.eqb_refl. Qed.

Local Lemma beneath_fresh a n ρ :
  max_name a < n ->
  quote a (under_name (fresh n) ρ) = rename raise (quote a ρ).
Proof.
  intros H; rewrite quote_rename; apply quote_ext.
  intros z Hz. unfold under_name, insert_name.
  destruct (String.eqb z (fresh n)) eqn:E; auto.
  apply String.eqb_eq in E; subst; rewrite fresh_length in Hz; lia.
Qed.

Local Definition bounded_permutation a n p :=
  forall z, String.length z <= max_name a -> String.length (p z) < n.

Local Lemma descend_binder_env x arg n p ρ z u :
  String.length x < n ->
  max_name arg < n ->
  String.length (p u) < n ->
  (forall z u, p z = p u -> z = u) ->
  insert_name x (quote arg (under_name (fresh n) ρ))
    (under_name (fresh n) ρ) (swap (p z) (fresh n) (p u)) =
  under_name z (fun u => insert_name x (quote arg ρ) ρ (p u)) u.
Proof.
  intros Hx Ha Hu Hp. rewrite beneath_fresh by assumption.
  unfold under_name, insert_name.
  destruct (String.eqb u z) eqn:E.
  - apply String.eqb_eq in E; subst u.
    rewrite swap_left.
    assert (String.eqb (fresh n) x = false) as Hneq.
    { apply String.eqb_neq; intros E; rewrite <- E, fresh_length in Hx; lia. }
    rewrite Hneq. now rewrite String.eqb_refl.
  - apply String.eqb_neq in E.
    rewrite swap_fresh_other.
    + destruct (String.eqb (p u) x); [reflexivity|].
      destruct (String.eqb (p u) (fresh n)) eqn:F; auto.
      apply String.eqb_eq in F; rewrite F, fresh_length in Hu; lia.
    + intros F; apply E, Hp, F.
    + intros F; rewrite F, fresh_length in Hu; lia.
Qed.

Local Lemma quote_descend a x arg p n ρ :
  String.length x < n ->
  max_name arg < n ->
  bounded_permutation a n p ->
  (forall z u, p z = p u -> z = u) ->
  quote (descend x arg p n a) ρ =
  quote a (fun u => insert_name x (quote arg ρ) ρ (p u)).
Proof.
  revert p n ρ.
  induction a; intros p n ρ Hx Ha Hb Hp; simpl; try reflexivity.
  all: try solve [unfold insert_name; now destruct (String.eqb (p x0) x)].
  all: f_equal; try match goal with |- Bind _ = Bind _ => f_equal end.
  all: match goal with
       | IH : forall _ _ _, _ -> _ -> _ -> _ -> quote (descend _ _ _ _ ?a) _ = _
         |- quote (descend _ _ _ _ ?a) _ = _ => rewrite IH
       end.
  all: try reflexivity; try lia; try assumption.
  all: try solve [intros; eapply Hp, swap_injective; eassumption].
  all: try solve [
    unfold bounded_permutation in *; intros u Hu; specialize (Hb u ltac:(simpl; lia));
    try assumption;
    simpl; unfold swap;
    repeat match goal with
    | |- context [String.eqb ?u ?v] => destruct (String.eqb u v) eqn:?
    end;
    try rewrite fresh_length;
    try match goal with H : String.eqb _ (fresh _) = true |- _ =>
      apply String.eqb_eq in H; rewrite H, fresh_length in Hb
    end; lia].
  all: apply quote_ext; intros u Hu; apply descend_binder_env; try assumption;
    apply Hb; simpl; lia.
Qed.

Local Lemma quote_subst a x arg ρ :
  quote (subst x arg a) ρ = quote a (insert_name x (quote arg ρ) ρ).
Proof.
  unfold subst. rewrite quote_descend; try reflexivity; auto with arith.
  all: unfold bounded_permutation in *; intros; lia.
Qed.

Local Ltac split_compare :=
  repeat match goal with
  | H : (?u && ?v)%bool = true |- _ =>
      (destruct (proj1 (Bool.andb_true_iff u v) H); clear H)
  | H : Bool.eqb ?u ?v = true |- _ =>
      (let J := fresh "J" in pose proof (proj1 (Bool.eqb_true_iff u v) H) as J; clear H; (subst))
  | H : String.eqb ?x ?y = true |- _ =>
      (let J := fresh "J" in pose proof (proj1 (String.eqb_eq x y) H) as J; clear H; (subst))
  end.

Local Lemma ground_compare_type (a b : expr) p q n :
  compare_raw p q n a b = true -> ground_type a = ground_type b.
Proof.
  revert b p q n.
  induction a; intros other p q n E; destruct other; simpl in *; try discriminate;
    split_compare; try reflexivity.
  - now rewrite (IHa1 other1 p q n), (IHa2 other2 p q n).
  - now rewrite (IHa1 other1 p q n), (IHa2 other2 p q n).
Qed.

Local Lemma ground_compare_value (a b : expr) p q n :
  compare_raw p q n a b = true -> ground_value a = ground_value b.
Proof.
  revert b p q n.
  induction a; intros other p q n E; destruct other; simpl in *; try discriminate;
    split_compare; try reflexivity.
  - now rewrite (IHa1 other1 p q n), (IHa2 other2 p q n).
  - f_equal; eauto using ground_compare_type.
Qed.

Local Lemma renamed_binder_env n p ρ z u :
  String.length (p u) < n ->
  (forall z u, p z = p u -> z = u) ->
  under_name (fresh n) ρ (swap (p z) (fresh n) (p u)) =
  under_name z (fun u => ρ (p u)) u.
Proof.
  intros Hu Hp. unfold under_name, insert_name.
  destruct (String.eqb u z) eqn:E.
  - apply String.eqb_eq in E; subst; now rewrite swap_left, String.eqb_refl.
  - apply String.eqb_neq in E.
    assert (p u <> fresh n) as F by (intros J; rewrite J, fresh_length in Hu; lia).
    rewrite swap_fresh_other by (auto; intros J; apply E, Hp, J).
    apply String.eqb_neq in F. now rewrite F.
Qed.

Local Lemma bounded_swap a n p z :
  bounded_permutation a n p ->
  bounded_permutation a (S n) (fun u => swap (p z) (fresh n) (p u)).
Proof.
  intros H u Hu. specialize (H u Hu). unfold swap.
  destruct (String.eqb (p u) (p z)); [rewrite fresh_length; lia|].
  destruct (String.eqb (p u) (fresh n)) eqn:E; auto with arith.
  apply String.eqb_eq in E. rewrite E, fresh_length in H. lia.
Qed.

Local Lemma quote_compare (a b : expr) p q n ρ :
  bounded_permutation a n p ->
  bounded_permutation b n q ->
  (forall z u, p z = p u -> z = u) ->
  (forall z u, q z = q u -> z = u) ->
  compare_raw p q n a b = true ->
  quote a (fun u => ρ (p u)) = quote b (fun u => ρ (q u)).
Proof.
  revert b p q n ρ.
  induction a; intros other p q n ρ Ha Hb Hp Hq E; destruct other;
    simpl in E |- *; try discriminate; split_compare; try congruence.
  all: try solve [f_equal; f_equal; eauto using ground_compare_type, ground_compare_value].
  all: f_equal; try match goal with |- Bind _ = Bind _ => f_equal end.
  all: try solve [
    match goal with
    | IH : forall _ _ _ _ _, _ -> _ -> _ -> _ -> _ -> quote ?a _ = _
      |- quote ?a _ = _ =>
        eapply IH
    end; try eassumption;
    (intros u Hu; first [apply Ha | apply Hb]; simpl; lia)].
  all: lazymatch goal with
  | IH : forall _ _ _ _ _, _ -> _ -> _ -> _ -> _ -> quote ?a _ = _
    |- quote ?a (under_name ?za _) = quote ?b (under_name ?zb _) =>
    transitivity (quote a (fun u => under_name (fresh n) ρ (swap (p za) (fresh n) (p u))));
      [symmetry; apply quote_ext; intros; apply renamed_binder_env;
       [apply Ha; simpl; lia|exact Hp]|];
    transitivity (quote b (fun u => under_name (fresh n) ρ (swap (q zb) (fresh n) (q u))));
      [eapply (IH b (fun u => swap (p za) (fresh n) (p u)) (fun u => swap (q zb) (fresh n) (q u)) (S n) (under_name (fresh n) ρ)); [apply (bounded_swap a n p za); unfold bounded_permutation; intros; apply Ha; simpl; lia
                 |apply (bounded_swap b n q zb); unfold bounded_permutation; intros; apply Hb; simpl; lia
                 |intros; eauto using swap_injective
                 |intros; eauto using swap_injective
                 |eassumption]
      |apply quote_ext; intros; apply renamed_binder_env;
       [apply Hb; simpl; lia|exact Hq]]
  end.
Qed.

Local Lemma quote_alpha (a b : expr) ρ : alpha a b -> quote a ρ = quote b ρ.
Proof.
  unfold alpha. apply quote_compare; try congruence;
    intros ? ?; unfold bounded_permutation in *; simpl in *; lia.
Qed.

Local Definition of_name (x : atom) := Var (free x).

Local Definition put_bound a v :=
  match v with
  | bound 0 => a
  | bound (S j) => Var (bound j)
  | free x => Var (free x)
  end.

Local Definition instantiate a body := replace (put_bound a) body.

Local Lemma instantiate_replace σ a body :
  replace σ (instantiate a body) =
  instantiate (replace σ a) (replace (up_sub σ) body).
Proof.
  unfold instantiate. rewrite !replace_compose.
  apply replace_ext. intros [[|j]|x]; simpl; auto;
    rewrite replace_rename; symmetry.
  all: etransitivity; [apply replace_ext; intros []; reflexivity|apply replace_id].
Qed.

Local Lemma instantiate_quote x a e ρ :
  instantiate a (quote e (under_name x ρ)) =
  quote e (insert_name x a ρ).
Proof.
  unfold instantiate. rewrite quote_replace. apply quote_ext; intros y _.
  unfold under_name, insert_name.
  destruct (String.eqb y x); simpl; auto.
  rewrite replace_rename. etransitivity; [apply replace_ext; intros []; reflexivity|apply replace_id].
Qed.

Local Lemma quote_open_fresh x z a ρ :
  max_name a < String.length x ->
  quote (subst z (EFVar x) a) (under_name x ρ) =
  quote a (under_name z ρ).
Proof.
  intros H. rewrite quote_subst; simpl. apply quote_ext; intros y Hy.
  unfold under_name, insert_name.
  rewrite String.eqb_refl. destruct (String.eqb y z); auto.
  destruct (String.eqb y x) eqn:E; auto.
  apply String.eqb_eq in E; subst. lia.
Qed.

Local Lemma name_outside L n :
  exists x, x ∉ L /\ n < String.length x.
Proof.
  pose (m := fold_right (fun x n => Nat.max (String.length x) n) n (elements L)).
  exists (fresh (S m)). rewrite fresh_length.
  assert (forall x, x ∈ elements L -> String.length x <= m) as H.
  { unfold m. induction (elements L) as [|a l IH]; simpl; intros x E.
    - set_solver.
    - apply elem_of_cons in E as [->|E]; auto with arith.
      apply IH in E; lia. }
  split.
  - intros E. apply elem_of_elements in E.
    specialize (H _ E). rewrite fresh_length in H. lia.
  - clear H; subst m. induction (elements L); simpl in *; lia.
Qed.

(* Conversion can erase tape, the term annotations, and the two modes
   of boolean and sum elimination. Type constructors retain their tags. *)
Local Fixpoint erase_ground (a : expr) : syntax :=
  match a with
  | EUnitV => Null NUnitV
  | EBoxedLit b => Null (NLit b)
  | EPair a b => Binary BPair (erase_ground a) (erase_ground b)
  | EBoxedInj b _ v => Binary (BInj false b) (Null NUnitT) (erase_ground v)
  | _ => Null NUnitT
  end.

Local Fixpoint erase (a : syntax) : syntax :=
  match a with
  | Var v => Var v
  | Bind a => Bind (erase a)
  | Null (NBoxedLit b) => Null (NLit b)
  | Null (NBoxedInj b _ (Some v)) =>
      Binary (BInj false b) (Null NUnitT) (erase_ground v)
  | Null k => Null k
  | Unary (UProj b) a => Unary (UProj b) (erase a)
  | Unary _ a => erase a
  | Binary (BAbs _) _ b => erase b
  | Binary BLet a b => Binary BApp (erase b) (erase a)
  | Binary (BInj _ b) _ a => Binary (BInj false b) (Null NUnitT) (erase a)
  | Binary k a b => Binary k (erase a) (erase b)
  | Ternary (TMatch _) a b c => Ternary (TMatch false) (erase a) (erase b) (erase c)
  | Ternary _ a b c => Ternary (TBranch false) (erase a) (erase b) (erase c)
  end.

Local Lemma erase_ground_rename a ρ : rename ρ (erase_ground a) = erase_ground a.
Proof. induction a; simpl; f_equal; auto. Qed.

Local Lemma erase_ground_replace a σ : replace σ (erase_ground a) = erase_ground a.
Proof. induction a; simpl; f_equal; auto. Qed.

Local Lemma erase_rename a ρ : erase (rename ρ a) = rename ρ (erase a).
Proof.
  revert ρ; induction a; intros ρ; simpl; f_equal; auto.
  - destruct n; simpl; auto; destruct o0; simpl; now rewrite ?erase_ground_rename.
  - destruct u; simpl; now rewrite IHa.
  - destruct b; simpl; now rewrite ?IHa1, ?IHa2.
  - destruct t; simpl; now rewrite IHa1, IHa2, IHa3.
Qed.

Local Lemma erase_replace a σ :
  erase (replace σ a) = replace (fun v => erase (σ v)) (erase a).
Proof.
  revert σ; induction a; intros σ; simpl; try reflexivity.
  - f_equal. rewrite IHa. apply replace_ext. intros [[|j]|x]; simpl;
      now rewrite ?erase_rename.
  - destruct n; simpl; auto; destruct o0; simpl; now rewrite ?erase_ground_replace.
  - destruct u; simpl; now rewrite IHa.
  - destruct b; simpl; now rewrite ?IHa1, ?IHa2.
  - destruct t; simpl; now rewrite IHa1, IHa2, IHa3.
Qed.

Local Lemma erase_instantiate a body :
  erase (instantiate a body) = instantiate (erase a) (erase body).
Proof.
  unfold instantiate. rewrite erase_replace. apply replace_ext.
  intros [[|j]|x]; reflexivity.
Qed.

Local Definition delta (Σ : gctx) (x : atom) : option syntax :=
  match Σ !! x with
  | Some (DFun _ e) => Some (erase (quote e of_name))
  | Some (DOADT z _ e) => Some (Bind (erase (quote e (under_name z of_name))))
  | _ => None
  end.

Local Definition agree (Γ : tctx) (ρ θ : atom -> syntax) :=
  forall x T, Γ !! x = Some T -> ρ x = θ x.

Local Definition supported Γ e :=
  forall ρ θ, agree Γ ρ θ -> quote e ρ = quote e θ.

Local Lemma supported_bind Γ z e T L ρ θ :
  (forall x, x ∉ L -> supported (<[x:=T]>Γ) (subst z (EFVar x) e)) ->
  agree Γ ρ θ -> quote e (under_name z ρ) = quote e (under_name z θ).
Proof.
  intros H J.
  destruct (name_outside L (max_name e)) as [x [Hx Hfresh]].
  rewrite <- (quote_open_fresh x z e ρ Hfresh), <- (quote_open_fresh x z e θ Hfresh).
  apply H; auto.
  intros y t Hy.
  unfold under_name, insert_name.
  destruct (String.eqb y x) eqn:E; auto.
  apply String.eqb_neq in E. rewrite lookup_insert_ne in Hy by congruence.
  now rewrite (J y t Hy).
Qed.

Scheme typing_mut := Induction for typing Sort Prop
  with kinding_mut := Induction for kinding Sort Prop.

Local Lemma judgments_supported Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> supported Γ e) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> supported Γ τ).
Proof.
  split; [apply typing_mut with (P0 := fun Γ e _ _ => supported Γ e)
         |apply kinding_mut with (P := fun Γ e _ _ _ => supported Γ e)];
    unfold supported in *; intros; simpl; try reflexivity; auto.
  all: try solve [eapply H0; eassumption].
  all: try solve [f_equal; eauto].
  all: f_equal; try (f_equal; eapply supported_bind; eassumption); eauto.
Qed.

Local Lemma empty_agree ρ θ : agree ∅ ρ θ.
Proof. intros x t H; rewrite lookup_empty in H; discriminate. Qed.

Local Lemma fun_closed Σ x l τ e :
  gctx_typing Σ -> Σ !! x = Some (DFun (l, τ) e) ->
  forall ρ θ, quote e ρ = quote e θ.
Proof.
  intros H J ρ θ. unfold gctx_typing in H.
  pose proof (H x _ J) as K. inversion K; subst.
  eapply (proj1 (judgments_supported Σ)); eauto using empty_agree.
Qed.

Local Lemma oadt_closed Σ X z τ e :
  gctx_typing Σ -> Σ !! X = Some (DOADT z τ e) ->
  forall ρ θ, quote e (under_name z ρ) = quote e (under_name z θ).
Proof.
  intros H J ρ θ. unfold gctx_typing in H.
  pose proof (H X _ J) as K. inversion K; subst.
  eapply supported_bind with (Γ := ∅).
  - intros x Hx. rewrite insert_empty.
    eapply (proj2 (judgments_supported Σ)); eauto.
  - apply empty_agree.
Qed.

Local Definition erase_free (_ : variable) := Null NUnitT.

Local Lemma delta_closed Σ x a σ :
  gctx_typing Σ -> delta Σ x = Some a -> replace σ a = a.
Proof.
  intros H J.
  assert (replace erase_free a = a) as C.
  { unfold delta in J.
    destruct (Σ !! x) as [[τ|[l τ] e|z τ e]|] eqn:E; inversion J; subst; clear J.
      change (replace (fun v => erase (erase_free v)) (erase (quote e of_name)) = erase (quote e of_name)).
    - rewrite <- (erase_replace (quote e of_name) erase_free), quote_replace.
      f_equal; eauto using fun_closed.
    - change (replace erase_free (erase (Bind (quote e (under_name z of_name)))) =
              erase (Bind (quote e (under_name z of_name)))).
      rewrite <- (erase_replace _ erase_free). simpl. f_equal. f_equal.
      rewrite quote_replace.
      transitivity (quote e (under_name z (fun _ => Null NUnitT))).
      + apply quote_ext. intros y _. unfold under_name, insert_name.
        destruct (String.eqb y z); reflexivity.
      + eauto using oadt_closed. }
  rewrite <- C at 1. rewrite replace_compose. exact C.
Qed.

Inductive parallel (Σ : gctx) : syntax -> syntax -> Prop :=
| PId a : parallel Σ a a
| PDelta x a : delta Σ x = Some a -> parallel Σ (Null (NGlobal x)) a
| PBind a a' : parallel Σ a a' -> parallel Σ (Bind a) (Bind a')
| PUnary k a a' : parallel Σ a a' -> parallel Σ (Unary k a) (Unary k a')
| PBinary k a a' c c' :
    parallel Σ a a' -> parallel Σ c c' -> parallel Σ (Binary k a c) (Binary k a' c')
| PTernary k a a' c c' d d' :
    parallel Σ a a' -> parallel Σ c c' -> parallel Σ d d' ->
    parallel Σ (Ternary k a c d) (Ternary k a' c' d')
| PBeta a a' c c' :
    parallel Σ a a' -> parallel Σ c c' ->
    parallel Σ (Binary BApp (Bind a) c) (instantiate c' a')
| PProjection b a a' c c' :
    parallel Σ a a' -> parallel Σ c c' ->
    parallel Σ (Unary (UProj b) (Binary BPair a c)) (if b then a' else c')
| PBranch b a a' c c' :
    parallel Σ a a' -> parallel Σ c c' ->
    parallel Σ (Ternary (TBranch false) (Null (NLit b)) a c) (if b then a' else c')
| PMatch b τ v v' a a' c c' :
    parallel Σ v v' -> parallel Σ a a' -> parallel Σ c c' ->
    parallel Σ (Ternary (TMatch false) (Binary (BInj false b) τ v) a c)
      (Binary BApp (if b then a' else c') v').

Local Hint Constructors parallel : parallel.

Local Definition conversion Σ (a c : syntax) : Prop :=
  exists d, rtc (parallel Σ) a d /\ rtc (parallel Σ) c d.

Local Fixpoint develop Σ a : syntax :=
  match a with
  | Null (NGlobal x) => default a (delta Σ x)
  | Bind a => Bind (develop Σ a)
  | Unary (UProj b) (Binary BPair a c) =>
      if b then develop Σ a else develop Σ c
  | Unary k a => Unary k (develop Σ a)
  | Binary BApp (Bind a) c => instantiate (develop Σ c) (develop Σ a)
  | Binary k a c => Binary k (develop Σ a) (develop Σ c)
  | Ternary (TBranch false) (Null (NLit b)) a c =>
      if b then develop Σ a else develop Σ c
  | Ternary (TMatch false) (Binary (BInj false b) _ v) a c =>
      Binary BApp (if b then develop Σ a else develop Σ c) (develop Σ v)
  | Ternary k a c d => Ternary k (develop Σ a) (develop Σ c) (develop Σ d)
  | _ => a
  end.

Local Fixpoint syntax_size a : nat :=
  match a with
  | Var _ | Null _ => 1
  | Bind a | Unary _ a => 1 + syntax_size a
  | Binary _ a c => 1 + syntax_size a + syntax_size c
  | Ternary _ a c d => 1 + syntax_size a + syntax_size c + syntax_size d
  end.

Local Lemma develops Σ a : parallel Σ a (develop Σ a).
Proof.
  induction a as [a IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ syntax_size)); destruct a; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
  - destruct n; simpl; try apply PId.
    destruct (delta Σ a) eqn:E; eauto with parallel.
  - destruct u; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
    destruct a; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
    destruct b0; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
  - destruct b; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
    destruct a1; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
  - destruct t; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
    + destruct b; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
      destruct a1; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
      destruct n; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
    + destruct b; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
      destruct a1; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
      destruct b; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
      destruct b; simpl; try solve [constructor; apply IH; unfold Wf_nat.ltof; simpl; lia].
Qed.

Local Lemma rename_instantiate ρ a body :
  rename ρ (instantiate a body) =
  instantiate (rename ρ a) (rename (up_ren ρ) body).
Proof.
  unfold instantiate. rewrite rename_replace, replace_rename.
  apply replace_ext. intros [[|j]|x]; simpl; auto;
    try destruct (ρ (bound j)); try destruct (ρ (free x)); reflexivity.
Qed.

Local Lemma parallel_rename Σ a a' ρ :
  gctx_typing Σ -> parallel Σ a a' ->
  parallel Σ (rename ρ a) (rename ρ a').
Proof.
  intros H G; revert ρ.
  induction G; intros ρ; simpl; eauto with parallel.
  - rewrite <- (replace_id (rename ρ a)), replace_rename.
    rewrite (delta_closed Σ x a (fun v => Var (ρ v)) H H0).
    now apply PDelta.
  - rewrite rename_instantiate. eauto with parallel.
  - destruct b; simpl; [eapply (PProjection Σ true)|eapply (PProjection Σ false)]; eauto.
  - destruct b; simpl; [eapply (PBranch Σ true)|eapply (PBranch Σ false)]; eauto.
  - destruct b; simpl; [eapply (PMatch Σ true)|eapply (PMatch Σ false)]; eauto.
Qed.

Local Lemma replace_parallel Σ a σ θ :
  gctx_typing Σ ->
  (forall v, parallel Σ (σ v) (θ v)) ->
  parallel Σ (replace σ a) (replace θ a).
Proof.
  intros H; revert σ θ.
  induction a; intros σ θ J; simpl; eauto with parallel.
  constructor. apply IHa. intros [[|j]|x]; simpl; eauto using parallel_rename with parallel.
Qed.

Local Lemma parallel_replace Σ a a' σ θ :
  gctx_typing Σ ->
  parallel Σ a a' ->
  (forall v, parallel Σ (σ v) (θ v)) ->
  parallel Σ (replace σ a) (replace θ a').
Proof.
  intros H G; revert σ θ.
  induction G; intros σ θ J; simpl; eauto using replace_parallel with parallel.
  - rewrite (delta_closed Σ x a θ H H0). eauto with parallel.
  - constructor. apply IHG. intros [[|j]|x]; simpl; eauto using parallel_rename with parallel.
  - rewrite instantiate_replace. apply PBeta; auto.
    apply IHG1. intros [[|j]|x]; simpl; eauto using parallel_rename with parallel.
  - destruct b; simpl; [eapply (PProjection Σ true)|eapply (PProjection Σ false)]; eauto.
  - destruct b; simpl; [eapply (PBranch Σ true)|eapply (PBranch Σ false)]; eauto.
  - destruct b; simpl; [eapply (PMatch Σ true)|eapply (PMatch Σ false)]; eauto.
Qed.

Local Ltac invert_parallel_hypotheses :=
  repeat match goal with
   | H : parallel _ (Bind _) _ |- _ => inversion H; subst; clear H
   | H : parallel _ (Unary _ _) _ |- _ => inversion H; subst; clear H
   | H : parallel _ (Binary BPair _ _) _ |- _ => inversion H; subst; clear H
   | H : parallel _ (Binary (BInj _ _) _ _) _ |- _ => inversion H; subst; clear H
   | H : parallel _ (Null (NLit _)) _ |- _ => inversion H; subst; clear H
  end.

Local Lemma parallel_triangle Σ a a' :
  gctx_typing Σ -> parallel Σ a a' -> parallel Σ a' (develop Σ a).
Proof.
  intros H G.
  induction G; simpl; eauto using develops with parallel.
  - rewrite H0; apply PId.
  - destruct k; simpl; eauto with parallel.
    destruct a; simpl in *; eauto with parallel.
    destruct b0; simpl in *; eauto with parallel.
    invert_parallel_hypotheses; destruct b; simpl in *;
      first [eapply (PProjection Σ true) | eapply (PProjection Σ false)];
      eauto using develops with parallel.
  - destruct k; simpl; eauto with parallel.
    destruct a; simpl in *; eauto with parallel.
    invert_parallel_hypotheses; eauto using develops with parallel.
  - destruct k; simpl; eauto with parallel; destruct b; simpl; eauto with parallel;
      destruct a; simpl in *; eauto with parallel.
    + destruct n; simpl in *; eauto with parallel.
      invert_parallel_hypotheses; destruct b; simpl in *; first [eapply (PBranch Σ true) | eapply (PBranch Σ false)]; eauto using develops with parallel.
    + destruct b; simpl in *; eauto with parallel.
      destruct b; simpl in *; eauto with parallel.
      invert_parallel_hypotheses; destruct b0; simpl in *;
        first [eapply (PMatch Σ true) | eapply (PMatch Σ false)]; eauto using develops with parallel.
  - unfold instantiate at 1 2. eapply parallel_replace; eauto.
    intros [[|j]|x]; simpl; eauto with parallel.
  - destruct b; auto.
  - destruct b; auto.
  - destruct b; eauto with parallel.
Qed.

Local Lemma parallel_confluent Σ :
  gctx_typing Σ -> confluent (parallel Σ).
Proof.
  intros H. apply diamond_confluent. intros a b c P Q.
  exists (develop Σ a); split; now apply parallel_triangle.
Qed.

Local Lemma conversion_trans Σ a c d :
  gctx_typing Σ -> conversion Σ a c -> conversion Σ c d -> conversion Σ a d.
Proof.
  intros H [u [A C]] [v [C' D]].
  destruct (parallel_confluent Σ H _ _ _ C C') as [w [U V]].
  exists w; split; eauto using rtc_trans.
Qed.

Local Lemma conversion_refl Σ a : conversion Σ a a.
Proof. exists a; split; constructor. Qed.

Local Lemma conversion_sym Σ a c : conversion Σ a c -> conversion Σ c a.
Proof. intros [d [? ?]]; exists d; auto. Qed.

Local Lemma parallel_conversion Σ a c : parallel Σ a c -> conversion Σ a c.
Proof. intros P; exists c; split; eauto using rtc_l, rtc_refl. Qed.

Local Lemma conversion_replace Σ a c σ :
  gctx_typing Σ -> conversion Σ a c ->
  conversion Σ (replace σ a) (replace σ c).
Proof.
  intros H [d [A C]]; exists (replace σ d); split;
    [induction A|induction C]; eauto using rtc_refl, rtc_l, parallel_replace with parallel.
Qed.

Local Lemma rtc_Bind Σ a c :
  rtc (parallel Σ) a c -> rtc (parallel Σ) (Bind a) (Bind c).
Proof. induction 1; eauto using rtc_refl, rtc_l with parallel. Qed.

Local Lemma rtc_Unary Σ k a c :
  rtc (parallel Σ) a c -> rtc (parallel Σ) (Unary k a) (Unary k c).
Proof. induction 1; eauto using rtc_refl, rtc_l with parallel. Qed.

Local Lemma rtc_Binary Σ k a a' c c' :
  rtc (parallel Σ) a a' -> rtc (parallel Σ) c c' ->
  rtc (parallel Σ) (Binary k a c) (Binary k a' c').
Proof.
  intros A C; induction A; eauto using rtc_l with parallel.
  induction C; eauto using rtc_refl, rtc_l with parallel.
Qed.

Local Lemma rtc_Ternary Σ k a a' c c' d d' :
  rtc (parallel Σ) a a' -> rtc (parallel Σ) c c' -> rtc (parallel Σ) d d' ->
  rtc (parallel Σ) (Ternary k a c d) (Ternary k a' c' d').
Proof.
  intros A C D; induction A; eauto using rtc_l with parallel.
  induction C; eauto using rtc_l with parallel.
  induction D; eauto using rtc_refl, rtc_l with parallel.
Qed.

Local Lemma conversion_Bind Σ a c :
  conversion Σ a c -> conversion Σ (Bind a) (Bind c).
Proof. intros [d [? ?]]; exists (Bind d); eauto using rtc_Bind. Qed.

Local Lemma conversion_Unary Σ k a c :
  conversion Σ a c -> conversion Σ (Unary k a) (Unary k c).
Proof. intros [d [? ?]]; exists (Unary k d); eauto using rtc_Unary. Qed.

Local Lemma conversion_Binary Σ k a a' c c' :
  conversion Σ a a' -> conversion Σ c c' ->
  conversion Σ (Binary k a c) (Binary k a' c').
Proof.
  intros [u [? ?]] [v [? ?]]; exists (Binary k u v); eauto using rtc_Binary.
Qed.

Local Lemma conversion_Ternary Σ k a a' c c' d d' :
  conversion Σ a a' -> conversion Σ c c' -> conversion Σ d d' ->
  conversion Σ (Ternary k a c d) (Ternary k a' c' d').
Proof.
  intros [u [? ?]] [v [? ?]] [w [? ?]]; exists (Ternary k u v w); eauto using rtc_Ternary.
Qed.

Local Hint Resolve conversion_refl conversion_Bind conversion_Unary conversion_Binary
  conversion_Ternary parallel_conversion : conversion.

Local Definition core e ρ := erase (quote e ρ).

Local Lemma ground_type_correct ω : otval ω -> ground_type ω = Some ω.
Proof. induction 1; simpl; now rewrite ?IHotval1, ?IHotval2. Qed.

Local Lemma ground_value_correct v : oval v -> ground_value v = Some v.
Proof. induction 1; simpl; now rewrite ?IHoval, ?IHoval1, ?IHoval2, ?ground_type_correct. Qed.

Local Lemma ovalty_ground v ω : ovalty v ω -> oval v /\ otval ω.
Proof.
  induction 1 as [|b|v1 v2 ω1 ω2 A [Av Aω] B [Bv Bω]|b v a c A [Av Aω] B];
    try solve [split; constructor; assumption].
  destruct b; simpl in *; split; repeat constructor; assumption.
Qed.

Local Lemma erase_oval v ρ : oval v -> core v ρ = erase_ground v.
Proof.
  unfold core. induction 1; simpl; now rewrite ?IHoval1, ?IHoval2, ?ground_value_correct.
Qed.

Local Lemma conversion_open Σ z w e e' L ρ :
  (forall x, x ∉ L -> forall ρ,
    conversion Σ (core (subst z (EFVar x) e) ρ) (core (subst w (EFVar x) e') ρ)) ->
  conversion Σ (core e (under_name z ρ)) (core e' (under_name w ρ)).
Proof.
  intros H.
  destruct (name_outside L (Nat.max (max_name e) (max_name e'))) as [x [Hx Hfresh]].
  unfold core in *.
  rewrite <- (quote_open_fresh x z e ρ ltac:(lia)).
  rewrite <- (quote_open_fresh x w e' ρ ltac:(lia)).
  auto.
Qed.

Local Lemma beta_quoted Σ a z e ρ :
  conversion Σ (Binary BApp (Bind (core e (under_name z ρ))) (core a ρ))
    (core (subst z a e) ρ).
Proof.
  unfold core. rewrite quote_subst, <- instantiate_quote, erase_instantiate.
  eauto with parallel conversion.
Qed.

Local Lemma conv_branch Σ b a c :
  conversion Σ (Ternary (TBranch false) (Null (NLit b)) a c) (if b then a else c).
Proof. eauto with parallel conversion. Qed.

Local Lemma conv_case Σ b τ v a c :
  conversion Σ (Ternary (TMatch false) (Binary (BInj false b) τ v) a c)
    (Binary BApp (if b then a else c) v).
Proof. eauto with parallel conversion. Qed.

Local Hint Resolve beta_quoted conv_branch conv_case conversion_open : conversion.

Local Ltac branch_conversion :=
  eapply conversion_trans; [eassumption|apply conv_branch|].

Local Ltac case_conversion :=
  eapply conversion_trans; [eassumption|apply conv_case|].

Local Ltac core_beta :=
  eapply conversion_trans; [eassumption| |apply beta_quoted];
  apply conversion_Binary;
    [apply conversion_Bind; eapply conversion_open; eassumption|eauto with conversion].

Local Lemma pared_conversion Σ a c :
  gctx_typing Σ -> pared Σ a c -> forall ρ, conversion Σ (core a ρ) (core c ρ).
Proof.
  intros H P. induction P; intros ρ; cbn [core quote erase] in *.
  - core_beta.
  - destruct T as [l τ].
    unfold core; rewrite (fun_closed _ _ _ _ _ H H0 ρ of_name).
    apply parallel_conversion, PDelta. unfold delta. now rewrite H0.
  - eapply conversion_trans; [exact H| |apply beta_quoted].
    apply conversion_Binary; [|apply IHP].
    unfold core; rewrite (oadt_closed _ _ _ _ _ H H0 ρ of_name).
    apply parallel_conversion, PDelta. unfold delta. now rewrite H0.
  - core_beta.
  - eapply conversion_trans; [exact H|apply parallel_conversion; apply PProjection; apply PId|].
    destruct b; eauto.
  - eauto.
  - branch_conversion. destruct b; eauto.
  - case_conversion. destruct b; cbn; core_beta.
  - branch_conversion. destruct b; eauto.
  - apply conversion_refl.
  - rewrite ground_value_correct by assumption. rewrite <- (erase_oval v ρ) by assumption. apply conversion_refl.
  - branch_conversion. destruct b; eauto.
  - destruct (ovalty_ground _ _ H1) as [A A'].
    destruct (ovalty_ground _ _ H2) as [B B'].
    rewrite ground_value_correct by assumption. rewrite <- erase_oval with (ρ := ρ) by assumption.
    case_conversion.
    eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch].
    destruct b; cbn; core_beta.
  - destruct b; (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      (apply conversion_Binary; [branch_conversion; eauto|eauto]).
  - destruct b; (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      branch_conversion; eauto.
  - destruct b; (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      (apply conversion_Ternary; [branch_conversion; eauto|eauto|eauto]).
  - destruct b; (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      apply conversion_Unary; branch_conversion; eauto.
  - destruct b; (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      (apply conversion_Ternary;
      [branch_conversion; eauto
      |apply conversion_Bind; eapply conversion_open; eassumption
      |apply conversion_Bind; eapply conversion_open; eassumption]).
  - destruct b; (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      branch_conversion; eauto.
  - apply conversion_Ternary; eauto using conversion_refl.
  - apply conversion_Binary; eauto with conversion.
  - apply conversion_refl.
  - apply conversion_refl.
  - apply conversion_refl.
  - apply conversion_Binary; eauto with conversion.
    apply conversion_Bind; eapply conversion_open; eassumption.
  - apply conversion_Bind; eapply conversion_open; eassumption.
  - apply conversion_Binary; eauto with conversion.
  - apply conversion_Binary; eauto with conversion.
    apply conversion_Bind; eapply conversion_open; eassumption.
  - eauto.
  - apply conversion_Ternary; eauto with conversion.
  - apply conversion_Binary; eauto with conversion.
  - apply conversion_Binary; eauto with conversion.
  - apply conversion_Unary; eauto with conversion.
  - apply conversion_Binary; eauto with conversion.
  - apply conversion_Binary; eauto using conversion_refl.
  - apply conversion_Ternary; eauto;
      apply conversion_Bind; eapply conversion_open; eassumption.
  - eauto.
  - eauto.
  - apply conversion_Ternary; eauto.
  - eauto.
  - apply conversion_refl.
Qed.

Local Lemma pared_equiv_conversion Σ a c :
  gctx_typing Σ -> pared_equiv Σ a c -> forall ρ, conversion Σ (core a ρ) (core c ρ).
Proof.
  intros H E. induction E; intros ρ.
  - unfold core. rewrite (quote_alpha _ _ ρ H0). apply conversion_refl.
  - eapply conversion_trans; eauto using pared_conversion.
  - apply conversion_sym. eapply conversion_trans; eauto using pared_conversion, conversion_sym.
Qed.

(* An oblivious type retains its shape when computations within it reduce. *)
Inductive oblivious_shape (Σ : gctx) : syntax -> Prop :=
| OShapeUnit : oblivious_shape Σ (Null NUnitT)
| OShapeBool : oblivious_shape Σ (Null (NBool true))
| OShapeProd A B :
    oblivious_shape Σ A -> oblivious_shape Σ B ->
    oblivious_shape Σ (Binary BProd A B)
| OShapeSum A B :
    oblivious_shape Σ A -> oblivious_shape Σ B ->
    oblivious_shape Σ (Binary (BSum true) A B)
| OShapeApp f a :
    oblivious_function Σ f -> oblivious_shape Σ (Binary BApp f a)
| OShapeIf c a d :
    oblivious_shape Σ a -> oblivious_shape Σ d ->
    oblivious_shape Σ (Ternary (TBranch false) c a d)
| OShapeCase c a d :
    oblivious_function Σ a -> oblivious_function Σ d ->
    oblivious_shape Σ (Ternary (TMatch false) c a d)
with oblivious_function (Σ : gctx) : syntax -> Prop :=
| OFunBind a : oblivious_shape Σ a -> oblivious_function Σ (Bind a)
| OFunGlobal X z τ e :
    Σ !! X = Some (DOADT z τ e) ->
    oblivious_function Σ (Null (NGlobal X)).

(* The checked syntax retains the annotations and leakage labels used by
   evaluation. Its conversion rule compares erased types. *)
Local Definition type_environment := variable -> option (bool * syntax).

Local Definition shift_entry (T : bool * syntax) := (T.1, rename raise T.2).

Local Definition push (l : bool) (A : syntax) (Γ : type_environment) : type_environment :=
  fun v =>
    match v with
    | bound 0 => Some (l, rename raise A)
    | bound (S j) => shift_entry <$> Γ (bound j)
    | free x => shift_entry <$> Γ (free x)
    end.

Local Definition env (Γ : tctx) : type_environment :=
  fun v =>
    match v with
    | bound _ => None
    | free x => (fun T : lexpr => (T.1, core T.2 of_name)) <$> Γ !! x
    end.

Local Definition sum_branch motive b :=
  instantiate (Binary (BInj false b) (Null NUnitT) (Var (bound 0)))
    (rename (up_ren raise) motive).

Local Definition oblivious_type Σ A :=
  exists B, oblivious_shape Σ B /\ conversion Σ A B.

Inductive typed (Σ : gctx) : type_environment -> syntax -> bool -> syntax -> Prop :=
| DVar Γ v l A : Γ v = Some (l, A) -> typed Σ Γ (Var v) l A
| DUnit Γ : typed Σ Γ (Null NUnitV) false (Null NUnitT)
| DLiteral Γ b : typed Σ Γ (Null (NLit b)) false (Null (NBool false))
| DFunction Γ X l τ e :
    Σ !! X = Some (DFun (l, τ) e) ->
    typed Σ Γ (Null (NGlobal X)) l (core τ of_name)
| DAbs Γ a e l1 l2 A B :
    typed Σ (push l2 A Γ) e l1 B ->
    typed Σ Γ (Binary (BAbs l2) a (Bind e)) l1 (Binary (BPi l2) A (Bind B))
| DLet Γ a e l1 l2 A B :
    typed Σ Γ a l1 A ->
    typed Σ (push l1 A Γ) e l2 B ->
    typed Σ Γ (Binary BLet a (Bind e)) (orb l1 l2) (instantiate (erase a) B)
| DApp Γ f a l1 l2 A B :
    typed Σ Γ f l1 (Binary (BPi l2) A (Bind B)) ->
    typed Σ Γ a l2 A ->
    typed Σ Γ (Binary BApp f a) l1 (instantiate (erase a) B)
| DPair Γ a e l1 l2 A B :
    typed Σ Γ a l1 A -> typed Σ Γ e l2 B ->
    typed Σ Γ (Binary BPair a e) (orb l1 l2) (Binary BProd A B)
| DProj Γ b a l A B :
    typed Σ Γ a l (Binary BProd A B) ->
    typed Σ Γ (Unary (UProj b) a) l (if b then A else B)
| DInj Γ b a v l A B :
    typed Σ Γ v l (if b then A else B) ->
    typed Σ Γ (Binary (BInj false b) a v) l (Binary (BSum false) A B)
| DIfDep Γ c a e l1 l2 B :
    typed Σ Γ c false (Null (NBool false)) ->
    typed Σ Γ a l1 (instantiate (Null (NLit true)) B) ->
    typed Σ Γ e l2 (instantiate (Null (NLit false)) B) ->
    typed Σ Γ (Ternary (TBranch false) c a e) (orb l1 l2) (instantiate (erase c) B)
| DIf Γ c a e l0 l1 l2 A :
    typed Σ Γ c l0 (Null (NBool false)) ->
    typed Σ Γ a l1 A -> typed Σ Γ e l2 A ->
    typed Σ Γ (Ternary (TBranch false) c a e) (orb (orb l0 l1) l2) A
| DCaseDep Γ c a e l1 l2 A B C :
    typed Σ Γ c false (Binary (BSum false) A B) ->
    typed Σ (push false A Γ) a l1 (sum_branch C true) ->
    typed Σ (push false B Γ) e l2 (sum_branch C false) ->
    typed Σ Γ (Ternary (TMatch false) c (Bind a) (Bind e))
      (orb l1 l2) (instantiate (erase c) C)
| DCase Γ c a e l0 l1 l2 A B C :
    typed Σ Γ c l0 (Binary (BSum false) A B) ->
    typed Σ (push l0 A Γ) a l1 (rename raise C) ->
    typed Σ (push l0 B Γ) e l2 (rename raise C) ->
    typed Σ Γ (Ternary (TMatch false) c (Bind a) (Bind e)) (orb (orb l0 l1) l2) C
| DFold Γ X a l τ :
    Σ !! X = Some (DADT τ) -> typed Σ Γ a l (core τ of_name) ->
    typed Σ Γ (Unary (UFold X) a) l (Null (NGlobal X))
| DUnfold Γ X a l τ :
    Σ !! X = Some (DADT τ) -> typed Σ Γ a l (Null (NGlobal X)) ->
    typed Σ Γ (Unary (UUnfold X) a) l (core τ of_name)
| DSec Γ a l :
    typed Σ Γ a l (Null (NBool false)) ->
    typed Σ Γ (Unary USec a) l (Null (NBool true))
| DMux Γ c a e A :
    typed Σ Γ c false (Null (NBool true)) ->
    typed Σ Γ a false A -> typed Σ Γ e false A ->
    typed Σ Γ (Ternary TMultiplex c a e) false A
| DOInj Γ b a v A B :
    typed Σ Γ v false (if b then A else B) ->
    annotation Σ Γ a ->
    conversion Σ (erase a) (Binary (BSum true) A B) ->
    typed Σ Γ (Binary (BInj true b) a v) false (Binary (BSum true) A B)
| DOIf Γ c a e l1 l2 A :
    typed Σ Γ c false (Null (NBool true)) ->
    typed Σ Γ a l1 A -> typed Σ Γ e l2 A ->
    typed Σ Γ (Ternary (TBranch true) c a e) true A
| DOCase Γ c a e l1 l2 A B C :
    typed Σ Γ c false (Binary (BSum true) A B) ->
    typed Σ (push false A Γ) a l1 (rename raise C) ->
    typed Σ (push false B Γ) e l2 (rename raise C) ->
    typed Σ Γ (Ternary (TMatch true) c (Bind a) (Bind e)) true C
| DTape Γ a l A :
    typed Σ Γ a l A -> oblivious_type Σ A ->
    typed Σ Γ (Unary UTape a) false A
| DBoxLit Γ b : typed Σ Γ (Null (NBoxedLit b)) false (Null (NBool true))
| DBoxInj Γ b ω v :
    ovalty (EBoxedInj b ω v) ω ->
    typed Σ Γ (Null (NBoxedInj b (Some ω) (Some v))) false (core ω of_name)
| DConvert Γ a l l' A A' :
    typed Σ Γ a l' A' -> conversion Σ A' A -> l' ⊑ l ->
    typed Σ Γ a l A
with annotation (Σ : gctx) : type_environment -> syntax -> Prop :=
| DAnnUnit Γ : annotation Σ Γ (Null NUnitT)
| DAnnBool Γ : annotation Σ Γ (Null (NBool true))
| DAnnProd Γ (a b : syntax) : annotation Σ Γ a -> annotation Σ Γ b ->
    annotation Σ Γ (Binary BProd a b)
| DAnnSum Γ (a b : syntax) : annotation Σ Γ a -> annotation Σ Γ b ->
    annotation Σ Γ (Binary (BSum true) a b)
| DAnnOADT Γ X z τ e a :
    Σ !! X = Some (DOADT z τ e) -> typed Σ Γ a false (core τ of_name) ->
    annotation Σ Γ (Binary BApp (Null (NGlobal X)) a)
| DAnnIf Γ (c a b : syntax) :
    typed Σ Γ c false (Null (NBool false)) -> annotation Σ Γ a -> annotation Σ Γ b ->
    annotation Σ Γ (Ternary (TBranch false) c a b)
| DAnnCase Γ (c a b : syntax) A B :
    typed Σ Γ c false (Binary (BSum false) A B) ->
    annotation Σ (push false A Γ) a -> annotation Σ (push false B Γ) b ->
    annotation Σ Γ (Ternary (TMatch false) c (Bind a) (Bind b))
| DAnnLet Γ c a A :
    typed Σ Γ c false A -> annotation Σ (push false A Γ) a ->
    annotation Σ Γ (Binary BLet c (Bind a)).

Local Lemma rename_as_replace ρ a :
  rename ρ a = replace (fun v => Var (ρ v)) a.
Proof. now rewrite <- replace_rename, replace_id. Qed.

Local Lemma instantiate_shift v A : instantiate v (rename raise A) = A.
Proof.
  unfold instantiate. rewrite replace_rename.
  etransitivity; [apply replace_ext; intros []; reflexivity|apply replace_id].
Qed.

Local Lemma shift_sum_branch σ B b :
  replace (up_sub σ) (sum_branch B b) = sum_branch (replace (up_sub σ) B) b.
Proof.
  unfold sum_branch. rewrite instantiate_replace. simpl.
  f_equal. rewrite replace_rename, rename_replace.
  apply replace_ext. intros [[|[|n]]|x]; simpl; auto;
    rewrite !rename_compose; apply rename_ext; intros v; destruct v; reflexivity.
Qed.

Local Lemma instantiate_sum_branch a B b :
  instantiate a (sum_branch B b) =
  instantiate (Binary (BInj false b) (Null NUnitT) a) B.
Proof.
  unfold sum_branch. unfold instantiate at 1. rewrite instantiate_replace. simpl. f_equal.
  rewrite replace_rename.
  transitivity (replace Var B); [apply replace_ext; intros [[|j]|x]; reflexivity|apply replace_id].
Qed.

Scheme shape_mut := Induction for oblivious_shape Sort Prop
  with shape_fun_mut := Induction for oblivious_function Sort Prop.

Local Lemma oblivious_shape_replace Σ :
  (forall a, oblivious_shape Σ a -> forall σ, oblivious_shape Σ (replace σ a)) /\
  (forall a, oblivious_function Σ a -> forall σ, oblivious_function Σ (replace σ a)).
Proof.
  split; [apply (shape_mut Σ (fun a _ => forall σ, oblivious_shape Σ (replace σ a))
                    (fun a _ => forall σ, oblivious_function Σ (replace σ a)))
         |apply (shape_fun_mut Σ (fun a _ => forall σ, oblivious_shape Σ (replace σ a))
                    (fun a _ => forall σ, oblivious_function Σ (replace σ a)))];
    simpl; intros; eauto using oblivious_shape, oblivious_function.
Qed.

Local Lemma rtc_type_binary Σ k a c d :
  (k = BProd \/ (exists l, k = BSum l) \/ (exists l, k = BPi l)) ->
  rtc (parallel Σ) (Binary k a c) d ->
  exists a' c', d = Binary k a' c' /\ rtc (parallel Σ) a a' /\ rtc (parallel Σ) c c'.
Proof.
  intros K H. remember (Binary k a c) as u eqn:E.
  revert k a c K E. induction H; intros k a c K ->.
  - exists a, c; repeat split; apply rtc_refl.
  - inversion H; subst.
    + eauto.
    + destruct (IHrtc _ _ _ K eq_refl) as [a'' [c'' [-> [A C]]]].
      exists a'', c''; split; auto; split; eauto using rtc_l.
    + destruct K as [K|[[l K]|[l K]]]; discriminate.
Qed.

Local Lemma rtc_type_bind Σ a d :
  rtc (parallel Σ) (Bind a) d ->
  exists a', d = Bind a' /\ rtc (parallel Σ) a a'.
Proof.
  intros H. remember (Bind a) as u eqn:E.
  revert a E. induction H; intros a ->.
  - exists a; split; auto using rtc_refl.
  - inversion H; subst; eauto using rtc_l.
    destruct (IHrtc _ eq_refl) as [? [-> ?]].
    eauto using rtc_l.
Qed.

Local Lemma rtc_type_null Σ k c :
  (forall x, k = NGlobal x -> delta Σ x = None) ->
  rtc (parallel Σ) (Null k) c -> c = Null k.
Proof.
  intros K H. remember (Null k) as u eqn:E.
  revert k K E. induction H; intros k K ->; auto.
  inversion H; subst.
  - now apply (IHrtc k K).
  - match goal with J : delta _ _ = Some _ |- _ => rewrite K in J by reflexivity; discriminate end.
Qed.

Local Lemma conversion_type_binary Σ k k' a c d f :
  (k = BProd \/ (exists l, k = BSum l) \/ (exists l, k = BPi l)) ->
  (k' = BProd \/ (exists l, k' = BSum l) \/ (exists l, k' = BPi l)) ->
  conversion Σ (Binary k a c) (Binary k' d f) ->
  k = k' /\ conversion Σ a d /\ conversion Σ c f.
Proof.
  intros K K' [u [U V]].
  destruct (rtc_type_binary _ _ _ _ _ K U) as [a' [c' [-> [A C]]]].
  destruct (rtc_type_binary _ _ _ _ _ K' V) as [d' [f' [E [D F]]]].
  inversion E; subst. split; auto. split; eexists; eauto.
Qed.

Local Lemma conversion_type_bind Σ a c :
  conversion Σ (Bind a) (Bind c) -> conversion Σ a c.
Proof.
  intros [d [A C]].
  destruct (rtc_type_bind _ _ _ A) as [a' [-> A']].
  destruct (rtc_type_bind _ _ _ C) as [c' [E C']].
  inversion E; subst. eexists; eauto.
Qed.

Local Lemma conversion_type_null Σ k k' :
  (forall x, k = NGlobal x -> delta Σ x = None) ->
  (forall x, k' = NGlobal x -> delta Σ x = None) ->
  conversion Σ (Null k) (Null k') -> k = k'.
Proof.
  intros K K' [u [U V]].
  rewrite (rtc_type_null _ _ _ K U) in V.
  pose proof (rtc_type_null _ _ _ K' V) as E. now inversion E.
Qed.

Local Lemma conversion_null_binary Σ k k' a c :
  (forall x, k = NGlobal x -> delta Σ x = None) ->
  (k' = BProd \/ (exists l, k' = BSum l) \/ (exists l, k' = BPi l)) ->
  conversion Σ (Null k) (Binary k' a c) -> False.
Proof.
  intros K K' [u [U V]].
  rewrite (rtc_type_null _ _ _ K U) in V.
  destruct (rtc_type_binary _ _ _ _ _ K' V) as [? [? [E _]]]; discriminate.
Qed.

Local Ltac kind_oblivious :=
  repeat match goal with
  | H : _ ⊑ _ |- _ => unfold sqsubseteq, kind_le, join, kind_join in H
  end; simpl in *; intuition congruence.

Local Lemma kinding_shape Σ Γ a K :
  kinding Σ Γ a K -> K = KAny \/ K = KObliv ->
  forall ρ, oblivious_shape Σ (core a ρ).
Proof.
  intros H. induction H; intros J ρ; cbn [core quote erase] in *;
    try solve [intuition discriminate];
    try solve [constructor; eauto].
  - destruct l; simpl in *; [constructor|intuition discriminate].
  - destruct κ; cbn [join kind_join] in J; intuition discriminate.
  - apply OShapeApp; eauto using oblivious_function.
  - apply OShapeCase.
    + apply OFunBind.
      destruct (name_outside L1 (max_name τ1)) as [x [Hx Hmax]].
      unfold core in *.
      rewrite <- (quote_open_fresh x z τ1 ρ Hmax). eauto.
    + apply OFunBind.
      destruct (name_outside L2 (max_name τ2)) as [x [Hx Hmax]].
      unfold core in *.
      rewrite <- (quote_open_fresh x u τ2 ρ Hmax). eauto.
  - apply OShapeApp, OFunBind.
    destruct (name_outside L (max_name τ)) as [x [Hx Hmax]].
    unfold core in *.
    rewrite <- (quote_open_fresh x z τ ρ Hmax). eauto.
  - apply IHkinding. destruct κ, κ'; kind_oblivious.
Qed.

Local Lemma oblivious_delta Σ X a :
  gctx_typing Σ ->
  oblivious_function Σ (Null (NGlobal X)) ->
  delta Σ X = Some a -> oblivious_function Σ a.
Proof.
  intros H F J. inversion F; subst. unfold delta in J; rewrite H1 in J.
  inversion J; subst. apply OFunBind.
  pose proof (H _ _ H1) as K; inversion K; subst.
  destruct (name_outside L (max_name e)) as [x [Hx Hmax]].
  unfold core. rewrite <- (quote_open_fresh x z e of_name Hmax).
  eapply kinding_shape; eauto.
Qed.

Local Lemma oblivious_shape_parallel Σ :
  gctx_typing Σ ->
  (forall a c, parallel Σ a c ->
    (oblivious_shape Σ a -> oblivious_shape Σ c) /\
  (oblivious_function Σ a -> oblivious_function Σ c)).
Proof.
  intros H a c G.
  induction G; split; intros M; try assumption;
    inversion M; subst; try solve [econstructor; eauto].
  all: try solve [eauto using oblivious_delta].
  all: try solve [destruct b; simpl; intuition].
  all: try solve [apply (proj1 (oblivious_shape_replace Σ)); intuition].
  all: repeat match goal with H : (_ -> _) /\ (_ -> _) |- _ => destruct H end.
  all: try solve [econstructor; eauto].
  all: try solve [destruct b; econstructor; eauto].
  match goal with J : oblivious_function _ (Bind _) |- _ => inversion J; subst end.
  unfold instantiate. apply (proj1 (oblivious_shape_replace Σ)); eauto.
Qed.

Local Lemma oblivious_shape_rtc Σ A A' :
  gctx_typing Σ -> oblivious_shape Σ A -> rtc (parallel Σ) A A' ->
  oblivious_shape Σ A'.
Proof.
  intros H Q P. induction P; auto.
  apply IHP. eapply (proj1 (oblivious_shape_parallel _ H _ _ H0)); eauto.
Qed.

Local Lemma oblivious_type_conversion Σ A B :
  gctx_typing Σ -> oblivious_type Σ A -> conversion Σ A B -> oblivious_type Σ B.
Proof.
  intros H [C [S Q]] P. exists C; split; auto.
  eapply conversion_trans; eauto using conversion_sym.
Qed.

Local Lemma closed_quote_replace e σ :
  supported ∅ e -> replace σ (core e of_name) = core e of_name.
Proof.
  intros H. unfold core.
  assert (replace erase_free (erase (quote e of_name)) = erase (quote e of_name)) as C.
  { change (replace (fun v => erase (erase_free v)) (erase (quote e of_name)) =
      erase (quote e of_name)).
    rewrite <- (erase_replace (quote e of_name) erase_free), quote_replace.
    f_equal. apply H, empty_agree. }
  rewrite <- C at 1. rewrite replace_compose. exact C.
Qed.

Local Lemma gdef_type_supported Σ X D τ :
  gctx_typing Σ -> Σ !! X = Some D ->
  (match D with DADT a | DFun (_, a) _ | DOADT _ a _ => a end) = τ ->
  supported ∅ τ.
Proof.
  intros H J <-. pose proof (H X D J) as K.
  inversion K; subst; eapply (proj2 (judgments_supported Σ)); eassumption.
Qed.

Local Lemma conversion_rename Σ a c ρ :
  gctx_typing Σ -> conversion Σ a c -> conversion Σ (rename ρ a) (rename ρ c).
Proof. rewrite !rename_as_replace. auto using conversion_replace. Qed.

Local Lemma oblivious_type_replace Σ a σ :
  gctx_typing Σ -> oblivious_type Σ a -> oblivious_type Σ (replace σ a).
Proof.
  intros H [A [S Q]]. exists (replace σ A); split; auto using conversion_replace.
  now apply (proj1 (oblivious_shape_replace Σ)).
Qed.

Local Lemma oblivious_type_rename Σ a ρ :
  gctx_typing Σ -> oblivious_type Σ a -> oblivious_type Σ (rename ρ a).
Proof. rewrite rename_as_replace. auto using oblivious_type_replace. Qed.

Local Lemma rename_shift ρ A :
  rename (up_ren ρ) (rename raise A) = rename raise (rename ρ A).
Proof. rewrite !rename_compose; apply rename_ext; intros []; reflexivity. Qed.

Local Lemma replace_shift σ A :
  replace (up_sub σ) (rename raise A) = rename raise (replace σ A).
Proof. rewrite replace_rename, rename_replace; apply replace_ext; intros []; reflexivity. Qed.

Local Lemma rename_sum_branch ρ b B :
  rename (up_ren ρ) (sum_branch B b) = sum_branch (rename (up_ren ρ) B) b.
Proof.
  rewrite !rename_as_replace.
  assert (forall a, replace (fun v => Var (up_ren ρ v)) a =
    replace (up_sub (fun v => Var (ρ v))) a) as E.
  { intros; apply replace_ext; intros [[|j]|x]; reflexivity. }
  rewrite !E.
  apply shift_sum_branch.
Qed.

Local Definition env_rename (Γ Δ : type_environment) ρ :=
  forall v l A, Γ v = Some (l, A) -> Δ (ρ v) = Some (l, rename ρ A).

Local Lemma env_rename_push Γ Δ ρ l A :
  env_rename Γ Δ ρ ->
  env_rename (push l A Γ) (push l (rename ρ A) Δ) (up_ren ρ).
Proof.
  intros H [[|j]|x] l' A' J; cbn [push up_ren] in *.
  - inversion J; subst. now rewrite rename_shift.
  - destruct (Γ (bound j)) as [[l0 A0]|] eqn:E; inversion J; subst.
    apply H in E. destruct (ρ (bound j)); simpl in *; now rewrite E, rename_shift.
  - destruct (Γ (free x)) as [[l0 A0]|] eqn:E; inversion J; subst.
    apply H in E. destruct (ρ (free x)); simpl in *; now rewrite E, rename_shift.
Qed.

Scheme typed_mut := Induction for typed Sort Prop
  with annotation_mut := Induction for annotation Sort Prop.

Local Hint Constructors typed annotation : typing_db.
Local Hint Resolve oblivious_type_rename oblivious_type_replace conversion_rename
  conversion_replace env_rename_push : typing_db.

Local Lemma otval_core_replace ω σ :
  otval ω -> replace σ (core ω of_name) = core ω of_name.
Proof. unfold core. induction 1; cbn [quote erase replace] in *; f_equal; assumption. Qed.

Local Lemma ovalty_type_replace v ω σ :
  ovalty v ω -> replace σ (core ω of_name) = core ω of_name.
Proof. intros P. apply otval_core_replace, (proj2 (ovalty_ground _ _ P)). Qed.

Local Ltac weaken_global_types :=
  repeat match goal with
  | H : ovalty _ ?A |- context [rename ?ρ (core ?A of_name)] =>
      rewrite (rename_as_replace ρ (core A of_name)); rewrite (ovalty_type_replace _ _ _ H)
  | H : ovalty _ ?A |- context [replace ?σ (core ?A of_name)] =>
      rewrite (ovalty_type_replace _ _ _ H)
  | H : ?Σ !! ?X = Some ?D |- context [rename ?ρ (core ?A of_name)] =>
      rewrite (rename_as_replace ρ (core A of_name));
      rewrite (closed_quote_replace A (fun v => Var (ρ v)))
        by (eapply (gdef_type_supported Σ X D); eauto; reflexivity)
  | H : ?Σ !! ?X = Some ?D |- context [replace ?σ (core ?A of_name)] =>
      rewrite (closed_quote_replace A σ)
        by (eapply (gdef_type_supported Σ X D); eauto; reflexivity)
  end.

Local Lemma judgments_rename Σ :
  gctx_typing Σ ->
  (forall Γ a l A, typed Σ Γ a l A ->
      forall Δ ρ, env_rename Γ Δ ρ -> typed Σ Δ (rename ρ a) l (rename ρ A)) /\
  (forall Γ a, annotation Σ Γ a ->
      forall Δ ρ, env_rename Γ Δ ρ -> annotation Σ Δ (rename ρ a)).
Proof.
  intros H.
  pose (P := fun Γ a l A (_ : typed Σ Γ a l A) =>
    forall Δ ρ, env_rename Γ Δ ρ -> typed Σ Δ (rename ρ a) l (rename ρ A)).
  pose (Q := fun Γ a (_ : annotation Σ Γ a) =>
    forall Δ ρ, env_rename Γ Δ ρ -> annotation Σ Δ (rename ρ a)).
  split; [apply (typed_mut Σ P Q) | apply (annotation_mut Σ P Q)];
    unfold P, Q in *;
    intros; cbn [rename]; weaken_global_types;
    try rewrite rename_instantiate;
    try rewrite <- erase_rename;
    try solve [eauto 6 with typing_db].
  all: try solve [destruct b; cbn; eauto 6 with typing_db].
  all: try solve [econstructor; (try eassumption); try solve [
    eauto 6 with typing_db |
    rewrite <- rename_sum_branch; eauto 6 with typing_db |
    rewrite <- rename_shift; eauto 6 with typing_db |
    rewrite <- erase_rename; eauto 6 with typing_db]].
  all: repeat match goal with
       | J : forall Δ ρ, env_rename ?G Δ ρ -> _, R : env_rename ?G ?D ?ρ |- _ =>
         specialize (J D ρ R)
       end.
  all: cbn [rename] in *; try rewrite rename_instantiate in *.
  all: try solve [destruct b; refine (DProj Σ _ _ _ _ (rename ρ A) (rename ρ B) _); eassumption].
  all: try solve [apply DIfDep; eassumption].
  all: try solve [eapply DOInj; [destruct b; eassumption|eassumption|
    rewrite erase_rename; eapply (conversion_rename Σ (erase a) (Binary (BSum true) A B)); eassumption]].
  all: match goal with
       | J : ?S !! ?X = Some ?D, T : typed _ _ _ _ (rename ?r (core ?A of_name)) |- _ =>
         rewrite (rename_as_replace r (core A of_name)), closed_quote_replace in T
           by (eapply (gdef_type_supported S X D); eauto; reflexivity);
         eauto using DFold, DAnnOADT
       end.
Qed.

Local Definition env_subst Σ Γ Δ σ :=
  forall v l A, Γ v = Some (l, A) ->
    typed Σ Δ (σ v) l (replace (fun v => erase (σ v)) A).

Local Lemma erase_up σ v : erase (up_sub σ v) = up_sub (fun v => erase (σ v)) v.
Proof. destruct v as [[|j]|x]; simpl; now rewrite ?erase_rename. Qed.

Local Lemma erase_up_replace σ A :
  replace (fun v => erase (up_sub σ v)) A = replace (up_sub (fun v => erase (σ v))) A.
Proof. apply replace_ext, erase_up. Qed.

Local Lemma rename_raise_env Γ l A :
  env_rename Γ (push l A Γ) raise.
Proof.
  intros [j|x] l' A' E; cbn [raise push]; now rewrite E.
Qed.

Local Lemma env_subst_push Σ Γ Δ σ l A :
  gctx_typing Σ -> env_subst Σ Γ Δ σ ->
  env_subst Σ (push l A Γ) (push l (replace (fun v => erase (σ v)) A) Δ) (up_sub σ).
Proof.
  intros H G.
  pose proof (proj1 (judgments_rename Σ H)) as Rename.
  intros [[|j]|x] l' A' E; cbn [push up_sub] in *;
    try match goal with H : context [Γ ?v] |- _ =>
      destruct (Γ v) as [[l0 A0]|] eqn:J
    end;
    inversion E; subst; clear E;
    rewrite erase_up_replace, replace_shift;
    eauto using Rename, rename_raise_env with typing_db.
Qed.

Local Hint Resolve env_subst_push : typing_db.

Local Lemma judgments_replace Σ :
  gctx_typing Σ ->
  (forall Γ a l A, typed Σ Γ a l A ->
    forall Δ σ, env_subst Σ Γ Δ σ ->
    typed Σ Δ (replace σ a) l (replace (fun v => erase (σ v)) A)) /\
  (forall Γ a, annotation Σ Γ a ->
    forall Δ σ, env_subst Σ Γ Δ σ -> annotation Σ Δ (replace σ a)).
Proof.
  intros H.
  pose (P := fun Γ a l A (_ : typed Σ Γ a l A) =>
    forall Δ σ, env_subst Σ Γ Δ σ ->
      typed Σ Δ (replace σ a) l (replace (fun v => erase (σ v)) A)).
  pose (Q := fun Γ a (_ : annotation Σ Γ a) =>
    forall Δ σ, env_subst Σ Γ Δ σ -> annotation Σ Δ (replace σ a)).
  split; [apply (typed_mut Σ P Q) | apply (annotation_mut Σ P Q)];
    unfold P, Q in *;
    intros; cbn [replace]; weaken_global_types;
    try rewrite instantiate_replace;
    try rewrite <- erase_replace;
    try solve [eauto 6 with typing_db].
  all: try solve [destruct b; cbn; eauto 6 with typing_db].
  all: try solve [econstructor; (try eassumption); try solve [
    eauto 6 with typing_db |
    rewrite <- shift_sum_branch, <- erase_up_replace; eauto 6 with typing_db |
    rewrite <- replace_shift, <- erase_up_replace; eauto 6 with typing_db |
    rewrite <- erase_up_replace; eauto 6 with typing_db |
    rewrite <- erase_replace; eauto 6 with typing_db]].
  all: repeat match goal with
       | J : forall Δ σ, env_subst ?S ?G Δ σ -> _, R : env_subst ?S ?G ?D ?s |- _ =>
         specialize (J D s R)
       end.
  all: cbn [replace] in *; try rewrite instantiate_replace in *.
  all: try solve [destruct b; refine (DProj Σ _ _ _ _
    (replace (fun v => erase (σ v)) A) (replace (fun v => erase (σ v)) B) _); eassumption].
  all: try solve [apply DIfDep; eassumption].
  all: try solve [eapply DOInj; [destruct b; eassumption|eassumption|
    rewrite erase_replace; eapply (conversion_replace Σ (erase a) (Binary (BSum true) A B)); eassumption]].
  all: match goal with
       | J : ?S !! ?X = Some ?D, T : typed _ _ _ _ (replace ?s (core ?A of_name)) |- _ =>
         rewrite closed_quote_replace in T
           by (eapply (gdef_type_supported S X D); eauto; reflexivity);
         eauto using DFold, DAnnOADT
       end.
Qed.

Local Lemma env_subst_instantiate Σ Γ l A a :
  typed Σ Γ a l A -> env_subst Σ (push l A Γ) Γ (put_bound a).
Proof.
  intros H.
  assert (forall B, replace (fun v => erase (put_bound a v)) B = instantiate (erase a) B) as F.
  { intro B. unfold instantiate. apply replace_ext. intros [[|j]|x]; reflexivity. }
  intros [[|j]|x] l' A' E; cbn [push put_bound] in *;
    try match goal with H : context [Γ ?v] |- _ =>
      destruct (Γ v) as [[l0 A0]|] eqn:J
    end;
    inversion E; subst; clear E;
    rewrite F, instantiate_shift; eauto with typing_db.
Qed.
Local Lemma typed_instantiate Σ Γ e l l' A B a :
  gctx_typing Σ -> typed Σ (push l' A Γ) e l B -> typed Σ Γ a l' A ->
  typed Σ Γ (instantiate a e) l (instantiate (erase a) B).
Proof.
  intros H P Q.
  unfold instantiate.
  change (typed Σ Γ (replace (put_bound a) e) l (replace (put_bound (erase a)) B)).
  replace (replace (put_bound (erase a)) B)
    with (replace (fun v => erase (put_bound a v)) B)
    by (apply replace_ext; intros [[|j]|x]; reflexivity).
  eapply (proj1 (judgments_replace Σ H)); eauto using env_subst_instantiate.
Qed.

Local Definition context_bound (Γ : tctx) :=
  fold_right (fun (entry : atom * lexpr) n => Nat.max (max_name entry.2.2) n)
    0 (map_to_list Γ).

Local Lemma context_bound_lookup Γ x l A :
  Γ !! x = Some (l, A) -> max_name A <= context_bound Γ.
Proof.
  intros H. apply elem_of_map_to_list in H.
  unfold context_bound.
  enough (forall ts : list (atom * lexpr), (x, (l,A)) ∈ ts ->
    max_name A <= fold_right (fun (entry : atom * lexpr) n => Nat.max (max_name entry.2.2) n) 0 ts)
    by (eapply H0; exact H).
  induction ts as [|[y [k B]] ts IH]; simpl; intros J.
  - inversion J.
  - apply elem_of_cons in J as [E|J]; [inversion E; lia|].
    apply IH in J. lia.
Qed.

Local Definition realizes (Γ : tctx) (Δ : type_environment) ρ :=
  forall x l A, Γ !! x = Some (l, A) ->
    exists v, ρ x = Var v /\ Δ v = Some (l, core A ρ).

Local Lemma core_shift_name x ρ e :
  max_name e < String.length x ->
  core e (under_name x ρ) = rename raise (core e ρ).
Proof.
  intros H. unfold core. rewrite <- erase_rename, quote_rename. f_equal.
  apply quote_ext. intros y Hy. unfold under_name, insert_name.
  destruct (String.eqb y x) eqn:E; auto.
  apply String.eqb_eq in E; subst; lia.
Qed.

Local Lemma core_shift_under x z ρ e :
  max_name e < String.length x ->
  core e (under_name z (under_name x ρ)) =
  rename (up_ren raise) (core e (under_name z ρ)).
Proof.
  intros H. unfold core. rewrite <- erase_rename, quote_rename. f_equal.
  apply quote_ext. intros y Hy. unfold under_name, insert_name.
  destruct (String.eqb y z); simpl; auto.
  destruct (String.eqb y x) eqn:E.
  - apply String.eqb_eq in E; subst; lia.
  - rewrite !rename_compose. apply rename_ext; intros []; reflexivity.
Qed.

Local Lemma realizes_push Γ Δ ρ l A x :
  context_bound Γ < String.length x ->
  max_name A < String.length x ->
  realizes Γ Δ ρ -> realizes (<[x:=(l,A)]>Γ) (push l (core A ρ) Δ) (under_name x ρ).
Proof.
  intros HΓ HA R y k B E.
  destruct (String.eqb y x) eqn:J.
  - apply String.eqb_eq in J; subst y. rewrite lookup_insert_eq in E; inversion E; subst.
    exists (bound 0); split.
    + unfold under_name, insert_name. now rewrite String.eqb_refl.
    + simpl. rewrite core_shift_name by assumption. reflexivity.
  - apply String.eqb_neq in J as N. rewrite lookup_insert_ne in E by congruence.
    destruct (R y k B E) as [v [Y T]]. exists (raise v); split.
    + unfold under_name, insert_name. now rewrite J, Y.
    + rewrite core_shift_name by (pose proof (context_bound_lookup _ _ _ _ E) as HB; lia).
      destruct v; simpl; now rewrite T.
Qed.

Local Lemma quote_instantiation e x a ρ :
  quote (subst x a e) ρ = instantiate (quote a ρ) (quote e (under_name x ρ)).
Proof. rewrite quote_subst, instantiate_quote; reflexivity. Qed.

Local Lemma core_instantiation e x a ρ :
  core (subst x a e) ρ = instantiate (core a ρ) (core e (under_name x ρ)).
Proof. unfold core. now rewrite quote_instantiation, erase_instantiate. Qed.

Local Lemma core_sum_branch x h (b : bool) A B C ρ :
  max_name C < String.length x ->
  core (subst h (EInj false b (ESum false A B) (EFVar x)) C) (under_name x ρ) =
  sum_branch (core C (under_name h ρ)) b.
Proof.
  intros H. rewrite core_instantiation, core_shift_under by assumption.
  unfold core, under_name, insert_name, sum_branch. simpl.
  now rewrite String.eqb_refl.
Qed.

Local Ltac instantiate_binder :=
  match goal with
  | IH : forall x, x ∉ ?L -> forall _ _, realizes _ _ _ -> _,
    R : realizes ?Γ ?Δ ?ρ
    |- typed _ (push ?l (core ?A ?ρ) ?Δ)
       (quote ?e (under_name ?z ?ρ)) _ ?B =>
    let H := fresh "H" in
    let x := fresh "x" in let Hx := fresh "Hx" in let J := fresh "J" in
    let n := constr:(Nat.max (context_bound Γ) (Nat.max (max_name A) (max_name e))) in
    lazymatch B with
    | core ?C (under_name ?h ρ) =>
      destruct (name_outside L (Nat.max n (max_name C))) as [x [Hx J]];
      specialize (IH x Hx _ _ (realizes_push Γ Δ ρ l A x ltac:(lia) ltac:(lia) R));
      rewrite (quote_open_fresh x z e ρ ltac:(lia)) in IH;
      unfold core in IH |- *; rewrite (quote_open_fresh x h C ρ ltac:(lia)) in IH;
      exact IH
    | rename raise (core ?C ρ) =>
      destruct (name_outside L (Nat.max n (max_name C))) as [x [Hx J]];
      specialize (IH x Hx _ _ (realizes_push Γ Δ ρ l A x ltac:(lia) ltac:(lia) R));
      rewrite (quote_open_fresh x z e ρ ltac:(lia)),
              (core_shift_name x ρ C ltac:(lia)) in IH;
      exact IH
    | sum_branch (core ?C (under_name ?h ρ)) ?b =>
      destruct (name_outside L (Nat.max n (max_name C))) as [x [Hx J]];
      specialize (IH x Hx _ _ (realizes_push Γ Δ ρ l A x ltac:(lia) ltac:(lia) R));
      rewrite (quote_open_fresh x z e ρ ltac:(lia)),
              (core_sum_branch x h b _ _ C ρ ltac:(lia)) in IH;
      exact IH
    end
  | IH : forall x, x ∉ ?L -> forall _ _, realizes _ _ _ -> _,
    R : realizes ?Γ ?Δ ?ρ
    |- annotation _ (push ?l (core ?A ?ρ) ?Δ) (quote ?e (under_name ?z ?ρ)) =>
    let x := fresh "x" in let Hx := fresh "Hx" in let J := fresh "J" in
    destruct (name_outside L (Nat.max (context_bound Γ) (Nat.max (max_name A) (max_name e))))
      as [x [Hx J]];
    specialize (IH x Hx _ _ (realizes_push Γ Δ ρ l A x ltac:(lia) ltac:(lia) R));
    rewrite (quote_open_fresh x z e ρ ltac:(lia)) in IH; eauto
  end.

Local Ltac close_global_core :=
  match goal with
  | H : gctx_typing ?Σ, J : ?Σ !! ?X = Some ?D
    |- context [core ?A ?ρ] =>
    let S := fresh "S" in
    assert (supported ∅ A) as S by
      (eapply (gdef_type_supported Σ X D); [exact H|exact J|reflexivity]);
    unfold core at 1; rewrite (S ρ of_name (empty_agree _ _))
  end.

Local Lemma quote_otval a ρ θ :
  otval a -> quote a ρ = quote a θ.
Proof. induction 1; simpl; f_equal; assumption. Qed.

Local Lemma ovalty_box_payload b a v :
  ovalty (EBoxedInj b a v) a -> oval v.
Proof. inversion 1; subst; match goal with J : ovalty v _ |- _ => exact (proj1 (ovalty_ground _ _ J)) end. Qed.

(* Interpret the cofinite premises by choosing a fresh name and mapping it
   to the new bound variable in the extended environment. *)
Local Lemma translate_typing Σ :
  gctx_typing Σ ->
  (forall Γ e l A, typing Σ Γ e l A ->
    forall Δ ρ, realizes Γ Δ ρ -> typed Σ Δ (quote e ρ) l (core A ρ)) /\
  (forall Γ A K, kinding Σ Γ A K ->
    forall Δ ρ, realizes Γ Δ ρ -> (K = KAny \/ K = KObliv) -> annotation Σ Δ (quote A ρ)).
Proof.
  intros H.
  pose (P := fun Γ e l A (_ : typing Σ Γ e l A) =>
    forall Δ ρ, realizes Γ Δ ρ -> typed Σ Δ (quote e ρ) l (core A ρ)).
  pose (Q := fun Γ A K (_ : kinding Σ Γ A K) =>
    forall Δ ρ, realizes Γ Δ ρ -> (K = KAny \/ K = KObliv) -> annotation Σ Δ (quote A ρ)).
  split; [apply (typing_mut Σ P Q) | apply (kinding_mut Σ P Q)];
    unfold P, Q in *;
    intros; cbn [quote]; subst;
    try solve [econstructor; eauto with typing_db];
    try solve [intuition discriminate].
  all: try solve [
    match goal with
    | R : realizes ?Γ ?Δ ?ρ, J : ?Γ !! ?x = Some (?l,?A)
      |- typed _ _ (?ρ ?x) _ _ =>
        destruct (R x l A J) as [v [-> E]]; now apply DVar
    end].
  all: try solve [close_global_core; eauto with typing_db].
  all: try solve [
    repeat rewrite core_instantiation;
    cbn [core quote erase] in *;
    econstructor; eauto with typing_db].
  all: try solve [
    repeat rewrite core_instantiation;
    first [eapply DAbs | eapply DLet | eapply DCaseDep | eapply DCase | eapply DOCase
          |eapply DAnnCase |eapply DAnnLet];
    try solve [eauto with typing_db]; instantiate_binder].
  all: try solve [
    eapply DConvert; eauto using pared_equiv_conversion with typing_db].
  all: try solve [
    apply DTape with (l := l); auto;
    exists (core τ ρ); split; eauto using kinding_shape, conversion_refl].
  all: try solve [
    apply DBoxInj; match goal with J : ovalty _ _ |- _ => exact J end].
  all: try solve [
    destruct κ, κ'; try solve [kind_oblivious]; eauto].
  all: try solve [
    refine (DAbs Σ Δ _ _ _ _ (core τ2 ρ) (core τ1 (under_name h ρ)) _);
    instantiate_binder].
  all: try solve [
    rewrite core_instantiation;
    refine (DLet Σ Δ _ _ _ _ (core τ1 ρ) (core τ2 (under_name h ρ)) _ _);
    [eauto|instantiate_binder]].
  all: try solve [
    destruct b; refine (DProj Σ Δ _ _ _ (core τ1 ρ) (core τ2 ρ) _); eauto].
  all: try solve [
    refine (DInj Σ Δ _ _ _ _ (core τ1 ρ) (core τ2 ρ) _);
    destruct b; simpl in *; eauto].
  all: try solve [
    rewrite core_instantiation; eapply DIfDep; eauto;
    rewrite <- core_instantiation; eauto].
  all: try solve [
    rewrite core_instantiation;
    refine (DCaseDep Σ Δ _ _ _ _ _ (core τ1 ρ) (core τ2 ρ) (core τ (under_name h ρ)) _ _ _);
    [eauto|instantiate_binder|instantiate_binder]].
  all: try solve [
    refine (DCase Σ Δ _ _ _ _ _ _ (core τ1 ρ) (core τ2 ρ) (core τ ρ) _ _ _);
    [eauto|instantiate_binder|instantiate_binder]].
  all: try solve [
    refine (DOCase Σ Δ _ _ _ _ _ (core τ1 ρ) (core τ2 ρ) (core τ ρ) _ _ _);
    [eauto|instantiate_binder|instantiate_binder]].
  all: try solve [
    refine (DOInj Σ Δ _ _ _ (core τ1 ρ) (core τ2 ρ) _ _ _);
    [destruct b; simpl in *; eauto|eauto|apply conversion_refl]].
  all: try solve [
    refine (DAnnCase Σ Δ _ _ _ (core τ1' ρ) (core τ2' ρ) _ _ _);
    [eauto|instantiate_binder|instantiate_binder]].
  all: try solve [
    refine (DAnnLet Σ Δ _ _ (core τ' ρ) _ _);
    [eauto|instantiate_binder]].
  all: try solve [destruct l; [apply DAnnBool|intuition discriminate]].
  all: try solve [destruct κ; cbn [kind_join join] in *; intuition discriminate].
  all: try solve [
    match goal with J : ovalty (EBoxedInj ?b ?a ?v) ?a |- _ =>
      destruct (ovalty_ground _ _ J) as [V A];
      inversion J; subst;
      rewrite ground_type_correct, ground_value_correct by (first [assumption|eapply (proj1 (ovalty_ground _ _ _)); eassumption]);
      assert (core a ρ = core a of_name) as G by
        (unfold core; f_equal; induction A; cbn [quote]; f_equal; assumption);
      rewrite G; apply DBoxInj; assumption
    end].
  all: try solve [
    match goal with J : ?S !! ?X = Some ?D |- _ =>
      let A := fresh "A" in
      pose (A := match D with DADT a | DFun (_, a) _ | DOADT _ a _ => a end);
      let G := fresh "G" in
      assert (core A ρ = core A of_name) as G by
        (unfold core; f_equal; eapply (gdef_type_supported S X D A); eauto using empty_agree; reflexivity);
      cbn in G;
      repeat match goal with
      | IH : forall Δ ρ, realizes ?Γ Δ ρ -> _, R : realizes ?Γ ?D ?ρ |- _ =>
        specialize (IH D ρ R)
      end;
      rewrite G in *; eauto with typing_db
    end].
  all: try solve [
    rewrite core_instantiation; apply DIfDep;
    [eauto|rewrite <- (core_instantiation τ h (ELit true) ρ); eauto
          |rewrite <- (core_instantiation τ h (ELit false) ρ); eauto]].
  all: try solve [
    match goal with J : ?S !! ?X = Some ?D |- _ =>
      let A := eval cbn in (match D with DADT a | DFun (_, a) _ | DOADT _ a _ => a end) in
      let G := fresh "G" in
      assert (core A ρ = core A of_name) as G
        by (unfold core; f_equal;
            exact (gdef_type_supported S X D A H J eq_refl ρ of_name (empty_agree _ _)));
      repeat match goal with
      | IH : forall Δ ρ, realizes ?Γ Δ ρ -> _, R : realizes ?Γ ?D ?ρ |- _ =>
        specialize (IH D ρ R)
      end;
      try rewrite G in *; eauto using DFold, DUnfold, DFunction, DAnnOADT
    end].
  all: try solve [
    match goal with J : ovalty (EBoxedInj ?b ?a ?v) ?a |- _ =>
      inversion J; subst;
      let T := fresh "T" in let V := fresh "V" in
      assert (otval a) as T by (apply (proj2 (ovalty_ground _ _ J)));
      assert (oval v) as V by (first [apply (proj1 (ovalty_ground _ _ ltac:(eassumption)))]);
      rewrite (ground_type_correct _ T), (ground_value_correct _ V);
      assert (core a ρ = core a of_name) as G
        by (unfold core; f_equal; induction T; cbn [quote]; f_equal; assumption);
      rewrite G; now apply DBoxInj
    end].
  all: try solve [
    rewrite core_instantiation; refine (DIfDep Σ Δ _ _ _ _ _ (core τ (under_name h ρ)) _ _ _);
    [apply H0; assumption
    |pose proof (H1 Δ ρ H4) as J; rewrite core_instantiation in J; exact J
    |pose proof (H2 Δ ρ H4) as J; rewrite core_instantiation in J; exact J]].
  all: rewrite (ground_type_correct ω (proj2 (ovalty_ground _ _ o))),
      (ground_value_correct v (ovalty_box_payload _ _ _ o));
    unfold core; rewrite (quote_otval ω ρ of_name (proj2 (ovalty_ground _ _ o)));
    now apply DBoxInj.
Qed.

Inductive direct (Σ : gctx) : type_environment -> syntax -> bool -> syntax -> Prop :=
| IVar Γ v l A : Γ v = Some (l, A) -> direct Σ Γ (Var v) l A
| IUnit Γ : direct Σ Γ (Null NUnitV) false (Null NUnitT)
| ILiteral Γ b : direct Σ Γ (Null (NLit b)) false (Null (NBool false))
| IFunction Γ X l τ e :
    Σ !! X = Some (DFun (l, τ) e) ->
    direct Σ Γ (Null (NGlobal X)) l (core τ of_name)
| IAbs Γ a e l1 l2 A B :
    typed Σ (push l2 A Γ) e l1 B ->
    direct Σ Γ (Binary (BAbs l2) a (Bind e)) l1 (Binary (BPi l2) A (Bind B))
| ILet Γ a e l1 l2 A B :
    typed Σ Γ a l1 A ->
    typed Σ (push l1 A Γ) e l2 B ->
    direct Σ Γ (Binary BLet a (Bind e)) (orb l1 l2) (instantiate (erase a) B)
| IApp Γ f a l1 l2 A B :
    typed Σ Γ f l1 (Binary (BPi l2) A (Bind B)) ->
    typed Σ Γ a l2 A ->
    direct Σ Γ (Binary BApp f a) l1 (instantiate (erase a) B)
| IPair Γ a e l1 l2 A B :
    typed Σ Γ a l1 A -> typed Σ Γ e l2 B ->
    direct Σ Γ (Binary BPair a e) (orb l1 l2) (Binary BProd A B)
| IProj Γ b a l A B :
    typed Σ Γ a l (Binary BProd A B) ->
    direct Σ Γ (Unary (UProj b) a) l (if b then A else B)
| IInj Γ b a v l A B :
    typed Σ Γ v l (if b then A else B) ->
    direct Σ Γ (Binary (BInj false b) a v) l (Binary (BSum false) A B)
| IIfDep Γ c a e l1 l2 B :
    typed Σ Γ c false (Null (NBool false)) ->
    typed Σ Γ a l1 (instantiate (Null (NLit true)) B) ->
    typed Σ Γ e l2 (instantiate (Null (NLit false)) B) ->
    direct Σ Γ (Ternary (TBranch false) c a e) (orb l1 l2) (instantiate (erase c) B)
| IIf Γ c a e l0 l1 l2 A :
    typed Σ Γ c l0 (Null (NBool false)) ->
    typed Σ Γ a l1 A -> typed Σ Γ e l2 A ->
    direct Σ Γ (Ternary (TBranch false) c a e) (orb (orb l0 l1) l2) A
| ICaseDep Γ c a e l1 l2 A B C :
    typed Σ Γ c false (Binary (BSum false) A B) ->
    typed Σ (push false A Γ) a l1 (sum_branch C true) ->
    typed Σ (push false B Γ) e l2 (sum_branch C false) ->
    direct Σ Γ (Ternary (TMatch false) c (Bind a) (Bind e))
      (orb l1 l2) (instantiate (erase c) C)
| ICase Γ c a e l0 l1 l2 A B C :
    typed Σ Γ c l0 (Binary (BSum false) A B) ->
    typed Σ (push l0 A Γ) a l1 (rename raise C) ->
    typed Σ (push l0 B Γ) e l2 (rename raise C) ->
    direct Σ Γ (Ternary (TMatch false) c (Bind a) (Bind e)) (orb (orb l0 l1) l2) C
| IFold Γ X a l τ :
    Σ !! X = Some (DADT τ) -> typed Σ Γ a l (core τ of_name) ->
    direct Σ Γ (Unary (UFold X) a) l (Null (NGlobal X))
| IUnfold Γ X a l τ :
    Σ !! X = Some (DADT τ) -> typed Σ Γ a l (Null (NGlobal X)) ->
    direct Σ Γ (Unary (UUnfold X) a) l (core τ of_name)
| ISec Γ a l :
    typed Σ Γ a l (Null (NBool false)) ->
    direct Σ Γ (Unary USec a) l (Null (NBool true))
| IMux Γ c a e A :
    typed Σ Γ c false (Null (NBool true)) ->
    typed Σ Γ a false A -> typed Σ Γ e false A ->
    direct Σ Γ (Ternary TMultiplex c a e) false A
| IOInj Γ b a v A B :
    typed Σ Γ v false (if b then A else B) ->
    annotation Σ Γ a ->
    conversion Σ (erase a) (Binary (BSum true) A B) ->
    direct Σ Γ (Binary (BInj true b) a v) false (Binary (BSum true) A B)
| IOIf Γ c a e l1 l2 A :
    typed Σ Γ c false (Null (NBool true)) ->
    typed Σ Γ a l1 A -> typed Σ Γ e l2 A ->
    direct Σ Γ (Ternary (TBranch true) c a e) true A
| IOCase Γ c a e l1 l2 A B C :
    typed Σ Γ c false (Binary (BSum true) A B) ->
    typed Σ (push false A Γ) a l1 (rename raise C) ->
    typed Σ (push false B Γ) e l2 (rename raise C) ->
    direct Σ Γ (Ternary (TMatch true) c (Bind a) (Bind e)) true C
| ITape Γ a l A :
    typed Σ Γ a l A -> oblivious_type Σ A ->
    direct Σ Γ (Unary UTape a) false A
| IBoxLit Γ b : direct Σ Γ (Null (NBoxedLit b)) false (Null (NBool true))
| IBoxInj Γ b ω v :
    ovalty (EBoxedInj b ω v) ω ->
    direct Σ Γ (Null (NBoxedInj b (Some ω) (Some v))) false (core ω of_name).

Local Hint Constructors direct : direct.

Local Lemma label_refl (l : bool) : l ⊑ l.
Proof. destruct l; exact I. Qed.

Local Lemma label_trans (l1 l2 l3 : bool) : l1 ⊑ l2 -> l2 ⊑ l3 -> l1 ⊑ l3.
Proof. destruct l1, l2, l3; simpl; tauto. Qed.

Local Lemma typed_direct Σ Γ e l A :
  gctx_typing Σ -> typed Σ Γ e l A ->
  exists l' A', direct Σ Γ e l' A' /\ conversion Σ A' A /\ l' ⊑ l.
Proof.
  intros H G; induction G; try solve [
    eexists; eexists; repeat split; eauto using conversion_refl, label_refl with direct].
  destruct IHG as [l0 [B [R [C L]]]].
  exists l0, B; split; auto. split; eauto using conversion_trans, label_trans.
Qed.

Local Lemma rtc_instantiate Σ v v' a a' :
  gctx_typing Σ ->
  rtc (parallel Σ) v v' -> rtc (parallel Σ) a a' ->
  rtc (parallel Σ) (instantiate v a) (instantiate v' a').
Proof.
  intros H V A.
  eapply rtc_trans with (y := instantiate v' a).
  - induction V; [apply rtc_refl|].
    eapply rtc_l; [|exact IHV].
    unfold instantiate. eapply parallel_replace; [exact H|apply PId|].
    intros [[|j]|name]; simpl; eauto with parallel.
  - induction A; [apply rtc_refl|].
    eapply rtc_l; [|exact IHA].
    unfold instantiate. eapply parallel_replace; eauto with parallel.
Qed.

Local Lemma conversion_instantiate Σ v v' a a' :
  gctx_typing Σ ->
  conversion Σ v v' -> conversion Σ a a' ->
  conversion Σ (instantiate v a) (instantiate v' a').
Proof.
  intros H [w [V V']] [c [A A']].
  exists (instantiate w c); split; eauto using rtc_instantiate.
Qed.

Local Lemma annotation_oblivious Σ Γ a :
  annotation Σ Γ a -> oblivious_shape Σ (erase a).
Proof.
  induction 1; simpl; eauto using oblivious_shape, oblivious_function.
Qed.

Local Lemma oblivious_type_bin Σ k A B :
  gctx_typing Σ ->
  (k = BProd \/ k = BSum true) ->
  oblivious_type Σ (Binary k A B) ->
  oblivious_type Σ A /\ oblivious_type Σ B.
Proof.
  intros H K [C [S [u [V W]]]].
  destruct (rtc_type_binary Σ k A B u ltac:(destruct K; subst; [left; reflexivity|right; left; exists true; reflexivity]) V)
    as [A' [B' [-> [P Q]]]].
  pose proof (oblivious_shape_rtc _ _ _ H S W) as R.
  destruct K as [-> | ->]; inversion R; subst;
    (split; [exists A'; split; [assumption|exists A'; eauto using rtc_refl]
            |exists B'; split; [assumption|exists B'; eauto using rtc_refl]]).
Qed.

Local Lemma rigid_otval Σ a ρ :
  otval a -> forall c, rtc (parallel Σ) (core a ρ) c -> c = core a ρ.
Proof.
  unfold core. induction 1; intros c G; cbn [core quote erase] in *;
    try solve [eapply rtc_type_null; [intros; discriminate|exact G]];
    match type of G with
    | rtc _ (Binary ?k ?A ?B) ?c =>
      destruct (rtc_type_binary Σ k A B c ltac:(first [left; reflexivity|right; left; exists true; reflexivity]) G)
        as [a [b [-> [P Q]]]]
    end;
    rewrite (IHotval1 _ P), (IHotval2 _ Q); reflexivity.
Qed.

Local Lemma core_otval_injective a c :
  otval a -> otval c -> core a of_name = core c of_name -> a = c.
Proof.
  intros H. revert c. induction H; intros c G E; inversion G; subst; cbn [core quote erase] in E;
    inversion E; subst; f_equal; auto.
Qed.

Local Lemma conversion_otval Σ a c :
  otval a -> otval c -> conversion Σ (core a of_name) (core c of_name) -> a = c.
Proof.
  intros A C [u [U V]]. apply core_otval_injective; auto.
  rewrite (rigid_otval _ _ _ A _ U) in V. exact (rigid_otval Σ c of_name C _ V).
Qed.

Local Lemma typed_ovalty Σ Γ v ω :
  ovalty v ω -> typed Σ Γ (quote v of_name) false (core ω of_name).
Proof.
  induction 1.
  - apply DUnit.
  - apply DBoxLit.
  - exact (DPair Σ Γ _ _ false false _ _ IHovalty1 IHovalty2).
  - pose proof (ovalty_ground _ _ H) as [V A].
    cbn [quote]. rewrite ground_value_correct by assumption.
    rewrite ground_type_correct by (destruct b; constructor; assumption).
    apply DBoxInj. now constructor.
Qed.

Local Lemma step_conversion Σ a c :
  gctx_typing Σ -> step Σ a c -> forall ρ, conversion Σ (core a ρ) (core c ρ).
Proof.
  intros H S; induction S; intros ρ; cbn [core quote erase] in *.
  - apply beta_quoted.
  - apply beta_quoted.
  - destruct b; apply conv_branch.
  - case_conversion. destruct b; apply beta_quoted.
  - destruct b; apply parallel_conversion;
      first [eapply (PProjection Σ true) | eapply (PProjection Σ false)]; apply PId.
  - apply conversion_refl.
  - destruct T as [l A]. unfold core.
    rewrite (fun_closed _ _ _ _ _ H H0 ρ of_name).
    apply parallel_conversion, PDelta. unfold delta; now rewrite H0.
  - eapply conversion_trans; [exact H| |apply beta_quoted].
    apply conversion_Binary; [|apply conversion_refl].
    unfold core. rewrite (oadt_closed _ _ _ _ _ H H1 ρ of_name).
    apply parallel_conversion, PDelta. unfold delta; now rewrite H1.
  - apply conversion_refl.
  - rewrite ground_value_correct by assumption. rewrite <- (erase_oval v ρ) by assumption. apply conversion_refl.
  - destruct b; apply conv_branch.
  - rewrite ground_value_correct by assumption.
    rewrite <- (erase_oval v ρ) by assumption.
    case_conversion.
    eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch].
    destruct b; apply beta_quoted.
  - apply conversion_refl.
  - apply conversion_refl.
  - apply conversion_refl.
  - apply conversion_refl.
  - apply conversion_refl.
  - destruct H0; destruct b; cbn [core quote erase];
      (eapply conversion_trans; [exact H| |apply conversion_sym; apply conv_branch]);
      eauto using conv_branch with conversion.
  - destruct H0; cbn [core quote erase]; eauto using conversion_refl with conversion.
Qed.

Local Lemma ovalty_inhabited ω : otval ω -> exists v, ovalty v ω.
Proof.
  induction 1.
  - exists EUnitV. constructor.
  - exists (EBoxedLit true). constructor.
  - destruct IHotval1 as [v1 A], IHotval2 as [v2 B].
    exists (EPair v1 v2); now constructor.
  - destruct IHotval1 as [v1 A].
    exists (EBoxedInj true (ESum true ω1 ω2) v1); now constructor.
Qed.

Local Lemma typed_weak_safe Σ Γ e l A :
  gctx_typing Σ -> wval e -> typed Σ Γ (quote e of_name) l A ->
  l = false -> val e.
Proof.
  intros H W. revert l A.
  induction W; intros leak A G ->; try solve [constructor; assumption];
    destruct (typed_direct _ _ _ _ _ H G) as [k [B [D [C K]]]];
    inversion D; subst; cbn in *; try contradiction;
    repeat match goal with l : bool |- _ => destruct l end;
    cbn in *; try contradiction; constructor; eauto.
Qed.

Local Lemma ground_type_exact a c :
  ground_type a = Some c -> a = c /\ otval a.
Proof.
  revert c. induction a; intros c E; simpl in E; try discriminate.
  - inversion E; subst; auto using otval.
  - destruct l; inversion E; subst; auto using otval.
  - destruct (ground_type a1) eqn:A, (ground_type a2) eqn:B;
      inversion E; subst. specialize (IHa1 _ eq_refl) as [-> P].
    specialize (IHa2 _ eq_refl) as [-> Q]. auto using otval.
  - destruct l; try discriminate.
    destruct (ground_type a1) eqn:A, (ground_type a2) eqn:B;
      inversion E; subst. specialize (IHa1 _ eq_refl) as [-> P].
    specialize (IHa2 _ eq_refl) as [-> Q]. auto using otval.
Qed.

Local Lemma ground_value_exact a c :
  ground_value a = Some c -> a = c /\ oval a.
Proof.
  revert c. induction a; intros c E; simpl in E; try discriminate.
  - inversion E; subst; auto using oval.
  - destruct (ground_value a1) eqn:A, (ground_value a2) eqn:B;
      inversion E; subst. specialize (IHa1 _ eq_refl) as [-> P].
    specialize (IHa2 _ eq_refl) as [-> Q]. auto using oval.
  - inversion E; subst; auto using oval.
  - destruct (ground_type a1) eqn:A, (ground_value a2) eqn:B;
      inversion E; subst. apply ground_type_exact in A as [-> P].
    specialize (IHa2 _ eq_refl) as [-> Q]. auto using oval.
Qed.

Local Lemma weak_type_elim Σ Γ e l A :
  gctx_typing Σ -> wval e -> typed Σ Γ (quote e of_name) l A ->
  ((exists b v1 v2, e = EIte true (EBoxedLit b) v1 v2 /\ l = true) \/
   (match e with
    | EUnitV => conversion Σ A (Null NUnitT)
    | ELit _ => conversion Σ A (Null (NBool false))
    | EAbs _ k _ _ => exists B C, conversion Σ A (Binary (BPi k) B (Bind C))
    | EPair _ _ => exists B C, conversion Σ A (Binary BProd B C)
    | EInj false _ _ _ => exists B C, conversion Σ A (Binary (BSum false) B C)
    | EFold X _ => exists τ, Σ !! X = Some (DADT τ) /\ conversion Σ A (Null (NGlobal X))
    | EBoxedLit _ => conversion Σ A (Null (NBool true))
    | EBoxedInj _ (ESum true B C) _ =>
        conversion Σ A (Binary (BSum true) (core B of_name) (core C of_name))
    | _ => False
    end)).
Proof.
  intros H W G.
  destruct (typed_direct _ _ _ _ _ H G) as [k [B [D [C K]]]].
  destruct W; inversion D; subst; cbn in *;
    try solve [right; eauto using conversion_sym].
  - rewrite ground_type_correct, ground_value_correct in * by assumption.
    repeat match goal with E : Some _ = Some _ |- _ => inversion E; subst; clear E end.
    match goal with J : ovalty (EBoxedInj _ _ _) _ |- _ => inversion J; subst end.
    right. apply conversion_sym, C.
  - left. do 3 eexists. split; [reflexivity|].
    destruct l; [reflexivity|exfalso; exact K].
Qed.

Local Lemma weak_oblivious Σ Γ e l A :
  gctx_typing Σ -> wval e -> typed Σ Γ (quote e of_name) l A ->
  oblivious_type Σ A -> woval e.
Proof.
  intros H W. revert l A.
  induction W; intros leak A G O; try solve [apply OWUnitV | apply OWBoxedLit | apply OWBoxedInj; assumption];
    destruct (typed_direct _ _ _ _ _ H G) as [k [B [D [C K]]]];
    inversion D; subst;
    match type of C with conversion _ ?B _ =>
      assert (oblivious_type Σ B) as O' by (eapply oblivious_type_conversion; eauto using conversion_sym)
    end.
  all: try solve [
    match goal with C : conversion _ (Binary BProd ?X ?Y) _ |- _ =>
      destruct (oblivious_type_bin Σ BProd X Y H (or_introl eq_refl) O') as [P Q]
    end; constructor; eauto].
  all: try solve [apply OWIf; eauto].
  all: destruct O' as [C' [S [u [U V]]]].
  all: try solve [
    match type of U with rtc _ (Null ?k) _ =>
      pose proof (rtc_type_null Σ k u ltac:(intros ? J;
        try discriminate; inversion J; subst; unfold delta; match goal with J : _ !! _ = Some (DADT _) |- _ => now rewrite J end) U) as E
    end;
    subst; pose proof (oblivious_shape_rtc _ _ _ H S V) as J; inversion J].
  all: match type of U with rtc _ (Binary ?k ?X ?Y) _ =>
      destruct (rtc_type_binary Σ k X Y u ltac:(first [right; left; eexists; reflexivity
                                                    |right; right; eexists; reflexivity]) U)
        as [? [? [-> _]]]
      end;
      pose proof (oblivious_shape_rtc _ _ _ H S V) as J; inversion J.
Qed.

Local Lemma woval_safe Σ Γ e A :
  gctx_typing Σ -> woval e -> typed Σ Γ (quote e of_name) false A -> oval e.
Proof.
  intros H W. revert A.
  induction W; intros A G; try solve [constructor; assumption];
    destruct (typed_direct _ _ _ _ _ H G) as [k [B [D [C K]]]];
    inversion D; subst;
    repeat match goal with l : bool |- _ => destruct l end;
    cbn in *; try contradiction; constructor; eauto.
Qed.

Local Ltac type_constructor :=
  first [left; reflexivity | right; left; eexists; reflexivity | right; right; eexists; reflexivity].

Local Ltac no_delta :=
  let E := fresh "E" in let X := fresh "X" in
  intros X E; try discriminate; inversion E; subst; unfold delta;
  match goal with H : _ !! _ = Some (DADT _) |- _ => now rewrite H end.

Local Ltac rule_out_type :=
  first [
    match goal with P : conversion ?S (Null ?h1) (Null ?h2) |- _ =>
      let E := fresh "E" in
      pose proof (conversion_type_null S h1 h2 ltac:(no_delta) ltac:(no_delta) P) as E;
      discriminate
    end
  | match goal with P : conversion ?S (Null ?k) (Binary ?k' ?a ?c) |- _ =>
      exfalso; exact (conversion_null_binary S k k' a c ltac:(no_delta) ltac:(type_constructor) P)
    end
  | match goal with P : conversion ?S (Binary ?k' ?a ?c) (Null ?k) |- _ =>
      exfalso; exact (conversion_null_binary S k k' a c ltac:(no_delta) ltac:(type_constructor) (conversion_sym _ _ _ P))
    end
  | match goal with P : conversion _ (Binary ?k ?a ?b) (Binary ?k' ?c ?d) |- _ =>
      destruct (conversion_type_binary _ k k' a b c d ltac:(type_constructor)
        ltac:(type_constructor) P) as [E _]; discriminate
    end].

Local Ltac eval_subterm a :=
  first [match goal with
         | IH : (forall _ _, typed _ _ (quote a of_name) _ _ -> _) /\ _,
           P : typed _ _ (quote a of_name) _ _ |- _ =>
           destruct ((proj1 IH) _ _ P)
         end
        | match goal with
          | IH : _ /\ (annotation _ _ (quote a of_name) -> _),
            P : annotation _ _ (quote a of_name) |- _ =>
            destruct ((proj2 IH) P)
          end].

Local Ltac commute_if :=
  right;
  match goal with
  | W : wval (EIte true (EBoxedLit ?b) ?a ?c) |- red (step ?S) ?whole =>
      let form := eval pattern (EIte true (EBoxedLit b) a c) in whole in
      lazymatch form with
      | ?F _ => eexists; refine (SOIf S b a c F _ _ _);
                [econstructor; eauto|inversion W; eauto|inversion W; eauto]
      end
  end.

Local Ltac inspect_weak a :=
  match goal with
  | H : gctx_typing _, W : wval a, T : typed _ _ (quote a of_name) _ _ |- _ =>
      let J := fresh "J" in pose proof (weak_type_elim _ _ _ _ _ H W T) as J;
      destruct J as [[? [? [? [-> ?]]]]|J];
      [first [discriminate|commute_if]
      |inversion W; subst; cbn in J; try tauto;
       try match goal with
       | V : wval (EBoxedInj _ ?ω _), T : otval ?ω |- _ =>
         inversion T; subst; cbn in J; try contradiction
       end;
       repeat match type of J with
       | ex _ => destruct J as [? J]
       | _ /\ _ => destruct J as [? J]
       end;
       try solve [rule_out_type]]
  end.

Local Ltac context_progress K :=
  right; match goal with
  | H : red (step ?Σ) ?a |- red (step ?Σ) ?whole =>
      let a' := fresh "a" in
      destruct H as [a' H];
      let form := eval pattern a in whole in
      lazymatch form with
      | ?F a => exists (F a'); refine (SCtx Σ F a a' _ H); apply K; eauto
      end
  end.

Local Lemma quoted_progress Σ :
  gctx_typing Σ ->
  forall e, (forall l A, typed Σ (env ∅) (quote e of_name) l A ->
               wval e \/ red (step Σ) e) /\
           (annotation Σ (env ∅) (quote e of_name) ->
               otval e \/ red (step Σ) e).
Proof.
  intros Good e. induction e; split; intros;
    try match goal with P : typed _ _ _ _ _ |- _ =>
      destruct (typed_direct _ _ _ _ _ Good P) as [k [B [D [C K]]]];
      cbn [quote] in D; inversion D; subst; clear D
    end;
    try match goal with P : annotation _ _ _ |- otval _ \/ _ =>
      cbn [quote] in P; inversion P; subst; clear P
    end;
    try solve [left; constructor; assumption];
    try solve [right; eexists; eapply SFun; eassumption];
    try solve [simpl in *; discriminate].
  all: try solve [match goal with
       | A : ground_type ?a = Some ?c, V : ground_value ?b = Some ?v |- _ =>
         apply ground_type_exact in A as [-> A]; apply ground_value_exact in V as [-> V];
         left; now constructor
       end].
  1: { eval_subterm e1; [|context_progress CtxProd1].
    eval_subterm e2; [left; now constructor|context_progress CtxProd2]. }
  1: { eval_subterm e1; [|context_progress CtxOSum1].
    eval_subterm e2; [left; now constructor|context_progress CtxOSum2]. }
  1: { eval_subterm e2; [|context_progress CtxApp2].
    eval_subterm e1; [|context_progress CtxApp1].
    inspect_weak e1. right; eexists; now apply SApp. }
  1: { destruct e1; cbn [quote of_name] in *; try discriminate.
    match goal with J : Null _ = Null _ |- _ => inversion J; subst end.
    eval_subterm e2; [right; eexists; eapply SOADT; eassumption|context_progress CtxApp2]. }
  1: { eval_subterm e1; [right; eexists; now apply SLet|context_progress CtxLet]. }
  1: { eval_subterm e1; [right; eexists; now apply SLet|context_progress CtxLet]. }
  all: try solve [
    eval_subterm e1; [inspect_weak e1; right; eexists; apply SIf|context_progress CtxIf]].
  all: try solve [
    eval_subterm e1; [inspect_weak e1|context_progress CtxOIf1];
    eval_subterm e2; [|context_progress CtxOIf2];
    eval_subterm e3; [left; now constructor|context_progress CtxOIf3]].
  all: try solve [
    eval_subterm e1; [|context_progress CtxPair1];
    eval_subterm e2; [left; now constructor|context_progress CtxPair2]].
  all: try solve [
    eval_subterm e; [inspect_weak e; right; eexists; eapply SProj; eassumption|context_progress CtxProj]].
  all: try solve [eval_subterm e2; [left; now constructor|context_progress CtxInj]].
  all: try solve [
    eval_subterm e1; [|context_progress CtxOInj1];
    eval_subterm e2; [|context_progress CtxOInj2];
    match goal with
    | K : annotation _ _ (quote ?ea of_name), C : conversion _ (erase (quote ?ea of_name)) _,
      T : typed _ _ (quote ?ev of_name) false (if ?b then ?A else ?B) |- _ =>
      let O := fresh "O" in
      assert (oblivious_type Σ (Binary (BSum true) A B)) as O
        by (eexists; split; [eapply annotation_oblivious; exact K|now apply conversion_sym]);
      let P := fresh "P" in let Q := fresh "Q" in
      destruct (oblivious_type_bin _ _ _ _ Good (or_intror eq_refl) O) as [P Q];
      assert (woval ev) by (eapply weak_oblivious; try eassumption; destruct b; assumption);
      right; eexists; apply SOInj; [assumption|eapply woval_safe; eassumption]
    end].
  all: try solve [
    eval_subterm e1; [inspect_weak e1; right; eexists; eapply SCase; eassumption|context_progress CtxCase]].
  all: try solve [
    eval_subterm e1; [inspect_weak e1|context_progress CtxOCase];
    match goal with
    | O : otval (ESum true ?A ?B) |- _ =>
      inversion O; subst;
      let a := fresh "a" in let b := fresh "b" in
      destruct (ovalty_inhabited A ltac:(assumption)) as [a ?];
      destruct (ovalty_inhabited B ltac:(assumption)) as [b ?];
      right; eexists; eapply SOCase; eassumption
    end].
  all: try solve [eval_subterm e; [left; now constructor|context_progress CtxFold]].
  all: try solve [eval_subterm e; [inspect_weak e; right; eexists; eapply SUnfold; eassumption|context_progress CtxUnfold]].
  all: try solve [eval_subterm e; [inspect_weak e; right; eexists; apply SSec|context_progress CtxSec]].
  all: try solve [
    eval_subterm e; [|context_progress CtxTape];
    assert (woval e) as W by (eapply weak_oblivious; eassumption);
    destruct W; right; eexists;
      first [apply STapeUnitV | apply STapeBoxedLit | apply STapeBoxedInj
            |apply STapePair | apply STapeOIf]; eassumption].
  all: try solve [
    eval_subterm e1; [inspect_weak e1|context_progress CtxMux1];
    eval_subterm e2; [|context_progress CtxMux2];
    eval_subterm e3; [right; eexists; apply SMux; eassumption|context_progress CtxMux3]].
  all: repeat match goal with
    | J : Some _ = ground_type _ |- _ => symmetry in J
    | J : Some _ = ground_value _ |- _ => symmetry in J
    | J : ground_type _ = Some _ |- _ => apply ground_type_exact in J as [-> J]
    | J : ground_value _ = Some _ |- _ => apply ground_value_exact in J as [-> J]
    end.
  all: try solve [left; apply WBoxedInj; assumption].
Qed.

Local Lemma annotation_instantiate Σ Γ e A a :
  gctx_typing Σ -> annotation Σ (push false A Γ) e -> typed Σ Γ a false A ->
  annotation Σ Γ (instantiate a e).
Proof.
  intros H P Q. unfold instantiate.
  eapply (proj2 (judgments_replace Σ H)); eauto using env_subst_instantiate.
Qed.

Local Lemma realizes_env Γ : realizes Γ (env Γ) of_name.
Proof.
  intros x l A E. exists (free x). split; auto.
  exact (f_equal (fun u : option lexpr => (fun T : lexpr => (T.1, core T.2 of_name)) <$> u) E).
Qed.

Local Lemma label_join_left l k : l ⊑ orb l k.
Proof. destruct l, k; exact I. Qed.

Local Lemma label_join_right l k : k ⊑ orb l k.
Proof. destruct l, k; exact I. Qed.

Local Lemma label_top l : l ⊑ true.
Proof. destruct l; exact I. Qed.

Local Hint Resolve label_refl label_join_left label_join_right label_top : typing_db.

Local Lemma typed_change_type Σ Γ a l A B :
  typed Σ Γ a l A -> conversion Σ A B -> typed Σ Γ a l B.
Proof. eauto with typing_db. Qed.

Local Lemma typed_increase_label Σ Γ a l k A :
  typed Σ Γ a l A -> l ⊑ k -> typed Σ Γ a k A.
Proof. eauto using conversion_refl with typing_db. Qed.

Local Lemma typed_unroll_fun Σ X l A e :
  gctx_typing Σ -> Σ !! X = Some (DFun (l,A) e) ->
  typed Σ (env ∅) (quote e of_name) l (core A of_name).
Proof.
  intros H J. pose proof (H _ _ J) as P. inversion P; subst.
  eapply (proj1 (translate_typing Σ H)); eauto using realizes_env.
Qed.

Local Lemma typed_unroll_oadt Σ X z A B a :
  gctx_typing Σ -> Σ !! X = Some (DOADT z A B) ->
  typed Σ (env ∅) (quote a of_name) false (core A of_name) ->
  annotation Σ (env ∅) (quote (subst z a B) of_name).
Proof.
  intros H J T. pose proof (H _ _ J) as P. inversion P; subst.
  rewrite quote_instantiation. eapply annotation_instantiate; eauto.
  destruct (name_outside L (Nat.max (context_bound (∅ : tctx)) (Nat.max (max_name A) (max_name B))))
    as [x [Hx Jx]].
  pose proof (realizes_push ∅ (env ∅) of_name false A x ltac:(lia) ltac:(lia) (realizes_env ∅)) as R.
  rewrite insert_empty in R.
  pose proof (proj2 (translate_typing Σ H) _ _ _ (H5 x Hx) _ _ R (or_intror eq_refl)) as Q.
  now rewrite (quote_open_fresh x z B of_name ltac:(lia)) in Q.
Qed.

Local Lemma val_ovalty Σ Γ e A :
  gctx_typing Σ -> oval e -> otval A ->
  typed Σ Γ (quote e of_name) false (core A of_name) -> ovalty e A.
Proof.
  intros H G; revert A.
  induction G; intros A O T;
    destruct (typed_direct _ _ _ _ _ H T) as [k [B [D [C K]]]];
    cbn [quote] in D; inversion D; subst.
  - assert (A = EUnitT) as ->; [|constructor].
    eapply conversion_otval; eauto using conversion_sym, OVUnitT.
  - assert (A = EBool true) as ->; [|constructor].
    eapply conversion_otval; eauto using conversion_sym, OVOBool.
  - inversion O; subst; cbn [core quote erase] in C; try solve [rule_out_type].
    destruct (conversion_type_binary _ _ _ _ _ _ _ ltac:(type_constructor)
      ltac:(type_constructor) C) as [_ [P Q]].
    assert (l1 = false /\ l2 = false) as [-> ->] by (destruct l1, l2; cbv in K; intuition).
    apply OTProd; [apply IHG1|apply IHG2]; auto; eapply typed_change_type; eassumption.
  - repeat match goal with
    | J : Some _ = ground_type _ |- _ => symmetry in J
    | J : Some _ = ground_value _ |- _ => symmetry in J
    | J : ground_type _ = Some _ |- _ => apply ground_type_exact in J as [-> ?]
    | J : ground_value _ = Some _ |- _ => apply ground_value_exact in J as [-> ?]
    end.
    match goal with
    | T : ovalty (EBoxedInj _ ?A0 _) ?A0 |- _ =>
      replace A with A0 by (eapply conversion_otval; eauto)
    end.
    assumption.
Qed.

Local Ltac invert_typed_value T :=
  lazymatch type of T with
  | typed ?S ?Γ ?e ?l ?A =>
    let D := fresh "D" in let C := fresh "C" in let K := fresh "K" in
    let G := constr:(ltac:(assumption) : gctx_typing S) in
    destruct (typed_direct S Γ e l A G T) as [? [? [D [C K]]]];
    cbn [quote] in D; inversion D; subst; clear D
  end.

Local Ltac split_type_conversion :=
  repeat match goal with
  | H : conversion ?S (Binary ?k ?a ?b) (Binary ?k' ?c ?d) |- _ =>
    destruct (conversion_type_binary S k k' a b c d ltac:(type_constructor)
      ltac:(type_constructor) H) as [? [? ?]]; clear H; subst
  | H : conversion _ (Bind _) (Bind _) |- _ => apply conversion_type_bind in H
  end.

Local Ltac solve_label :=
  first [assumption | apply label_refl | apply label_top | apply label_join_left
        |apply label_join_right
        |repeat match goal with l : bool |- _ => destruct l end;
          repeat match goal with H : _ ⊑ _ |- _ => progress cbv in H end;
          cbv; tauto].

Local Ltac preserve_context :=
  first [
    solve [econstructor; eassumption]
  | solve [
      match goal with
      | E : conversion ?S (core ?a of_name) (core ?c of_name)
        |- typed ?S ?Γ ?t ?l (instantiate (erase (quote ?a of_name)) ?B) =>
        refine (DConvert S Γ t l l _ (instantiate (erase (quote c of_name)) B) _ _ (label_refl l));
        [econstructor; eassumption
        |apply conversion_instantiate; [assumption|apply conversion_sym, E|apply conversion_refl]]
      end]
  | solve [
      eapply DOInj; [eassumption|eassumption|];
      eapply conversion_trans; [assumption|apply conversion_sym; eassumption|eassumption]]].

Local Ltac raise_available :=
  cbn [quote erase] in *;
  first [assumption |
    match goal with
    | T : typed ?S ?Γ ?a ?l ?A |- typed ?S ?Γ ?a ?k ?A =>
      refine (typed_increase_label S Γ a l k A T _); solve_label
    end].

Local Lemma quote_global_inv e X :
  quote e of_name = Null (NGlobal X) -> e = EGVar X.
Proof. destruct e; cbn [quote of_name]; intros E; inversion E; reflexivity. Qed.

Local Lemma step_global_inv Σ X e :
  step Σ (EGVar X) e -> exists T, Σ !! X = Some (DFun T e).
Proof.
  inversion 1; subst; try solve [eexists; eassumption].
  all: match goal with H : lectx _ |- _ => destruct H end || 
       match goal with H : ectx _ |- _ => destruct H end;
    discriminate.
Qed.

Local Ltac retype_available :=
  first [raise_available
  |match goal with
   | T : typed ?S ?Γ ?a ?l ?A, P : conversion ?S ?A ?B
     |- typed ?S ?Γ ?a ?k ?B =>
     exact (DConvert S Γ a k l B A T P ltac:(solve_label))
   | T : typed ?S ?Γ ?a ?l ?A, P : conversion ?S ?B ?A
     |- typed ?S ?Γ ?a ?k ?B =>
     exact (DConvert S Γ a k l B A T (conversion_sym _ _ _ P) ltac:(solve_label))
   end].

Local Ltac preserve_branch :=
  try rewrite quote_instantiation;
  match goal with
  | T : typed ?S (push ?l ?A ?Γ) ?a ?k ?B |- typed _ _ (instantiate ?v ?a) _ _ =>
    let V := fresh "V" in
    assert (typed S Γ v l A) as V by retype_available;
    let J := fresh "J" in
    pose proof (typed_instantiate S Γ a k l A B v ltac:(assumption) T V) as J;
    try rewrite instantiate_shift in J;
    try rewrite instantiate_sum_branch in J;
    cbn [erase quote] in *; retype_available
  end.

Local Lemma typed_if_components Σ Γ b a c l A :
  gctx_typing Σ -> typed Σ Γ (Ternary (TBranch true) (Null (NBoxedLit b)) a c) l A ->
  l = true /\ typed Σ Γ a true A /\ typed Σ Γ c true A.
Proof.
  intros H T.
  destruct (typed_direct _ _ _ _ _ H T) as [? [? [D [C K]]]].
  inversion D; subst.
  split; [destruct l; [reflexivity|exfalso; exact K]|].
  split; eapply DConvert; try eassumption; apply label_top.
Qed.

(* Evaluation preserves the translated typing and the annotation judgment. *)
Local Lemma quoted_preservation Σ :
  gctx_typing Σ ->
  forall e e', step Σ e e' ->
    (forall l A, typed Σ (env ∅) (quote e of_name) l A ->
      typed Σ (env ∅) (quote e' of_name) l A) /\
  (annotation Σ (env ∅) (quote e of_name) ->
      annotation Σ (env ∅) (quote e' of_name)).
Proof.
  intros Good e e' Step. induction Step;
    try match goal with H : ectx _ |- _ => destruct H end;
    try match goal with H : lectx _ |- _ => destruct H end;
    split; intros;
    try match goal with T : typed _ _ _ _ _ |- typed _ _ _ _ _ =>
      let D := fresh "D" in let C := fresh "C" in let K := fresh "K" in
      destruct (typed_direct _ _ _ _ _ Good T) as [? [? [D [C K]]]];
      refine (DConvert _ _ _ _ _ _ _ _ C K);
      clear T C K; cbn [quote] in D; inversion D; subst; clear D
    end;
    try match goal with T : annotation _ _ (quote _ _) |- annotation _ _ _ =>
      cbn [quote] in T; inversion T; subst; clear T
    end;
    cbn [quote] in *.
  all: try match goal with
       | Step : step _ ?a ?c |- _ =>
         pose proof (step_conversion _ _ _ Good Step of_name) as StepEq
       end.
  all: try destruct IHStep as [TStep AStep].
  all: try match goal with
  | S : step _ ?a ?c, T : typed _ _ (quote ?a of_name) ?l ?A |- _ =>
    pose proof (TStep l A T) as Changed
  end.
  all: try match goal with
  | S : step _ ?a ?c, T : annotation _ _ (quote ?a of_name) |- _ =>
    pose proof (AStep T) as ChangedKind
  end.
  all: try solve [preserve_context].
  all: try solve [eapply typed_unroll_fun; eassumption | eapply typed_unroll_oadt; eassumption].
  all: try rewrite quote_instantiation.
  all: try solve [
    eapply typed_increase_label; [eapply typed_instantiate; eassumption|solve_label]].
  all: try solve [eapply annotation_instantiate; eassumption].
  all: try solve [
    match goal with F : typed _ _ (Binary (BAbs _) _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    eapply DConvert;
    [eapply typed_instantiate; [exact Good|eassumption|eapply typed_change_type; eauto using conversion_sym]
    |apply conversion_instantiate; auto using conversion_refl
    |solve_label]].
  all: try solve [
    destruct b; cbn in *; eapply typed_increase_label; [eassumption|solve_label]].
  all: try solve [
    match goal with F : typed _ _ (Binary BPair _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    destruct b; cbn in *; eapply DConvert; [eassumption|eassumption|solve_label]].
  all: try solve [
    match goal with F : typed _ _ (Unary (UFold _) _) _ _ |- _ =>
      invert_typed_value F;
      match goal with C : conversion _ (Null (NGlobal _)) (Null (NGlobal _)) |- _ =>
        apply conversion_type_null in C; [inversion C; subst|..];
          try solve [intros; inversion H; subst; unfold delta; congruence]
      end
    end;
    eapply typed_increase_label; [eassumption|solve_label]].
  all: try solve [
    match goal with F : typed _ _ (Binary (BInj false _) _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    destruct b; cbn in *; rewrite quote_instantiation;
    first [
      rewrite <- instantiate_shift with (v := erase (quote v of_name)) at 2 |
      rewrite <- instantiate_sum_branch];
    eapply typed_increase_label;
      [eapply typed_instantiate; [exact Good|eassumption|eapply DConvert; [eassumption|eauto 2 with conversion|solve_label]]
      |solve_label]].
  all: try solve [
    match goal with F : typed _ _ (Binary (BInj false _) _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    destruct b; cbn in *; rewrite quote_instantiation;
    eapply annotation_instantiate; [exact Good|eassumption|eapply DConvert; [eassumption|eauto 2 with conversion|solve_label]]].
  all: try solve [
    match goal with F : typed _ _ (Ternary (TBranch true) _ _ _) _ _ |- _ =>
      invert_typed_value F; cbn in *; try contradiction
    end;
    eapply DOIf; [apply DBoxLit| |]; preserve_context].
  all: try solve [
    match goal with F : typed _ _ (Ternary (TBranch true) _ _ _) _ _ |- _ =>
      invert_typed_value F
    end;
    cbn in *; contradiction].
  all: try solve [destruct b; raise_available].
  all: try solve [destruct b; cbn; assumption].
  all: try solve [
    match goal with F : typed _ _ (Null (NGlobal _)) _ _,
      J : _ !! _ = Some (DOADT _ _ _) |- _ =>
      invert_typed_value F; congruence
    end].
  all: try solve [
    match goal with F : typed _ _ (Binary (BAbs _) _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    match goal with
    | V : typed ?S ?Γ ?v ?l ?A,
      T : typed ?S (push ?l ?A' ?Γ) ?e ?k ?B',
      D : conversion ?S ?A' ?A, C : conversion ?S ?B' ?B
      |- typed ?S ?Γ (instantiate ?v ?e) ?l0 (instantiate (erase ?v) ?B) =>
      refine (DConvert S Γ _ l0 k _ (instantiate (erase v) B') _ _ _);
      [refine (typed_instantiate S Γ e k l A' B' v Good T _);
       exact (typed_change_type S Γ v l A A' V (conversion_sym _ _ _ D))
      |apply conversion_instantiate; [exact Good|apply conversion_refl|exact C]
      |solve_label]
    end].
  all: try solve [
    match goal with F : typed _ _ (Binary BPair _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    destruct b; cbn [quote] in *;
    eapply DConvert; [eassumption|eassumption|solve_label]].
  all: try solve [
    match goal with F : typed _ _ (Unary (UFold _) _) _ _ |- _ =>
      invert_typed_value F;
      match goal with C : conversion ?S (Null ?k) (Null ?h) |- _ =>
        let E := fresh "E" in
        pose proof (conversion_type_null S k h ltac:(no_delta) ltac:(no_delta) C) as E;
        inversion E; subst
      end
    end;
    match goal with J : _ !! _ = Some (DADT _), E : _ !! _ = Some (DADT _) |- _ =>
      rewrite J in E; inversion E; subst
    end;
    raise_available].
  all: try solve [
    match goal with J : ?S !! ?X = Some (DFun ?T ?e),
       E : ?S !! ?X = Some (DFun (_,_) _) |- _ =>
      destruct T; rewrite J in E; inversion E; subst; eapply typed_unroll_fun; eassumption
    end].
  all: try solve [
    match goal with J : ?S !! ?X = Some (DOADT ?z ?A ?B),
      E : ?S !! ?X = Some (DOADT _ _ _) |- annotation _ _ (instantiate ?v _) =>
        rewrite J in E; inversion E; subst;
        rewrite <- (quote_instantiation B z _ of_name);
        eapply typed_unroll_oadt; eassumption
    end].
  all: try solve [eapply typed_increase_label; [apply DBoxLit|solve_label]].
  all: try solve [
    match goal with J : ?S !! ?X = Some (DOADT _ _ _),
      E : Null (NGlobal ?X) = quote ?e of_name, P : step ?S ?e ?e' |- _ =>
      symmetry in E; apply quote_global_inv in E; subst e;
      destruct (step_global_inv _ _ _ P); congruence
    end].
  all: try solve [
    match goal with E : Null (NGlobal _) = quote _ of_name
      |- annotation _ _ (Binary BApp (quote _ of_name) _) =>
      rewrite <- E; eapply DAnnOADT; eassumption
    end].
  all: try solve [
    match goal with F : typed _ _ (Binary (BInj false _) _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    destruct b; preserve_branch].
  all: try solve [
    match goal with F : typed _ _ (Binary (BInj false _) _ _) _ _ |- _ =>
      invert_typed_value F; split_type_conversion
    end;
    destruct b; cbn [quote]; rewrite quote_instantiation;
    eapply annotation_instantiate; [exact Good|eassumption|retype_available]].
  all: try solve [
    match goal with
    | P : otval ?ω, V : oval ?v,
      C : conversion _ (erase (quote ?ω of_name)) (Binary (BSum true) _ _)
      |- typed _ _ (Null (NBoxedInj ?b (ground_type ?ω) (ground_value ?v))) false _ =>
      inversion P; subst; cbn [quote erase] in C; try solve [rule_out_type];
      let R := fresh "R" in
      assert (ovalty (EBoxedInj b ω v) ω) as R by
        (split_type_conversion; apply OTOSum; destruct b; simpl in *;
         try assumption; eapply val_ovalty; [exact Good|exact V|assumption|retype_available]);
      rewrite ground_type_correct, ground_value_correct by assumption;
      eapply typed_change_type; [apply DBoxInj; exact R|exact C]
    end].
  all: try solve [
    match goal with F : typed _ _ (Null (NBoxedInj _ _ _)) false _,
      J1 : ovalty ?v1 ?ω1, J2 : ovalty ?v2 ?ω2 |-
      typed _ _ (Ternary (TBranch true) (Null (NBoxedLit ?b)) _ _) true _ =>
        invert_typed_value F;
        rewrite ground_type_correct, ground_value_correct in * by (first [assumption|now constructor]);
        repeat match goal with E : Some _ = Some _ |- _ => inversion E; subst; clear E end;
        match goal with J : ovalty (EBoxedInj _ _ ?v) _ |- _ =>
          inversion J; subst;
          let T := fresh "T" in
          assert (typed Σ (env ∅) (quote v of_name) false (core (if b then ω1 else ω2) of_name)) as T
            by (apply typed_ovalty; assumption)
        end;
        pose proof (typed_ovalty _ (env ∅) _ _ J1) as D1;
        pose proof (typed_ovalty _ (env ∅) _ _ J2) as D2;
        cbn [core quote erase] in *; split_type_conversion;
        destruct b; (eapply DOIf; [apply DBoxLit|preserve_branch|preserve_branch])
    end].
  all: try solve [
    match goal with F : typed _ _ (Ternary (TBranch true) _ _ _) _ _,
      O : oblivious_type _ ?A |- typed _ _ (Ternary TMultiplex _ _ _) false ?A =>
      invert_typed_value F;
      apply DMux; [apply DBoxLit|eapply DTape; [retype_available|exact O]
                                  |eapply DTape; [retype_available|exact O]]
    end].
  all: try solve [
    match goal with F : typed _ _ (Binary BPair _ _) _ _,
      O : oblivious_type _ ?A |- typed _ _ (Binary BPair (Unary UTape _) (Unary UTape _)) false ?A =>
      invert_typed_value F;
      match goal with C : conversion ?S (Binary BProd ?B ?D) ?A |- _ =>
        let O' := fresh "O" in
        assert (oblivious_type S (Binary BProd B D)) as O'
          by (eapply oblivious_type_conversion; [exact Good|exact O|exact (conversion_sym _ _ _ C)]);
        let P := fresh "P" in let Q := fresh "Q" in
        destruct (oblivious_type_bin S BProd B D Good (or_introl eq_refl) O') as [P Q];
        eapply typed_change_type; [|exact C];
        refine (DPair S _ _ _ false false B D _ _);
        [eapply DTape; [eassumption|exact P]|eapply DTape; [eassumption|exact Q]]
      end
    end].
  all: try solve [
    match goal with F : typed _ _ (Null _) _ _ |- typed _ _ (Null _) false _ =>
      invert_typed_value F;
      repeat match goal with E : context [ground_type _] |- _ =>
        rewrite ground_type_correct in E by assumption
      end;
      repeat match goal with E : context [ground_value _] |- _ =>
        rewrite ground_value_correct in E by assumption
      end;
      repeat match goal with E : Some _ = Some _ |- _ => inversion E; subst; clear E end;
      eapply typed_change_type; [first [apply DUnit|apply DBoxLit|apply DBoxInj; assumption]|assumption]
    end].
  all: try solve [
    match goal with F : typed _ _ (Ternary (TBranch true) (Null (NBoxedLit _)) _ _) _ _ |- _ =>
      destruct (typed_if_components _ _ _ _ _ _ _ Good F) as [E [V W]];
      first [discriminate|subst; simpl in *]
    end;
    apply DOIf with (l1 := true) (l2 := true); [apply DBoxLit| |];
    first [
      match goal with T : typed ?S ?Γ ?f true (Binary (BPi ?l) ?A (Bind ?B)),
        V : typed ?S ?Γ ?a ?l ?A |- typed _ _ (Binary BApp ?f ?a) true _ =>
        exact (DApp S Γ f a true l A B T V)
      end
    |match goal with T : typed ?S ?Γ ?a true (Binary BProd ?A ?B)
        |- typed _ _ (Unary (UProj ?b) ?a) true _ =>
        exact (DProj S Γ b a true A B T)
     end
    |apply DIf with (l0 := true); eassumption
    |apply DCase with (l0 := true); eassumption
    |econstructor; eassumption]].
  8: {
    destruct (typed_if_components _ _ _ _ _ _ _ Good H5) as [-> [V1 V2]].
    exact (DOIf Σ (env ∅) _ _ _ true true x1 (DBoxLit Σ (env ∅) b)
      (DCase Σ (env ∅) _ _ _ true l1 l2 A0 B x1 V1 H8 H9)
      (DCase Σ (env ∅) _ _ _ true l1 l2 A0 B x1 V2 H8 H9)).
  }
  7: {
    destruct (typed_if_components _ _ _ _ _ _ _ Good H5) as [-> [V1 V2]].
    exact (DOIf Σ (env ∅) _ _ _ true true x0 (DBoxLit Σ (env ∅) b)
      (DIf Σ (env ∅) _ _ _ true l1 l2 x0 V1 H8 H9)
      (DIf Σ (env ∅) _ _ _ true l1 l2 x0 V2 H8 H9)).
  }
  4: {
    rewrite H0 in H5. inversion H5; subst z τ0 e.
    pose proof (typed_unroll_oadt Σ X x τ' τ v Good H0 H6) as P.
    now rewrite quote_instantiation in P.
  }
  1: {
    invert_typed_value H3; split_type_conversion.
    inversion H0; subst l2.
    pose proof (typed_change_type Σ (env ∅) _ l _ _ H6 (conversion_sym _ _ _ H1)) as V.
    pose proof (typed_instantiate Σ (env ∅) _ x1 l A1 B0 _ Good H8 V) as T.
    refine (DConvert Σ _ _ x0 x1 _ _ T _ K).
    apply conversion_instantiate; [exact Good|apply conversion_refl|exact H2].
  }
  1: {
    invert_typed_value H5; split_type_conversion.
    destruct b; cbn [quote] in *; rewrite quote_instantiation.
    - refine (annotation_instantiate Σ (env ∅) _ A _ Good H6 _).
      exact (DConvert Σ _ _ false x0 A A0 H9 H1 K).
    - refine (annotation_instantiate Σ (env ∅) _ B _ Good H7 _).
      exact (DConvert Σ _ _ false x0 B B0 H9 H2 K).
  }
  1: {
    invert_typed_value H6; split_type_conversion.
    destruct b; cbn [quote].
    - exact (DConvert Σ _ _ x l1 A0 A1 H4 H2
        (label_trans l1 (orb l1 l2) x (label_join_left l1 l2) K)).
    - exact (DConvert Σ _ _ x l2 B B0 H8 H3
        (label_trans l2 (orb l1 l2) x (label_join_right l1 l2) K)).
  }
  1: {
    inversion H; subst; cbn [quote erase] in H9; try solve [rule_out_type].
    destruct (conversion_type_binary Σ (BSum true) (BSum true) _ _ A0 B
      ltac:(type_constructor) ltac:(type_constructor) H9) as [_ [C1 C2]].
    assert (ovalty v (if b then ω1 else ω2)) as R.
    { destruct b; cbn in H5 |- *; eapply val_ovalty; try eassumption.
      - exact (typed_change_type Σ _ _ false _ _ H5 (conversion_sym _ _ _ C1)).
      - exact (typed_change_type Σ _ _ false _ _ H5 (conversion_sym _ _ _ C2)). }
    assert (ovalty (EBoxedInj b (ESum true ω1 ω2) v) (ESum true ω1 ω2)) as T.
    { apply OTOSum; [exact R|destruct b; assumption]. }
    rewrite ground_type_correct, ground_value_correct by assumption.
    exact (typed_change_type Σ _ _ false _ _ (DBoxInj Σ _ b _ v T) H9).
  }
  1: {
    pose proof (proj2 (ovalty_ground _ _ H0)) as O1.
    pose proof (proj2 (ovalty_ground _ _ H1)) as O2.
    rewrite (ground_type_correct _ O1), (ground_type_correct _ O2),
      (ground_value_correct _ H) in H6.
    cbn [lift_option2] in H6.
    invert_typed_value H6.
    repeat match goal with E : Some _ = Some _ |- _ => inversion E; subst; clear E end.
    match goal with J : ovalty (EBoxedInj _ _ _) _ |- _ =>
      inversion J; subst
    end.
    pose proof (typed_ovalty Σ (env ∅) _ _ H0) as P1.
    pose proof (typed_ovalty Σ (env ∅) _ _ H1) as P2.
    match goal with J : ovalty v _ |- _ =>
      pose proof (typed_ovalty Σ (env ∅) _ _ J) as PV
    end.
    cbn [core quote erase] in *; split_type_conversion.
    destruct b; cbn [quote] in *;
      (refine (DOIf Σ (env ∅) _ _ _ l1 l2 x1 (DBoxLit Σ (env ∅) _) _ _);
       preserve_branch).
  }
Qed.

Definition stuck (Σ : gctx) (e : expr) : Prop :=
  nf (@step Σ) e /\ ¬val e.

Theorem soundness e Σ τ e' :
  Σ; e ▷ τ ->
  Σ ⊨ e -->* e' ->
  ¬(stuck Σ e').
Proof.
  intros [Good Initial] Run [Normal NoValue].
  assert (typed Σ (env ∅) (quote e of_name) false (core τ of_name)) as T.
  { eapply (proj1 (translate_typing Σ Good)); eauto using realizes_env. }
  assert (typed Σ (env ∅) (quote e' of_name) false (core τ of_name)) as T'.
  { clear Initial Normal NoValue. induction Run; auto.
    apply IHRun. eapply (proj1 (quoted_preservation Σ Good _ _ H)); eassumption. }
  destruct ((proj1 (quoted_progress Σ Good e')) _ _ T') as [W|S].
  - apply NoValue. eapply typed_weak_safe; eauto.
  - exact (Normal S).
Qed.
