Require Import Definitions.Syntax Definitions.Semantics Definitions.Typing
  Definitions.CTSanity.
Require Import Definitions.FJTyping Definitions.SubDenotation.
From Stdlib Require Import List ListSet Arith Lia.
Require Import RFJ.Utils.Referable.

(** * General list helpers *)

Lemma Forall2_nth_iff : forall {A B} (R : A -> B -> Prop) l1 l2,
  Forall2 R l1 l2 <->
  (length l1 = length l2 /\
   forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b).
Proof.
  intros A B R l1. induction l1 as [|x l1 IH]; intros [|y l2]; split; intros H; simpl in *.
  - split; auto. intros [|i] a b H1; discriminate.
  - constructor.
  - inversion H.
  - destruct H; discriminate.
  - inversion H.
  - destruct H; discriminate.
  - inversion H as [|? ? ? ? Hxy Hrest]; subst. apply IH in Hrest. destruct Hrest as [Hl Hn].
    split; [congruence|].
    intros [|i] a b H1 H2; simpl in *.
    + inversion H1; inversion H2; subst; auto.
    + eauto.
  - destruct H as [Hl Hn]. constructor.
    + apply (Hn 0); reflexivity.
    + apply IH. split; [congruence|]. intros i a b H1 H2. apply (Hn (S i)); auto.
Qed.

Lemma Forall2_mono : forall {A B} (R R' : A -> B -> Prop) l1 l2,
  (forall a b, R a b -> R' a b) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof. intros A B R R' l1 l2 HR H. induction H; constructor; auto. Qed.

Lemma Forall2_map_r : forall {A B C} (R : A -> C -> Prop) (f : B -> C) l1 l2,
  Forall2 R l1 (map f l2) <-> Forall2 (fun a b => R a (f b)) l1 l2.
Proof.
  intros A B C R f l1. induction l1 as [|x l1 IH]; intros [|y l2]; simpl; split; intros H;
    inversion H; subst; constructor; auto; apply IH; auto.
Qed.

Lemma Forall2_map_l : forall {A B C} (R : C -> B -> Prop) (f : A -> C) l1 l2,
  Forall2 R (map f l1) l2 <-> Forall2 (fun a b => R (f a) b) l1 l2.
Proof.
  intros A B C R f l1. induction l1 as [|x l1 IH]; intros [|y l2]; simpl; split; intros H;
    inversion H; subst; constructor; auto; apply IH; auto.
Qed.

Lemma Forall2_trans3 : forall {A B C} (P : A -> B -> Prop) (Q : B -> C -> Prop)
  (R : A -> C -> Prop) l1 l2 l3,
  (forall a b c, P a b -> Q b c -> R a c) ->
  Forall2 P l1 l2 -> Forall2 Q l2 l3 -> Forall2 R l1 l3.
Proof.
  intros A B C P Q R l1 l2 l3 HR H1. revert l3. induction H1; intros l3 H2;
    inversion H2; subst; constructor; eauto.
Qed.

Lemma Forall_Forall2_combine : forall {A B} (Q : A -> Prop) (R R' : A -> B -> Prop) l1 l2,
  (forall a b, Q a -> R a b -> R' a b) -> Forall Q l1 -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof.
  intros A B Q R R' l1 l2 HR H1 H2. induction H2; inversion H1; subst; constructor; auto.
Qed.

Lemma Forall2_Forall_l : forall {A B} (Q : A -> Prop) (R : A -> B -> Prop) l1 l2,
  (forall a b, R a b -> Q a) -> Forall2 R l1 l2 -> Forall Q l1.
Proof. intros A B Q R l1 l2 HR H. induction H; constructor; eauto. Qed.

Lemma Forall_mp : forall {A} (P Q : A -> Prop) l,
  Forall (fun x => P x -> Q x) l -> Forall P l -> Forall Q l.
Proof. intros A P Q l H1 H2. induction H1; inversion H2; subst; constructor; auto. Qed.

Lemma map_ext_Forall : forall {A B} (f g : A -> B) l,
  Forall (fun x => f x = g x) l -> map f l = map g l.
Proof. intros A B f g l H. induction H; simpl; f_equal; auto. Qed.

Lemma map_id_Forall : forall {A} (f : A -> A) l,
  Forall (fun x => f x = x) l -> map f l = l.
Proof. intros A f l H. induction H; simpl; f_equal; auto. Qed.

Lemma fresh_var : forall (l : list nat), exists y, ~ In y l.
Proof.
  intros l. exists (S (list_max l)). intros H.
  assert (Hle : list_max l <= list_max l) by lia.
  apply list_max_le in Hle. rewrite Forall_forall in Hle. specialize (Hle _ H). lia.
Qed.

Lemma notin_union : forall y a b, ~ Elem y (union a b) -> ~ Elem y a /\ ~ Elem y b.
Proof.
  intros y a b H. unfold Elem, union, set_In in *. split; intros H'; apply H;
    apply set_union_iff; auto.
Qed.

Lemma find_in : forall {A} {R : Referable A} k l x, find k l = Some x -> In x l /\ ref x = k.
Proof.
  intros A R k l. unfold find. induction l as [|a l IH]; intros x H; simpl in H.
  - discriminate.
  - destruct (k =? ref a) eqn:E.
    + inversion H; subst. split; [left; auto|]. symmetry. apply Nat.eqb_eq. auto.
    + destruct (IH x H). split; [right|]; auto.
Qed.

(** * Induction on expressions *)

Section ExprInd.
Variable P : expr -> Prop.
Hypothesis HBc : forall b, P (Bc b).
Hypothesis HIc : forall n, P (Ic n).
Hypothesis HBV : forall i, P (BV i).
Hypothesis HFV : forall x, P (FV x).
Hypothesis HUn : forall o e, P e -> P (ExpUnOp o e).
Hypothesis HBin : forall o e1 e2, P e1 -> P e2 -> P (ExpBinOp o e1 e2).
Hypothesis HField : forall e f, P e -> P (ExpFieldAccess e f).
Hypothesis HInv : forall e1 m e2, P e1 -> P e2 -> P (ExpMethodInvoc e1 m e2).
Hypothesis HNew : forall c es, Forall P es -> P (ExpNew c es).
Hypothesis HLet : forall e1 e2, P e1 -> P e2 -> P (ExpLet e1 e2).

Fixpoint expr_ind' (e : expr) : P e :=
  match e with
  | Bc b => HBc b
  | Ic n => HIc n
  | BV i => HBV i
  | FV x => HFV x
  | ExpUnOp o e1 => HUn o e1 (expr_ind' e1)
  | ExpBinOp o e1 e2 => HBin o e1 e2 (expr_ind' e1) (expr_ind' e2)
  | ExpFieldAccess e1 f => HField e1 f (expr_ind' e1)
  | ExpMethodInvoc e1 m e2 => HInv e1 m e2 (expr_ind' e1) (expr_ind' e2)
  | ExpNew c es => HNew c es
      ((fix F (l : list expr) : Forall P l :=
          match l with
          | nil => Forall_nil P
          | x :: xs => @Forall_cons expr P x xs (expr_ind' x) (F xs)
          end) es)
  | ExpLet e1 e2 => HLet e1 e2 (expr_ind' e1) (expr_ind' e2)
  end.
End ExprInd.

Lemma open_new : forall j y c es,
  open_at j y (ExpNew c es) = ExpNew c (map (open_at j y) es).
Proof. intros. simpl. f_equal. all: induction es; simpl; f_equal; auto. Qed.

Lemma subFV_new : forall x v c es,
  subFV x v (ExpNew c es) = ExpNew c (map (subFV x v) es).
Proof. intros. simpl. f_equal. all: induction es; simpl; f_equal; auto. Qed.

Lemma subBV_new : forall j v c es,
  subBV_at j v (ExpNew c es) = ExpNew c (map (subBV_at j v) es).
Proof. intros. simpl. f_equal. all: induction es; simpl; f_equal; auto. Qed.

Lemma isValue_new : forall c es, isValue (ExpNew c es) <-> Forall isValue es.
Proof.
  intros. simpl. induction es as [|a es IH]; simpl.
  - split; auto.
  - rewrite IH. split; [intros [H1 H2]; constructor; auto | intros H; inversion H; auto].
Qed.

Lemma notfv_new : forall y c es,
  ~ Elem y (fv (ExpNew c es)) -> Forall (fun e => ~ Elem y (fv e)) es.
Proof.
  intros y c es. simpl. induction es as [|a es IH]; intros H; constructor.
  - apply notin_union in H. tauto.
  - apply IH. apply notin_union in H. tauto.
Qed.

Lemma val_subFV : forall v, isValue v -> forall y u, subFV y u v = v.
Proof.
  induction v using expr_ind'; intros Hv y u; try (simpl in Hv; contradiction); auto.
  rewrite subFV_new. f_equal. apply map_id_Forall.
  rewrite isValue_new in Hv. revert Hv. apply Forall_mp.
  revert H. apply Forall_mp, Forall_forall. intros x _ Hx Hv'. apply Hx; auto.
Qed.

Lemma val_open : forall v, isValue v -> forall j y, open_at j y v = v.
Proof.
  induction v using expr_ind'; intros Hv j y; try (simpl in Hv; contradiction); auto.
  rewrite open_new. f_equal. apply map_id_Forall.
  rewrite isValue_new in Hv. revert Hv. apply Forall_mp.
  revert H. apply Forall_mp, Forall_forall. intros x _ Hx Hv'. apply Hx; auto.
Qed.

Lemma val_subBV : forall v, isValue v -> forall j u, subBV_at j u v = v.
Proof.
  induction v using expr_ind'; intros Hv j u; try (simpl in Hv; contradiction); auto.
  rewrite subBV_new. f_equal. apply map_id_Forall.
  rewrite isValue_new in Hv. revert Hv. apply Forall_mp.
  revert H. apply Forall_mp, Forall_forall. intros x _ Hx Hv'. apply Hx; auto.
Qed.

(* substitution for a variable after opening with it *)
Lemma subFV_open_same : forall e v y j, isValue v ->
  subFV y v (open_at j y e) = subBV_at j v (subFV y v e).
Proof.
  induction e using expr_ind'; intros v y j Hv;
    try (rewrite open_new, !subFV_new, subBV_new, !map_map; f_equal; apply map_ext_Forall;
      revert H; apply Forall_mp, Forall_forall; intros x _ Hx; apply Hx; auto; fail);
    simpl; try (f_equal; auto; fail).
  - destruct (j =? i); simpl; [rewrite Nat.eqb_refl|]; auto.
  - destruct (y =? x); simpl; [rewrite val_subBV|]; auto.
Qed.

Lemma subFV_open_comm : forall e v y z j, y <> z -> isValue v ->
  subFV y v (open_at j z e) = open_at j z (subFV y v e).
Proof.
  induction e using expr_ind'; intros v y z j Hyz Hv;
    try (rewrite open_new, !subFV_new, open_new, !map_map; f_equal; apply map_ext_Forall;
      revert H; apply Forall_mp, Forall_forall; intros x _ Hx; apply Hx; auto; fail);
    simpl; try (f_equal; auto; fail).
  - destruct (j =? i); simpl; auto.
    destruct (y =? z) eqn:E; auto. apply Nat.eqb_eq in E. contradiction.
  - destruct (y =? x); simpl; [rewrite val_open|]; auto.
Qed.

Lemma subFV_subBV_comm : forall e v w y j, isValue v -> isValue w ->
  subFV y v (subBV_at j w e) = subBV_at j w (subFV y v e).
Proof.
  induction e using expr_ind'; intros v w y j Hv Hw;
    try (rewrite subBV_new, !subFV_new, subBV_new, !map_map; f_equal; apply map_ext_Forall;
      revert H; apply Forall_mp, Forall_forall; intros x _ Hx; apply Hx; auto; fail);
    simpl; try (f_equal; auto; fail).
  - destruct (j =? i); simpl; [rewrite val_subFV|]; auto.
  - destruct (y =? x); simpl; [rewrite val_subBV|]; auto.
Qed.

Lemma subFV_notfv : forall e y v, ~ Elem y (fv e) -> subFV y v e = e.
Proof.
  induction e using expr_ind'; intros y v Hn;
    try (rewrite subFV_new; f_equal; apply map_id_Forall; apply notfv_new in Hn; revert Hn;
      apply Forall_mp; revert H; apply Forall_mp, Forall_forall; intros x _ Hx; apply Hx; fail);
    simpl;
    try (simpl in Hn; apply notin_union in Hn; destruct Hn; f_equal; auto; fail);
    try (f_equal; auto; fail).
  destruct (y =? x) eqn:E; auto. apply Nat.eqb_eq in E. subst.
  exfalso. apply Hn. simpl. left. reflexivity.
Qed.

(** * Subtyping on erased types *)

Lemma FJSubtype_refl : forall t, FJSubtype t t.
Proof. intros [| | |n]; constructor. apply SubCRefl. Qed.

Lemma FJSubtype_trans : forall a b c, FJSubtype a b -> FJSubtype b c -> FJSubtype a c.
Proof.
  intros a b c H1 H2. inversion H1; subst; inversion H2; subst; try constructor.
  eapply SubCTrans; eauto.
Qed.

Lemma iface_sub : forall a b, SubClass a b -> forall I, a = TInterface I -> b = TInterface I.
Proof.
  intros a b H. induction H; intros I0 E; try discriminate; eauto.
Qed.

Lemma erase_tsubBV_at : forall j e t, erase (tsubBV_at j e t) = erase t.
Proof. intros j e [b ps]. reflexivity. Qed.

Lemma erase_tsubBV : forall e t, erase (tsubBV e t) = erase t.
Proof. intros e [b ps]. reflexivity. Qed.

Lemma erase_self : forall t e, erase (self t e) = erase t.
Proof. intros [b ps] e. reflexivity. Qed.

Lemma erase_openT : forall j y t, erase (openT_at j y t) = erase t.
Proof. intros j y [b ps]. reflexivity. Qed.

Lemma Subtype_erase : forall g s t, Subtype g s t -> FJSubtype (erase s) (erase t).
Proof. intros g s t H. inversion H; subst. simpl. auto. Qed.

Lemma bound_in_erase : forall x t g, bound_in x t g -> bound_inF x (erase t) (erase_env g).
Proof.
  intros x t g. induction g; simpl; auto. intros [[H1 H2]|H]; subst; auto.
Qed.

(** * Induction principles with nested hypotheses *)

Section FJInd.
Variable P : fjenv -> expr -> fjtype -> Prop.
Hypothesis HBC : forall g b, P g (Bc b) TBool.
Hypothesis HIC : forall g n, P g (Ic n) TInt.
Hypothesis HVar : forall g x b, bound_inF x b g -> P g (FV x) b.
Hypothesis HUn : forall g e op, HasFJtype g e (erase (intype op)) ->
  P g e (erase (intype op)) -> P g (ExpUnOp op e) (erase (ty' op)).
Hypothesis HBin : forall g e1 e2 op,
  HasFJtype g e1 (erase (fst (intype2 op))) -> P g e1 (erase (fst (intype2 op))) ->
  HasFJtype g e2 (erase (snd (intype2 op))) -> P g e2 (erase (snd (intype2 op))) ->
  P g (ExpBinOp op e1 e2) (erase (ty'2 op)).
Hypothesis HInv : forall g e1 e2 m t rt C ps,
  HasFJtype g e1 (TNom (TClass C)) -> P g e1 (TNom (TClass C)) ->
  mtype(m, C) = ps ~> t ~> rt ->
  HasFJtype g e2 (erase t) -> P g e2 (erase t) ->
  P g (ExpMethodInvoc e1 m e2) (erase rt).
Hypothesis HInvI : forall g e1 e2 m t rt C ps,
  HasFJtype g e1 (TNom (TInterface C)) -> P g e1 (TNom (TInterface C)) ->
  mtypei(m, C) = ps ~> t ~> rt ->
  HasFJtype g e2 (erase t) -> P g e2 (erase t) ->
  P g (ExpMethodInvoc e1 m e2) (erase rt).
Hypothesis HField : forall g e f T C F i ff,
  HasFJtype g e (TNom (TClass C)) -> P g e (TNom (TClass C)) ->
  Reffields C F -> nth_error F i = Some ff -> ref ff = f -> ReffieldType ff = T ->
  P g (ExpFieldAccess e f) (erase T).
Hypothesis HNew : forall g es C Fs Us fs,
  Us = map erase (map ReffieldType Fs) -> fs = map ReffieldName Fs -> Reffields C Fs ->
  Forall2 (HasFJtype g) es Us -> Forall2 (P g) es Us ->
  P g (ExpNew C es) (TNom (TClass C)).
Hypothesis HLet : forall g e_x b e b' nms,
  HasFJtype g e_x b -> P g e_x b ->
  (forall y, ~ Elem y nms -> HasFJtype (FCons y b g) (unbind y e) b') ->
  (forall y, ~ Elem y nms -> P (FCons y b g) (unbind y e) b') ->
  P g (ExpLet e_x e) b'.
Hypothesis HSub : forall g e s t, HasFJtype g e s -> P g e s -> FJSubtype s t -> P g e t.

Fixpoint HasFJtype_ind' g e t (H : HasFJtype g e t) {struct H} : P g e t :=
  match H in HasFJtype g e t return P g e t with
  | FTBC g b => HBC g b
  | FTIC g n => HIC g n
  | FTVar g x b h => HVar g x b h
  | FTUnOP g e op h => HUn g e op h (HasFJtype_ind' _ _ _ h)
  | FTBinOP g e1 e2 op h1 h2 =>
      HBin g e1 e2 op h1 (HasFJtype_ind' _ _ _ h1) h2 (HasFJtype_ind' _ _ _ h2)
  | FTInvok g e1 e2 m t rt C ps h1 hm h2 =>
      HInv g e1 e2 m t rt C ps h1 (HasFJtype_ind' _ _ _ h1) hm h2 (HasFJtype_ind' _ _ _ h2)
  | FTInvokI g e1 e2 m t rt C ps h1 hm h2 =>
      HInvI g e1 e2 m t rt C ps h1 (HasFJtype_ind' _ _ _ h1) hm h2 (HasFJtype_ind' _ _ _ h2)
  | FTField g e f T C F i ff h hr hn hf ht =>
      HField g e f T C F i ff h (HasFJtype_ind' _ _ _ h) hr hn hf ht
  | FTNew g es C Fs Us fs h1 h2 h3 h4 =>
      HNew g es C Fs Us fs h1 h2 h3 h4
        ((fix F (l1 : list expr) (l2 : list fjtype) (h : Forall2 (HasFJtype g) l1 l2)
            {struct h} : Forall2 (P g) l1 l2 :=
            match h in Forall2 _ l1 l2 return Forall2 (P g) l1 l2 with
            | @Forall2_nil _ _ _ => @Forall2_nil _ _ (P g)
            | @Forall2_cons _ _ _ x y l l' hx hl =>
                @Forall2_cons _ _ (P g) x y l l' (HasFJtype_ind' _ _ _ hx) (F l l' hl)
            end) es Us h4)
  | FTLet g e_x b e b' nms h1 h2 =>
      HLet g e_x b e b' nms h1 (HasFJtype_ind' _ _ _ h1) h2
        (fun y hy => HasFJtype_ind' _ _ _ (h2 y hy))
  | FTSub g e s t h hs => HSub g e s t h (HasFJtype_ind' _ _ _ h) hs
  end.
End FJInd.

Section RInd.
Variable P : env -> expr -> type -> Prop.
Hypothesis HBC : forall g b, P g (Bc b) (tybc b).
Hypothesis HIC : forall g m, P g (Ic m) (tyic m).
Hypothesis HUn : forall g e op t, Hastype g e t -> P g e t -> Subtype g t (intype op) ->
  isLC e -> P g (ExpUnOp op e) (tsubBV e (ty' op)).
Hypothesis HBin : forall g e1 e2 op t t',
  Hastype g e1 t -> P g e1 t -> Subtype g t (fst (intype2 op)) ->
  Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 (snd (intype2 op))) ->
  isLC e1 -> isLC e2 ->
  P g (ExpBinOp op e1 e2) (tsubBV_at 1 e1 (tsubBV e2 (ty'2 op))).
Hypothesis HVar : forall g x t, bound_in x t g -> WFtype g t -> P g (FV x) (self t (FV x)).
Hypothesis HInv : forall g e1 e2 m t t' rt C ps ps',
  Hastype g e1 (TRefn (TNom (TClass C)) ps') -> P g e1 (TRefn (TNom (TClass C)) ps') ->
  mtype(m, C) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TClass C)) ps') (TRefn (TNom (TClass C)) ps) ->
  Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
  P g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Hypothesis HInvI : forall g e1 e2 m t t' rt I ps ps',
  Hastype g e1 (TRefn (TNom (TInterface I)) ps') -> P g e1 (TRefn (TNom (TInterface I)) ps') ->
  mtypei(m, I) = ps ~> t ~> rt ->
  Subtype g (TRefn (TNom (TInterface I)) ps') (TRefn (TNom (TInterface I)) ps) ->
  Hastype g e2 t' -> P g e2 t' -> Subtype g t' (tsubBV e1 t) -> isLC e2 -> isLC e1 ->
  P g (ExpMethodInvoc e1 m e2) (self (tsubBV_at 1 e1 (tsubBV e2 rt)) (ExpMethodInvoc e1 m e2)).
Hypothesis HField : forall g e f C Fs i fi ps,
  isLC e -> Hastype g e (TRefn (TNom (TClass C)) ps) -> P g e (TRefn (TNom (TClass C)) ps) ->
  Reffields C Fs -> nth_error Fs i = Some fi -> ref fi = f ->
  P g (ExpFieldAccess e f) (self (tsubBV e (ReffieldType fi)) (ExpFieldAccess e f)).
Hypothesis HNew : forall g es Ts C Fs Us fs,
  Us = map ReffieldType Fs -> fs = map ref Fs -> Forall isLC es -> Reffields C Fs ->
  Forall2 (Hastype g) es Ts -> Forall2 (P g) es Ts ->
  Forall2 (Subtype g) Ts (map (tsubBV (ExpNew C es)) Us) ->
  P g (ExpNew C es) (self (TRefn (TNom (TClass C)) PEmpty) (ExpNew C es)).
Hypothesis HLet : forall g e_x b e b' nms,
  WFtype g b' -> Hastype g e_x b -> P g e_x b ->
  (forall y, ~ Elem y nms -> Hastype (Cons y b g) (unbind y e) (unbindT y b')) ->
  (forall y, ~ Elem y nms -> P (Cons y b g) (unbind y e) (unbindT y b')) ->
  P g (ExpLet e_x e) (self b' (ExpLet e_x e)).
Hypothesis HSub : forall g e s t, Hastype g e s -> P g e s -> WFtype g t -> Subtype g s t ->
  P g e t.

Fixpoint Hastype_ind' g e t (H : Hastype g e t) {struct H} : P g e t :=
  match H in Hastype g e t return P g e t with
  | TBC g b => HBC g b
  | TIC g m => HIC g m
  | TUnOP g e op t h hs hl => HUn g e op t h (Hastype_ind' _ _ _ h) hs hl
  | TBinOP g e1 e2 op t t' h1 hs1 h2 hs2 hl1 hl2 =>
      HBin g e1 e2 op t t' h1 (Hastype_ind' _ _ _ h1) hs1 h2 (Hastype_ind' _ _ _ h2) hs2 hl1 hl2
  | TVar g x t hb hw => HVar g x t hb hw
  | TInvok g e1 e2 m t t' rt C ps ps' h1 hm hs h2 hs2 hl2 hl1 =>
      HInv g e1 e2 m t t' rt C ps ps' h1 (Hastype_ind' _ _ _ h1) hm hs h2
        (Hastype_ind' _ _ _ h2) hs2 hl2 hl1
  | TInvokI g e1 e2 m t t' rt Ii ps ps' h1 hm hs h2 hs2 hl2 hl1 =>
      HInvI g e1 e2 m t t' rt Ii ps ps' h1 (Hastype_ind' _ _ _ h1) hm hs h2
        (Hastype_ind' _ _ _ h2) hs2 hl2 hl1
  | TField g e f C Fs i fi ps hl h hr hn hf =>
      HField g e f C Fs i fi ps hl h (Hastype_ind' _ _ _ h) hr hn hf
  | TNew g es Ts C Fs Us fs h1 h2 hl hr h4 hs =>
      HNew g es Ts C Fs Us fs h1 h2 hl hr h4
        ((fix F (l1 : list expr) (l2 : list type) (h : Forall2 (Hastype g) l1 l2)
            {struct h} : Forall2 (P g) l1 l2 :=
            match h in Forall2 _ l1 l2 return Forall2 (P g) l1 l2 with
            | @Forall2_nil _ _ _ => @Forall2_nil _ _ (P g)
            | @Forall2_cons _ _ _ x y l l' hx hl =>
                @Forall2_cons _ _ (P g) x y l l' (Hastype_ind' _ _ _ hx) (F l l' hl)
            end) es Ts h4) hs
  | TLet g e_x b e b' nms hw h1 h2 =>
      HLet g e_x b e b' nms hw h1 (Hastype_ind' _ _ _ h1) h2
        (fun y hy => Hastype_ind' _ _ _ (h2 y hy))
  | TSub g e s t h hw hs => HSub g e s t h (Hastype_ind' _ _ _ h) hw hs
  end.
End RInd.

Lemma erasure : forall g e t, Hastype g e t -> HasFJtype (erase_env g) e (erase t).
Proof.
  apply (Hastype_ind' (fun g e t => HasFJtype (erase_env g) e (erase t))).
  - intros g b. apply FTBC.
  - intros g n. apply FTIC.
  - intros g e op t Ht IH Hs Hl.
    rewrite erase_tsubBV. apply FTUnOP. eapply FTSub; eauto. apply Subtype_erase in Hs. auto.
  - intros g e1 e2 op t t' H1 IH1 Hs1 H2 IH2 Hs2 Hl1 Hl2.
    rewrite erase_tsubBV_at, erase_tsubBV. apply FTBinOP.
    + eapply FTSub; eauto. apply Subtype_erase in Hs1. auto.
    + eapply FTSub; eauto. apply Subtype_erase in Hs2. rewrite erase_tsubBV in Hs2. auto.
  - intros g x t Hb Hw. rewrite erase_self. apply FTVar. apply bound_in_erase. auto.
  - intros g e1 e2 m t t' rt C ps ps' H1 IH1 Hm Hs H2 IH2 Hs2 Hl2 Hl1.
    rewrite erase_self, erase_tsubBV_at, erase_tsubBV. eapply FTInvok; eauto.
    eapply FTSub; eauto. apply Subtype_erase in Hs2. rewrite erase_tsubBV in Hs2. auto.
  - intros g e1 e2 m t t' rt C ps ps' H1 IH1 Hm Hs H2 IH2 Hs2 Hl2 Hl1.
    rewrite erase_self, erase_tsubBV_at, erase_tsubBV. eapply FTInvokI; eauto.
    eapply FTSub; eauto. apply Subtype_erase in Hs2. rewrite erase_tsubBV in Hs2. auto.
  - intros g e f C Fs i fi ps Hl H IH Hr Hn Hf.
    rewrite erase_self, erase_tsubBV. eapply FTField; eauto.
  - intros g es Ts C Fs Us fs HUs Hfs Hl Hr H4 IH4 Hsub.
    rewrite erase_self. simpl.
    apply FTNew with (Fs := Fs) (Us := map erase (map ReffieldType Fs))
      (fs := map ReffieldName Fs); auto.
    assert (Hc : Forall2 (fun e w => HasFJtype (erase_env g) e (erase w)) es
                   (map (tsubBV (ExpNew C es)) Us)).
    { eapply Forall2_trans3; [|exact IH4|exact Hsub]. simpl. intros a b c Hab Hbc.
      eapply FTSub; [exact Hab|]. apply Subtype_erase in Hbc. exact Hbc. }
    subst Us. apply (proj1 (Forall2_map_r _ _ _ _)) in Hc.
    apply (proj2 (Forall2_map_r _ erase _ _)).
    revert Hc. apply Forall2_mono. intros a b Hab. rewrite erase_tsubBV in Hab. exact Hab.
  - intros g e_x b e b' nms Hw H1 IH1 H2 IH2.
    rewrite erase_self. apply FTLet with (b := erase b) (nms := nms); auto.
    intros y Hy. specialize (IH2 y Hy).
    simpl in IH2. unfold unbindT in IH2. rewrite erase_openT in IH2. exact IH2.
  - intros g e s t H IH Hw Hs. eapply FTSub; [exact IH|]. exact (Subtype_erase g s t Hs).
Qed.

(** * Inversion lemmas for FJ typing *)

Lemma inv_bc : forall g b T, HasFJtype g (Bc b) T -> FJSubtype TBool T.
Proof.
  intros g b T H. remember (Bc b) as e eqn:E. induction H; try discriminate.
  - apply FJSubtype_refl.
  - eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_ic : forall g n T, HasFJtype g (Ic n) T -> FJSubtype TInt T.
Proof.
  intros g n T H. remember (Ic n) as e eqn:E. induction H; try discriminate.
  - apply FJSubtype_refl.
  - eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_new : forall g C es T, HasFJtype g (ExpNew C es) T ->
  exists Fs, Reffields C Fs /\ Forall2 (HasFJtype g) es (map erase (map ReffieldType Fs)) /\
             FJSubtype (TNom (TClass C)) T.
Proof.
  intros g C es T H. remember (ExpNew C es) as e eqn:E. induction H; try discriminate.
  - inversion E; subst. exists Fs. split; auto. split; auto. apply FJSubtype_refl.
  - destruct (IHHasFJtype E) as [Fs [H1 [H2 H3]]]. exists Fs. split; auto. split; auto.
    eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_unop : forall g op e T, HasFJtype g (ExpUnOp op e) T ->
  HasFJtype g e (erase (intype op)) /\ FJSubtype (erase (ty' op)) T.
Proof.
  intros g op e T H. destruct op. remember (ExpUnOp Not e) as e0 eqn:E. induction H; try discriminate.
  - inversion E; subst. destruct op. split; auto. apply FJSubtype_refl.
  - destruct (IHHasFJtype E). split; auto. eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_binop : forall g op e1 e2 T, HasFJtype g (ExpBinOp op e1 e2) T ->
  HasFJtype g e1 (erase (fst (intype2 op))) /\ HasFJtype g e2 (erase (snd (intype2 op))) /\
  FJSubtype (erase (ty'2 op)) T.
Proof.
  intros g op e1 e2 T H. remember (ExpBinOp op e1 e2) as e0 eqn:E. induction H; try discriminate.
  - inversion E; subst. split; auto. split; auto. apply FJSubtype_refl.
  - destruct (IHHasFJtype E) as [? [? ?]]. split; auto. split; auto. eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_invok : forall g e1 m e2 T, HasFJtype g (ExpMethodInvoc e1 m e2) T ->
  exists t rt ps, FJSubtype (erase rt) T /\ HasFJtype g e2 (erase t) /\
    ((exists C, HasFJtype g e1 (TNom (TClass C)) /\ mtype(m, C) = ps ~> t ~> rt) \/
     (exists I, HasFJtype g e1 (TNom (TInterface I)) /\ mtypei(m, I) = ps ~> t ~> rt)).
Proof.
  intros g e1 m e2 T H. remember (ExpMethodInvoc e1 m e2) as e0 eqn:E.
  induction H; try discriminate.
  - inversion E; subst. exists t, rt, ps. split; [apply FJSubtype_refl|].
    split; auto. left. eauto.
  - inversion E; subst. exists t, rt, ps. split; [apply FJSubtype_refl|].
    split; auto. right. eauto.
  - destruct (IHHasFJtype E) as [t0 [rt [ps [H1 [H2 H3]]]]]. exists t0, rt, ps.
    split; [eapply FJSubtype_trans; eauto|]. auto.
Qed.

Lemma inv_field : forall g e f T, HasFJtype g (ExpFieldAccess e f) T ->
  exists C F i ff, HasFJtype g e (TNom (TClass C)) /\ Reffields C F /\
    nth_error F i = Some ff /\ ref ff = f /\ FJSubtype (erase (ReffieldType ff)) T.
Proof.
  intros g e f T H. remember (ExpFieldAccess e f) as e0 eqn:E. induction H; try discriminate.
  - inversion E; subst. exists C, F, i, ff. repeat split; auto. apply FJSubtype_refl.
  - destruct (IHHasFJtype E) as [C [F [i [ff [H1 [H2 [H3 [H4 H5]]]]]]]].
    exists C, F, i, ff. repeat split; auto. eapply FJSubtype_trans; eauto.
Qed.

Lemma inv_let : forall g e_x e T, HasFJtype g (ExpLet e_x e) T ->
  exists b b' nms, HasFJtype g e_x b /\
    (forall y, ~ Elem y nms -> HasFJtype (FCons y b g) (unbind y e) b') /\ FJSubtype b' T.
Proof.
  intros g e_x e T H. remember (ExpLet e_x e) as e0 eqn:E. induction H; try discriminate.
  - inversion E; subst. exists b, b', nms. repeat split; auto. apply FJSubtype_refl.
  - destruct (IHHasFJtype E) as [b [b' [nms [H1 [H2 H3]]]]].
    exists b, b', nms. repeat split; auto. eapply FJSubtype_trans; eauto.
Qed.

(** * Class table lemmas *)

Lemma Reffields_det : forall C F1, Reffields C F1 -> forall F2, Reffields C F2 -> F1 = F2.
Proof.
  intros C F1 H1. induction H1; intros F2 H2; inversion H2; subst; auto.
  - rewrite obj_notin_dom in H. discriminate.
  - rewrite obj_notin_dom in H. discriminate.
  - rewrite H in H3. injection H3 as E1 E2 E3. subst.
    f_equal. apply IHReffields. auto.
Qed.

Lemma Reffields_nodup : forall C F, Reffields C F -> NoDup (refs F).
Proof. intros C F H. destruct H; auto. constructor. Qed.

Lemma sub_fields : forall a b, SubClass a b -> forall C D FC, a = TClass C -> b = TClass D ->
  Reffields C FC -> exists FD r, Reffields D FD /\ FC = FD ++ r.
Proof.
  intros a b H. induction H; intros C0 D0 FC Ea Eb Hf; try discriminate.
  - rewrite Ea in Eb. injection Eb as Eb; subst. exists FC, nil. rewrite app_nil_r. auto.
  - destruct b2 as [D2|I2].
    + destruct (IHSubClass1 C0 D2 FC Ea eq_refl Hf) as [F2 [r1 [Hf2 E1]]].
      destruct (IHSubClass2 D2 D0 F2 eq_refl Eb Hf2) as [F3 [r2 [Hf3 E2]]].
      exists F3, (r2 ++ r1). split; auto. subst. rewrite app_assoc. auto.
    + rewrite (iface_sub _ _ H0 I2 eq_refl) in Eb. discriminate.
  - injection Ea as Ea; injection Eb as Eb; subst.
    inversion Hf; subst.
    + rewrite obj_notin_dom in H. discriminate.
    + rewrite H in H0. injection H0 as E1 E2 E3; subst. eauto.
Qed.
Lemma cok_facts : forall C D Is Fs nd K Ms nd2,
  find C RefCT = Some (RefCDecl C D Is Fs nd K Ms nd2) ->
  Forall (MType_OK C) Ms /\ (forall i I, nth_error Is i = Some I -> Class_implemented C I).
Proof.
  intros C D Is Fs nd K Ms nd2 H. pose proof (cok _ _ _ _ _ _ _ _ H) as Hc.
  inversion Hc; subst. split; auto.
Qed.

Ltac same_find :=
  match goal with
  | H1 : find ?C ?L = Some _, H2 : find ?C ?L = Some _ |- _ =>
      rewrite H1 in H2; injection H2; intros; subst; clear H2
  | H1 : find ?C ?L = Some _, H2 : find ?C ?L = None |- _ =>
      rewrite H1 in H2; discriminate H2
  end.

Lemma mbody_det : forall m C e1, mbody(m, C) = e1 -> forall e2, mbody(m, C) = e2 -> e1 = e2.
Proof.
  intros m C e1 H1. induction H1; intros e2 H2; inversion H2; subst;
    repeat same_find; auto.
Qed.

Lemma mtype_body : forall m C ps t rt, mtype(m, C) = ps ~> t ~> rt ->
  exists C0 e, SubClass (TClass C) (TClass C0) /\ mbody(m, C) = e /\
               MType_OK C0 (MDefn (MDecl rt m ps t) e).
Proof.
  intros m C ps t rt H. induction H.
  - exists C, e. split; [apply SubCRefl|]. split; [eapply mbdy_ok; eauto|].
    destruct (cok_facts _ _ _ _ _ _ _ _ H) as [Hok _]. rewrite Forall_forall in Hok.
    apply Hok. apply (proj1 (find_in _ _ _ H0)).
  - destruct IHm_type as [C0 [e [Hs [Hb Hok]]]]. exists C0, e.
    split; [eapply SubCTrans; [eapply SubCInh; eauto| exact Hs]|].
    split; auto. eapply mbdy_no_override; eauto.
Qed.

Lemma mtype_sub_class : forall a b, SubClass a b -> forall C D, a = TClass C -> b = TClass D ->
  forall m ps t rt, mtype(m, D) = ps ~> t ~> rt ->
  exists ps' t' rt', mtype(m, C) = ps' ~> t' ~> rt' /\
    FJSubtype (erase t) (erase t') /\ FJSubtype (erase rt') (erase rt).
Proof.
  intros a b H. induction H; intros C0 D0 Ea Eb m ps t rt Hm; try discriminate.
  - rewrite Ea in Eb. injection Eb as Eb; subst. exists ps, t, rt. split; auto.
    split; apply FJSubtype_refl.
  - destruct b2 as [D2|I2].
    + destruct (IHSubClass2 D2 D0 eq_refl Eb m ps t rt Hm) as [ps2 [t2 [rt2 [Hm2 [Ht2 Hr2]]]]].
      destruct (IHSubClass1 C0 D2 Ea eq_refl m ps2 t2 rt2 Hm2)
        as [ps3 [t3 [rt3 [Hm3 [Ht3 Hr3]]]]].
      exists ps3, t3, rt3. split; auto. split; eapply FJSubtype_trans; eauto.
    + rewrite (iface_sub _ _ H0 I2 eq_refl) in Eb. discriminate.
  - injection Ea as Ea; injection Eb as Eb; subst.
    destruct (find m mds) as [md|] eqn:Em.
    + destruct md as [[rt' m' ps' t'] e]. pose proof (find_in _ _ _ Em) as [Hin Hr].
      simpl in Hr. subst m'.
      destruct (cok_facts _ _ _ _ _ _ _ _ H) as [Hok _]. rewrite Forall_forall in Hok.
      specialize (Hok _ Hin). inversion Hok; subst. repeat same_find.
      match goal with Hov : override _ _ _ _ _ _ |- _ =>
        destruct (Hov _ _ _ Hm) as [_ [Hsu Hsu2]] end.
      exists ps', t', rt'. split; [eapply mty_ok; eauto|]. split.
      * specialize (Hsu 0). apply Subtype_erase in Hsu. rewrite !erase_openT in Hsu. exact Hsu.
      * specialize (Hsu2 0 1 ltac:(discriminate)). apply Subtype_erase in Hsu2.
        rewrite !erase_openT in Hsu2. exact Hsu2.
    + exists ps, t, rt. split; [eapply mty_no_override; eauto|]. split; apply FJSubtype_refl.
Qed.

Lemma mtype_sub_iface : forall a b, SubClass a b -> forall C I, a = TClass C -> b = TInterface I ->
  forall m ps t rt, mtypei(m, I) = ps ~> t ~> rt ->
  exists ps' t' rt', mtype(m, C) = ps' ~> t' ~> rt' /\
    FJSubtype (erase t) (erase t') /\ FJSubtype (erase rt') (erase rt).
Proof.
  intros a b H. induction H; intros C0 I0 Ea Eb m ps t rt Hm; try discriminate.
  - rewrite Ea in Eb. discriminate.
  - destruct b2 as [D2|I2].
    + destruct (IHSubClass2 D2 I0 eq_refl Eb m ps t rt Hm) as [ps2 [t2 [rt2 [Hm2 [Ht2 Hr2]]]]].
      destruct (mtype_sub_class _ _ H C0 D2 Ea eq_refl m ps2 t2 rt2 Hm2)
        as [ps3 [t3 [rt3 [Hm3 [Ht3 Hr3]]]]].
      exists ps3, t3, rt3. split; auto. split; eapply FJSubtype_trans; eauto.
    + pose proof (iface_sub _ _ H0 I2 eq_refl) as E. rewrite Eb in E.
      injection E as E; subst. eapply IHSubClass1; eauto.
  - injection Ea as Ea; injection Eb as Eb; subst.
    destruct (cok_facts _ _ _ _ _ _ _ _ H) as [_ Himpl]. specialize (Himpl _ _ H0).
    inversion Himpl; subst. inversion Hm; subst. repeat same_find.
    match goal with Hi : forall im irt ips it, _ -> implement _ _ _ _ _ ,
                    Hf : find m _ = Some _ |- _ =>
      destruct (Hi _ _ _ _ Hf) as [Ds [D0 [ps' [Hmt [_ [Hsu Hsu2]]]]]] end.
    exists ps', Ds, D0. split; auto. split.
    * specialize (Hsu 0). apply Subtype_erase in Hsu. rewrite !erase_openT in Hsu. exact Hsu.
    * specialize (Hsu2 0 1 ltac:(discriminate)). apply Subtype_erase in Hsu2.
      rewrite !erase_openT in Hsu2. exact Hsu2.
Qed.

(** Every method invoked on an object of a subtype has a body. *)
Lemma invok_target : forall C es T m ps t rt,
  HasFJtype FEmpty (ExpNew C es) T ->
  ((exists C', T = TNom (TClass C') /\ mtype(m, C') = ps ~> t ~> rt) \/
   (exists I, T = TNom (TInterface I) /\ mtypei(m, I) = ps ~> t ~> rt)) ->
  exists ps' t' rt', mtype(m, C) = ps' ~> t' ~> rt' /\
    FJSubtype (erase t) (erase t') /\ FJSubtype (erase rt') (erase rt).
Proof.
  intros C es T m ps t rt H Hc. apply inv_new in H. destruct H as [Fs [_ [_ Hs]]].
  destruct Hc as [[C' [E Hm]]|[I [E Hm]]]; subst; inversion Hs; subst.
  - eapply mtype_sub_class; eauto.
  - eapply mtype_sub_iface; eauto.
Qed.

(** * Canonical forms and progress *)

Lemma can_bool : forall g v, HasFJtype g v TBool -> isValue v -> exists b, v = Bc b.
Proof.
  intros g v H Hv. destruct v; simpl in Hv; try contradiction.
  - eauto.
  - apply inv_ic in H. inversion H.
  - apply inv_new in H. destruct H as [? [? [? Hs]]]. inversion Hs.
Qed.

Lemma can_nom : forall g v n, HasFJtype g v (TNom n) -> isValue v -> exists C es, v = ExpNew C es.
Proof.
  intros g v n H Hv. destruct v; simpl in Hv; try contradiction.
  - apply inv_bc in H. inversion H.
  - apply inv_ic in H. inversion H.
  - eauto.
Qed.

Lemma list_progress : forall es, Forall (fun e => isValue e \/ exists e', Step e e') es ->
  Forall isValue es \/
  exists i ei ei' es', Step ei ei' /\ nth_error es i = Some ei /\ nth_error es' i = Some ei' /\
    (forall j, j <> i -> nth_error es j = nth_error es' j) /\ length es = length es'.
Proof.
  intros es H. induction H as [|x l Hx Hl IH].
  - left. constructor.
  - destruct Hx as [Hv|[x' Hs]].
    + destruct IH as [Hall|[i [ei [ei' [es' [H1 [H2 [H3 [H4 H5]]]]]]]]].
      * left. constructor; auto.
      * right. exists (S i), ei, ei', (x :: es'). repeat split; simpl; auto.
        all: try (intros [|j] Hj; simpl; auto; apply H4; intro E; apply Hj; subst; auto).
    + right. exists 0, x, x', (x' :: l). repeat split; auto.
      all: try (intros [|j] Hj; simpl; [contradiction|auto]).
Qed.

Lemma progress_gen : forall g e T, HasFJtype g e T -> g = FEmpty ->
  isValue e \/ exists e', Step e e'.
Proof.
  apply (HasFJtype_ind' (fun g e T => g = FEmpty -> isValue e \/ exists e', Step e e')).
  - intros g b _. left. simpl. auto.
  - intros g n _. left. simpl. auto.
  - intros g x b Hb Eg. subst. simpl in Hb. contradiction.
  - intros g e op He IH Eg. right. destruct (IH Eg) as [Hv|[e' Hs]].
    + subst. destruct op. simpl in He. destruct (can_bool _ _ He Hv) as [b E]. subst.
      exists (udelta Not (Bc b) (isCpt_Not b)). apply EUnOp2. simpl. auto.
    + exists (ExpUnOp op e'). apply EUnOp1. auto.
  - intros g e1 e2 op H1 IH1 H2 IH2 Eg. right.
    destruct (IH1 Eg) as [Hv1|[e1' Hs1]];
      [|exists (ExpBinOp op e1' e2); apply EBinOp1; auto].
    destruct (IH2 Eg) as [Hv2|[e2' Hs2]];
      [|exists (ExpBinOp op e1 e2'); apply EBinOp2; auto].
    subst. destruct op; simpl in H1, H2.
    + destruct (can_bool _ _ H1 Hv1) as [b1 E1]; destruct (can_bool _ _ H2 Hv2) as [b2 E2]; subst.
      exists (bdelta And (Bc b1) (Bc b2) (isCpt_And b1 b2)). apply EBinOp3; simpl; auto.
    + destruct (can_bool _ _ H1 Hv1) as [b1 E1]; destruct (can_bool _ _ H2 Hv2) as [b2 E2]; subst.
      exists (bdelta Or (Bc b1) (Bc b2) (isCpt_Or b1 b2)). apply EBinOp3; simpl; auto.
    + exists (bdelta Eq e1 e2 (isCpt_Eq e1 e2 Hv1 Hv2)). apply EBinOp3; auto.
  - intros g e1 e2 m t rt C ps H1 IH1 Hm H2 IH2 Eg. right.
    destruct (IH1 Eg) as [Hv1|[e1' Hs1]];
      [|exists (ExpMethodInvoc e1' m e2); apply Refc_Invok1; auto].
    destruct (IH2 Eg) as [Hv2|[e2' Hs2]];
      [|exists (ExpMethodInvoc e1 m e2'); apply Refc_Invok2; auto].
    subst. destruct (can_nom _ _ _ H1 Hv1) as [C0 [es E]]. subst.
    destruct (invok_target C0 es _ m ps t rt H1) as [ps' [t' [rt' [Hm' _]]]]; [left; eauto|].
    destruct (mtype_body _ _ _ _ _ Hm') as [C1 [body [_ [Hb _]]]].
    exists (subBV_at 1 (ExpNew C0 es) (subBV e2 body)). apply Refc_Invok3; auto.
  - intros g e1 e2 m t rt C ps H1 IH1 Hm H2 IH2 Eg. right.
    destruct (IH1 Eg) as [Hv1|[e1' Hs1]];
      [|exists (ExpMethodInvoc e1' m e2); apply Refc_Invok1; auto].
    destruct (IH2 Eg) as [Hv2|[e2' Hs2]];
      [|exists (ExpMethodInvoc e1 m e2'); apply Refc_Invok2; auto].
    subst. destruct (can_nom _ _ _ H1 Hv1) as [C0 [es E]]. subst.
    destruct (invok_target C0 es _ m ps t rt H1) as [ps' [t' [rt' [Hm' _]]]]; [right; eauto|].
    destruct (mtype_body _ _ _ _ _ Hm') as [C1 [body [_ [Hb _]]]].
    exists (subBV_at 1 (ExpNew C0 es) (subBV e2 body)). apply Refc_Invok3; auto.
  - intros g e f T C F i ff He IH Hr Hn Hf HT Eg. right.
    destruct (IH Eg) as [Hv|[e' Hs]]; [|exists (ExpFieldAccess e' f); apply RefRC_Field; auto].
    subst. destruct (can_nom _ _ _ He Hv) as [C0 [es E]]. subst.
    pose proof He as Hn'. apply inv_new in Hn'. destruct Hn' as [Fs [HrC [Hes Hs]]].
    inversion Hs as [| | |? ? Hsc]; subst.
    destruct (sub_fields _ _ Hsc C0 C Fs eq_refl eq_refl HrC) as [FD [r [HrD EF]]].
    rewrite (Reffields_det _ _ HrD _ Hr) in EF. subst Fs.
    assert (Hlt : i < length F) by (apply nth_error_Some; congruence).
    apply Forall2_length in Hes. rewrite !length_map, length_app in Hes.
    destruct (nth_error es i) as [ei|] eqn:Ei.
    + exists ei. eapply Refc_Field; eauto. rewrite nth_error_app1; auto.
    + apply nth_error_None in Ei. lia.
  - intros g es C Fs Us fs HUs Hfs Hr H4 IH4 Eg.
    assert (Hp : Forall (fun e => isValue e \/ exists e', Step e e') es).
    { eapply Forall2_Forall_l; [|exact IH4]. simpl. intros a b Hab. apply Hab. auto. }
    destruct (list_progress es Hp) as [Hall|[i [ei [ei' [es' [H1 [H2 [H3 [H5 H6]]]]]]]]].
    + left. apply isValue_new. auto.
    + right. exists (ExpNew C es'). eapply RefRC_New_Arg; eauto.
  - intros g e_x b e b' nms H1 IH1 H2 IH2 Eg. right.
    destruct (IH1 Eg) as [Hv|[e' Hs]].
    + exists (subBV e_x e). apply ELetV. auto.
    + exists (ExpLet e' e). apply ELet. auto.
  - intros g e s t H IH Hs Eg. auto.
Qed.

(** * Weakening for values and substitution *)

Lemma val_weaken : forall v, isValue v -> forall g T, HasFJtype g v T -> forall g', HasFJtype g' v T.
Proof.
  induction v using expr_ind'; intros Hv g T Ht g'; try (simpl in Hv; contradiction).
  - apply inv_bc in Ht. eapply FTSub; [apply FTBC|exact Ht].
  - apply inv_ic in Ht. eapply FTSub; [apply FTIC|exact Ht].
  - apply inv_new in Ht. destruct Ht as [Fs [Hr [Hf Hs]]]. eapply FTSub; [|exact Hs].
    apply FTNew with (Fs := Fs) (Us := map erase (map ReffieldType Fs))
      (fs := map ReffieldName Fs); auto.
    rewrite isValue_new in Hv.
    assert (Hq : Forall (fun e => forall g T, HasFJtype g e T -> forall g', HasFJtype g' e T) es)
      by (eapply Forall_mp; [exact H|exact Hv]).
    eapply Forall_Forall2_combine; [|exact Hq|exact Hf]. simpl. intros a b Ha Hab. eauto.
Qed.

Fixpoint fjapp (g1 g2 : fjenv) : fjenv :=
  match g1 with
  | FEmpty => g2
  | FCons x t g => FCons x t (fjapp g g2)
  end.

Lemma bound_app : forall x t g1 g2, bound_inF x t (fjapp g1 g2) -> bound_inF x t g1 \/ bound_inF x t g2.
Proof.
  intros x t g1 g2. induction g1; simpl; auto. intros [H|H]; auto.
  destruct (IHg1 H); auto.
Qed.

Lemma subst_fj : forall g e T, HasFJtype g e T -> forall g1 y bx v,
  g = fjapp g1 (FCons y bx FEmpty) -> (forall t, ~ bound_inF y t g1) -> isValue v ->
  HasFJtype FEmpty v bx -> HasFJtype g1 (subFV y v e) T.
Proof.
  apply (HasFJtype_ind' (fun g e T => forall g1 y bx v,
    g = fjapp g1 (FCons y bx FEmpty) -> (forall t, ~ bound_inF y t g1) -> isValue v ->
    HasFJtype FEmpty v bx -> HasFJtype g1 (subFV y v e) T)).
  - intros. simpl. apply FTBC.
  - intros. simpl. apply FTIC.
  - intros g x b Hb g1 y bx v Eg Hy Hv Hvt. subst g. simpl. destruct (y =? x) eqn:E.
    + apply Nat.eqb_eq in E. subst x. apply bound_app in Hb. destruct Hb as [Hb|Hb].
      * exfalso. eapply Hy; eauto.
      * simpl in Hb. destruct Hb as [[_ Eb]|[]]. subst. eapply val_weaken; eauto.
    + apply Nat.eqb_neq in E. apply bound_app in Hb. destruct Hb as [Hb|Hb].
      * apply FTVar. auto.
      * simpl in Hb. destruct Hb as [[Ex _]|[]]. subst. contradiction.
  - intros g e op He IH g1 y bx v Eg Hy Hv Hvt. simpl. apply FTUnOP. eapply IH; eauto.
  - intros g e1 e2 op H1 IH1 H2 IH2 g1 y bx v Eg Hy Hv Hvt. simpl.
    apply FTBinOP; [eapply IH1|eapply IH2]; eauto.
  - intros g e1 e2 m t rt C ps H1 IH1 Hm H2 IH2 g1 y bx v Eg Hy Hv Hvt. simpl.
    eapply FTInvok; [eapply IH1|exact Hm|eapply IH2]; eauto.
  - intros g e1 e2 m t rt C ps H1 IH1 Hm H2 IH2 g1 y bx v Eg Hy Hv Hvt. simpl.
    eapply FTInvokI; [eapply IH1|exact Hm|eapply IH2]; eauto.
  - intros g e f T C F i ff He IH Hr Hn Hf HT g1 y bx v Eg Hy Hv Hvt. simpl.
    eapply FTField; [eapply IH|exact Hr|exact Hn|exact Hf|exact HT]; eauto.
  - intros g es C Fs Us fs HUs Hfs Hr H4 IH4 g1 y bx v Eg Hy Hv Hvt.
    rewrite subFV_new. eapply FTNew; [exact HUs|exact Hfs|exact Hr|].
    apply (proj2 (Forall2_map_l _ _ _ _)). revert IH4. apply Forall2_mono.
    intros a b Hab. eapply Hab; eauto.
  - intros g e_x b e b' nms H1 IH1 H2 IH2 g1 y bx v Eg Hy Hv Hvt. simpl.
    apply FTLet with (b := b) (nms := union nms (singleton y)).
    + eapply IH1; eauto.
    + intros z Hz. apply notin_union in Hz. destruct Hz as [Hz1 Hz2].
      assert (Hzy : z <> y) by (intro; subst; apply Hz2; simpl; auto).
      unfold unbind. rewrite <- subFV_open_comm; auto.
      apply (IH2 z Hz1 (FCons z b g1) y bx v); auto.
      * subst g. reflexivity.
      * simpl. intros t [[E _]|Hb]; [congruence|eapply Hy; eauto].
  - intros g e s t H IH Hs g1 y bx v Eg Hy Hv Hvt. eapply FTSub; eauto.
Qed.

(** * Preservation *)

Lemma mtype_ok_body : forall C0 rt m ps t e, MType_OK C0 (MDefn (MDecl rt m ps t) e) ->
  (forall y y', y <> y' ->
     Hastype (Cons y' (openT_at 0 y t) (Cons y (TRefn (TNom (TClass C0)) ps) Empty))
             (open_at 1 y (open_at 0 y' e)) (openT_at 1 y (openT_at 0 y' rt))) /\
  fv e = empty.
Proof. intros C0 rt m ps t e H. inversion H; subst. split; auto. Qed.

Lemma preservation : forall e e', Step e e' -> forall T, HasFJtype FEmpty e T -> HasFJtype FEmpty e' T.
Proof.
  intros e e' Hs. induction Hs; intros T HT.
  - apply inv_unop in HT. destruct HT as [He Hsub]. eapply FTSub; [|exact Hsub].
    apply FTUnOP. auto.
  - revert HT. destruct pf. intros HT. apply inv_unop in HT. destruct HT as [_ Hsub].
    simpl in Hsub. destruct b; simpl; (eapply FTSub; [apply FTBC|exact Hsub]).
  - apply inv_binop in HT. destruct HT as [H1 [H2 Hsub]]. eapply FTSub; [|exact Hsub].
    apply FTBinOP; auto.
  - apply inv_binop in HT. destruct HT as [H1 [H2 Hsub]]. eapply FTSub; [|exact Hsub].
    apply FTBinOP; auto.
  - revert HT. destruct pf; intros HT; apply inv_binop in HT; destruct HT as [_ [_ Hsub]];
      simpl in Hsub; simpl; (eapply FTSub; [apply FTBC|exact Hsub]).
  - apply inv_invok in HT. destruct HT as [t [rt [ps [Hsub [H2 [[C [H1 Hm]]|[I [H1 Hm]]]]]]]];
      eapply FTSub; try exact Hsub; [eapply FTInvok|eapply FTInvokI]; eauto.
  - apply inv_invok in HT. destruct HT as [t [rt [ps [Hsub [H2 [[C [H1 Hm]]|[I [H1 Hm]]]]]]]];
      eapply FTSub; try exact Hsub; [eapply FTInvok|eapply FTInvokI]; eauto.
  - rename e into body. apply inv_invok in HT. destruct HT as [t [rt [ps [Hsub [Hv2 Hcase]]]]].
    assert (Hrecv : exists T0, HasFJtype FEmpty (ExpNew C es) T0 /\
      ((exists C', T0 = TNom (TClass C') /\ mtype(m, C') = ps ~> t ~> rt) \/
       (exists I, T0 = TNom (TInterface I) /\ mtypei(m, I) = ps ~> t ~> rt))).
    { destruct Hcase as [[C' [H1' Hm]]|[I [H1' Hm]]]; eexists; split; eauto. }
    destruct Hrecv as [T0 [Hrt Hc]].
    destruct (invok_target _ _ _ _ _ _ _ Hrt Hc) as [ps1 [t1 [rt1 [Hm1 [Ht1 Hr1]]]]].
    destruct (mtype_body _ _ _ _ _ Hm1) as [C0 [e0 [HsubC [Hb Hok]]]].
    rewrite (mbody_det _ _ _ H _ Hb).
    apply mtype_ok_body in Hok. destruct Hok as [Hty Hfv].
    pose proof (Hty 0 1 ltac:(discriminate)) as Hbody.
    apply erasure in Hbody. simpl in Hbody. rewrite !erase_openT in Hbody.
    pose proof Hrt as Hrn. apply inv_new in Hrn. destruct Hrn as [Fs [HrF [HesF HsF]]].
    assert (Hw : HasFJtype FEmpty (ExpNew C es) (TNom (TClass C0))).
    { eapply FTSub; [eapply FTNew; [reflexivity|reflexivity|exact HrF|exact HesF]|].
      constructor. exact HsubC. }
    pose proof (subst_fj _ _ _ Hbody (FCons 1 (erase t1) FEmpty) 0 (TNom (TClass C0))
                  (ExpNew C es) eq_refl ltac:(intros ? [[E _]|[]]; discriminate) H1 Hw) as Hb1.
    pose proof (subst_fj _ _ _ Hb1 FEmpty 1 (erase t1) v eq_refl ltac:(intros ? [])
                  H0 (FTSub _ _ _ _ Hv2 Ht1)) as Hb2.
    assert (Eq : subFV 1 v (subFV 0 (ExpNew C es) (open_at 1 0 (open_at 0 1 e0))) =
                 subBV_at 1 (ExpNew C es) (subBV v e0)).
    { rewrite subFV_open_same by auto.
      rewrite subFV_open_comm by (auto; discriminate).
      rewrite (subFV_notfv e0) by (rewrite Hfv; intros []).
      rewrite subFV_subBV_comm by auto.
      rewrite subFV_open_same by auto.
      rewrite (subFV_notfv e0) by (rewrite Hfv; intros []).
      reflexivity. }
    rewrite <- Eq. eapply FTSub; [exact Hb2|]. eapply FJSubtype_trans; eauto.
  - apply inv_field in HT. destruct HT as [C' [F [j [ff [Hrt [HrF [Hnj [Href Hsub]]]]]]]].
    apply inv_new in Hrt. destruct Hrt as [Fs0 [Hr0 [Hes HsC]]].
    rewrite (Reffields_det _ _ Hr0 _ H) in Hes.
    inversion HsC as [| | |? ? Hsc]; subst.
    destruct (sub_fields _ _ Hsc C C' Fs eq_refl eq_refl H) as [FD [r [HrD EF]]].
    rewrite (Reffields_det _ _ HrD _ HrF) in EF.
    assert (Hnj' : nth_error Fs j = Some ff).
    { rewrite EF, nth_error_app1; [exact Hnj|]. apply nth_error_Some. congruence. }
    assert (Eij : i = j).
    { pose proof (Reffields_nodup _ _ H) as Hnd. unfold refs in Hnd.
      rewrite NoDup_nth_error in Hnd. apply Hnd.
      - rewrite length_map. apply nth_error_Some. congruence.
      - rewrite !nth_error_map, H0, Hnj'. exact (f_equal Some (eq_sym Href)). }
    subst j. rewrite H0 in Hnj'. injection Hnj' as E. subst ff.
    apply Forall2_nth_iff in Hes. destruct Hes as [_ Hn].
    eapply FTSub; [|exact Hsub]. eapply Hn; [exact H1|].
    rewrite !nth_error_map, H0. reflexivity.
  - apply inv_field in HT. destruct HT as [C' [F [j [ff [Hrt [HrF [Hnj [Href Hsub]]]]]]]].
    eapply FTSub; [|exact Hsub]. eapply FTField; eauto.
  - apply inv_new in HT. destruct HT as [Fs [Hr [Hes Hsub]]]. eapply FTSub; [|exact Hsub].
    apply FTNew with (Fs := Fs) (Us := map erase (map ReffieldType Fs))
      (fs := map ReffieldName Fs); auto.
    apply Forall2_nth_iff in Hes. destruct Hes as [Hl Hn].
    apply Forall2_nth_iff. split; [congruence|].
    intros k a b Ha Hb. destruct (Nat.eq_dec k i).
    + subst k. rewrite H0 in Ha. injection Ha as Ha. subst a. apply IHHs. eapply Hn; eauto.
    + rewrite <- H1 in Ha; auto. eapply Hn; eauto.
  - apply inv_let in HT. destruct HT as [b [b' [nms [H1 [H2 Hsub]]]]].
    eapply FTSub; [|exact Hsub]. apply FTLet with (b := b) (nms := nms); auto.
  - apply inv_let in HT. destruct HT as [b [b' [nms [H1 [H2 Hsub]]]]].
    destruct (fresh_var (nms ++ fv e)) as [y Hy].
    assert (Hy1 : ~ Elem y nms) by (intro; apply Hy; apply in_or_app; auto).
    assert (Hy2 : ~ Elem y (fv e)) by (intro; apply Hy; apply in_or_app; auto).
    pose proof (subst_fj _ _ _ (H2 y Hy1) FEmpty y b v eq_refl ltac:(intros ? []) H H1) as Hs.
    unfold unbind in Hs. rewrite subFV_open_same in Hs by auto.
    rewrite subFV_notfv in Hs by auto. eapply FTSub; [exact Hs|exact Hsub].
Qed.

Theorem type_soundness : forall (e e':expr) (t:type),
    EvalsTo e e' -> Hastype Empty e t -> isValue e' \/  exists e'', Step e' e''.
Proof.
  intros e e' t Hev Ht. apply erasure in Ht. simpl in Ht.
  revert Ht. generalize (erase t) as T. induction Hev; intros T Ht.
  - eapply progress_gen; eauto.
  - eapply IHHev. eapply preservation; eauto.
Qed.
