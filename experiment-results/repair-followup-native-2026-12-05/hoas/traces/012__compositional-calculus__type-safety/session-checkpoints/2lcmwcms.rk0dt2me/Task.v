Require Import Infrastructure.

Require Import Coq.Program.Equality.

Require Import List.

Import ListNotations.

Require Import Arith Lia.

Local Ltac fresh_atom x L H := destruct (atom_fresh L) as [x H].
Local Ltac freshness := solve [fsetdec].
Local Ltac cases_index :=
  repeat match goal with
  | |- context [lt_eq_lt_dec ?i ?k] =>
      destruct (lt_eq_lt_dec i k) as [[?|?]|?]
  end.

(* Ordinary components distribute intersections through result types.
   The flags record which type variables have bottom-like bounds. *)
Local Fixpoint bottom (A : typ) : bool :=
  match A with
  | t_bot => true
  | t_and B C => (bottom B || bottom C)%bool
  | _ => false
  end.

Local Definition flags := nat -> bool.
Local Definition free_flags := atom -> bool.
Local Definition push (b : bool) (bs : flags) : flags :=
  fun i => match i with 0 => b | S j => bs j end.

Local Fixpoint top (F : free_flags) (bs : flags) (A : typ) : Prop :=
  match A with
  | t_tvar_b i => bs i = true
  | t_tvar_f X => F X = true
  | t_top => True
  | t_and B C => top F bs B /\ top F bs C
  | t_arrow _ C | t_rcd _ C => top F bs C
  | t_forall B C => top F (push (bottom B) bs) C
  | _ => False
  end.

Inductive part : typ -> typ -> Prop :=
| part_b : forall i, part (t_tvar_b i) (t_tvar_b i)
| part_f : forall X, part (t_tvar_f X) (t_tvar_f X)
| part_int : part t_int t_int
| part_bot : part t_bot t_bot
| part_top : part t_top t_top
| part_arrow : forall A B C, part B C -> part (t_arrow A B) (t_arrow A C)
| part_all : forall A B C, part B C -> part (t_forall A B) (t_forall A C)
| part_rcd : forall l B C, part B C -> part (t_rcd l B) (t_rcd l C)
| part_left : forall A B C, part A C -> part (t_and A B) C
| part_right : forall A B C, part B C -> part (t_and A B) C.

Inductive sub (F : free_flags) : flags -> typ -> typ -> Prop :=
| sub_parts : forall bs A B,
    (forall b, part B b -> top F bs b \/
       exists a, part A a /\ beneath F bs a b) ->
    sub F bs A B
with beneath (F : free_flags) : flags -> typ -> typ -> Prop :=
| beneath_b : forall bs i, beneath F bs (t_tvar_b i) (t_tvar_b i)
| beneath_f : forall bs X, beneath F bs (t_tvar_f X) (t_tvar_f X)
| beneath_int : forall bs, beneath F bs t_int t_int
| beneath_bot : forall bs B, beneath F bs t_bot B
| beneath_arrow : forall bs A B C D,
    sub F bs C A -> sub F bs B D ->
    beneath F bs (t_arrow A B) (t_arrow C D)
| beneath_rcd : forall bs l B D, sub F bs B D ->
    beneath F bs (t_rcd l B) (t_rcd l D)
| beneath_all : forall bs A B C D,
    sub F bs C A -> sub F (push (bottom C) bs) B D ->
    beneath F bs (t_forall A B) (t_forall C D).


Local Hint Constructors part beneath : safe_types.

Local Ltac inv H := inversion H; subst; clear H.

Local Lemma sub_part F bs A B b :
  sub F bs A B -> part B b ->
  top F bs b \/ exists a, part A a /\ beneath F bs a b.
Proof. intros H; inversion H; auto. Qed.

Local Lemma top_part F bs A :
  top F bs A <-> forall a, part A a -> top F bs a.
Proof.
  split.
  - intros H a P. revert bs H. induction P; cbn; intuition.
  - revert bs. induction A; intros bs H; simpl in *;
      try solve [exact (H _ (part_b n)) | exact (H _ (part_f X)) | exact (H _ part_int) | exact (H _ part_bot) | exact I].
    + apply IHA2. intros. exact (H _ (part_all _ _ _ H0)).
    + apply IHA2. intros. exact (H _ (part_arrow _ _ _ H0)).
    + split; [apply IHA1 | apply IHA2]; intros; [exact (H _ (part_left _ _ _ H0)) | exact (H _ (part_right _ _ _ H0))].
    + apply IHA. intros. exact (H _ (part_rcd _ _ _ H0)).
Qed.

Local Lemma bottom_part A :
  bottom A = true <-> part A t_bot.
Proof.
  split.
  - induction A; simpl; try discriminate; eauto with safe_types.
    intros H. apply Bool.orb_true_iff in H. destruct H; eauto with safe_types.
  - intros H. remember t_bot as B eqn:E. induction H; inversion E; subst;
      simpl; auto; apply Bool.orb_true_iff; auto.
Qed.

Local Lemma sub_bottom F bs A B : bottom A = true -> sub F bs A B.
Proof.
  intros H. apply bottom_part in H. constructor.
  intros. right. exists t_bot. auto with safe_types.
Qed.

Local Lemma sub_top F bs A B : top F bs B -> sub F bs A B.
Proof. intros H. constructor. intros b P. left. exact ((proj1 (top_part F bs B) H) b P). Qed.

Local Lemma sub_and F bs A B C :
  sub F bs A (t_and B C) <-> sub F bs A B /\ sub F bs A C.
Proof.
  split.
  - intros H. split; constructor; intros b P.
    + exact (sub_part F bs A _ b H (part_left _ _ _ P)).
    + exact (sub_part F bs A _ b H (part_right _ _ _ P)).
  - intros [H1 H2]. constructor. intros b P. inv P.
    + exact (sub_part F bs A B b H1 ltac:(assumption)).
    + exact (sub_part F bs A C b H2 ltac:(assumption)).
Qed.

Local Lemma sub_and_left F bs A B C :
  sub F bs A C -> sub F bs (t_and A B) C.
Proof.
  intros H. constructor. intros b P. apply (sub_part _ _ _ _ _ H) in P.
  destruct P as [P|[a [P Q]]]; eauto with safe_types.
Qed.

Local Lemma sub_and_right F bs A B C :
  sub F bs B C -> sub F bs (t_and A B) C.
Proof.
  intros H. constructor. intros b P. apply (sub_part _ _ _ _ _ H) in P.
  destruct P as [P|[a [P Q]]]; eauto with safe_types.
Qed.

Local Lemma part_trans A B C : part A B -> part B C -> part A C.
Proof.
  intros P. revert C. induction P; intros c Q; auto with safe_types;
    inversion Q; subst; eauto with safe_types.
Qed.

Local Lemma part_self A B : part A B -> part B B.
Proof. induction 1; eauto with safe_types. Qed.

Local Lemma part_not_and A B C : part A (t_and B C) -> False.
Proof. intros H. remember (t_and B C) as T. induction H; try discriminate; auto. Qed.

Local Lemma part_unique A B : part A A -> part A B -> B = A.
Proof.
  revert B. induction A; intros b P Q; inv Q; try reflexivity;
    try solve [exfalso; eapply part_not_and; eauto];
    inv P; f_equal; auto.
Qed.

Local Lemma beneath_sub F bs A B :
  part A A -> part B B -> beneath F bs A B -> sub F bs A B.
Proof.
  intros PA PB H. constructor. intros b P. replace b with B by (symmetry; eauto using part_unique).
  right. exists A. auto.
Qed.

Local Hint Resolve part_self beneath_sub : safe_types.

Local Lemma sub_arrow F bs A B C D :
  sub F bs C A -> sub F bs B D -> sub F bs (t_arrow A B) (t_arrow C D).
Proof.
  intros Contra Co. constructor. intros d P. inv P.
  match goal with P : part D ?x |- _ =>
    destruct (sub_part _ _ _ _ _ Co P) as [T|[b [Pb Hb]]]
  end.
  - left. exact T.
  - right. exists (t_arrow A b). split; eauto with safe_types.
Qed.

Local Lemma sub_rcd F bs l B D :
  sub F bs B D -> sub F bs (t_rcd l B) (t_rcd l D).
Proof.
  intros Co. constructor. intros d P. inv P.
  match goal with P : part D ?x |- _ =>
    destruct (sub_part _ _ _ _ _ Co P) as [T|[b [Pb Hb]]]
  end.
  - left. exact T.
  - right. exists (t_rcd l b). split; eauto with safe_types.
Qed.

Local Lemma sub_all F bs A B C D :
  sub F bs C A -> sub F (push (bottom C) bs) B D ->
  sub F bs (t_forall A B) (t_forall C D).
Proof.
  intros Contra Co. constructor. intros d P. inv P.
  match goal with P : part D ?x |- _ =>
    destruct (sub_part _ _ _ _ _ Co P) as [T|[b [Pb Hb]]]
  end.
  - left. exact T.
  - right. exists (t_forall A b). split; eauto with safe_types.
Qed.

Local Fixpoint size (A : typ) : nat :=
  match A with
  | t_arrow B C | t_and B C | t_forall B C => S (size B + size C)
  | t_rcd _ B => S (size B)
  | _ => 1
  end.

Local Lemma size_positive A : 0 < size A.
Proof. destruct A; simpl; lia. Qed.

Local Lemma part_size A B : part A B -> size B <= size A.
Proof. induction 1; simpl; lia. Qed.

Local Lemma bottom_sub F bs A B :
  sub F bs A B -> bottom B = true -> bottom A = true.
Proof.
  intros H P. apply bottom_part in P.
  destruct (sub_part _ _ _ _ _ H P) as [T|[a [Pa K]]]; [contradiction|].
  inv K. now apply bottom_part.
Qed.

Local Definition flag_le (bs cs : flags) :=
  forall i, bs i = true -> cs i = true.
Local Definition free_le (F G : free_flags) :=
  forall X, F X = true -> G X = true.

Local Lemma push_le b c bs cs :
  (b = true -> c = true) -> flag_le bs cs ->
  flag_le (push b bs) (push c cs).
Proof. intros Hb H [|i]; cbn; auto. Qed.

Local Lemma top_mono F G bs cs A :
  free_le F G -> flag_le bs cs -> top F bs A -> top G cs A.
Proof.
  revert bs cs. induction A; intros bs cs HF HC H; cbn in *;
    try solve [auto | intuition eauto].
  eapply IHA2; eauto using push_le.
Qed.

Local Lemma sub_mono F G :
  free_le F G ->
  forall A B bs cs, flag_le bs cs -> sub F bs A B -> sub G cs A B.
Proof.
  intros HG.
  assert (forall n A B bs cs, size A + size B <= n ->
      flag_le bs cs -> sub F bs A B -> sub G cs A B) as Aux.
  { induction n as [|n IH]; intros A B bs cs Size Hle H;
      [pose proof (size_positive A); lia | constructor; intros b P].
    all: destruct (sub_part _ _ _ _ _ H P) as [T|[a [Q K]]].
    all: try solve [left; exact (top_mono F G bs cs b HG Hle T)].
    all: right; exists a; split; [exact Q|].
    all: pose proof (part_size _ _ P); pose proof (part_size _ _ Q).
    all: inv K; constructor; try solve [eapply IH; [simpl in *; lia| |eassumption];
      auto using push_le]. }
  eauto.
Qed.

Local Lemma sub_top_forward F :
  forall A B bs, sub F bs A B -> top F bs A -> top F bs B.
Proof.
  assert (forall n A B bs, size A + size B <= n ->
      sub F bs A B -> top F bs A -> top F bs B) as Aux.
  { induction n as [|n IH]; intros A B bs Size H T; [pose proof (size_positive A); lia|].
    all: apply (proj2 (top_part F bs B)); intros b P.
    all: destruct (sub_part _ _ _ _ _ H P) as [U|[a [Q K]]]; [exact U|].
    all: pose proof (part_size _ _ P); pose proof (part_size _ _ Q).
    all: pose proof ((proj1 (top_part F bs A) T) _ Q) as Ta.
    all: inv K; cbn in *; try contradiction; try assumption.
    all: match goal with H : sub ?f ?fs ?a ?b |- top ?f ?fs ?b =>
      eapply (IH a b fs); [lia|exact H|] end.
    all: try assumption.
    eapply top_mono; [| |exact Ta].
    - intros X; auto.
    - apply push_le; [eauto using bottom_sub | intros i; auto]. }
  eauto.
Qed.

Local Lemma sub_refl F bs A : sub F bs A A.
Proof.
  revert bs. induction A; intros; eauto using sub_top, sub_bottom, sub_all, sub_arrow, sub_rcd.
  - eauto with safe_types.
  - eauto with safe_types.
  - eauto with safe_types.
  - apply sub_top. exact I.
  - apply sub_and. eauto using sub_and_left, sub_and_right.
Qed.

Local Lemma sub_trans F :
  forall A B C bs, sub F bs A B -> sub F bs B C -> sub F bs A C.
Proof.
  assert (forall n A B C bs, size B <= n ->
      sub F bs A B -> sub F bs B C -> sub F bs A C) as Aux.
  { induction n as [|n IH]; intros A B C bs Size H1 H2; [pose proof (size_positive B); lia|].
    all: constructor; intros c P.
    all: destruct (sub_part _ _ _ _ _ H2 P) as [T|[b [Q K]]]; [left; exact T|].
    all: destruct (sub_part _ _ _ _ _ H1 Q) as [T|[a [R L]]].
    - left. exact (sub_top_forward F b c bs
        (beneath_sub F bs b c (part_self _ _ Q) (part_self _ _ P) K) T).
    - right; exists a; split; [exact R|].
    all: pose proof (part_size _ _ Q).
    all: inversion L; subst; try assumption; try solve [constructor].
    all: inv K; constructor; try solve [
      match goal with H : sub ?f ?g ?a ?b, K : sub ?f ?g ?b ?c |- sub ?f ?g ?a ?c =>
        eapply (IH a b c g); [simpl in *; lia|exact H|exact K] end].
    match goal with K : sub ?f ?g ?b ?c |- sub ?f ?g ?a ?c =>
      eapply (IH a b c g); [simpl in *; lia| |exact K] end.
    eapply sub_mono; [intros X; auto | apply push_le | eassumption].
    all: try solve [unfold flag_le; auto].
    all: intros Bot; match goal with H : sub ?f ?g ?a ?b |- bottom ?a = true =>
      exact (bottom_sub f g a b H Bot) end. }
  eauto.
Qed.

Local Lemma sub_from_part F bs A A' B :
  part A A' -> sub F bs A' B -> sub F bs A B.
Proof.
  intros P S. constructor. intros b Q.
  destruct (sub_part _ _ _ _ _ S Q) as [T|[a [R H]]]; [now left|].
  right. exists a. eauto using part_trans.
Qed.

Local Definition op := open_typ_wrt_typ_rec.

Local Fixpoint ftv (A : typ) : atoms :=
  match A with
  | t_tvar_f X => singleton X
  | t_arrow B C | t_and B C | t_forall B C => ftv B `union` ftv C
  | t_rcd _ B => ftv B
  | _ => {}
  end.

Local Fixpoint ty_scope (k : nat) (A : typ) : Prop :=
  match A with
  | t_tvar_b i => i < k
  | t_arrow B C | t_and B C => ty_scope k B /\ ty_scope k C
  | t_forall B C => ty_scope k B /\ ty_scope (S k) C
  | t_rcd _ B => ty_scope k B
  | _ => True
  end.

Local Lemma scope_mono k j A : k <= j -> ty_scope k A -> ty_scope j A.
Proof. revert k j; induction A; simpl; intuition eauto; try lia; eauto with arith. Qed.

Local Lemma scope_open A :
  forall k U, ty_scope 0 U ->
  (ty_scope (S k) A <-> ty_scope k (op k U A)).
Proof.
  induction A; intros k U H; cbn [op open_typ_wrt_typ_rec ty_scope];
    try solve [intuition eauto].
  - cases_index; subst; cbn; split; intros; try lia; eauto using scope_mono with arith.
  - rewrite (IHA1 k U H), (IHA2 (S k) U H). reflexivity.
  - now rewrite (IHA1 k U H), (IHA2 k U H).
  - now rewrite (IHA1 k U H), (IHA2 k U H).
  - apply IHA; assumption.
Qed.

Local Lemma ftv_open_subset A :
  forall k U, AtomSetImpl.Subset (ftv (op k U A)) (ftv A `union` ftv U).
Proof.
  induction A; unfold AtomSetImpl.Subset in *; intros k U Z H;
    cbn [op open_typ_wrt_typ_rec ftv] in *; try freshness.
  - revert H. cases_index; cbn; intros; freshness.
  - specialize (IHA1 k U Z). specialize (IHA2 (S k) U Z). freshness.
  - specialize (IHA1 k U Z). specialize (IHA2 k U Z). freshness.
  - specialize (IHA1 k U Z). specialize (IHA2 k U Z). freshness.
  - specialize (IHA k U Z). freshness.
Qed.

Local Lemma ftv_open_superset A :
  forall k U, AtomSetImpl.Subset (ftv A) (ftv (op k U A)).
Proof.
  induction A; unfold AtomSetImpl.Subset in *; intros k U Z H;
    cbn [op open_typ_wrt_typ_rec ftv] in *; try freshness.
  - specialize (IHA1 k U Z). specialize (IHA2 (S k) U Z). freshness.
  - specialize (IHA1 k U Z). specialize (IHA2 k U Z). freshness.
  - specialize (IHA1 k U Z). specialize (IHA2 k U Z). freshness.
  - specialize (IHA k U Z). freshness.
Qed.

Local Lemma bottom_open A :
  forall k U, bottom A = true -> bottom (op k U A) = true.
Proof.
  induction A; intros; cbn [op open_typ_wrt_typ_rec bottom] in *; try discriminate; auto.
  apply Bool.orb_true_iff in H. apply Bool.orb_true_iff. intuition eauto.
Qed.

Local Lemma bottom_open_atom A :
  forall k X, bottom (op k (t_tvar_f X) A) = bottom A.
Proof.
  induction A; intros; cbn [op open_typ_wrt_typ_rec bottom]; try reflexivity.
  - cases_index; reflexivity.
  - now rewrite IHA1, IHA2.
Qed.

Local Lemma size_open_atom A :
  forall k X, size (op k (t_tvar_f X) A) = size A.
Proof.
  induction A; intros; cbn [op open_typ_wrt_typ_rec size];
    try reflexivity; try solve [now rewrite ?IHA1, ?IHA2, ?IHA].
  cases_index; reflexivity.
Qed.

Local Lemma top_scope F A :
  forall k bs cs, ty_scope k A ->
  (forall i, i < k -> bs i = cs i) ->
  top F bs A -> top F cs A.
Proof.
  induction A; intros k bs cs W H T; cbn in *; try solve [intuition eauto].
  - intros. rewrite <- H; auto.
  - destruct W. eapply IHA2; [eassumption| |eassumption].
    intros [|i] Less; cbn; auto with arith.
Qed.

Local Definition opened_flags (F : free_flags) (bs cs : flags) k U :=
  (forall i, i < k -> bs i = true -> cs i = true) /\
  (forall i, k < i -> bs i = true -> cs (i - 1) = true) /\
  (bs k = true -> forall ds, top F ds U).

Local Lemma opened_push F bs cs k U b c :
  opened_flags F bs cs k U -> (b = true -> c = true) ->
  opened_flags F (push b bs) (push c cs) (S k) U.
Proof.
  intros [L [R T]] H. split; [|split]; try exact T.
  - intros [|i]; cbn; auto with arith.
  - intros [|i] Less E; [lia|]. cbn in E.
    destruct i; [lia|]. change (cs i = true).
    replace i with (S i - 1) by lia. apply R; auto with arith.
Qed.

Local Lemma top_open F A :
  forall k U bs cs, opened_flags F bs cs k U ->
  top F bs A -> top F cs (op k U A).
Proof.
  induction A; intros k U bs cs H T; cbn [op open_typ_wrt_typ_rec top] in *;
    try solve [intuition eauto].
  - destruct H as [L [R V]]. cases_index; subst; cbn; auto.
  - apply (IHA2 (S k) U (push (bottom A1) bs)); [eapply opened_push; eauto using bottom_open|exact T].
Qed.

Local Lemma open_parts A :
  forall k U b, part (op k U A) b ->
  exists a, part A a /\ part (op k U a) b.
Proof.
  induction A; intros k U b P; cbn [op open_typ_wrt_typ_rec] in *;
    try solve [eexists; split; [constructor | exact P]].
  all: inv P.
  all: match goal with IH : forall k U b, part (op k U ?a) b -> _,
      P : part (op ?k ?u ?a) ?b |- _ =>
      destruct (IH k u b P) as [c [Q R]];
      eexists; split; [solve [eauto with safe_types]|cbn [op open_typ_wrt_typ_rec]; eauto with safe_types]
  end.
Qed.

Local Lemma sub_open_projection F A B :
  part A B -> forall bs k U, sub F bs (op k U A) (op k U B).
Proof.
  induction 1; intros; cbn [op open_typ_wrt_typ_rec];
    eauto using sub_refl, sub_all, sub_arrow, sub_rcd, sub_and_left, sub_and_right.
Qed.

Local Lemma sub_open F :
  forall A B k U bs cs,
    opened_flags F bs cs k U ->
    sub F bs A B -> sub F cs (op k U A) (op k U B).
Proof.
  assert (forall n A B k U bs cs, size A + size B <= n ->
      opened_flags F bs cs k U ->
      sub F bs A B -> sub F cs (op k U A) (op k U B)) as Aux.
  { induction n as [|n IH]; intros A B k U bs cs Large Flags S;
      [pose proof (size_positive A); lia|].
    constructor. intros b P.
    destruct (open_parts _ _ _ _ P) as [d [Q R]].
    destruct (sub_part _ _ _ _ _ S Q) as [T|[a [W K]]].
    - exact (sub_part _ _ _ _ _ (sub_top F cs _ _ (top_open F d k U bs cs Flags T)) R).
    - pose proof (part_size _ _ Q) as SzD.
      pose proof (part_size _ _ W) as SzA.
      assert (sub F cs (op k U a) (op k U d)) as S'.
      { inv K; cbn [op open_typ_wrt_typ_rec] in *;
          try solve [apply sub_refl | apply sub_bottom; reflexivity].
        all: (apply sub_arrow || apply sub_rcd || apply sub_all).
        all: try solve [eapply IH; [simpl in *; lia|exact Flags|eassumption]].
        eapply IH; [simpl in *; lia|eapply opened_push; [exact Flags|apply bottom_open]|eassumption]. }
      exact (sub_part _ _ _ _ _
        (sub_trans F _ _ _ cs (sub_open_projection F _ _ W cs k U) S') R). }
  eauto.
Qed.

Local Lemma part_open_atom A B :
  part A B -> forall k X, part (op k (t_tvar_f X) A) (op k (t_tvar_f X) B).
Proof.
  induction 1; intros; cbn [op open_typ_wrt_typ_rec]; eauto with safe_types.
  cases_index; constructor.
Qed.

Local Lemma op_atom_inj A :
  forall B k X, X `notin` ftv A -> X `notin` ftv B ->
    op k (t_tvar_f X) A = op k (t_tvar_f X) B -> A = B.
Proof.
  induction A; destruct B; intros k Z FA FB Eq;
    cbn [op open_typ_wrt_typ_rec ftv] in *;
    repeat match type of Eq with
    | context [lt_eq_lt_dec ?i ?k] =>
        destruct (lt_eq_lt_dec i k) as [[?|?]|?]
    end;
    try discriminate; try solve [inversion Eq; subst; try reflexivity; try freshness; f_equal; lia];
    inv Eq; f_equal; eauto; try freshness.
Qed.

Local Definition atom_flags (F G : free_flags) (bs cs : flags) (k : nat) (X : atom) :=
  (forall Y, Y <> X -> F Y = G Y) /\
  (forall i, i < k -> bs i = cs i) /\
  (forall i, k < i -> bs i = cs (i - 1)) /\ bs k = G X.

Local Lemma atom_flags_push F G bs cs k X b :
  atom_flags F G bs cs k X ->
  atom_flags F G (push b bs) (push b cs) (S k) X.
Proof.
  intros [V [L [R E]]]. repeat split; try exact V; try exact E.
  - intros [|i] Lt; cbn; auto with arith.
  - intros [|[|i]] Lt; try lia. change (bs (S i) = cs i).
    rewrite R by lia. f_equal. lia.
Qed.

Local Lemma top_atom F G A :
  forall bs cs k X, atom_flags F G bs cs k X -> X `notin` ftv A ->
  (top F bs A <-> top G cs (op k (t_tvar_f X) A)).
Proof.
  induction A; intros bs cs k Z Flags Fresh; cbn [top op open_typ_wrt_typ_rec ftv] in *;
    try tauto.
  - destruct Flags as [_ [L [R E]]]. cases_index; subst; cbn;
      first [rewrite L by lia | rewrite R by lia | rewrite E]; tauto.
  - destruct Flags as [V _]. rewrite V by freshness. tauto.
  - rewrite bottom_open_atom. apply IHA2; [now apply atom_flags_push|freshness].
  - apply IHA2; auto.
  - rewrite <- (IHA1 bs cs k Z Flags ltac:(freshness)).
    rewrite <- (IHA2 bs cs k Z Flags ltac:(freshness)). tauto.
  - apply IHA; auto.
Qed.

Local Lemma ftv_part A B : part A B -> AtomSetImpl.Subset (ftv B) (ftv A).
Proof.
  induction 1; unfold AtomSetImpl.Subset in *; cbn in *; intros Z Hx;
    eauto using AtomSetImpl.union_2, AtomSetImpl.union_3.
  all: apply AtomSetImpl.union_1 in Hx; destruct Hx;
    eauto using AtomSetImpl.union_2, AtomSetImpl.union_3.
Qed.

Local Ltac open_atom_shape E :=
  repeat match type of E with
    | context [lt_eq_lt_dec ?i ?k] =>
      destruct (lt_eq_lt_dec i k) as [[?|?]|?]
  end;
  try discriminate; inv E.

Local Lemma sub_atom_reflect F G :
  forall A B bs cs k X,
    atom_flags F G bs cs k X ->
    X `notin` ftv A -> X `notin` ftv B ->
    sub G cs (op k (t_tvar_f X) A) (op k (t_tvar_f X) B) ->
    sub F bs A B.
Proof.
  assert (forall n A B bs cs k X, size A + size B <= n ->
    atom_flags F G bs cs k X ->
    X `notin` ftv A -> X `notin` ftv B ->
    sub G cs (op k (t_tvar_f X) A) (op k (t_tvar_f X) B) ->
    sub F bs A B) as Aux.
  { induction n as [|n IH]; intros A B bs cs k X Sz Flags FA FB S;
      [pose proof (size_positive A); lia|].
    constructor. intros b P.
    specialize (sub_part _ _ _ _ _ S (part_open_atom _ _ P k X)) as U.
    assert (X `notin` ftv b) as Fb by (pose proof (ftv_part _ _ P); freshness).
    destruct U as [T | [ao [Q K]]].
    - left. exact (proj2 (top_atom F G b bs cs k X Flags Fb) T).
    - destruct (open_parts _ _ _ _ Q) as [a [R Pa]].
      pose proof (part_open_atom _ _ (part_self _ _ R) k X) as Self.
      rewrite (part_unique _ _ Self Pa) in K.
      assert (X `notin` ftv a) as Fa by (pose proof (ftv_part _ _ R); freshness).
      pose proof (part_size _ _ P) as SzB.
      pose proof (part_size _ _ R) as SzA.
      assert (sub F bs a b) as Fact.
      { remember (op k (t_tvar_f X) a) as u eqn:Eu.
        remember (op k (t_tvar_f X) b) as v eqn:Ev.
        destruct K.
        all: try solve [assert (a = b) by (apply (op_atom_inj a b k X); [exact Fa|exact Fb|congruence]); subst; apply sub_refl].
        - destruct a; cbn [op open_typ_wrt_typ_rec] in Eu; open_atom_shape Eu.
          apply sub_bottom; reflexivity.
        - destruct a, b; cbn [op open_typ_wrt_typ_rec] in Eu, Ev;
            open_atom_shape Eu; open_atom_shape Ev.
          apply sub_arrow; (eapply IH; [simpl in *; lia | exact Flags | cbn in *; freshness | cbn in *; freshness | eassumption]).
        - destruct a, b; cbn [op open_typ_wrt_typ_rec] in Eu, Ev;
            open_atom_shape Eu; open_atom_shape Ev.
          apply sub_rcd. eapply IH; [simpl in *; lia | exact Flags | cbn in *; freshness | cbn in *; freshness | eassumption].
        - destruct a, b; cbn [op open_typ_wrt_typ_rec] in Eu, Ev;
            open_atom_shape Eu; open_atom_shape Ev.
          apply sub_all.
          + eapply IH; [simpl in *; lia | exact Flags | cbn in *; freshness | cbn in *; freshness | eassumption].
          + repeat match goal with H : sub _ (push (bottom (op _ (t_tvar_f _) _)) _) _ _ |- _ => rewrite bottom_open_atom in H end.
            eapply IH; [simpl in *; lia | eapply atom_flags_push; exact Flags | cbn in *; freshness | cbn in *; freshness | eassumption]. }
      exact (sub_part _ _ _ _ _ (sub_from_part F bs A a b R Fact) (part_self _ _ P)). }
  eauto.
Qed.

Local Lemma lc_scope A : lc_typ A <-> ty_scope 0 A.
Proof.
  split.
  - induction 1; simpl; auto.
    split; auto. destruct (atom_fresh {}) as [X HX].
    exact (proj2 (scope_open B 0 (t_tvar_f X) I) (H1 X)).
  - assert (forall n A, size A <= n -> ty_scope 0 A -> lc_typ A) as Aux.
    { induction n as [|n IH]; intros B Sz P; [pose proof (size_positive B); lia|].
      destruct B; cbn in P; try lia; try solve [constructor].
      - constructor.
        + apply (IH B1); [simpl in Sz; lia|tauto].
        + intros X. apply (IH (op 0 (t_tvar_f X) B2)).
          * rewrite size_open_atom. simpl in Sz. lia.
          * exact (proj1 (scope_open B2 0 (t_tvar_f X) I) (proj2 P)).
      - constructor; (apply IH; [simpl in Sz; lia|tauto]).
      - constructor; (apply IH; [simpl in Sz; lia|tauto]).
      - constructor. apply IH; [simpl in Sz; lia|assumption]. }
    eauto.
Qed.

Local Definition well (D : tctx) (A : typ) :=
  ty_scope 0 A /\ AtomSetImpl.Subset (ftv A) (dom D).

Local Lemma well_open D A B X :
  well D A -> ty_scope 1 B -> AtomSetImpl.Subset (ftv B) (dom D) ->
  well ((X,A)::D) (op 0 (t_tvar_f X) B).
Proof.
  intros W S F. split; [exact (proj1 (scope_open B 0 (t_tvar_f X) I) S)|].
  pose proof (ftv_open_subset B 0 (t_tvar_f X)). simpl in H |- *. freshness.
Qed.

Local Lemma well_close D A B X :
  X `notin` ftv B -> well ((X,A)::D) (op 0 (t_tvar_f X) B) ->
  ty_scope 1 B /\ AtomSetImpl.Subset (ftv B) (dom D).
Proof.
  intros Fr [S F]. split; [exact (proj2 (scope_open B 0 (t_tvar_f X) I) S)|].
  pose proof (ftv_open_superset B 0 (t_tvar_f X)). simpl in F. freshness.
Qed.

Local Lemma well_TWell D A : well D A <-> TWell D A.
Proof.
  split; [|induction 1].
  - assert (forall n D A, size A <= n -> well D A -> TWell D A) as Aux.
    { induction n as [|n IH]; intros E B Sz [P Q]; [pose proof (size_positive B); lia|].
      destruct B; cbn in P, Q; try lia; try solve [constructor].
      - assert (X `in` dom E) as Xin by (apply Q; freshness).
        destruct (binds_In_inv _ X E Xin) as [U H].
        + eapply TW_var; eauto.
      - apply (TW_all (dom E)).
        + apply (IH _ B1); [simpl in Sz; lia|split; [tauto|freshness]].
        + intros X Fr. apply (IH _ (op 0 (t_tvar_f X) B2)).
          * rewrite size_open_atom. simpl in Sz. lia.
          * apply well_open; [split; [tauto|freshness]|tauto|freshness].
      - apply TW_arrow; (apply IH; [simpl in Sz; lia|split; [tauto|freshness]]).
      - apply TW_and; (apply IH; [simpl in Sz; lia|split; [tauto|freshness]]).
      - constructor. apply IH; simpl in Sz; [lia|split; auto]. }
    eauto.
  - split; simpl; auto; freshness.
  - split; simpl; auto; freshness.
  - split; simpl; auto; freshness.
  - pose proof (binds_In _ _ _ _ H). split; simpl; auto; freshness.
  - exact IHTWell.
  - destruct IHTWell1, IHTWell2. split; simpl; [tauto|freshness].
  - destruct IHTWell1, IHTWell2. split; simpl; [tauto|freshness].
  - destruct IHTWell as [P Q]. fresh_atom X (L `union` ftv B) Fr.
    destruct (well_close D A B X ltac:(freshness) (H1 X ltac:(freshness))) as [R V].
    split; simpl; [auto | freshness].
Qed.

Local Lemma bottom_like A : lc_typ A -> (bottom A = true <-> botLike A).
Proof.
  intro W. split.
  - induction A; simpl; intro K; try discriminate; [constructor|].
    inv W. apply Bool.orb_true_iff in K. destruct K; auto using BL_andl, BL_andr.
  - clear W; induction 1; simpl; auto.
    all: apply Bool.orb_true_iff; auto.
Qed.

Local Fixpoint split_type (A : typ) : option (typ * typ) :=
  match A with
  | t_and B C => Some (B,C)
  | t_arrow B C =>
      option_map (fun '(C1,C2) => (t_arrow B C1,t_arrow B C2)) (split_type C)
  | t_forall B C =>
      option_map (fun '(C1,C2) => (t_forall B C1,t_forall B C2)) (split_type C)
  | t_rcd l B =>
      option_map (fun '(B1,B2) => (t_rcd l B1,t_rcd l B2)) (split_type B)
  | _ => None
  end.

Local Lemma split_open_atom A :
  forall k X, split_type (op k (t_tvar_f X) A) =
    option_map (fun '(B,C) => (op k (t_tvar_f X) B, op k (t_tvar_f X) C))
      (split_type A).
Proof.
  induction A; intros; cbn [split_type op open_typ_wrt_typ_rec]; try reflexivity.
  - cases_index; reflexivity.
  - rewrite IHA2. destruct (split_type A2) as [[B C]|]; reflexivity.
  - rewrite IHA2. destruct (split_type A2) as [[B C]|]; reflexivity.
  - rewrite IHA. destruct (split_type A) as [[B C]|]; reflexivity.
Qed.

Local Ltac split_part_constructor IH S :=
  destruct IH as [P Q];
  destruct (split_type S) as [[U V]|] eqn:ES; simpl in *;
  [ split;
    [ split; [discriminate|intros K; inv K;
      match goal with T : part S S |- _ => apply P in T; discriminate end]
    | intros B C K; inv K; intros a; split;
      [ intro K; inv K;
        match goal with T : part S ?r |- _ =>
          destruct (proj1 (Q U V eq_refl r) T); eauto with safe_types
        end
      | intros [K|K]; inv K; constructor; apply (proj2 (Q U V eq_refl _)); auto ] ]
  | split; [split; [intros; constructor; tauto|auto]|discriminate] ].

Local Lemma split_part A :
  (split_type A = None <-> part A A) /\
  (forall B C, split_type A = Some (B,C) ->
    forall a, part A a <-> part B a \/ part C a).
Proof.
  induction A; cbn [split_type]; try solve
    [split; [split; [intros; constructor|auto]|discriminate]].
  - split_part_constructor IHA2 A2.
  - split_part_constructor IHA2 A2.
  - split.
    + split; [discriminate|intros K; exfalso; eapply part_not_and; eauto].
    + intros B C K. inv K. split; [intros H; inv H; auto|intros [H|H]; eauto with safe_types].
  - split_part_constructor IHA A.
Qed.

Local Lemma split_size A B C :
  split_type A = Some (B,C) -> size B < size A /\ size C < size A.
Proof.
  revert B C. induction A; intros B C E; cbn [split_type] in E; try discriminate.
  - destruct (split_type A2) as [[U V]|] eqn:P; inv E.
    destruct (IHA2 _ _ eq_refl); simpl; lia.
  - destruct (split_type A2) as [[U V]|] eqn:P; inv E.
    destruct (IHA2 _ _ eq_refl); simpl; lia.
  - inv E. simpl; lia.
  - destruct (split_type A) as [[U V]|] eqn:P; inv E.
    destruct (IHA _ _ eq_refl); simpl; lia.
Qed.

Local Lemma split_none_ord A : lc_typ A -> split_type A = None -> ord A.
Proof.
  induction 1; cbn [split_type]; intro O; try constructor.
  - eapply O_all with (L := {}); [assumption|]. intros X _.
    apply H1. change (split_type (op 0 (t_tvar_f X) B) = None).
    rewrite split_open_atom. destruct (split_type B) as [[C D]|]; simpl in *; congruence.
  - assumption.
  - apply IHlc_typ2. destruct (split_type B) as [[C D]|]; simpl in *; congruence.
  - discriminate.
  - apply IHlc_typ. destruct (split_type A) as [[C D]|]; simpl in *; congruence.
Qed.

Local Lemma split_fv A : forall B C,
  split_type A = Some (B,C) ->
  AtomSetImpl.Subset (ftv B) (ftv A) /\ AtomSetImpl.Subset (ftv C) (ftv A).
Proof.
  induction A; intros B C E; cbn [split_type] in E; try discriminate.
  all: try solve [inv E; cbn; split; freshness].
  all: match goal with E : option_map _ (split_type ?Z) = _ |- _ =>
    destruct (split_type Z) as [[P Q]|] eqn:HS; inv E end.
  all: match goal with IH : forall B C, Some (?P,?Q) = _ -> _ |- _ =>
    destruct (IH P Q eq_refl) end.
  all: cbn; split; freshness.
Qed.

Local Lemma spl_split A B C : spl A B C -> split_type A = Some (B,C).
Proof.
  induction 1; cbn [split_type]; auto; try now rewrite IHspl.
  fresh_atom X (L `union` ftv B `union` ftv C1 `union` ftv C2) Fr.
  specialize (H1 X ltac:(freshness)).
  change (split_type (op 0 (t_tvar_f X) B) =
      Some (op 0 (t_tvar_f X) C1, op 0 (t_tvar_f X) C2)) in H1.
  rewrite split_open_atom in H1. destruct (split_type B) as [[U V]|] eqn:Eq;
    [|discriminate].
  injection H1 as E1 E2.
  destruct (split_fv _ _ _ Eq) as [FU FV].
  assert (U = C1) by (apply (op_atom_inj U C1 0 X); [freshness|freshness|exact E1]).
  assert (V = C2) by (apply (op_atom_inj V C2 0 X); [freshness|freshness|exact E2]).
  now subst.
Qed.

Local Lemma split_spl A B C : lc_typ A -> split_type A = Some (B,C) -> spl A B C.
Proof.
  intros LC. revert B C. induction LC; intros U V E;
    cbn [split_type] in E; try discriminate.
  - destruct (split_type B) as [[P Q]|] eqn:D; inv E.
    apply (Sp_all {}); [assumption|]. intros X _.
    apply H0. change (split_type (op 0 (t_tvar_f X) B) =
      Some (op 0 (t_tvar_f X) P, op 0 (t_tvar_f X) Q)).
    now rewrite split_open_atom, D.
  - destruct (split_type B) as [[P Q]|] eqn:D; inv E. constructor; auto.
  - inv E. constructor; auto.
  - destruct (split_type A) as [[P Q]|] eqn:D; inv E. constructor; auto.
Qed.

Local Lemma split_scope A : forall k B C,
  split_type A = Some (B,C) ->
  (ty_scope k A <-> ty_scope k B /\ ty_scope k C).
Proof.
  induction A; intros k B C E; cbn [split_type] in E; try discriminate.
  all: try solve [inv E; cbn; tauto].
  all: match goal with E : option_map _ (split_type ?Z) = _ |- _ =>
    destruct (split_type Z) as [[P Q]|] eqn:HS; inv E end.
  all: cbn; try rewrite (IHA2 k P Q eq_refl);
    try rewrite (IHA2 (S k) P Q eq_refl); try rewrite (IHA k P Q eq_refl); tauto.
Qed.

(* Connect the component relation to the supplied locally nameless rules. *)
Local Definition empty_flags : flags := fun _ => false.
Local Fixpoint ctx_flags (D : tctx) (X : atom) : bool :=
  match D with
  | nil => false
  | (Y,A)::E => if Atom.eq_dec X Y then bottom A else ctx_flags E X
  end.

Local Lemma ctx_flag_bound D X A :
  uniq D -> binds X A D -> ctx_flags D X = bottom A.
Proof.
  induction D as [|[Y B] D IH]; intros U H; [inv H|].
  simpl. destruct (Atom.eq_dec X Y) as [->|Ne].
  - assert (binds Y B ((Y,B)::D)) by (apply binds_cons_2; reflexivity).
    assert (A = B) by (eapply binds_unique; eauto). subst. reflexivity.
  - apply IH; [now inversion U|].
    apply binds_cons_1 in H. destruct H as [[Eq _]|H]; congruence.
Qed.

Local Lemma ctx_flag_true D X :
  ctx_flags D X = true -> exists A, binds X A D /\ bottom A = true.
Proof.
  induction D as [|[Y B] D IH]; cbn; [discriminate|].
  destruct (Atom.eq_dec X Y) as [->|Ne]; intros H.
  - exists B. split; auto using binds_cons_2.
  - destruct (IH H) as [A [Bind Bot]]. exists A. split; auto using binds_cons_3.
Qed.

Local Lemma ctx_atom_flags D X A :
  atom_flags (ctx_flags D) (ctx_flags ((X,A)::D))
    (push (bottom A) empty_flags) empty_flags 0 X.
Proof.
  split; [|repeat split].
  - intros Y Ne. simpl. destruct (Atom.eq_dec Y X); congruence.
  - intros; lia.
  - intros [|i] Less; [lia|reflexivity].
  - simpl. destruct (Atom.eq_dec X X); congruence.
Qed.

Local Lemma TCWell_uniq D : TCWell D -> uniq D.
Proof. induction 1; auto. Qed.

Local Lemma TWell_lc D A : TWell D A -> lc_typ A.
Proof. intro W. apply lc_scope. exact (proj1 (proj2 (well_TWell D A) W)). Qed.

Local Lemma TCWell_binds D X A : TCWell D -> binds X A D -> TWell D A.
Proof.
  intros W. induction W as [|D Y B WD IH WB U]; intro Bind.
  - inv Bind.
  - apply (proj1 (well_TWell _ _)).
    apply binds_cons_1 in Bind. destruct Bind as [[? ?]|Bind].
    + subst. apply well_TWell in WB. destruct WB. split; simpl; auto; freshness.
    + specialize (IH Bind). apply well_TWell in IH. destruct IH. split; simpl; auto; freshness.
Qed.

Local Lemma topLike_top D A : topLike D A -> top (ctx_flags D) empty_flags A.
Proof.
  induction 1; simpl; auto.
  - fresh_atom X (L `union` ftv B) Fr.
    apply (proj2 (top_atom _ _ B _ _ 0 X (ctx_atom_flags D X A) ltac:(freshness))).
    apply H0. freshness.
  - rewrite (ctx_flag_bound D X A) by eauto using TCWell_uniq.
    clear H0; induction H1; simpl; auto; apply Bool.orb_true_iff; auto.
Qed.

Local Lemma top_topLike D A :
  TCWell D -> well D A -> top (ctx_flags D) empty_flags A -> topLike D A.
Proof.
  assert (forall n D A, size A <= n ->
    TCWell D -> well D A -> top (ctx_flags D) empty_flags A -> topLike D A) as Aux.
  { induction n as [|n IH]; intros E B Sz Ctx [Scope Free] H;
      [pose proof (size_positive B); lia|].
    destruct B; simpl in H, Scope, Free; try contradiction; try lia.
    - destruct (ctx_flag_true _ _ H) as [C [Bind Bot]].
      eapply TL_var; [exact Ctx|exact Bind|].
      apply bottom_like; eauto using TCWell_binds, TWell_lc.
    - now constructor.
    - apply (TL_all (dom E)). intros X Fr.
      assert (X `notin` ftv B2) as XX by freshness.
      assert (well E B1) as W by (split; [tauto|freshness]).
      apply (IH _ (op 0 (t_tvar_f X) B2)).
      + rewrite size_open_atom. simpl in Sz. lia.
      + constructor; [exact Ctx|now apply well_TWell|apply uniq_push; [now apply TCWell_uniq|exact Fr]].
      + apply well_open; [assumption|tauto|freshness].
      + apply (proj1 (top_atom _ _ B2 _ _ 0 X (ctx_atom_flags E X B1) XX)); exact H.
    - constructor.
      + apply well_TWell. split; [tauto|freshness].
      + apply IH; [simpl in Sz; lia|exact Ctx|split; [tauto|freshness]|exact H].
    - constructor; (apply IH; [simpl in Sz; lia|exact Ctx|split; [tauto|freshness]|tauto]).
    - constructor. apply IH; [simpl in Sz; lia|exact Ctx|split; auto|exact H]. }
  eauto.
Qed.

Local Lemma algo_sub_sound D A B :
  algo_sub D A B -> sub (ctx_flags D) empty_flags A B.
Proof.
  induction 1; eauto using sub_refl, sub_bottom, topLike_top,
    sub_and_left, sub_and_right, sub_arrow, sub_rcd.
  - apply sub_top. now apply topLike_top.
  - apply sub_all; [assumption|].
    fresh_atom X (L `union` ftv A2 `union` ftv B2) Fr.
    eapply (sub_atom_reflect _ _ A2 B2 _ _ 0 X);
      [apply ctx_atom_flags|freshness|freshness|].
    apply H2. freshness.
  - constructor. intros b P.
    destruct (proj1 (proj2 (split_part B) B1 B2 (spl_split _ _ _ H) b) P);
      [exact (sub_part _ _ _ _ _ IHalgo_sub1 H2)|exact (sub_part _ _ _ _ _ IHalgo_sub2 H2)].
Qed.

Local Lemma ctx_flags_fresh D X : X `notin` dom D -> ctx_flags D X = false.
Proof.
  intro Fr. destruct (ctx_flags D X) eqn:E; auto.
  destruct (ctx_flag_true _ _ E) as [A [H _]].
  pose proof (binds_In _ _ _ _ H). freshness.
Qed.

Local Lemma sub_open_ctx D U X A B :
  X `notin` dom D ->
  sub (ctx_flags D) (push (bottom U) empty_flags) A B ->
  sub (ctx_flags ((X,U)::D)) empty_flags (op 0 (t_tvar_f X) A) (op 0 (t_tvar_f X) B).
Proof.
  intros Fr H. apply (sub_open _ A B 0 (t_tvar_f X) (push (bottom U) empty_flags) empty_flags).
  - split; [intros; lia|split].
    + intros [|i] Less K; discriminate || lia.
    + simpl. intros K ds. destruct (Atom.eq_dec X X); congruence.
  - refine (sub_mono (ctx_flags D) _ _ A B _ _ _ H).
    2: unfold flag_le; auto.
    intros Y K. simpl. destruct (Atom.eq_dec Y X); subst; auto.
    rewrite ctx_flags_fresh in K by assumption. discriminate.
Qed.

Local Lemma well_split D A B C :
  split_type A = Some (B,C) -> well D A -> well D B /\ well D C.
Proof.
  intros E [S F]. destruct (split_fv _ _ _ E) as [P Q].
  apply (proj1 (split_scope A 0 B C E)) in S.
  destruct S. split; split; eauto; freshness.
Qed.

Local Ltac well_piece W :=
  let Scope := fresh in let Free := fresh in
  destruct W as [Scope Free]; cbn in Scope, Free;
  split; [cbn; tauto|cbn; freshness].

Local Lemma algo_sub_complete :
  forall D A B, TCWell D -> well D A -> well D B ->
  sub (ctx_flags D) empty_flags A B -> algo_sub D A B.
Proof.
  assert (forall n D A B, size A + size B <= n -> TCWell D ->
    well D A -> well D B -> sub (ctx_flags D) empty_flags A B -> algo_sub D A B) as Aux.
  { induction n as [|n IH]; intros D A B Sz Ctx W1 W2 S;
      [pose proof (size_positive A); lia|].
    destruct (split_type B) as [[U V]|] eqn:E.
    - destruct (well_split D B U V E W2) as [WU WV].
      destruct (split_size _ _ _ E) as [SU SV].
      assert (lc_typ B) as LC by exact (proj2 (lc_scope B) (proj1 W2)).
      apply (S_and D A B U V); [now apply split_spl| |].
      all: apply IH; try solve [lia|assumption].
      all: constructor; intros b P;
        eapply sub_part; [exact S|apply (proj2 (proj2 (split_part B) U V E b)); auto].
    - assert (Ord : ord B) by (apply split_none_ord; [apply (proj2 (lc_scope B)); exact (proj1 W2)|exact E]).
      pose proof (proj1 (proj1 (split_part B)) E) as PB.
      destruct (sub_part _ _ _ _ _ S PB) as [T|[a [P K]]].
      + apply S_top; [now apply well_TWell|exact Ord|exact (top_topLike D B Ctx W2 T)].
      + clear S E. destruct P as [i | X | | | | A C a P | A C a P | l C a P | A C a P | A C a P].
        * destruct W1 as [N _]. simpl in N. lia.
        * inv K. apply S_var; [exact Ctx|now apply well_TWell].
        * inv K. constructor; assumption.
        * apply S_bot; [exact Ctx|now apply well_TWell|exact Ord].
        * inv K.
        * inv K. apply S_arrow.
          -- inv Ord. assumption.
          -- apply IH; [simpl in *; lia|exact Ctx|well_piece W2|well_piece W1|eassumption].
          -- apply IH; [simpl in *; lia|exact Ctx|well_piece W1|well_piece W2|].
             eapply sub_from_part; eauto.
        * inv K. inv Ord.
          match goal with H : forall X, X `notin` ?L -> ord _ |- _ =>
            apply S_all with (L := L `union` dom D);
            [intros X Fr; apply H; freshness| |]
          end.
          -- apply IH; [simpl in *; lia|exact Ctx|well_piece W2|well_piece W1|eassumption].
          -- intros X Fr.
             apply IH; [unfold open_typ_wrt_typ; fold op; rewrite !size_open_atom; simpl in *; lia| | | |].
             ++ constructor; [exact Ctx|apply well_TWell; well_piece W2|].
                apply uniq_push; [apply TCWell_uniq; exact Ctx|freshness].
             ++ destruct W1, W2. cbn in *.
                apply well_open; [split; [tauto|freshness]|tauto|freshness].
             ++ destruct W2. cbn in *.
                apply well_open; [split; [tauto|freshness]|tauto|freshness].
             ++ apply sub_open_ctx; [freshness|].
                eapply sub_from_part; eauto.
        * inv K. apply S_rcd.
          -- inv Ord. assumption.
          -- apply IH; [simpl in *; lia|exact Ctx|exact W1|exact W2|].
             eapply sub_from_part; eauto.
        * apply S_andl; [apply well_TWell; well_piece W1|exact Ord|].
          apply IH; [simpl in *; lia|exact Ctx|well_piece W1|exact W2|].
          eapply sub_from_part; [exact P|]. apply beneath_sub; eauto with safe_types.
        * apply S_andr; [apply well_TWell; well_piece W1|exact Ord|].
          apply IH; [simpl in *; lia|exact Ctx|well_piece W1|exact W2|].
          eapply sub_from_part; [exact P|]. apply beneath_sub; eauto with safe_types. }
  eauto.
Qed.

Local Lemma algo_sub_trans D A B C :
  TCWell D -> TWell D A -> TWell D C ->
  algo_sub D A B -> algo_sub D B C -> algo_sub D A C.
Proof.
  intros TD WA WC AB BC. apply algo_sub_complete.
  - exact TD.
  - now apply well_TWell.
  - now apply well_TWell.
  - eapply sub_trans; eauto using algo_sub_sound.
Qed.

(* This implementation satisfies the exported binding interface, but
   changing a captured variable to a nonvariable can erase a nested body. *)
Module BindingInterfaceCounterexample.
Module Model.
Inductive expression : Set :=
| bound_var : nat -> expression
| free_var : atom -> expression
| unit : expression
| literal : int -> expression
| abs : typ -> template -> expression
| fixpoint : typ -> template -> expression
| app : expression -> expression -> expression
| merge : expression -> expression -> expression
| anno : expression -> typ -> expression
| record : label -> expression -> expression
| proj : expression -> label -> expression
| tabs : expression -> expression
| tapp : expression -> typ -> expression
with template : Set :=
| hole : template
| body_bound_var : nat -> template
| body_free_var : atom -> template
| body_unit : template
| body_literal : int -> template
| body_abs : typ -> template -> template
| body_fixpoint : typ -> template -> template
| body_app : template -> template -> template
| body_merge : template -> template -> template
| body_anno : template -> typ -> template
| body_record : label -> template -> template
| body_proj : template -> label -> template
| body_tabs : template -> template
| body_tapp : template -> typ -> template
| guard : atom -> template
| outer : template.

Definition exp := expression.
Definition binder := template.
Definition e_var_b := bound_var.
Definition e_var_f := free_var.
Definition e_top := unit.
Definition e_lit := literal.
Definition e_abs := abs.
Definition e_fixpoint := fixpoint.
Definition e_app := app.
Definition e_merge := merge.
Definition e_anno := anno.
Definition e_rcd := record.
Definition e_proj := proj.
Definition e_tabs := tabs.
Definition e_tapp := tapp.

Definition inner_domain := t_arrow t_int t_int.

Fixpoint quote (e : expression) : template :=
  match e with
  | bound_var i => body_bound_var i
  | free_var x => body_free_var x
  | unit => body_unit
  | literal i => body_literal i
  | abs A b => body_abs A b
  | fixpoint A b => body_fixpoint A b
  | app e f => body_app (quote e) (quote f)
  | merge e f => body_merge (quote e) (quote f)
  | anno e A => body_anno (quote e) A
  | record l e => body_record l (quote e)
  | proj e l => body_proj (quote e) l
  | tabs e => body_tabs (quote e)
  | tapp e A => body_tapp (quote e) A
  end.

Definition guard_argument (e : expression) : template :=
  match e with free_var x => guard x | _ => body_unit end.

Fixpoint run (b : template) (u : expression) : expression :=
  match b with
  | hole => u
  | body_bound_var i => bound_var i
  | body_free_var x => free_var x
  | body_unit => unit
  | body_literal i => literal i
  | body_abs A b => abs A b
  | body_fixpoint A b => fixpoint A b
  | body_app b c => app (run b u) (run c u)
  | body_merge b c => merge (run b u) (run c u)
  | body_anno b A => anno (run b u) A
  | body_record l b => record l (run b u)
  | body_proj b l => proj (run b u) l
  | body_tabs b => tabs (run b u)
  | body_tapp b A => tapp (run b u) A
  | guard x => abs t_top (body_app (quote u) (body_free_var x))
  | outer => abs inner_domain (guard_argument u)
  end.

Local Lemma run_quote e u : run (quote e) u = e.
Proof. induction e; simpl; congruence. Qed.

Definition Body (f : exp -> exp) := exists b, forall u, f u = run b u.

Definition view (e : expression) : shape exp binder :=
  match e with
  | bound_var n => v_e_var_b n
  | free_var x => v_e_var_f x
  | unit => v_e_top
  | literal i => v_e_lit i
  | abs A b => v_e_abs A b
  | fixpoint A b => v_e_fixpoint A b
  | app a b => v_e_app a b
  | merge a b => v_e_merge a b
  | anno e A => v_e_anno e A
  | record l e => v_e_rcd l e
  | proj e l => v_e_proj e l
  | tabs e => v_e_tabs e
  | tapp e A => v_e_tapp e A
  end.
Definition pack (s:shape exp binder) : exp := match s with
 | v_e_var_b p => e_var_b p
 | v_e_var_f p => e_var_f p
 | v_e_top  => e_top 
 | v_e_lit p => e_lit p
 | v_e_abs p q => e_abs p q
 | v_e_fixpoint p q => e_fixpoint p q
 | v_e_app p q => e_app p q
 | v_e_merge p q => e_merge p q
 | v_e_anno p q => e_anno p q
 | v_e_rcd p q => e_rcd p q
 | v_e_proj p q => e_proj p q
 | v_e_tabs p => e_tabs p
 | v_e_tapp p q => e_tapp p q
 end.
Lemma view_e_var_b : forall p, view (e_var_b p) = v_e_var_b p. Proof. reflexivity. Qed.
Lemma view_e_var_f : forall p, view (e_var_f p) = v_e_var_f p. Proof. reflexivity. Qed.
Lemma view_e_top : view (e_top ) = v_e_top . Proof. reflexivity. Qed.
Lemma view_e_lit : forall p, view (e_lit p) = v_e_lit p. Proof. reflexivity. Qed.
Lemma view_e_abs : forall p q, view (e_abs p q) = v_e_abs p q. Proof. reflexivity. Qed.
Lemma view_e_fixpoint : forall p q, view (e_fixpoint p q) = v_e_fixpoint p q. Proof. reflexivity. Qed.
Lemma view_e_app : forall p q, view (e_app p q) = v_e_app p q. Proof. reflexivity. Qed.
Lemma view_e_merge : forall p q, view (e_merge p q) = v_e_merge p q. Proof. reflexivity. Qed.
Lemma view_e_anno : forall p q, view (e_anno p q) = v_e_anno p q. Proof. reflexivity. Qed.
Lemma view_e_rcd : forall p q, view (e_rcd p q) = v_e_rcd p q. Proof. reflexivity. Qed.
Lemma view_e_proj : forall p q, view (e_proj p q) = v_e_proj p q. Proof. reflexivity. Qed.
Lemma view_e_tabs : forall p, view (e_tabs p) = v_e_tabs p. Proof. reflexivity. Qed.
Lemma view_e_tapp : forall p q, view (e_tapp p q) = v_e_tapp p q. Proof. reflexivity. Qed.
Lemma pack_view : forall e,pack(view e)=e. Proof. destruct e; reflexivity. Qed.

Fixpoint binder_height (b : template) : nat :=
  match b with
  | body_abs _ p | body_fixpoint _ p => S (binder_height p)
  | body_app p q | body_merge p q => S (Nat.max (binder_height p) (binder_height q))
  | body_anno p _ | body_record _ p | body_proj p _ | body_tabs p | body_tapp p _ =>
      S (binder_height p)
  | guard _ => 3
  | outer => 4
  | _ => 1
  end.

Fixpoint height (e : expression) : nat :=
  match e with
  | abs _ b | fixpoint _ b => S (binder_height b)
  | app a b | merge a b => S (Nat.max (height a) (height b))
  | anno e _ | record _ e | proj e _ | tabs e | tapp e _ => S (height e)
  | _ => 1
  end.

Fixpoint binder_names (b : template) : atoms :=
  match b with
  | body_free_var x => singleton x
  | body_abs _ p | body_fixpoint _ p => {} `union` binder_names p
  | body_app p q | body_merge p q => ({} `union` binder_names p) `union` binder_names q
  | body_anno p _ | body_record _ p | body_proj p _ | body_tabs p | body_tapp p _ =>
      {} `union` binder_names p
  | guard x => {} `union` (({} `union` {}) `union` singleton x)
  | outer => {} `union` {}
  | _ => {}
  end.

Fixpoint names (e : expression) : atoms :=
  match e with
  | free_var x => singleton x
  | abs _ b | fixpoint _ b => {} `union` binder_names b
  | app a b | merge a b => ({} `union` names a) `union` names b
  | anno e _ | record _ e | proj e _ | tabs e | tapp e _ => {} `union` names e
  | _ => {}
  end.
Lemma height_view : forall e,height e=match view e with
 | v_e_var_b p => S (0)
 | v_e_var_f p => S (0)
 | v_e_top  => S (0)
 | v_e_lit p => S (0)
 | v_e_abs p q => S ((Nat.max 0 (binder_height q)))
 | v_e_fixpoint p q => S ((Nat.max 0 (binder_height q)))
 | v_e_app p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | v_e_merge p q => S ((Nat.max (Nat.max 0 (height p)) (height q)))
 | v_e_anno p q => S ((Nat.max 0 (height p)))
 | v_e_rcd p q => S ((Nat.max 0 (height q)))
 | v_e_proj p q => S ((Nat.max 0 (height p)))
 | v_e_tabs p => S ((Nat.max 0 (height p)))
 | v_e_tapp p q => S ((Nat.max 0 (height p)))
 end.
Proof. destruct e; reflexivity. Qed.
Lemma names_view : forall e,names e=match view e with
 | v_e_var_b p => {}
 | v_e_var_f p => singleton p
 | v_e_top  => {}
 | v_e_lit p => {}
 | v_e_abs p q => (union {} (binder_names q))
 | v_e_fixpoint p q => (union {} (binder_names q))
 | v_e_app p q => (union (union {} (names p)) (names q))
 | v_e_merge p q => (union (union {} (names p)) (names q))
 | v_e_anno p q => (union {} (names p))
 | v_e_rcd p q => (union {} (names q))
 | v_e_proj p q => (union {} (names p))
 | v_e_tabs p => (union {} (names p))
 | v_e_tapp p q => (union {} (names p))
 end.
Proof. destruct e; reflexivity. Qed.

Definition abstract_abs x A b :=
  if AtomSetImpl.mem x (binder_names b) then
    match A, b with
    | t_top, body_app (body_free_var p) (body_free_var q) =>
        if Atom.eq_dec x p then guard q else body_unit
    | t_arrow t_int t_int, guard p =>
        if Atom.eq_dec x p then outer else body_unit
    | _, _ => body_unit
    end
  else body_abs A b.

Fixpoint abstract (x : atom) (e : expression) : template :=
  match e with
  | free_var y => if Atom.eq_dec x y then hole else body_free_var y
  | bound_var i => body_bound_var i
  | unit => body_unit
  | literal i => body_literal i
  | abs A b => abstract_abs x A b
  | fixpoint A b => body_fixpoint A b
  | app a b => body_app (abstract x a) (abstract x b)
  | merge a b => body_merge (abstract x a) (abstract x b)
  | anno e A => body_anno (abstract x e) A
  | record l e => body_record l (abstract x e)
  | proj e l => body_proj (abstract x e) l
  | tabs e => body_tabs (abstract x e)
  | tapp e A => body_tapp (abstract x e) A
  end.

Definition bind (f : exp -> exp) : binder :=
  let x := proj1_sig (atom_fresh (names (f unit))) in abstract x (f (free_var x)).

Local Lemma mem_false x s : x `notin` s -> AtomSetImpl.mem x s = false.
Proof.
  intros Fresh. destruct (AtomSetImpl.mem x s) eqn:E; auto.
  apply AtomSetImpl.mem_2 in E. contradiction.
Qed.

Local Lemma abstract_quote x e : x `notin` names e -> abstract x e = quote e.
Proof.
  induction e; cbn [names abstract quote]; intros Fresh;
    try solve [reflexivity | f_equal; intuition eauto; apply IHe; fsetdec].
  - destruct (Atom.eq_dec x a) as [->|]; [fsetdec|reflexivity].
  - unfold abstract_abs. rewrite mem_false by fsetdec. reflexivity.
Qed.

Local Lemma quote_names e : binder_names (quote e) = names e.
Proof. induction e; simpl; congruence. Qed.

Lemma probe_names : forall b, names (run b e_top) = binder_names b.
Proof. induction b; cbn [names binder_names run e_top quote guard_argument]; congruence. Qed.

Local Ltac decide_atom :=
  destruct (Atom.eq_dec _ _) as [?|?]; try contradiction; try reflexivity.

Lemma abstract_run : forall b x, x `notin` binder_names b ->
  abstract x (run b (e_var_f x)) = b.
Proof.
  induction b; intros z Fresh; cbn [run abstract binder_names e_var_f quote] in *;
    try solve [reflexivity | decide_atom | f_equal; eauto; apply IHb; fsetdec].
  - destruct (Atom.eq_dec z a) as [->|]; [fsetdec|reflexivity].
  - unfold abstract_abs. rewrite mem_false by fsetdec. reflexivity.
  - unfold abstract_abs; cbn [binder_names].
    rewrite AtomSetImpl.mem_1 by fsetdec. decide_atom.
  - unfold abstract_abs; cbn [guard_argument binder_names e_var_f].
    rewrite AtomSetImpl.mem_1 by fsetdec. decide_atom.
Qed.

Lemma bind_ext : forall f g, (forall u, f u = g u) -> bind f = bind g.
Proof. intros f g E. unfold bind. rewrite E. now rewrite E. Qed.

Lemma bind_run : forall b, bind (run b) = b.
Proof.
  intro b. unfold bind. rewrite probe_names.
  destruct (atom_fresh (binder_names b)) as [x Fresh]. simpl.
  now apply abstract_run.
Qed.

Lemma run_bind : forall f, Body f -> forall u, run (bind f) u = f u.
Proof.
  intros f [b E] u. rewrite (bind_ext f (run b) E), bind_run. symmetry. apply E.
Qed.

Lemma run_height : forall b x, height (run b (e_var_f x)) = binder_height b.
Proof. induction b; cbn; intros; congruence. Qed.

Fixpoint under_replace (x : atom) (u : expression) (b : template) : template :=
  match b with
  | body_free_var y => if Atom.eq_dec x y then quote u else body_free_var y
  | body_abs A b => body_abs A (under_replace x u b)
  | body_fixpoint A b => body_fixpoint A (under_replace x u b)
  | body_app a b => body_app (under_replace x u a) (under_replace x u b)
  | body_merge a b => body_merge (under_replace x u a) (under_replace x u b)
  | body_anno b A => body_anno (under_replace x u b) A
  | body_record l b => body_record l (under_replace x u b)
  | body_proj b l => body_proj (under_replace x u b) l
  | body_tabs b => body_tabs (under_replace x u b)
  | body_tapp b A => body_tapp (under_replace x u b) A
  | guard y => if Atom.eq_dec x y then guard_argument u else guard y
  | _ => b
  end.

Fixpoint replace (x : atom) (u e : expression) : expression :=
  match e with
  | free_var y => if Atom.eq_dec x y then u else free_var y
  | abs A b => abs A (under_replace x u b)
  | fixpoint A b => fixpoint A (under_replace x u b)
  | app a b => app (replace x u a) (replace x u b)
  | merge a b => merge (replace x u a) (replace x u b)
  | anno e A => anno (replace x u e) A
  | record l e => record l (replace x u e)
  | proj e l => proj (replace x u e) l
  | tabs e => tabs (replace x u e)
  | tapp e A => tapp (replace x u e) A
  | _ => e
  end.

Local Lemma under_replace_id x u b :
  x `notin` binder_names b -> under_replace x u b = b.
Proof.
  induction b; cbn [binder_names under_replace]; intros Fresh; try reflexivity;
    try solve [f_equal; auto; apply IHb; fsetdec].
  all: destruct (Atom.eq_dec x a) as [->|]; [fsetdec|reflexivity].
Qed.

Lemma run_with_fresh : forall b x u, x `notin` binder_names b ->
    run b u = replace x u (run b (e_var_f x)).
Proof.
  induction b; intros z u Fresh; cbn [run replace under_replace e_var_f quote binder_names] in *;
    try solve [reflexivity | decide_atom | f_equal; symmetry; apply under_replace_id; fsetdec |
      f_equal; auto; apply IHb; fsetdec].
  - destruct (Atom.eq_dec z a) as [->|]; [fsetdec|reflexivity].
  - destruct (Atom.eq_dec z z) as [_|N]; [|contradiction].
    destruct (Atom.eq_dec z a) as [->|]; [fsetdec|reflexivity].
  - cbn [guard_argument under_replace e_var_f]. decide_atom.
Qed.

Local Lemma under_replace_names x u b :
  AtomSetImpl.Subset (binder_names (under_replace x u b)) (binder_names b `union` names u).
Proof.
  induction b; cbn [under_replace binder_names]; try fsetdec.
  - destruct (Atom.eq_dec x a); [rewrite quote_names|cbn [binder_names]]; fsetdec.
  - destruct (Atom.eq_dec x a) as [->|]; [destruct u|];
      cbn [guard_argument binder_names names]; fsetdec.
Qed.

Local Lemma abstract_guard z u :
  abstract_abs z t_top (body_app (body_free_var z) (quote u)) = guard_argument u.
Proof.
  unfold abstract_abs. cbn [binder_names].
  rewrite AtomSetImpl.mem_1 by fsetdec.
  destruct u; cbn [quote guard_argument]; try reflexivity.
  decide_atom.
Qed.

Local Lemma under_replace_fresh_raw : forall x u b z,
  z <> x -> z `notin` binder_names b -> z `notin` names u ->
  under_replace x u b = abstract z (replace x u (run b (e_var_f z))).
Proof.
  intros x u b. induction b; intros z Distinct Fresh FreshU;
    cbn [under_replace run replace abstract e_var_f binder_names quote] in *;
    try solve [reflexivity | decide_atom | f_equal; eauto; apply IHb; auto; fsetdec].
  - destruct (Atom.eq_dec x z) as [Eq|_]; [congruence|].
    cbn [abstract]. decide_atom.
  - destruct (Atom.eq_dec x a) as [->|]; [symmetry; now apply abstract_quote|].
    cbn [abstract]. destruct (Atom.eq_dec z a) as [->|]; [fsetdec|reflexivity].
  - unfold abstract_abs. rewrite mem_false; [reflexivity|].
    pose proof (under_replace_names x u b). fsetdec.
  - destruct (Atom.eq_dec x z) as [Eq|_]; [congruence|].
    destruct (Atom.eq_dec x a) as [->|Ne].
    + symmetry. apply abstract_guard.
    + unfold abstract_abs. cbn [binder_names].
      rewrite AtomSetImpl.mem_1 by fsetdec. decide_atom.
  - cbn [guard_argument under_replace abstract_abs e_var_f].
    destruct (Atom.eq_dec x z) as [Eq|_]; [congruence|].
    unfold abstract_abs. cbn [binder_names].
    rewrite AtomSetImpl.mem_1 by fsetdec. decide_atom.
Qed.

Fixpoint under_type (k : nat) (U : typ) (b : template) : template :=
  match b with
  | body_abs A b => body_abs (open_typ_wrt_typ_rec k U A) (under_type k U b)
  | body_fixpoint A b => body_fixpoint (open_typ_wrt_typ_rec k U A) (under_type k U b)
  | body_app a b => body_app (under_type k U a) (under_type k U b)
  | body_merge a b => body_merge (under_type k U a) (under_type k U b)
  | body_anno b A => body_anno (under_type k U b) (open_typ_wrt_typ_rec k U A)
  | body_record l b => body_record l (under_type k U b)
  | body_proj b l => body_proj (under_type k U b) l
  | body_tabs b => body_tabs (under_type (S k) U b)
  | body_tapp b A => body_tapp (under_type k U b) (open_typ_wrt_typ_rec k U A)
  | _ => b
  end.

Fixpoint open_type (k : nat) (U : typ) (e : expression) : expression :=
  match e with
  | abs A b => abs (open_typ_wrt_typ_rec k U A) (under_type k U b)
  | fixpoint A b => fixpoint (open_typ_wrt_typ_rec k U A) (under_type k U b)
  | app a b => app (open_type k U a) (open_type k U b)
  | merge a b => merge (open_type k U a) (open_type k U b)
  | anno e A => anno (open_type k U e) (open_typ_wrt_typ_rec k U A)
  | record l e => record l (open_type k U e)
  | proj e l => proj (open_type k U e) l
  | tabs e => tabs (open_type (S k) U e)
  | tapp e A => tapp (open_type k U e) (open_typ_wrt_typ_rec k U A)
  | _ => e
  end.

Local Lemma under_type_quote k U e :
  under_type k U (quote e) = quote (open_type k U e).
Proof. revert k. induction e; intros; simpl; congruence. Qed.

Lemma open_type_run : forall k U b u, (forall j, open_type j U u = u) ->
  open_type k U (run b u) = run (under_type k U b) u.
Proof.
  intros k U b. revert k. induction b; intros; simpl; try solve [auto | f_equal; eauto].
  - now rewrite under_type_quote, H.
  - destruct u; reflexivity.
Qed.

Local Lemma under_type_names k U b : binder_names (under_type k U b) = binder_names b.
Proof. revert k. induction b; intros; simpl; congruence. Qed.

Lemma type_under_fresh : forall b x k U, x `notin` binder_names b ->
  under_type k U b = abstract x (open_type k U (run b (e_var_f x))).
Proof.
  intros. rewrite open_type_run by reflexivity. symmetry.
  apply abstract_run. now rewrite under_type_names.
Qed.

Lemma uniform : forall f, Body f ->
  (forall u, f u = u) \/ (forall u v, tag (view (f u)) = tag (view (f v))).
Proof.
  intros f [b E]. destruct b; try solve [left; intros; rewrite E; reflexivity];
    right; intros; repeat rewrite E; reflexivity.
Qed.

Lemma body_const : forall e, Body (fun _ => e).
Proof. intro e. exists (quote e). intros. symmetry. apply run_quote. Qed.
Lemma body_id : Body (fun u => u).
Proof. exists hole. reflexivity. Qed.
Lemma replace_e_var_b : forall x u p, replace x u (e_var_b p) = e_var_b p. Proof. reflexivity. Qed.
Lemma open_type_e_var_b : forall k U p, open_type k U (e_var_b p) = e_var_b p. Proof. reflexivity. Qed.
Lemma replace_e_var_f : forall x u p, replace x u (e_var_f p) = if Atom.eq_dec x p then u else e_var_f p. Proof. reflexivity. Qed.
Lemma open_type_e_var_f : forall k U p, open_type k U (e_var_f p) = e_var_f p. Proof. reflexivity. Qed.
Lemma body_e_var_f : forall p, Body (fun u=>e_var_f p). Proof. intros; apply body_const. Qed.
Lemma replace_e_top : forall x u , replace x u (e_top ) = e_top . Proof. reflexivity. Qed.
Lemma open_type_e_top : forall k U , open_type k U (e_top ) = e_top . Proof. reflexivity. Qed.
Lemma body_e_top : Body (fun u=>e_top ). Proof. intros; apply body_const. Qed.
Lemma replace_e_lit : forall x u p, replace x u (e_lit p) = e_lit p. Proof. reflexivity. Qed.
Lemma open_type_e_lit : forall k U p, open_type k U (e_lit p) = e_lit p. Proof. reflexivity. Qed.
Lemma body_e_lit : forall p, Body (fun u=>e_lit p). Proof. intros; apply body_const. Qed.
Lemma replace_e_abs : forall x u p q, replace x u (e_abs p q) = e_abs p (under_replace x u q). Proof. reflexivity. Qed.
Lemma open_type_e_abs : forall k U p q, open_type k U (e_abs p q) = e_abs (open_typ_wrt_typ_rec k U p) (under_type k U q). Proof. reflexivity. Qed.
Lemma replace_e_fixpoint : forall x u p q, replace x u (e_fixpoint p q) = e_fixpoint p (under_replace x u q). Proof. reflexivity. Qed.
Lemma open_type_e_fixpoint : forall k U p q, open_type k U (e_fixpoint p q) = e_fixpoint (open_typ_wrt_typ_rec k U p) (under_type k U q). Proof. reflexivity. Qed.
Lemma replace_e_app : forall x u p q, replace x u (e_app p q) = e_app (replace x u p) (replace x u q). Proof. reflexivity. Qed.
Lemma open_type_e_app : forall k U p q, open_type k U (e_app p q) = e_app (open_type k U p) (open_type k U q). Proof. reflexivity. Qed.
Lemma body_e_app : forall p q, Body p -> Body q -> Body (fun u=>e_app (p u) (q u)). Proof. intros p q [b E] [c F]. exists (body_app b c). intros; simpl; now rewrite E, F. Qed.
Lemma replace_e_merge : forall x u p q, replace x u (e_merge p q) = e_merge (replace x u p) (replace x u q). Proof. reflexivity. Qed.
Lemma open_type_e_merge : forall k U p q, open_type k U (e_merge p q) = e_merge (open_type k U p) (open_type k U q). Proof. reflexivity. Qed.
Lemma body_e_merge : forall p q, Body p -> Body q -> Body (fun u=>e_merge (p u) (q u)). Proof. intros p q [b E] [c F]. exists (body_merge b c). intros; simpl; now rewrite E, F. Qed.
Lemma replace_e_anno : forall x u p q, replace x u (e_anno p q) = e_anno (replace x u p) q. Proof. reflexivity. Qed.
Lemma open_type_e_anno : forall k U p q, open_type k U (e_anno p q) = e_anno (open_type k U p) (open_typ_wrt_typ_rec k U q). Proof. reflexivity. Qed.
Lemma body_e_anno : forall p q, Body p -> Body (fun u=>e_anno (p u) q). Proof. intros p q [b E]. exists (body_anno b q). intros; simpl; now rewrite E. Qed.
Lemma replace_e_rcd : forall x u p q, replace x u (e_rcd p q) = e_rcd p (replace x u q). Proof. reflexivity. Qed.
Lemma open_type_e_rcd : forall k U p q, open_type k U (e_rcd p q) = e_rcd p (open_type k U q). Proof. reflexivity. Qed.
Lemma body_e_rcd : forall p q, Body q -> Body (fun u=>e_rcd p (q u)). Proof. intros p q [b E]. exists (body_record p b). intros; simpl; now rewrite E. Qed.
Lemma replace_e_proj : forall x u p q, replace x u (e_proj p q) = e_proj (replace x u p) q. Proof. reflexivity. Qed.
Lemma open_type_e_proj : forall k U p q, open_type k U (e_proj p q) = e_proj (open_type k U p) q. Proof. reflexivity. Qed.
Lemma body_e_proj : forall p q, Body p -> Body (fun u=>e_proj (p u) q). Proof. intros p q [b E]. exists (body_proj b q). intros; simpl; now rewrite E. Qed.
Lemma replace_e_tabs : forall x u p, replace x u (e_tabs p) = e_tabs (replace x u p). Proof. reflexivity. Qed.
Lemma open_type_e_tabs : forall k U p, open_type k U (e_tabs p) = e_tabs (open_type (S k) U p). Proof. reflexivity. Qed.
Lemma body_e_tabs : forall p, Body p -> Body (fun u=>e_tabs (p u)). Proof. intros p [b E]. exists (body_tabs b). intros; simpl; now rewrite E. Qed.
Lemma replace_e_tapp : forall x u p q, replace x u (e_tapp p q) = e_tapp (replace x u p) q. Proof. reflexivity. Qed.
Lemma open_type_e_tapp : forall k U p q, open_type k U (e_tapp p q) = e_tapp (open_type k U p) (open_typ_wrt_typ_rec k U q). Proof. reflexivity. Qed.
Lemma body_e_tapp : forall p q, Body p -> Body (fun u=>e_tapp (p u) q). Proof. intros p q [b E]. exists (body_tapp b q). intros; simpl; now rewrite E. Qed.

Fixpoint scoped_body (k : nat) (b : template) : Prop :=
  match b with
  | body_bound_var i => i < k
  | body_abs _ b | body_fixpoint _ b => scoped_body k b
  | body_app a b | body_merge a b => scoped_body k a /\ scoped_body k b
  | body_anno b _ | body_record _ b | body_proj b _ | body_tabs b | body_tapp b _ =>
      scoped_body k b
  | _ => True
  end.

Fixpoint scoped (k : nat) (e : expression) : Prop :=
  match e with
  | bound_var i => i < k
  | abs _ b | fixpoint _ b => scoped_body k b
  | app a b | merge a b => scoped k a /\ scoped k b
  | anno e _ | record _ e | proj e _ | tabs e | tapp e _ => scoped k e
  | _ => True
  end.
Lemma scoped_view : forall k e,scoped k e <-> match view e with
 | v_e_var_b p => p < k
 | v_e_var_f p => True
 | v_e_top  => True
 | v_e_lit p => True
 | v_e_abs p q => scoped_body k q
 | v_e_fixpoint p q => scoped_body k q
 | v_e_app p q => scoped k p /\ scoped k q
 | v_e_merge p q => scoped k p /\ scoped k q
 | v_e_anno p q => scoped k p
 | v_e_rcd p q => scoped k q
 | v_e_proj p q => scoped k p
 | v_e_tabs p => scoped k p
 | v_e_tapp p q => scoped k p
 end.
Proof. destruct e; reflexivity. Qed.
Lemma scoped_run : forall k b x, scoped_body k b <-> scoped k (run b (e_var_f x)).
Proof.
  induction b; cbn; intros x;
    repeat match goal with H : forall x : atom, _ <-> _ |- _ => specialize (H x) end;
    tauto.
Qed.

Lemma under_replace_fresh : forall x u b z, z <> x -> z `notin` binder_names b ->
  z `notin` names u -> scoped 0 u ->
  under_replace x u b = abstract z (replace x u (run b (e_var_f z))).
Proof. intros. now apply under_replace_fresh_raw. Qed.
End Model.


(* Use the supplied calculus with an arbitrary binding implementation.
   The local notations keep the loaded rules referring to S after the
   import at the beginning of syntax_ott.v. *)
Module Calculus (S : HigherOrder).
Local Notation "'exp'" := S.exp (at level 0, only parsing).
Local Notation "'binder'" := S.binder (at level 0, only parsing).
Local Notation "'run'" := S.run (at level 0, only parsing).
Local Notation "'bind'" := S.bind (at level 0, only parsing).
Local Notation "'open_type'" := S.open_type (at level 0, only parsing).
Local Notation "'e_var_b'" := S.e_var_b (at level 0, only parsing).
Local Notation "'e_var_f'" := S.e_var_f (at level 0, only parsing).
Local Notation "'e_top'" := S.e_top (at level 0, only parsing).
Local Notation "'e_lit'" := S.e_lit (at level 0, only parsing).
Local Notation "'e_abs'" := S.e_abs (at level 0, only parsing).
Local Notation "'e_fixpoint'" := S.e_fixpoint (at level 0, only parsing).
Local Notation "'e_app'" := S.e_app (at level 0, only parsing).
Local Notation "'e_merge'" := S.e_merge (at level 0, only parsing).
Local Notation "'e_anno'" := S.e_anno (at level 0, only parsing).
Local Notation "'e_rcd'" := S.e_rcd (at level 0, only parsing).
Local Notation "'e_proj'" := S.e_proj (at level 0, only parsing).
Local Notation "'e_tabs'" := S.e_tabs (at level 0, only parsing).
Local Notation "'e_tapp'" := S.e_tapp (at level 0, only parsing).
Load "syntax_ott.v".

Definition safety := forall e e' A,
  Typing nil nil e Inf A -> Infrastructure.star S.exp step e e' ->
  value e' \/ exists e'', step e' e''.

Definition nested_replacement_commutes := forall x u b z,
  z <> x -> z \notin S.binder_names b -> z \notin S.names u -> S.scoped 0 u ->
  S.run (S.under_replace x u b) (S.e_var_f z) =
    S.replace x u (S.run b (S.e_var_f z)).
End Calculus.

Module Type Refutation.
  Declare Module BindingModel : HigherOrder.
  Module Rules := Calculus BindingModel.
  Parameter nested_replacement_fails : ~ Rules.nested_replacement_commutes.
  Parameter unsafe : ~ Rules.safety.
End Refutation.

Module Checked : Refutation.
Module BindingModel := Model.
Module Rules := Calculus BindingModel.
Import Rules Model.

Theorem nested_replacement_fails : ~ Rules.nested_replacement_commutes.
Proof.
  intros Commutes.
  destruct (atom_fresh {}) as [x _].
  destruct (atom_fresh (singleton x)) as [z Fresh].
  assert (z <> x) as Distinct by fsetdec.
  pose proof (Commutes x (literal 0) (guard x) z Distinct
    ltac:(cbn [binder_names]; fsetdec) ltac:(cbn [names]; fsetdec) I) as Eq.
  cbn [BindingModel.run BindingModel.under_replace BindingModel.replace
    BindingModel.e_var_f BindingModel.quote BindingModel.guard_argument] in Eq.
  destruct (Atom.eq_dec x x), (Atom.eq_dec x z); try congruence.
  change (unit = abs t_top (body_app (body_free_var z) (body_literal 0))) in Eq.
  discriminate Eq.
Qed.

Local Definition int_type := t_int.
Local Definition identity_type := t_arrow int_type int_type.
Local Definition result_type := t_arrow t_top int_type.
Local Definition inner_type := t_arrow identity_type result_type.
Local Definition outer_type := t_arrow int_type inner_type.

(* The source is (f 0) id, where f is the annotated
   lambda x. lambda g. lambda z. g x. *)
Local Definition function := e_anno (e_abs int_type outer) outer_type.
Local Definition identity := e_abs int_type hole.
Local Definition initial := e_app (e_app function (e_lit 0)) identity.
Local Definition intermediate := e_app (e_anno (e_abs identity_type body_unit) inner_type) identity.
Local Definition stuck := e_anno e_top result_type.

Local Hint Constructors TWell TCWell CWell lc_typ lc_exp ord papp value prevalue : model.
Local Hint Constructors Typing : model.
Local Hint Resolve uniq_nil uniq_push binds_cons_2 binds_cons_3 : model.

Local Lemma identity_lc : lc_exp identity.
Proof. unfold identity. apply lc_e_abs; [constructor|intros; constructor]. Qed.

Local Lemma outer_lc : lc_exp (e_abs int_type outer).
Proof.
  apply lc_e_abs; [constructor|].
  intro x. change (lc_exp (e_abs identity_type (guard x))).
  apply lc_e_abs; [unfold identity_type; eauto with model|].
  intro y. change (lc_exp (e_abs t_top (body_app (body_free_var y) (body_free_var x)))).
  apply lc_e_abs; [constructor|]. intro z. apply lc_e_app; constructor.
Qed.

Local Lemma intermediate_lc : lc_exp (e_abs identity_type body_unit).
Proof. apply lc_e_abs; [unfold identity_type; eauto with model|intros; constructor]. Qed.

Local Lemma int_sub D : TCWell D -> algo_sub D int_type int_type.
Proof. apply S_int. Qed.

Local Lemma top_sub D : TCWell D -> algo_sub D t_top t_top.
Proof. intros. apply S_top; constructor; auto. Qed.

Local Lemma identity_sub D : TCWell D -> algo_sub D identity_type identity_type.
Proof. intros. apply S_arrow; [constructor|now apply int_sub|now apply int_sub]. Qed.

Local Lemma int_not_top : notTopLike nil int_type.
Proof. constructor; [constructor|constructor|intro H; inversion H]. Qed.

Local Lemma identity_not_top : notTopLike nil identity_type.
Proof.
  constructor; try solve [unfold identity_type; eauto with model].
  intro H. inversion H; subst.
  match goal with E : topLike _ int_type |- _ => inversion E end.
Qed.

Local Lemma result_not_top : ~ topLike nil result_type.
Proof.
  intro H. inversion H; subst.
  match goal with E : topLike _ int_type |- _ => inversion E end.
Qed.

Local Lemma identity_typing : Typing nil nil identity Chk identity_type.
Proof.
  apply (Typ_abs {}); [apply int_sub; constructor|].
  intros y _. change (Typing nil [(y, int_type)] (e_var_f y) Chk int_type).
  apply Typ_sub with (A := int_type); [|apply int_sub; constructor].
  apply Typ_var.
  - constructor.
  - apply CW_cons; [apply CW_empty|apply TW_int].
  - apply binds_cons_2; reflexivity.
  - apply uniq_push; [apply uniq_nil|fsetdec].
Qed.

Local Lemma function_typing : Typing nil nil function Inf outer_type.
Proof.
  apply Typ_anno. apply (Typ_abs {}); [apply int_sub; constructor|].
  intros x _. change (Typing nil [(x, int_type)] (e_abs identity_type (guard x)) Chk inner_type).
  apply (Typ_abs (singleton x)); [apply identity_sub; constructor|].
  intros y FreshY.
  change (Typing nil [(y, identity_type); (x, int_type)]
    (e_abs t_top (body_app (body_free_var y) (body_free_var x))) Chk result_type).
  apply (Typ_abs (singleton x `union` singleton y)); [apply top_sub; constructor|].
  intros z FreshZ.
  change (Typing nil [(z, t_top); (y, identity_type); (x, int_type)]
    (e_app (e_var_f y) (e_var_f x)) Chk int_type).
  assert (TCWell (nil : tctx)) as TC by constructor.
  assert (CWell nil [(z, t_top); (y, identity_type); (x, int_type)]) as CW
    by (unfold identity_type; eauto 6 with model).
  assert (uniq [(z, t_top); (y, identity_type); (x, int_type)]) as U by solve_uniq.
  eapply Typ_sub; [|apply int_sub; exact TC].
  eapply Typ_app with (A := identity_type) (B := int_type).
  - eapply Typ_var; [exact TC|exact CW| |exact U].
    apply binds_cons_3. apply binds_cons_2; reflexivity.
  - apply AD_refl. unfold identity_type. eauto with model.
  - eapply Typ_sub; [|apply int_sub; exact TC].
    eapply Typ_var; [exact TC|exact CW| |exact U].
    apply binds_cons_3, binds_cons_3. apply binds_cons_2; reflexivity.
Qed.

Local Lemma initial_typing : Typing nil nil initial Inf result_type.
Proof.
  eapply Typ_app with (A := inner_type) (B := identity_type).
  - eapply Typ_app with (A := outer_type) (B := int_type).
    + exact function_typing.
    + apply AD_refl. unfold outer_type, inner_type, result_type, identity_type. eauto 12 with model.
    + eapply Typ_sub; [apply Typ_lit; constructor|apply int_sub; constructor].
  - apply AD_refl. unfold inner_type, result_type, identity_type. eauto 12 with model.
  - exact identity_typing.
Qed.

Local Lemma initial_step : step initial intermediate.
Proof.
  apply Step_appl; [exact identity_lc|].
  change (step (e_app function (e_lit 0))
     (e_anno (open_exp_wrt_exp outer (e_anno (e_lit 0) int_type)) inner_type)).
  apply Step_papp.
  - unfold function. apply V_abs; [constructor|exact outer_lc|].
    unfold outer_type, inner_type, result_type, identity_type. eauto 12 with model.
  - eapply PApp_abs; [exact outer_lc|apply AD_refl|].
    + unfold outer_type, inner_type, result_type, identity_type. eauto 12 with model.
    + apply EW_anno; [constructor|constructor|exact int_not_top].
Qed.

Local Lemma intermediate_step : step intermediate stuck.
Proof.
  change (step intermediate (e_anno (open_exp_wrt_exp body_unit (e_anno identity identity_type)) result_type)).
  apply Step_papp.
  - apply V_abs; [unfold identity_type; eauto with model|exact intermediate_lc|].
    unfold inner_type, result_type, identity_type. eauto 12 with model.
  - eapply PApp_abs; [exact intermediate_lc|apply AD_refl|].
    + unfold inner_type, result_type, identity_type. eauto 12 with model.
    + apply EW_anno; [exact identity_lc|unfold identity_type; eauto with model|exact identity_not_top].
Qed.

Local Lemma no_top_step e : ~ step e_top e.
Proof. intro H. inversion H. Qed.

Local Lemma stuck_bad : ~ (value stuck \/ exists e, step stuck e).
Proof.
  intros [V|[e Step]].
  - unfold stuck in V. inversion V.
  - unfold stuck in Step. inversion Step; subst.
    + match goal with C : casting _ _ _ |- _ => inversion C; subst end.
      * now apply result_not_top.
      * match goal with E : spl result_type _ _ |- _ =>
          unfold result_type in E; inversion E; subst
        end.
        match goal with E : spl int_type _ _ |- _ => inversion E end.
    + eapply no_top_step; eassumption.
Qed.

Theorem unsafe : ~ Rules.safety.
Proof.
  intro Safe. apply stuck_bad. eapply Safe; [exact initial_typing|].
  eapply star_step; [exact initial_step|].
  eapply star_step; [exact intermediate_step|]. constructor.
Qed.
End Checked.
End BindingInterfaceCounterexample.

Theorem type_safety : forall e e' A,
    Typing nil nil e Inf A ->
    e ->* e' ->
    value e' \/ exists e'', step e' e''.
