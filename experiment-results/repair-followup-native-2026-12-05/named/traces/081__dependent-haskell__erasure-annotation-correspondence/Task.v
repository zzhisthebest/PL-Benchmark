Require Import Language.
From Stdlib Require Import PeanoNat Lia.

Fixpoint binder_index (x : atom) (scope : list atom) : option nat :=
  match scope with
  | nil => None
  | y :: scope' => if Atom.eq_dec x y then Some 0
                  else option_map S (binder_index x scope')
  end.

(* The encoding separates locally bound term variables from exterior slots.
   Bound indices use even slots and exterior slots use odd ones. *)
Fixpoint encode_tm (site : list atom) (e:tm) {struct e} : tm := match e with
 | a_Star => a_Star
 | a_Dangling n => a_Dangling (S (n+n))
 | a_Var_f x => match binder_index x site with
     | Some n => a_Dangling (n+n)
     | None => a_Var_f x
     end
 | a_Abs p0 p1 binder p2 => a_Abs p0 (encode_tm site p1) Fix (encode_tm (binder :: site) p2)
 | a_UAbs p0 binder p1 => a_UAbs p0 Fix (encode_tm (binder :: site) p1)
 | a_App p0 p1 p2 => a_App (encode_tm site p0) p1 (encode_tm site p2)
 | a_Fam p0 => a_Fam p0
 | a_Const p0 => a_Const p0
 | a_Pi p0 p1 binder p2 => a_Pi p0 (encode_tm site p1) Fix (encode_tm (binder :: site) p2)
 | a_Conv p0 p1 => a_Conv (encode_tm site p0) (encode_co site p1)
 | a_CPi p0 p1 => a_CPi (encode_constraint site p0) (encode_tm site p1)
 | a_CAbs p0 p1 => a_CAbs (encode_constraint site p0) (encode_tm site p1)
 | a_UCAbs p0 => a_UCAbs (encode_tm site p0)
 | a_CApp p0 p1 => a_CApp (encode_tm site p0) (encode_co site p1)
 | a_Bullet => a_Bullet
 | a_DataCon p0 => a_DataCon p0
 | a_Case p0 p1 => a_Case (encode_tm site p0) (encode_brs site p1)
 end
with encode_brs (site : list atom) (e:brs) {struct e} : brs := match e with
 | br_None => br_None
 | br_One p0 p1 p2 => br_One p0 (encode_tm site p1) (encode_brs site p2)
 end
with encode_co (site : list atom) (e:co) {struct e} : co := match e with
 | g_Triv => g_Triv
 | g_Var_b p0 => g_Var_b p0
 | g_Var_f p0 => g_Var_f p0
 | g_Beta p0 p1 => g_Beta (encode_tm site p0) (encode_tm site p1)
 | g_Refl p0 => g_Refl (encode_tm site p0)
 | g_Refl2 p0 p1 p2 => g_Refl2 (encode_tm site p0) (encode_tm site p1) (encode_co site p2)
 | g_Sym p0 => g_Sym (encode_co site p0)
 | g_Trans p0 p1 => g_Trans (encode_co site p0) (encode_co site p1)
 | g_PiCong p0 p1 binder p2 => g_PiCong p0 (encode_co site p1) Fix (encode_co (binder :: site) p2)
 | g_AbsCong p0 p1 binder p2 => g_AbsCong p0 (encode_co site p1) Fix (encode_co (binder :: site) p2)
 | g_AppCong p0 p1 p2 => g_AppCong (encode_co site p0) p1 (encode_co site p2)
 | g_PiFst p0 => g_PiFst (encode_co site p0)
 | g_CPiFst p0 => g_CPiFst (encode_co site p0)
 | g_IsoSnd p0 => g_IsoSnd (encode_co site p0)
 | g_PiSnd p0 p1 => g_PiSnd (encode_co site p0) (encode_co site p1)
 | g_CPiCong p0 p1 => g_CPiCong (encode_co site p0) (encode_co site p1)
 | g_CAbsCong p0 p1 p2 => g_CAbsCong (encode_co site p0) (encode_co site p1) (encode_co site p2)
 | g_CAppCong p0 p1 p2 => g_CAppCong (encode_co site p0) (encode_co site p1) (encode_co site p2)
 | g_CPiSnd p0 p1 p2 => g_CPiSnd (encode_co site p0) (encode_co site p1) (encode_co site p2)
 | g_Cast p0 p1 => g_Cast (encode_co site p0) (encode_co site p1)
 | g_EqCong p0 p1 p2 => g_EqCong (encode_co site p0) (encode_tm site p1) (encode_co site p2)
 | g_IsoConv p0 p1 p2 => g_IsoConv (encode_constraint site p0) (encode_constraint site p1) (encode_co site p2)
 | g_Eta p0 => g_Eta (encode_tm site p0)
 | g_Left p0 p1 => g_Left (encode_co site p0) (encode_co site p1)
 | g_Right p0 p1 => g_Right (encode_co site p0) (encode_co site p1)
 end
with encode_constraint (site : list atom) (e:constraint) {struct e} : constraint := match e with
 | Eq p0 p1 p2 => Eq (encode_tm site p0) (encode_tm site p1) (encode_tm site p2)
 end.

Fixpoint decode_tm (avoid : atoms) (site : list atom) (e:tm) {struct e} : tm := match e with
 | a_Star => a_Star
 | a_Dangling n => if Nat.even n then
     match nth_error site (Nat.div2 n) with
     | Some x => a_Var_f x
     | None => a_Dangling n
     end
   else a_Dangling (Nat.div2 n)
 | a_Var_f p0 => a_Var_f p0
 | a_Abs p0 p1 binder p2 =>
   let fresh := proj1_sig (atom_fresh avoid) in a_Abs p0 (decode_tm avoid site p1) fresh (decode_tm (add fresh avoid) (fresh :: site) p2)
 | a_UAbs p0 binder p1 =>
   let fresh := proj1_sig (atom_fresh avoid) in a_UAbs p0 fresh (decode_tm (add fresh avoid) (fresh :: site) p1)
 | a_App p0 p1 p2 => a_App (decode_tm avoid site p0) p1 (decode_tm avoid site p2)
 | a_Fam p0 => a_Fam p0
 | a_Const p0 => a_Const p0
 | a_Pi p0 p1 binder p2 =>
   let fresh := proj1_sig (atom_fresh avoid) in a_Pi p0 (decode_tm avoid site p1) fresh (decode_tm (add fresh avoid) (fresh :: site) p2)
 | a_Conv p0 p1 => a_Conv (decode_tm avoid site p0) (decode_co avoid site p1)
 | a_CPi p0 p1 => a_CPi (decode_constraint avoid site p0) (decode_tm avoid site p1)
 | a_CAbs p0 p1 => a_CAbs (decode_constraint avoid site p0) (decode_tm avoid site p1)
 | a_UCAbs p0 => a_UCAbs (decode_tm avoid site p0)
 | a_CApp p0 p1 => a_CApp (decode_tm avoid site p0) (decode_co avoid site p1)
 | a_Bullet => a_Bullet
 | a_DataCon p0 => a_DataCon p0
 | a_Case p0 p1 => a_Case (decode_tm avoid site p0) (decode_brs avoid site p1)
 end
with decode_brs (avoid : atoms) (site : list atom) (e:brs) {struct e} : brs := match e with
 | br_None => br_None
 | br_One p0 p1 p2 => br_One p0 (decode_tm avoid site p1) (decode_brs avoid site p2)
 end
with decode_co (avoid : atoms) (site : list atom) (e:co) {struct e} : co := match e with
 | g_Triv => g_Triv
 | g_Var_b p0 => g_Var_b p0
 | g_Var_f p0 => g_Var_f p0
 | g_Beta p0 p1 => g_Beta (decode_tm avoid site p0) (decode_tm avoid site p1)
 | g_Refl p0 => g_Refl (decode_tm avoid site p0)
 | g_Refl2 p0 p1 p2 => g_Refl2 (decode_tm avoid site p0) (decode_tm avoid site p1) (decode_co avoid site p2)
 | g_Sym p0 => g_Sym (decode_co avoid site p0)
 | g_Trans p0 p1 => g_Trans (decode_co avoid site p0) (decode_co avoid site p1)
 | g_PiCong p0 p1 binder p2 =>
   let fresh := proj1_sig (atom_fresh avoid) in g_PiCong p0 (decode_co avoid site p1) fresh (decode_co (add fresh avoid) (fresh :: site) p2)
 | g_AbsCong p0 p1 binder p2 =>
   let fresh := proj1_sig (atom_fresh avoid) in g_AbsCong p0 (decode_co avoid site p1) fresh (decode_co (add fresh avoid) (fresh :: site) p2)
 | g_AppCong p0 p1 p2 => g_AppCong (decode_co avoid site p0) p1 (decode_co avoid site p2)
 | g_PiFst p0 => g_PiFst (decode_co avoid site p0)
 | g_CPiFst p0 => g_CPiFst (decode_co avoid site p0)
 | g_IsoSnd p0 => g_IsoSnd (decode_co avoid site p0)
 | g_PiSnd p0 p1 => g_PiSnd (decode_co avoid site p0) (decode_co avoid site p1)
 | g_CPiCong p0 p1 => g_CPiCong (decode_co avoid site p0) (decode_co avoid site p1)
 | g_CAbsCong p0 p1 p2 => g_CAbsCong (decode_co avoid site p0) (decode_co avoid site p1) (decode_co avoid site p2)
 | g_CAppCong p0 p1 p2 => g_CAppCong (decode_co avoid site p0) (decode_co avoid site p1) (decode_co avoid site p2)
 | g_CPiSnd p0 p1 p2 => g_CPiSnd (decode_co avoid site p0) (decode_co avoid site p1) (decode_co avoid site p2)
 | g_Cast p0 p1 => g_Cast (decode_co avoid site p0) (decode_co avoid site p1)
 | g_EqCong p0 p1 p2 => g_EqCong (decode_co avoid site p0) (decode_tm avoid site p1) (decode_co avoid site p2)
 | g_IsoConv p0 p1 p2 => g_IsoConv (decode_constraint avoid site p0) (decode_constraint avoid site p1) (decode_co avoid site p2)
 | g_Eta p0 => g_Eta (decode_tm avoid site p0)
 | g_Left p0 p1 => g_Left (decode_co avoid site p0) (decode_co avoid site p1)
 | g_Right p0 p1 => g_Right (decode_co avoid site p0) (decode_co avoid site p1)
 end
with decode_constraint (avoid : atoms) (site : list atom) (e:constraint) {struct e} : constraint := match e with
 | Eq p0 p1 p2 => Eq (decode_tm avoid site p0) (decode_tm avoid site p1) (decode_tm avoid site p2)
 end.

Record binder_edit := {
  edit_tm_slot : nat -> nat -> nat -> tm;
  edit_tm_free : nat -> nat -> atom -> tm;
  edit_co_slot : nat -> nat -> nat -> co;
  edit_co_free : nat -> nat -> atom -> co;
}.

Fixpoint edit_tm (f : binder_edit) (depth co_depth : nat) (e:tm) {struct e} : tm := match e with
 | a_Star => a_Star
 | a_Dangling n => edit_tm_slot f depth co_depth n
 | a_Var_f x => edit_tm_free f depth co_depth x
 | a_Abs p0 p1 binder p2 => a_Abs p0 (edit_tm f depth co_depth p1) binder (edit_tm f (S depth) co_depth p2)
 | a_UAbs p0 binder p1 => a_UAbs p0 binder (edit_tm f (S depth) co_depth p1)
 | a_App p0 p1 p2 => a_App (edit_tm f depth co_depth p0) p1 (edit_tm f depth co_depth p2)
 | a_Fam p0 => a_Fam p0
 | a_Const p0 => a_Const p0
 | a_Pi p0 p1 binder p2 => a_Pi p0 (edit_tm f depth co_depth p1) binder (edit_tm f (S depth) co_depth p2)
 | a_Conv p0 p1 => a_Conv (edit_tm f depth co_depth p0) (edit_co f depth co_depth p1)
 | a_CPi p0 p1 => a_CPi (edit_constraint f depth co_depth p0) (edit_tm f depth (S co_depth) p1)
 | a_CAbs p0 p1 => a_CAbs (edit_constraint f depth co_depth p0) (edit_tm f depth (S co_depth) p1)
 | a_UCAbs p0 => a_UCAbs (edit_tm f depth (S co_depth) p0)
 | a_CApp p0 p1 => a_CApp (edit_tm f depth co_depth p0) (edit_co f depth co_depth p1)
 | a_Bullet => a_Bullet
 | a_DataCon p0 => a_DataCon p0
 | a_Case p0 p1 => a_Case (edit_tm f depth co_depth p0) (edit_brs f depth co_depth p1)
 end
with edit_brs (f : binder_edit) (depth co_depth : nat) (e:brs) {struct e} : brs := match e with
 | br_None => br_None
 | br_One p0 p1 p2 => br_One p0 (edit_tm f depth co_depth p1) (edit_brs f depth co_depth p2)
 end
with edit_co (f : binder_edit) (depth co_depth : nat) (e:co) {struct e} : co := match e with
 | g_Triv => g_Triv
 | g_Var_b n => edit_co_slot f depth co_depth n
 | g_Var_f x => edit_co_free f depth co_depth x
 | g_Beta p0 p1 => g_Beta (edit_tm f depth co_depth p0) (edit_tm f depth co_depth p1)
 | g_Refl p0 => g_Refl (edit_tm f depth co_depth p0)
 | g_Refl2 p0 p1 p2 => g_Refl2 (edit_tm f depth co_depth p0) (edit_tm f depth co_depth p1) (edit_co f depth co_depth p2)
 | g_Sym p0 => g_Sym (edit_co f depth co_depth p0)
 | g_Trans p0 p1 => g_Trans (edit_co f depth co_depth p0) (edit_co f depth co_depth p1)
 | g_PiCong p0 p1 binder p2 => g_PiCong p0 (edit_co f depth co_depth p1) binder (edit_co f (S depth) co_depth p2)
 | g_AbsCong p0 p1 binder p2 => g_AbsCong p0 (edit_co f depth co_depth p1) binder (edit_co f (S depth) co_depth p2)
 | g_AppCong p0 p1 p2 => g_AppCong (edit_co f depth co_depth p0) p1 (edit_co f depth co_depth p2)
 | g_PiFst p0 => g_PiFst (edit_co f depth co_depth p0)
 | g_CPiFst p0 => g_CPiFst (edit_co f depth co_depth p0)
 | g_IsoSnd p0 => g_IsoSnd (edit_co f depth co_depth p0)
 | g_PiSnd p0 p1 => g_PiSnd (edit_co f depth co_depth p0) (edit_co f depth co_depth p1)
 | g_CPiCong p0 p1 => g_CPiCong (edit_co f depth co_depth p0) (edit_co f depth (S co_depth) p1)
 | g_CAbsCong p0 p1 p2 => g_CAbsCong (edit_co f depth co_depth p0) (edit_co f depth (S co_depth) p1) (edit_co f depth co_depth p2)
 | g_CAppCong p0 p1 p2 => g_CAppCong (edit_co f depth co_depth p0) (edit_co f depth co_depth p1) (edit_co f depth co_depth p2)
 | g_CPiSnd p0 p1 p2 => g_CPiSnd (edit_co f depth co_depth p0) (edit_co f depth co_depth p1) (edit_co f depth co_depth p2)
 | g_Cast p0 p1 => g_Cast (edit_co f depth co_depth p0) (edit_co f depth co_depth p1)
 | g_EqCong p0 p1 p2 => g_EqCong (edit_co f depth co_depth p0) (edit_tm f depth co_depth p1) (edit_co f depth co_depth p2)
 | g_IsoConv p0 p1 p2 => g_IsoConv (edit_constraint f depth co_depth p0) (edit_constraint f depth co_depth p1) (edit_co f depth co_depth p2)
 | g_Eta p0 => g_Eta (edit_tm f depth co_depth p0)
 | g_Left p0 p1 => g_Left (edit_co f depth co_depth p0) (edit_co f depth co_depth p1)
 | g_Right p0 p1 => g_Right (edit_co f depth co_depth p0) (edit_co f depth co_depth p1)
 end
with edit_constraint (f : binder_edit) (depth co_depth : nat) (e:constraint) {struct e} : constraint := match e with
 | Eq p0 p1 p2 => Eq (edit_tm f depth co_depth p0) (edit_tm f depth co_depth p1) (edit_tm f depth co_depth p2)
 end.

Scheme syntax_tm_ind := Induction for tm Sort Prop
with syntax_branches_ind := Induction for brs Sort Prop
with syntax_co_ind := Induction for co Sort Prop
with syntax_constraint_ind := Induction for constraint Sort Prop.
Combined Scheme syntax_ind from syntax_tm_ind, syntax_branches_ind,
  syntax_co_ind, syntax_constraint_ind.

Local Hint Resolve AtomSetImpl.add_1 AtomSetImpl.add_2 AtomSetImpl.union_2
  AtomSetImpl.union_3 AtomSetImpl.singleton_2 : syntax_names.

Lemma even_double : forall n, Nat.even (n+n) = true.
Proof. intro n. rewrite Nat.even_add. now destruct (Nat.even n). Qed.

Lemma odd_double : forall n, Nat.even (S (n+n)) = false.
Proof. intro n. now rewrite Nat.even_succ, <- Nat.negb_even, even_double. Qed.

Lemma div2_double : forall n, Nat.div2 (n+n) = n.
Proof.
  induction n; cbn; auto. rewrite <- Nat.add_succ_comm. cbn. now rewrite IHn.
Qed.

Lemma div2_odd_double : forall n, Nat.div2 (S (n+n)) = n.
Proof.
  intro n. replace (S (n+n)) with (2*n+1) by lia. apply Nat.div2_odd'.
Qed.

Lemma binder_index_lt : forall x scope n,
  binder_index x scope = Some n -> n < length scope.
Proof.
  intros x scope; induction scope as [|y scope IH]; cbn; intros n H.
  - discriminate.
  - destruct (Atom.eq_dec x y).
    + injection H as <-. lia.
    + destruct (binder_index x scope) as [k|]; cbn in H; try discriminate.
      injection H as <-. specialize (IH _ eq_refl). lia.
Qed.

Definition relocate (source target : list atom) (x : atom) : atom :=
  match binder_index x source with
  | Some n => match nth_error target n with Some y => y | None => x end
  | None => x
  end.

Definition renames_at source target rename names :=
  forall x, x `in` names -> rename x = relocate source target x.

Lemma relocate_shadow : forall x y z source target rename,
  rename z = relocate source target z ->
  shadow x y rename z = relocate (x :: source) (y :: target) z.
Proof.
  intros. unfold shadow, relocate in *. cbn.
  destruct (Atom.eq_dec z x); cbn; auto. now destruct (binder_index z source).
Qed.

Lemma decode_encode_walk :
  (forall e source target avoid rename depth,
     length source = length target ->
     renames_at source target rename (names_tm e) ->
     decode_tm avoid target (encode_tm source e) =
     walk_tm avoid rename target depth untouched_tm untouched_co e) /\
  (forall e source target avoid rename depth,
     length source = length target ->
     renames_at source target rename (names_brs e) ->
     decode_brs avoid target (encode_brs source e) =
     walk_brs avoid rename target depth untouched_tm untouched_co e) /\
  (forall e source target avoid rename depth,
     length source = length target ->
     renames_at source target rename (names_co e) ->
     decode_co avoid target (encode_co source e) =
     walk_co avoid rename target depth untouched_tm untouched_co e) /\
  (forall e source target avoid rename depth,
     length source = length target ->
     renames_at source target rename (names_constraint e) ->
     decode_constraint avoid target (encode_constraint source e) =
     walk_constraint avoid rename target depth untouched_tm untouched_co e).
Proof.
  apply syntax_ind; intros; cbn -[Nat.even Nat.div2] in *; try reflexivity.
  { now rewrite odd_double, div2_odd_double. }
  { assert (Hx : x `in` singleton x) by auto with syntax_names.
    specialize (H0 x Hx). unfold relocate in H0.
    destruct (binder_index x source) eqn:Hindex; cbn [decode_tm].
    - rewrite even_double, div2_double. destruct (nth_error target n) eqn:Hnth.
      + now subst.
      + apply binder_index_lt in Hindex. apply nth_error_None in Hnth. lia.
    - now rewrite H0. }
  all: f_equal.
  all: match goal with
  | IH : forall _ _ _ _ _, _ -> renames_at _ _ _ _ -> _ |- _ =>
    eapply IH;
    [ solve [assumption | cbn; f_equal; assumption] | ];
    unfold renames_at in *; intros;
    try apply relocate_shadow; eauto 8 with syntax_names
  end.
Qed.

Definition preserves_index source target rename x :=
  binder_index (rename x) target = binder_index x source /\
  (binder_index x source = None -> rename x = x).

Definition fresh_for_walk source target rename avoid names :=
  forall x, x `in` names ->
     preserves_index source target rename x /\ rename x `in` avoid.

Lemma preserves_index_shadow : forall source target rename avoid binder x,
  preserves_index source target rename x ->
  rename x `in` avoid ->
  let fresh := proj1_sig (atom_fresh avoid) in
  preserves_index (binder :: source) (fresh :: target) (shadow binder fresh rename) x /\
  shadow binder fresh rename x `in` add fresh avoid.
Proof.
  unfold preserves_index, shadow.
  intros source target rename avoid binder x [Hidx Hfree] Hmem. cbv zeta.
  set (fresh := proj1_sig (atom_fresh avoid)).
  cbn [binder_index].
  destruct (Atom.eq_dec x binder) as [Heq | Hneq].
  - split; [split | auto with syntax_names].
    + destruct (Atom.eq_dec fresh fresh); congruence.
    + discriminate.
  - assert (Hfresh : rename x <> fresh).
    { intro Heq; unfold fresh in Heq; apply (proj2_sig (atom_fresh avoid)). now rewrite <- Heq. }
    destruct (Atom.eq_dec (rename x) fresh); [contradiction |].
    rewrite Hidx. split; [split | auto with syntax_names].
    + reflexivity.
    + destruct (binder_index x source); cbn; auto; discriminate.
Qed.

Ltac syntax_fresh :=
  unfold fresh_for_walk in *; let query := fresh "name" in intros query ?;
  first [solve [auto 8 with syntax_names] | apply preserves_index_shadow;
    match goal with
    | H : forall z, _ -> preserves_index _ _ _ z /\ _ |- _ =>
      edestruct (H query) as [Hidx Hfresh]; auto 8 with syntax_names
    end].

Lemma encode_walk :
  (forall e source target avoid rename depth,
     fresh_for_walk source target rename avoid (names_tm e) ->
     encode_tm target (walk_tm avoid rename target depth untouched_tm untouched_co e) =
     encode_tm source e) /\
  (forall e source target avoid rename depth,
     fresh_for_walk source target rename avoid (names_brs e) ->
     encode_brs target (walk_brs avoid rename target depth untouched_tm untouched_co e) =
     encode_brs source e) /\
  (forall e source target avoid rename depth,
     fresh_for_walk source target rename avoid (names_co e) ->
     encode_co target (walk_co avoid rename target depth untouched_tm untouched_co e) =
     encode_co source e) /\
  (forall e source target avoid rename depth,
     fresh_for_walk source target rename avoid (names_constraint e) ->
     encode_constraint target (walk_constraint avoid rename target depth untouched_tm untouched_co e) =
     encode_constraint source e).
Proof.
  apply syntax_ind; intros; cbn in *; try reflexivity.
  { assert (Hx : x `in` singleton x) by auto with syntax_names.
    destruct (H x Hx) as [[Hidx Hfree] Hmem].
    unfold untouched_tm. cbn [encode_tm]. rewrite Hidx.
    destruct (binder_index x source); auto. now rewrite Hfree. }
  all: f_equal.
  all: match goal with
    | IH : forall _ _ _ _ _, fresh_for_walk _ _ _ _ _ -> _ |- _ => eapply IH; syntax_fresh
  end.
Qed.

Ltac prove_alpha_encode alpha names observe reify :=
  intros p q; unfold alpha;
  let avoid := constr:(union (names p) (names q)) in
  let ident := constr:(fun x : atom => x) in
  let H := fresh "H" in
  split;
  [ intro H;
    let Hp := fresh "Hp" in let Hq := fresh "Hq" in
    pose proof (observe p nil nil avoid ident 0) as Hp;
    pose proof (observe q nil nil avoid ident 0) as Hq;
    rewrite <- Hp, <- Hq; [now rewrite H | ..];
    unfold fresh_for_walk, preserves_index; cbn; auto 8 with syntax_names
  | intro H;
    rewrite <- (reify p nil nil avoid ident 0), <- (reify q nil nil avoid ident 0);
    [now rewrite H | first [reflexivity | red; reflexivity] ..] ].

Lemma alpha_tm_encode : forall p q,
  alpha_tm p q <-> encode_tm nil p = encode_tm nil q.
Proof.
  destruct encode_walk as [observe _].
  destruct decode_encode_walk as [reify _].
  prove_alpha_encode alpha_tm names_tm observe reify.
Qed.

Lemma alpha_co_encode : forall p q,
  alpha_co p q <-> encode_co nil p = encode_co nil q.
Proof.
  destruct encode_walk as [_ [_ [observe _]]].
  destruct decode_encode_walk as [_ [_ [reify _]]].
  prove_alpha_encode alpha_co names_co observe reify.
Qed.

Lemma alpha_constraint_encode : forall p q,
  alpha_constraint p q <-> encode_constraint nil p = encode_constraint nil q.
Proof.
  destruct encode_walk as [_ [_ [_ observe]]].
  destruct decode_encode_walk as [_ [_ [_ reify]]].
  prove_alpha_encode alpha_constraint names_constraint observe reify.
Qed.

Lemma alpha_brs_encode : forall p q,
  alpha_brs p q <-> encode_brs nil p = encode_brs nil q.
Proof.
  destruct encode_walk as [_ [observe _]].
  destruct decode_encode_walk as [_ [reify _]].
  prove_alpha_encode alpha_brs names_brs observe reify.
Qed.

Lemma encode_erase :
  (forall a site, encode_tm site (erase_tm a) = erase_tm (encode_tm site a)) /\
  (forall bs site, encode_brs site (erase_brs bs) = erase_brs (encode_brs site bs)) /\
  (forall phi site, encode_constraint site (erase_constraint phi) =
                    erase_constraint (encode_constraint site phi)).
Proof.
  destruct (syntax_ind
    (fun a => forall site, encode_tm site (erase_tm a) = erase_tm (encode_tm site a))
    (fun bs => forall site, encode_brs site (erase_brs bs) = erase_brs (encode_brs site bs))
    (fun _ => True)
    (fun phi => forall site, encode_constraint site (erase_constraint phi) =
                    erase_constraint (encode_constraint site phi))) as [Htm [Hbr [_ Hphi]]];
    try (repeat split; auto); intros; cbn; auto;
    try (destruct rho); cbn; try (destruct (binder_index x site));
    f_equal; auto.
Qed.

Lemma erase_alpha_tm : forall a b,
  alpha_tm a b -> alpha_tm (erase_tm a) (erase_tm b).
Proof.
  intros a b. rewrite !alpha_tm_encode.
  destruct encode_erase as [H _]. rewrite !H. congruence.
Qed.

Lemma erase_alpha_constraint : forall a b,
  alpha_constraint a b -> alpha_constraint (erase_constraint a) (erase_constraint b).
Proof.
  intros a b. rewrite !alpha_constraint_encode.
  destruct encode_erase as [_ [_ H]]. rewrite !H. congruence.
Qed.

Lemma binder_index_outside : forall x scope,
  ~ In x scope -> binder_index x scope = None.
Proof.
  intros x scope; induction scope as [|y scope IH]; cbn; auto.
  intro H. destruct (Atom.eq_dec x y); auto.
  - subst. exfalso. apply H. auto.
  - rewrite IH; auto.
Qed.

Lemma binder_index_some_app : forall x prefix suffix n,
  binder_index x prefix = Some n ->
  binder_index x (prefix ++ suffix) = Some n.
Proof.
  intros x prefix; induction prefix as [|y prefix IH]; cbn; intros suffix n H; try discriminate.
  destruct (Atom.eq_dec x y); auto.
  destruct (binder_index x prefix) as [k|]; cbn in H; try discriminate.
  injection H as <-. now rewrite (IH suffix k eq_refl).
Qed.

Lemma binder_index_none_app : forall x prefix suffix,
  binder_index x prefix = None ->
  binder_index x (prefix ++ suffix) = option_map (Nat.add (length prefix)) (binder_index x suffix).
Proof.
  intros x prefix; induction prefix as [|y prefix IH]; cbn; intros suffix H.
  - now destruct (binder_index x suffix).
  - destruct (Atom.eq_dec x y); [discriminate|].
    destruct (binder_index x prefix); try discriminate.
    rewrite IH by reflexivity. now destruct (binder_index x suffix).
Qed.

Lemma binder_index_nth_nodup : forall site i x,
  NoDup site -> nth_error site i = Some x -> binder_index x site = Some i.
Proof.
  intros site; induction site as [|y site IH]; intros [|i] x Hdistinct Hnth; cbn in *; try discriminate.
  - injection Hnth as <-. destruct (Atom.eq_dec y y); congruence.
  - inversion Hdistinct; subst. destruct (Atom.eq_dec x y).
    + subst. exfalso. eapply H1; now apply nth_error_In in Hnth.
    + now rewrite (IH i x H2 Hnth).
Qed.

Lemma binder_index_some_in : forall x scope n,
  binder_index x scope = Some n -> In x scope.
Proof.
  intros x scope; induction scope as [|y scope IH]; cbn; intros n H; try discriminate.
  destruct (Atom.eq_dec x y) as [<-|]; auto.
  destruct (binder_index x scope); try discriminate.
  right. eapply IH. reflexivity.
Qed.

Definition keep_slots : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition at_site_code size : binder_edit :=
  {| edit_tm_slot := fun depth _ n =>
      if Nat.even n then a_Dangling n
      else
        let i := Nat.div2 n in
        if i <? size then a_Dangling ((i + depth) + (i + depth))
        else a_Dangling (S ((i - size) + (i - size)));
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Lemma encode_at_site :
  (forall a inside site k,
    NoDup site ->
    (forall x, In x inside -> ~ In x site) ->
    (forall x, x `in` names_tm a -> ~ In x site) ->
    encode_tm (inside ++ site) (at_site_tm site a) =
    edit_tm (at_site_code (length site)) (length inside) k (encode_tm inside a)) /\
  (forall bs inside site k,
    NoDup site ->
    (forall x, In x inside -> ~ In x site) ->
    (forall x, x `in` names_brs bs -> ~ In x site) ->
    encode_brs (inside ++ site) (at_site_brs site bs) =
    edit_brs (at_site_code (length site)) (length inside) k (encode_brs inside bs)) /\
  (forall g inside site k,
    NoDup site ->
    (forall x, In x inside -> ~ In x site) ->
    (forall x, x `in` names_co g -> ~ In x site) ->
    encode_co (inside ++ site) (at_site_co site g) =
    edit_co (at_site_code (length site)) (length inside) k (encode_co inside g)) /\
  (forall phi inside site k,
    NoDup site ->
    (forall x, In x inside -> ~ In x site) ->
    (forall x, x `in` names_constraint phi -> ~ In x site) ->
    encode_constraint (inside ++ site) (at_site_constraint site phi) =
    edit_constraint (at_site_code (length site)) (length inside) k (encode_constraint inside phi)).
Proof.
  apply syntax_ind; intros; cbn -[Nat.even Nat.div2 Nat.ltb] in *; try reflexivity.
  { rewrite odd_double, div2_odd_double.
    destruct (nth_error site n) as [x|] eqn:Hnth.
    - cbn -[Nat.ltb]. pose proof (nth_error_In _ _ Hnth) as Hin.
      rewrite binder_index_none_app by (apply binder_index_outside; intro Hbad; exact (H0 _ Hbad Hin)).
      rewrite (binder_index_nth_nodup site n x H Hnth).
      assert (Hbound : n < length site).
      { apply Nat.nle_gt. intro Hle. apply nth_error_None in Hle. congruence. }
      rewrite (proj2 (Nat.ltb_lt _ _) Hbound). cbn. now rewrite (Nat.add_comm (length inside) n).
    - apply nth_error_None in Hnth.
      now rewrite (proj2 (Nat.ltb_ge _ _) Hnth). }
  { destruct (binder_index x inside) as [n|] eqn:Hidx.
    - rewrite (binder_index_some_app _ _ site _ Hidx).
      cbn -[Nat.even]. now rewrite even_double.
    - rewrite binder_index_none_app by assumption.
      rewrite binder_index_outside by (apply H1; auto with syntax_names).
      reflexivity. }
  all: f_equal.
  all: try match goal with
    | IH : forall _ _ _, NoDup _ -> _ -> _ -> _ |- _ =>
      solve [eapply IH; [assumption|assumption| intros; eauto 8 with syntax_names]]
  end.
  all: match goal with
    | IH : forall _ _ _, NoDup _ -> _ -> _ -> _ |- _ =>
      solve [eapply (IH (binder :: inside) site);
      [ assumption
      | cbn; intros x [<-|Hin]; eauto 8 with syntax_names
      | intros; eauto 8 with syntax_names ]]
  end.
Qed.

Definition safe_sites nms site avoid :=
  NoDup site /\
  (forall z, In z site -> z `in` avoid) /\
  (forall z, z `in` nms -> z `in` avoid /\ ~ In z site).

Lemma safe_sites_cons : forall nms site avoid,
  safe_sites nms site avoid ->
  let fresh := proj1_sig (atom_fresh avoid) in
  safe_sites nms (fresh :: site) (add fresh avoid).
Proof.
  intros nms site avoid [Hdistinct [Hsite Harg]].
  pose proof (proj2_sig (atom_fresh avoid)) as Hfresh. cbv zeta.
  split; [| split].
  - constructor; [auto|assumption].
  - intros z [<-|Hin]; eauto 8 with syntax_names.
  - intros z Hz. destruct (Harg z Hz) as [Hmem Hnot].
    split; [auto with syntax_names|].
    intros [<-|Hin]; auto.
Qed.

Lemma safe_sites_nil : forall nms avoid,
  AtomSetImpl.Subset nms avoid -> safe_sites nms nil avoid.
Proof.
  unfold safe_sites, AtomSetImpl.Subset. intros nms avoid H.
  split; [constructor|]. split; cbn; [intros z []|auto].
Qed.

Definition replace_term_arg binder (arg : tm) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun depth _ x =>
       if Atom.eq_dec x binder then edit_tm (at_site_code depth) 0 0 arg else a_Var_f x;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition fill_term_var binder arg x site :=
  if Atom.eq_dec x binder then at_site_tm site arg else a_Var_f x.

Lemma encode_instantiation_walk :
  (forall a source target avoid rename depth binder arg,
     fresh_for_walk source target rename avoid (names_tm a) ->
     safe_sites (add binder (names_tm arg)) target avoid ->
     encode_tm target (walk_tm avoid rename target depth (fill_term_var binder arg) untouched_co a) =
     edit_tm (replace_term_arg binder (encode_tm nil arg)) (length target) depth (encode_tm source a)) /\
  (forall bs source target avoid rename depth binder arg,
     fresh_for_walk source target rename avoid (names_brs bs) ->
     safe_sites (add binder (names_tm arg)) target avoid ->
     encode_brs target (walk_brs avoid rename target depth (fill_term_var binder arg) untouched_co bs) =
     edit_brs (replace_term_arg binder (encode_tm nil arg)) (length target) depth (encode_brs source bs)) /\
  (forall g source target avoid rename depth binder arg,
     fresh_for_walk source target rename avoid (names_co g) ->
     safe_sites (add binder (names_tm arg)) target avoid ->
     encode_co target (walk_co avoid rename target depth (fill_term_var binder arg) untouched_co g) =
     edit_co (replace_term_arg binder (encode_tm nil arg)) (length target) depth (encode_co source g)) /\
  (forall phi source target avoid rename depth binder arg,
     fresh_for_walk source target rename avoid (names_constraint phi) ->
     safe_sites (add binder (names_tm arg)) target avoid ->
     encode_constraint target (walk_constraint avoid rename target depth (fill_term_var binder arg) untouched_co phi) =
     edit_constraint (replace_term_arg binder (encode_tm nil arg)) (length target) depth (encode_constraint source phi)).
Proof.
  apply syntax_ind; intros; cbn in *; try reflexivity.
  { assert (Hx : x `in` singleton x) by auto with syntax_names.
    destruct (H x Hx) as [[Hidx Hfree] Hmem].
    destruct H0 as [Hdistinct [_ Harg]].
    unfold fill_term_var.
    destruct (binder_index x source) as [n|] eqn:Hsrc.
    - destruct (Atom.eq_dec (rename x) binder) as [Heq|].
      + exfalso.
        apply binder_index_some_in in Hidx. rewrite Heq in Hidx.
        apply (proj2 (Harg binder ltac:(auto with syntax_names))). exact Hidx.
      + cbn. now rewrite Hidx.
    - rewrite Hfree by reflexivity.
      destruct (Atom.eq_dec x binder) as [<-|].
      + cbn [edit_tm replace_term_arg edit_tm_free].
        destruct (Atom.eq_dec x x); try contradiction.
        change (encode_tm (nil ++ target) (at_site_tm target arg) =
          edit_tm (at_site_code (length target)) (length (@nil atom)) 0 (encode_tm nil arg)).
        eapply (proj1 encode_at_site); eauto with syntax_names.
        intros z Hz. apply (proj2 (Harg z ltac:(auto with syntax_names))).
      + cbn [edit_tm replace_term_arg edit_tm_free].
        destruct (Atom.eq_dec x binder); try contradiction.
        cbn. rewrite Hfree in Hidx by reflexivity. now rewrite Hidx. }
  all: f_equal.
  all: match goal with
    | IH : forall _ _ _ _ _ _ _, fresh_for_walk _ _ _ _ _ -> safe_sites _ _ _ -> _ |- _ =>
       eapply IH; [syntax_fresh | first [assumption | apply safe_sites_cons; assumption] ]
  end.
Qed.


Lemma encode_instantiate_tm : forall binder a arg,
  encode_tm nil (instantiate_tm binder a arg) =
  edit_tm (replace_term_arg binder (encode_tm nil arg)) 0 0 (encode_tm nil a).
Proof.
  intros. unfold instantiate_tm.
  apply (proj1 encode_instantiation_walk).
  - unfold fresh_for_walk, preserves_index; cbn; auto 8 with syntax_names.
  - apply safe_sites_nil. unfold AtomSetImpl.Subset. intros. fsetdec.
Qed.

Lemma encode_instantiate_co : forall binder a arg,
  encode_co nil (instantiate_co binder a arg) =
  edit_co (replace_term_arg binder (encode_tm nil arg)) 0 0 (encode_co nil a).
Proof.
  intros. unfold instantiate_co.
  apply (proj1 (proj2 (proj2 encode_instantiation_walk))).
  - unfold fresh_for_walk, preserves_index; cbn; auto 8 with syntax_names.
  - apply safe_sites_nil. unfold AtomSetImpl.Subset. intros. fsetdec.
Qed.

Lemma encode_instantiate_constraint : forall binder a arg,
  encode_constraint nil (instantiate_constraint binder a arg) =
  edit_constraint (replace_term_arg binder (encode_tm nil arg)) 0 0 (encode_constraint nil a).
Proof.
  intros. unfold instantiate_constraint.
  apply (proj2 (proj2 (proj2 encode_instantiation_walk))).
  - unfold fresh_for_walk, preserves_index; cbn; auto 8 with syntax_names.
  - apply safe_sites_nil. unfold AtomSetImpl.Subset. intros. fsetdec.
Qed.

Lemma instantiate_alpha : forall binder a b u v,
  alpha_tm a b -> alpha_tm u v ->
  alpha_tm (instantiate_tm binder a u) (instantiate_tm binder b v).
Proof.
  intros binder a b u v Ha Hu.
  apply alpha_tm_encode in Ha, Hu. apply alpha_tm_encode.
  now rewrite !encode_instantiate_tm, Ha, Hu.
Qed.

Definition open_co_code (arg : co) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun depth co_depth i =>
       match Nat.compare i co_depth with
       | Lt => g_Var_b i
       | Datatypes.Eq => edit_co (at_site_code depth) 0 0 arg
       | Gt => g_Var_b (Nat.pred i)
       end;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition fill_co_slot arg i s k :=
  match Nat.compare i k with
  | Lt => g_Var_b i
  | Datatypes.Eq => at_site_co s arg
  | Gt => g_Var_b (Nat.pred i)
  end.

Lemma encode_co_opening_walk :
  (forall a source target avoid rename depth arg,
     fresh_for_walk source target rename avoid (names_tm a) ->
     safe_sites (names_co arg) target avoid ->
     encode_tm target (walk_tm avoid rename target depth untouched_tm (fill_co_slot arg) a) =
     edit_tm (open_co_code (encode_co nil arg)) (length target) depth (encode_tm source a)) /\
  (forall bs source target avoid rename depth arg,
     fresh_for_walk source target rename avoid (names_brs bs) ->
     safe_sites (names_co arg) target avoid ->
     encode_brs target (walk_brs avoid rename target depth untouched_tm (fill_co_slot arg) bs) =
     edit_brs (open_co_code (encode_co nil arg)) (length target) depth (encode_brs source bs)) /\
  (forall g source target avoid rename depth arg,
     fresh_for_walk source target rename avoid (names_co g) ->
     safe_sites (names_co arg) target avoid ->
     encode_co target (walk_co avoid rename target depth untouched_tm (fill_co_slot arg) g) =
     edit_co (open_co_code (encode_co nil arg)) (length target) depth (encode_co source g)) /\
  (forall phi source target avoid rename depth arg,
     fresh_for_walk source target rename avoid (names_constraint phi) ->
     safe_sites (names_co arg) target avoid ->
     encode_constraint target (walk_constraint avoid rename target depth untouched_tm (fill_co_slot arg) phi) =
     edit_constraint (open_co_code (encode_co nil arg)) (length target) depth (encode_constraint source phi)).
Proof.
  apply syntax_ind; intros; cbn in *; try reflexivity.
  { assert (Hx : x `in` singleton x) by auto with syntax_names.
    destruct (H x Hx) as [[Hidx Hfree] Hmem]. rewrite Hidx.
    destruct (binder_index x source); cbn; auto. now rewrite Hfree. }
  all: try match goal with |- encode_co _ (fill_co_slot _ ?n _ ?depth) = _ =>
    unfold fill_co_slot, open_co_code; cbn [edit_co_slot]; destruct (Nat.compare n depth); try reflexivity;
    destruct H0 as [Hdistinct [_ Harg]];
    change (encode_co (nil ++ target) (at_site_co target arg) =
      edit_co (at_site_code (length target)) (length (@nil atom)) 0 (encode_co nil arg));
    eapply (proj1 (proj2 (proj2 encode_at_site)));
    [assumption | solve [cbn; auto] | intros z Hz; exact (proj2 (Harg z Hz))]
  end.
  all: f_equal.
  all: match goal with
    | IH : forall _ _ _ _ _ _, fresh_for_walk _ _ _ _ _ -> safe_sites _ _ _ -> _ |- _ =>
       eapply IH; [syntax_fresh | first [assumption | apply safe_sites_cons; assumption] ]
  end.
Qed.

Ltac root_encoding :=
  first [unfold fresh_for_walk, preserves_index; cbn; solve [auto 8 with syntax_names]
        | apply safe_sites_nil; unfold AtomSetImpl.Subset; intros; fsetdec].

Lemma encode_open_tm_co : forall a g,
  encode_tm nil (open_tm_wrt_co a g) =
  edit_tm (open_co_code (encode_co nil g)) 0 0 (encode_tm nil a).
Proof. intros; unfold open_tm_wrt_co; apply (proj1 encode_co_opening_walk); root_encoding. Qed.

Lemma encode_open_co_co : forall a g,
  encode_co nil (open_co_wrt_co a g) =
  edit_co (open_co_code (encode_co nil g)) 0 0 (encode_co nil a).
Proof.
  intros; unfold open_co_wrt_co; apply (proj1 (proj2 (proj2 encode_co_opening_walk))); root_encoding.
Qed.

Lemma encode_open_constraint_co : forall a g,
  encode_constraint nil (open_constraint_wrt_co a g) =
  edit_constraint (open_co_code (encode_co nil g)) 0 0 (encode_constraint nil a).
Proof.
  intros; unfold open_constraint_wrt_co; apply (proj2 (proj2 (proj2 encode_co_opening_walk))); root_encoding.
Qed.

Lemma open_co_alpha : forall a b g h,
  alpha_tm a b -> alpha_co g h ->
  alpha_tm (open_tm_wrt_co a g) (open_tm_wrt_co b h).
Proof.
  intros. apply alpha_tm_encode in H. apply alpha_co_encode in H0.
  apply alpha_tm_encode. now rewrite !encode_open_tm_co, H, H0.
Qed.

Definition erased_edit (old new : binder_edit) :=
  forall d k,
    (forall n, erase_tm (edit_tm_slot old d k n) = edit_tm_slot new d k n) /\
    (forall x, erase_tm (edit_tm_free old d k x) = edit_tm_free new d k x).

Lemma erase_edit :
  (forall a old new d k,
    erased_edit old new ->
    erase_tm (edit_tm old d k a) = edit_tm new d k (erase_tm a)) /\
  (forall bs old new d k,
    erased_edit old new ->
    erase_brs (edit_brs old d k bs) = edit_brs new d k (erase_brs bs)) /\
  (forall phi old new d k,
    erased_edit old new ->
    erase_constraint (edit_constraint old d k phi) =
    edit_constraint new d k (erase_constraint phi)).
Proof.
  destruct (syntax_ind
    (fun a => forall old new d k,
      erased_edit old new ->
      erase_tm (edit_tm old d k a) = edit_tm new d k (erase_tm a))
    (fun bs => forall old new d k,
      erased_edit old new ->
      erase_brs (edit_brs old d k bs) = edit_brs new d k (erase_brs bs))
    (fun _ => True)
    (fun phi => forall old new d k,
      erased_edit old new ->
      erase_constraint (edit_constraint old d k phi) =
      edit_constraint new d k (erase_constraint phi)))
    as [Htm [Hbr [_ Hphi]]];
    try (repeat split; auto); intros; cbn; auto;
    try (destruct rho); cbn; f_equal; auto.
  - apply (H d k).
  - apply (H d k).
Qed.

Lemma at_site_erased_edit : forall n, erased_edit (at_site_code n) (at_site_code n).
Proof.
  unfold erased_edit, at_site_code; cbn.
  split; intros; repeat match goal with |- context [if ?test then _ else _] => destruct test end; reflexivity.
Qed.

Lemma erase_replace_term_arg : forall binder arg,
  erased_edit (replace_term_arg binder arg) (replace_term_arg binder (erase_tm arg)).
Proof.
  unfold erased_edit, replace_term_arg; cbn.
  split; intros; auto. destruct (Atom.eq_dec x binder); auto.
  apply (proj1 erase_edit), at_site_erased_edit.
Qed.

Lemma erase_instantiate : forall binder a arg,
  alpha_tm (erase_tm (instantiate_tm binder a arg))
           (instantiate_tm binder (erase_tm a) (erase_tm arg)).
Proof.
  intros binder a arg. apply alpha_tm_encode.
  destruct encode_erase as [Hen _].
  rewrite Hen, !encode_instantiate_tm, !Hen.
  apply (proj1 erase_edit), erase_replace_term_arg.
Qed.

Lemma erase_open : forall a g h,
  alpha_tm (erase_tm (open_tm_wrt_co a g)) (open_tm_wrt_co (erase_tm a) h).
Proof.
  intros. apply alpha_tm_encode. rewrite encode_open_tm_co.
  destruct encode_erase as [Hen _]. rewrite Hen, encode_open_tm_co, Hen.
  apply (proj1 erase_edit). repeat split; reflexivity.
Qed.

Record syntax_check := {
  check_tm_slot : nat -> nat -> nat -> Prop;
  check_tm_free : nat -> nat -> atom -> Prop;
  check_co_slot : nat -> nat -> nat -> Prop;
  check_co_free : nat -> nat -> atom -> Prop;
}.

Fixpoint check_tm (f : syntax_check) (depth co_depth : nat) (e:tm) {struct e} : Prop := match e with
 | a_Star => True
 | a_Dangling n => check_tm_slot f depth co_depth n
 | a_Var_f x => check_tm_free f depth co_depth x
 | a_Abs p0 p1 binder p2 => (check_tm f depth co_depth p1) /\ (check_tm f (S depth) co_depth p2)
 | a_UAbs p0 binder p1 => (check_tm f (S depth) co_depth p1)
 | a_App p0 p1 p2 => (check_tm f depth co_depth p0) /\ (check_tm f depth co_depth p2)
 | a_Fam p0 => True
 | a_Const p0 => True
 | a_Pi p0 p1 binder p2 => (check_tm f depth co_depth p1) /\ (check_tm f (S depth) co_depth p2)
 | a_Conv p0 p1 => (check_tm f depth co_depth p0) /\ (check_co f depth co_depth p1)
 | a_CPi p0 p1 => (check_constraint f depth co_depth p0) /\ (check_tm f depth (S co_depth) p1)
 | a_CAbs p0 p1 => (check_constraint f depth co_depth p0) /\ (check_tm f depth (S co_depth) p1)
 | a_UCAbs p0 => (check_tm f depth (S co_depth) p0)
 | a_CApp p0 p1 => (check_tm f depth co_depth p0) /\ (check_co f depth co_depth p1)
 | a_Bullet => True
 | a_DataCon p0 => True
 | a_Case p0 p1 => (check_tm f depth co_depth p0) /\ (check_brs f depth co_depth p1)
 end
with check_brs (f : syntax_check) (depth co_depth : nat) (e:brs) {struct e} : Prop := match e with
 | br_None => True
 | br_One p0 p1 p2 => (check_tm f depth co_depth p1) /\ (check_brs f depth co_depth p2)
 end
with check_co (f : syntax_check) (depth co_depth : nat) (e:co) {struct e} : Prop := match e with
 | g_Triv => True
 | g_Var_b n => check_co_slot f depth co_depth n
 | g_Var_f x => check_co_free f depth co_depth x
 | g_Beta p0 p1 => (check_tm f depth co_depth p0) /\ (check_tm f depth co_depth p1)
 | g_Refl p0 => (check_tm f depth co_depth p0)
 | g_Refl2 p0 p1 p2 => (check_tm f depth co_depth p0) /\ (check_tm f depth co_depth p1) /\ (check_co f depth co_depth p2)
 | g_Sym p0 => (check_co f depth co_depth p0)
 | g_Trans p0 p1 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1)
 | g_PiCong p0 p1 binder p2 => (check_co f depth co_depth p1) /\ (check_co f (S depth) co_depth p2)
 | g_AbsCong p0 p1 binder p2 => (check_co f depth co_depth p1) /\ (check_co f (S depth) co_depth p2)
 | g_AppCong p0 p1 p2 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p2)
 | g_PiFst p0 => (check_co f depth co_depth p0)
 | g_CPiFst p0 => (check_co f depth co_depth p0)
 | g_IsoSnd p0 => (check_co f depth co_depth p0)
 | g_PiSnd p0 p1 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1)
 | g_CPiCong p0 p1 => (check_co f depth co_depth p0) /\ (check_co f depth (S co_depth) p1)
 | g_CAbsCong p0 p1 p2 => (check_co f depth co_depth p0) /\ (check_co f depth (S co_depth) p1) /\ (check_co f depth co_depth p2)
 | g_CAppCong p0 p1 p2 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1) /\ (check_co f depth co_depth p2)
 | g_CPiSnd p0 p1 p2 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1) /\ (check_co f depth co_depth p2)
 | g_Cast p0 p1 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1)
 | g_EqCong p0 p1 p2 => (check_co f depth co_depth p0) /\ (check_tm f depth co_depth p1) /\ (check_co f depth co_depth p2)
 | g_IsoConv p0 p1 p2 => (check_constraint f depth co_depth p0) /\ (check_constraint f depth co_depth p1) /\ (check_co f depth co_depth p2)
 | g_Eta p0 => (check_tm f depth co_depth p0)
 | g_Left p0 p1 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1)
 | g_Right p0 p1 => (check_co f depth co_depth p0) /\ (check_co f depth co_depth p1)
 end
with check_constraint (f : syntax_check) (depth co_depth : nat) (e:constraint) {struct e} : Prop := match e with
 | Eq p0 p1 p2 => (check_tm f depth co_depth p0) /\ (check_tm f depth co_depth p1) /\ (check_tm f depth co_depth p2)
 end.


Definition pointwise_check (a b : syntax_check) :=
  (forall d k n, check_tm_slot a d k n -> check_tm_slot b d k n) /\
  (forall d k x, check_tm_free a d k x -> check_tm_free b d k x) /\
  (forall d k n, check_co_slot a d k n -> check_co_slot b d k n) /\
  (forall d k x, check_co_free a d k x -> check_co_free b d k x).

Lemma check_monotonic :
  (forall a x y d k, pointwise_check x y -> check_tm x d k a -> check_tm y d k a) /\
  (forall a x y d k, pointwise_check x y -> check_brs x d k a -> check_brs y d k a) /\
  (forall a x y d k, pointwise_check x y -> check_co x d k a -> check_co y d k a) /\
  (forall a x y d k, pointwise_check x y -> check_constraint x d k a -> check_constraint y d k a).
Proof.
  apply syntax_ind; intros; cbn in *; try exact I;
    unfold pointwise_check in *;
    intuition eauto.
Qed.

Definition check_and (a b : syntax_check) : syntax_check :=
  {| check_tm_slot := fun d k n => check_tm_slot a d k n /\ check_tm_slot b d k n;
     check_tm_free := fun d k x => check_tm_free a d k x /\ check_tm_free b d k x;
     check_co_slot := fun d k n => check_co_slot a d k n /\ check_co_slot b d k n;
     check_co_free := fun d k x => check_co_free a d k x /\ check_co_free b d k x |}.

Lemma check_conjunction :
  (forall e a b d k, check_tm (check_and a b) d k e <-> check_tm a d k e /\ check_tm b d k e) /\
  (forall e a b d k, check_brs (check_and a b) d k e <-> check_brs a d k e /\ check_brs b d k e) /\
  (forall e a b d k, check_co (check_and a b) d k e <-> check_co a d k e /\ check_co b d k e) /\
  (forall e a b d k, check_constraint (check_and a b) d k e <-> check_constraint a d k e /\ check_constraint b d k e).
Proof.
  apply syntax_ind; intros; cbn;
  repeat match goal with H : forall _ _ _ _, _ <-> _ |- _ => progress rewrite H end;
  tauto.
Qed.

Definition check_preimage (check : syntax_check) (f : binder_edit) : syntax_check :=
  {| check_tm_slot := fun d k n => check_tm check d k (edit_tm_slot f d k n);
     check_tm_free := fun d k x => check_tm check d k (edit_tm_free f d k x);
     check_co_slot := fun d k n => check_co check d k (edit_co_slot f d k n);
     check_co_free := fun d k x => check_co check d k (edit_co_free f d k x) |}.

Lemma checked_edit :
  (forall e check f d k, check_tm check d k (edit_tm f d k e) <-> check_tm (check_preimage check f) d k e) /\
  (forall e check f d k, check_brs check d k (edit_brs f d k e) <-> check_brs (check_preimage check f) d k e) /\
  (forall e check f d k, check_co check d k (edit_co f d k e) <-> check_co (check_preimage check f) d k e) /\
  (forall e check f d k, check_constraint check d k (edit_constraint f d k e) <-> check_constraint (check_preimage check f) d k e).
Proof.
  apply syntax_ind; intros; cbn;
  repeat match goal with H : forall _ _ _ _, _ <-> _ |- _ => progress rewrite H end;
  reflexivity.
Qed.

Definition edit_equal_on (f g : binder_edit) : syntax_check :=
  {| check_tm_slot := fun d k n => edit_tm_slot f d k n = edit_tm_slot g d k n;
     check_tm_free := fun d k x => edit_tm_free f d k x = edit_tm_free g d k x;
     check_co_slot := fun d k n => edit_co_slot f d k n = edit_co_slot g d k n;
     check_co_free := fun d k x => edit_co_free f d k x = edit_co_free g d k x |}.

Lemma edit_congr :
  (forall e f g d k, check_tm (edit_equal_on f g) d k e -> edit_tm f d k e = edit_tm g d k e) /\
  (forall e f g d k, check_brs (edit_equal_on f g) d k e -> edit_brs f d k e = edit_brs g d k e) /\
  (forall e f g d k, check_co (edit_equal_on f g) d k e -> edit_co f d k e = edit_co g d k e) /\
  (forall e f g d k, check_constraint (edit_equal_on f g) d k e -> edit_constraint f d k e = edit_constraint g d k e).
Proof.
  apply syntax_ind; intros; cbn in *; auto;
    f_equal; intuition eauto.
Qed.

Definition compose_edit (f g : binder_edit) : binder_edit :=
  {| edit_tm_slot := fun d k v => edit_tm f d k (edit_tm_slot g d k v);
     edit_tm_free := fun d k x => edit_tm f d k (edit_tm_free g d k x);
     edit_co_slot := fun d k v => edit_co f d k (edit_co_slot g d k v);
     edit_co_free := fun d k x => edit_co f d k (edit_co_free g d k x) |}.

Lemma edit_compose :
  (forall e f g d k, edit_tm f d k (edit_tm g d k e) = edit_tm (compose_edit f g) d k e) /\
  (forall e f g d k, edit_brs f d k (edit_brs g d k e) = edit_brs (compose_edit f g) d k e) /\
  (forall e f g d k, edit_co f d k (edit_co g d k e) = edit_co (compose_edit f g) d k e) /\
  (forall e f g d k, edit_constraint f d k (edit_constraint g d k e) = edit_constraint (compose_edit f g) d k e).
Proof. apply syntax_ind; intros; cbn; try reflexivity; f_equal; auto. Qed.

Lemma edit_identity :
  (forall e d k, edit_tm keep_slots d k e = e) /\
  (forall e d k, edit_brs keep_slots d k e = e) /\
  (forall e d k, edit_co keep_slots d k e = e) /\
  (forall e d k, edit_constraint keep_slots d k e = e).
Proof. apply syntax_ind; intros; cbn; try reflexivity; f_equal; auto. Qed.

Definition scoped_check : syntax_check :=
  {| check_tm_slot := fun d _ n => Nat.even n = true /\ Nat.div2 n < d;
     check_tm_free := fun _ _ _ => True;
     check_co_slot := fun _ k n => n < k;
     check_co_free := fun _ _ _ => True |}.

Definition no_exterior_check : syntax_check :=
  {| check_tm_slot := fun _ _ n => Nat.even n = true;
     check_tm_free := fun _ _ _ => True;
     check_co_slot := fun _ _ _ => True;
     check_co_free := fun _ _ _ => True |}.

Lemma scoped_no_exterior : pointwise_check scoped_check no_exterior_check.
Proof. repeat split; simpl; tauto. Qed.

Lemma at_site_scoped_identity :
  (forall e size d k, check_tm no_exterior_check d k e -> edit_tm (at_site_code size) d k e = e) /\
  (forall e size d k, check_brs no_exterior_check d k e -> edit_brs (at_site_code size) d k e = e) /\
  (forall e size d k, check_co no_exterior_check d k e -> edit_co (at_site_code size) d k e = e) /\
  (forall e size d k, check_constraint no_exterior_check d k e -> edit_constraint (at_site_code size) d k e = e).
Proof.
  apply syntax_ind; intros; cbn in *; try reflexivity.
  { now rewrite H. }
  all: f_equal; intuition eauto.
Qed.

Definition shift_check c dd dk : syntax_check :=
  {| check_tm_slot := fun d k x => check_tm_slot c (d+dd) (k+dk) x;
     check_tm_free := fun d k x => check_tm_free c (d+dd) (k+dk) x;
     check_co_slot := fun d k x => check_co_slot c (d+dd) (k+dk) x;
     check_co_free := fun d k x => check_co_free c (d+dd) (k+dk) x |}.

Definition shift_edit e dd dk : binder_edit :=
  {| edit_tm_slot := fun d k x => edit_tm_slot e (d+dd) (k+dk) x;
     edit_tm_free := fun d k x => edit_tm_free e (d+dd) (k+dk) x;
     edit_co_slot := fun d k x => edit_co_slot e (d+dd) (k+dk) x;
     edit_co_free := fun d k x => edit_co_free e (d+dd) (k+dk) x |}.

Lemma check_shift :
  (forall a c d k dd dk, check_tm (shift_check c dd dk) d k a <-> check_tm c (d+dd) (k+dk) a) /\
  (forall a c d k dd dk, check_brs (shift_check c dd dk) d k a <-> check_brs c (d+dd) (k+dk) a) /\
  (forall a c d k dd dk, check_co (shift_check c dd dk) d k a <-> check_co c (d+dd) (k+dk) a) /\
  (forall a c d k dd dk, check_constraint (shift_check c dd dk) d k a <-> check_constraint c (d+dd) (k+dk) a).
Proof.
  apply syntax_ind; intros; cbn;
  repeat match goal with H : forall _ _ _ _ _, _ <-> _ |- _ => progress rewrite H end;
  reflexivity.
Qed.

Lemma edit_shift :
  (forall a e d k dd dk, edit_tm (shift_edit e dd dk) d k a = edit_tm e (d+dd) (k+dk) a) /\
  (forall a e d k dd dk, edit_brs (shift_edit e dd dk) d k a = edit_brs e (d+dd) (k+dk) a) /\
  (forall a e d k dd dk, edit_co (shift_edit e dd dk) d k a = edit_co e (d+dd) (k+dk) a) /\
  (forall a e d k dd dk, edit_constraint (shift_edit e dd dk) d k a = edit_constraint e (d+dd) (k+dk) a).
Proof. apply syntax_ind; intros; cbn; try reflexivity; f_equal; auto. Qed.

Definition raw_scope : syntax_check :=
  {| check_tm_slot := fun _ _ _ => False;
     check_tm_free := fun _ _ _ => True;
     check_co_slot := fun _ k n => n < k;
     check_co_free := fun _ _ _ => True |}.

Definition safe_tm := check_tm raw_scope 0 0.
Definition safe_co := check_co raw_scope 0 0.
Definition safe_constraint := check_constraint raw_scope 0 0.

Lemma raw_scope_shift_equal : forall d k,
  pointwise_check (shift_check raw_scope d k) (shift_check raw_scope 0 k) /\
  pointwise_check (shift_check raw_scope 0 k) (shift_check raw_scope d k).
Proof. unfold pointwise_check, shift_check, raw_scope; cbn. tauto. Qed.

Lemma scope_encoded :
  (forall a sc k, check_tm scoped_check (length sc) k (encode_tm sc a) <-> check_tm raw_scope (length sc) k a) /\
  (forall a sc k, check_brs scoped_check (length sc) k (encode_brs sc a) <-> check_brs raw_scope (length sc) k a) /\
  (forall a sc k, check_co scoped_check (length sc) k (encode_co sc a) <-> check_co raw_scope (length sc) k a) /\
  (forall a sc k, check_constraint scoped_check (length sc) k (encode_constraint sc a) <-> check_constraint raw_scope (length sc) k a).
Proof.
  apply syntax_ind; intros; cbn -[Nat.even Nat.div2] in *; try reflexivity.
  { now rewrite odd_double. }
  { destruct (binder_index x sc) eqn:Hindex; cbn -[Nat.even Nat.div2]; [|reflexivity].
    rewrite even_double, div2_double. apply binder_index_lt in Hindex. tauto. }
  all: repeat match goal with
  | IH : forall _ _, _ <-> _ |- _ => progress rewrite IH
  end; try reflexivity.
  all: repeat match goal with
  | IH : forall _ _, _ <-> _ |- _ => progress rewrite (IH (binder :: sc))
  end; reflexivity.
Qed.

Lemma safe_alpha_tm : forall a b, alpha_tm a b -> safe_tm a -> safe_tm b.
Proof.
  intros a b H. apply alpha_tm_encode in H. unfold safe_tm.
  pose proof ((proj1 scope_encoded) a nil 0) as Ha.
  pose proof ((proj1 scope_encoded) b nil 0) as Hb.
  cbn [length] in *. rewrite <- Ha, <- Hb, H. auto.
Qed.

Lemma safe_alpha_co : forall a b, alpha_co a b -> safe_co a -> safe_co b.
Proof.
  intros a b H. apply alpha_co_encode in H. unfold safe_co.
  pose proof ((proj1 (proj2 (proj2 scope_encoded))) a nil 0) as Ha.
  pose proof ((proj1 (proj2 (proj2 scope_encoded))) b nil 0) as Hb.
  cbn [length] in *. rewrite <- Ha, <- Hb, H. auto.
Qed.

Lemma safe_alpha_constraint : forall a b, alpha_constraint a b -> safe_constraint a -> safe_constraint b.
Proof.
  intros a b H. apply alpha_constraint_encode in H. unfold safe_constraint.
  pose proof ((proj2 (proj2 (proj2 scope_encoded))) a nil 0) as Ha.
  pose proof ((proj2 (proj2 (proj2 scope_encoded))) b nil 0) as Hb.
  cbn [length] in *. rewrite <- Ha, <- Hb, H. auto.
Qed.

Lemma lift_scope :
  (forall e d k, check_tm scoped_check 0 0 e -> check_tm scoped_check d k e) /\
  (forall e d k, check_brs scoped_check 0 0 e -> check_brs scoped_check d k e) /\
  (forall e d k, check_co scoped_check 0 0 e -> check_co scoped_check d k e) /\
  (forall e d k, check_constraint scoped_check 0 0 e -> check_constraint scoped_check d k e).
Proof.
  assert (Hlift : forall d k, pointwise_check scoped_check (shift_check scoped_check d k)).
  { unfold pointwise_check, scoped_check, shift_check; cbn. intuition lia. }
  destruct check_shift as [T [B [C P]]].
  destruct check_monotonic as [T' [B' [C' P']]].
  repeat split; intros.
  - apply (proj1 (T _ _ 0 0 d k)). now apply T' with (x:=scoped_check); [apply Hlift|].
  - apply (proj1 (B _ _ 0 0 d k)). now apply B' with (x:=scoped_check); [apply Hlift|].
  - apply (proj1 (C _ _ 0 0 d k)). now apply C' with (x:=scoped_check); [apply Hlift|].
  - apply (proj1 (P _ _ 0 0 d k)). now apply P' with (x:=scoped_check); [apply Hlift|].
Qed.

Lemma raw_scope_ignore_term_depth : forall i k,
  (forall e, check_tm raw_scope i k e <-> check_tm raw_scope 0 k e) /\
  (forall e, check_brs raw_scope i k e <-> check_brs raw_scope 0 k e) /\
  (forall e, check_co raw_scope i k e <-> check_co raw_scope 0 k e) /\
  (forall e, check_constraint raw_scope i k e <-> check_constraint raw_scope 0 k e).
Proof.
  intros i k.
  destruct check_shift as [T [B [C P]]].
  destruct check_monotonic as [T' [B' [C' P']]].
  repeat split; intros.
  - apply (proj1 (T _ _ 0 0 0 k)); apply T' with (x:=shift_check raw_scope i k);
      [apply raw_scope_shift_equal| now apply (proj2 (T _ _ 0 0 i k))].
  - apply (proj1 (T _ _ 0 0 i k)); apply T' with (x:=shift_check raw_scope 0 k);
      [apply raw_scope_shift_equal| now apply (proj2 (T _ _ 0 0 0 k))].
  - apply (proj1 (B _ _ 0 0 0 k)); apply B' with (x:=shift_check raw_scope i k);
      [apply raw_scope_shift_equal| now apply (proj2 (B _ _ 0 0 i k))].
  - apply (proj1 (B _ _ 0 0 i k)); apply B' with (x:=shift_check raw_scope 0 k);
      [apply raw_scope_shift_equal| now apply (proj2 (B _ _ 0 0 0 k))].
  - apply (proj1 (C _ _ 0 0 0 k)); apply C' with (x:=shift_check raw_scope i k);
      [apply raw_scope_shift_equal| now apply (proj2 (C _ _ 0 0 i k))].
  - apply (proj1 (C _ _ 0 0 i k)); apply C' with (x:=shift_check raw_scope 0 k);
      [apply raw_scope_shift_equal| now apply (proj2 (C _ _ 0 0 0 k))].
  - apply (proj1 (P _ _ 0 0 0 k)); apply P' with (x:=shift_check raw_scope i k);
      [apply raw_scope_shift_equal| now apply (proj2 (P _ _ 0 0 i k))].
  - apply (proj1 (P _ _ 0 0 i k)); apply P' with (x:=shift_check raw_scope 0 k);
      [apply raw_scope_shift_equal| now apply (proj2 (P _ _ 0 0 0 k))].
Qed.

Definition checks_equiv c1 c2 := pointwise_check c1 c2 /\ pointwise_check c2 c1.

Lemma checks_equiv_full :
 (forall e c1 c2 d k, checks_equiv c1 c2 -> (check_tm c1 d k e <-> check_tm c2 d k e)) /\
 (forall e c1 c2 d k, checks_equiv c1 c2 -> (check_brs c1 d k e <-> check_brs c2 d k e)) /\
 (forall e c1 c2 d k, checks_equiv c1 c2 -> (check_co c1 d k e <-> check_co c2 d k e)) /\
 (forall e c1 c2 d k, checks_equiv c1 c2 -> (check_constraint c1 d k e <-> check_constraint c2 d k e)).
Proof.
  destruct check_monotonic as [T [B [C P]]].
  repeat split; intros; destruct H; eauto 3.
Qed.

Lemma safe_arg_encode_tm : forall a, safe_tm a <-> check_tm scoped_check 0 0 (encode_tm nil a).
Proof. intro a. symmetry. apply ((proj1 scope_encoded) a nil 0). Qed.

Lemma safe_arg_encode_co : forall a, safe_co a <-> check_co scoped_check 0 0 (encode_co nil a).
Proof. intro a. symmetry. apply ((proj1 (proj2 (proj2 scope_encoded))) a nil 0). Qed.

Lemma safe_arg_encode_constraint : forall a, safe_constraint a <-> check_constraint scoped_check 0 0 (encode_constraint nil a).
Proof. intro a. symmetry. apply ((proj2 (proj2 (proj2 scope_encoded))) a nil 0). Qed.

Lemma scoped_term_edit : forall x u,
  check_tm scoped_check 0 0 u ->
  checks_equiv scoped_check (check_preimage scoped_check (replace_term_arg x u)).
Proof.
  intros x u H.
  pose proof (proj1 check_monotonic _ _ _ _ _ scoped_no_exterior H) as Hext.
  assert (Hfree : forall d k y, check_tm scoped_check d k (edit_tm_free (replace_term_arg x u) d k y)).
  { intros; cbn [replace_term_arg edit_tm_free].
    destruct (Atom.eq_dec y x); [|exact I].
    rewrite ((proj1 at_site_scoped_identity) _ _ _ _ Hext).
    now apply (proj1 lift_scope). }
  unfold checks_equiv, pointwise_check; cbn; intuition; apply Hfree.
Qed.

Lemma scoped_co_edit : forall g,
  check_co scoped_check 0 0 g ->
  checks_equiv (shift_check scoped_check 0 1) (check_preimage scoped_check (open_co_code g)).
Proof.
  intros g H.
  pose proof (proj1 (proj2 (proj2 check_monotonic)) _ _ _ _ _ scoped_no_exterior H) as Hext.
  assert (Hslot : forall d k n,
    n < k+1 <-> check_co scoped_check d k (edit_co_slot (open_co_code g) d k n)).
  { intros; cbn [open_co_code edit_co_slot].
    destruct (Nat.compare n k) eqn:Hcmp; cbn.
    - apply Nat.compare_eq in Hcmp. subst k.
      rewrite ((proj1 (proj2 (proj2 at_site_scoped_identity))) _ _ _ _ Hext).
      split; [intros; now apply (proj1 (proj2 (proj2 lift_scope)))|lia].
    - apply Nat.compare_lt_iff in Hcmp. lia.
    - apply Nat.compare_gt_iff in Hcmp. lia. }
  unfold checks_equiv, pointwise_check; cbn.
  setoid_rewrite Nat.add_0_r. intuition.
  - exact (proj1 (Hslot d k n) H0).
  - exact (proj2 (Hslot d k n) H0).
Qed.

Lemma safe_instantiate_tm : forall x a u,
  safe_tm u -> (safe_tm (instantiate_tm x a u) <-> safe_tm a).
Proof.
  intros x a u H. apply safe_arg_encode_tm in H.
  rewrite !safe_arg_encode_tm, encode_instantiate_tm.
  rewrite (proj1 checked_edit).
  apply (proj1 checks_equiv_full).
  split; apply (scoped_term_edit x _ H).
Qed.

Lemma safe_instantiate_co : forall x a u,
  safe_tm u -> (safe_co (instantiate_co x a u) <-> safe_co a).
Proof.
  intros x a u H. apply safe_arg_encode_tm in H.
  rewrite !safe_arg_encode_co, encode_instantiate_co.
  rewrite (proj1 (proj2 (proj2 checked_edit))).
  apply (proj1 (proj2 (proj2 checks_equiv_full))).
  split; apply (scoped_term_edit x _ H).
Qed.

Lemma safe_open_tm : forall a g,
  safe_co g -> (safe_tm (open_tm_wrt_co a g) <-> check_tm raw_scope 0 1 a).
Proof.
  intros a g H. apply safe_arg_encode_co in H.
  rewrite safe_arg_encode_tm, encode_open_tm_co.
  rewrite (proj1 checked_edit).
  pose proof ((proj1 check_shift) (encode_tm nil a) scoped_check 0 0 0 1) as Hshift.
  pose proof ((proj1 scope_encoded) a nil 1) as Hraw.
  cbn [length Nat.add] in Hshift, Hraw.
  rewrite <- Hraw, <- Hshift.
  apply (proj1 checks_equiv_full).
  split; apply (scoped_co_edit _ H).
Qed.

Lemma safe_open_co : forall a g,
  safe_co g -> (safe_co (open_co_wrt_co a g) <-> check_co raw_scope 0 1 a).
Proof.
  intros a g H. apply safe_arg_encode_co in H.
  rewrite safe_arg_encode_co, encode_open_co_co.
  rewrite (proj1 (proj2 (proj2 checked_edit))).
  pose proof ((proj1 (proj2 (proj2 check_shift))) (encode_co nil a) scoped_check 0 0 0 1) as Hshift.
  pose proof ((proj1 (proj2 (proj2 scope_encoded))) a nil 1) as Hraw.
  cbn [length Nat.add] in Hshift, Hraw.
  rewrite <- Hraw, <- Hshift.
  apply (proj1 (proj2 (proj2 checks_equiv_full))).
  split; apply (scoped_co_edit _ H).
Qed.

Definition safe_sort s :=
  match s with Tm a => safe_tm a | Co p => safe_constraint p end.
Definition safe_context (G : context) := List.Forall (fun b => safe_sort (snd b)) G.

Lemma safe_bound_sort : forall G x s, safe_context G -> binds x s G -> safe_sort s.
Proof.
  intros G x s H Hbind. apply List.Forall_forall with (x := (x,s)) in H; assumption.
Qed.

Lemma alpha_sort_sym : forall a b, alpha_sort a b -> alpha_sort b a.
Proof.
  destruct a, b; cbn; try contradiction;
    rewrite !alpha_tm_encode || rewrite !alpha_constraint_encode; congruence.
Qed.

Lemma alpha_tm_sym : forall a b, alpha_tm a b -> alpha_tm b a.
Proof. intros a b; rewrite !alpha_tm_encode; congruence. Qed.
Lemma alpha_co_sym : forall a b, alpha_co a b -> alpha_co b a.
Proof. intros a b; rewrite !alpha_co_encode; congruence. Qed.
Lemma alpha_constraint_sym : forall a b, alpha_constraint a b -> alpha_constraint b a.
Proof. intros a b; rewrite !alpha_constraint_encode; congruence. Qed.

Lemma safe_alpha_context : forall G H,
  alpha_context G H -> safe_context H -> safe_context G.
Proof.
  intros G H Hal.
  induction Hal as [|[x [A|p]] [y [B|q]] G H [Hid Hs] Hal IH];
    cbn in *; intros Hctx; try contradiction; constructor.
  all: inversion Hctx; cbn in *; eauto using safe_alpha_tm, safe_alpha_constraint, alpha_tm_sym, alpha_constraint_sym.
  all: apply IH; inversion Hctx; assumption.
Qed.

Lemma safe_pi_parts : forall r A x B,
  safe_tm (a_Pi r A x B) <-> safe_tm A /\ safe_tm B.
Proof.
  intros; unfold safe_tm at 1; cbn.
  rewrite (proj1 (raw_scope_ignore_term_depth 1 0)). reflexivity.
Qed.

Lemma safe_abs_parts : forall r A x B,
  safe_tm (a_Abs r A x B) <-> safe_tm A /\ safe_tm B.
Proof.
  intros; unfold safe_tm at 1; cbn.
  rewrite (proj1 (raw_scope_ignore_term_depth 1 0)). reflexivity.
Qed.

Lemma safe_pi_cong_parts : forall r g x h,
  safe_co (g_PiCong r g x h) <-> safe_co g /\ safe_co h.
Proof.
  intros; unfold safe_co at 1; cbn.
  rewrite (proj1 (proj2 (proj2 (raw_scope_ignore_term_depth 1 0)))). reflexivity.
Qed.

Lemma safe_abs_cong_parts : forall r g x h,
  safe_co (g_AbsCong r g x h) <-> safe_co g /\ safe_co h.
Proof.
  intros; unfold safe_co at 1; cbn.
  rewrite (proj1 (proj2 (proj2 (raw_scope_ignore_term_depth 1 0)))). reflexivity.
Qed.

Lemma safe_var : forall x, safe_tm (a_Var_f x).
Proof. intros; exact I. Qed.
Lemma safe_cov : forall c, safe_co (g_Var_f c).
Proof. intros; exact I. Qed.

Scheme ann_wff_ind := Induction for AnnPropWff Sort Prop
with ann_typing_ind := Induction for AnnTyping Sort Prop
with ann_iso_ind := Induction for AnnIso Sort Prop
with ann_eq_ind := Induction for AnnDefEq Sort Prop
with ann_ctx_ind := Induction for AnnCtx Sort Prop.
Combined Scheme ann_ind from ann_wff_ind, ann_typing_ind, ann_iso_ind, ann_eq_ind, ann_ctx_ind.

Local Hint Resolve safe_var safe_cov safe_alpha_context safe_alpha_tm safe_alpha_co
  safe_alpha_constraint alpha_tm_sym alpha_co_sym alpha_constraint_sym : scope_judgment.

Ltac use_one_fresh :=
  match goal with
  | H : forall x, x `notin` ?L -> _ |- _ =>
    let z := fresh "z" in let Hz := fresh "Hz" in
    destruct (atom_fresh L) as [z Hz];
    repeat match goal with
    | H' : forall x, x `notin` L -> _ |- _ => specialize (H' z Hz)
    end
  end.

Ltac unpack_scope :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : safe_tm (a_Pi _ _ _ _) |- _ => apply safe_pi_parts in H
  | H : safe_tm (a_Abs _ _ _ _) |- _ => apply safe_abs_parts in H
  | H : safe_tm (a_CPi ?phi ?body) |- _ =>
    change (safe_constraint phi /\ check_tm raw_scope 0 1 body) in H
  | H : safe_tm (a_CAbs ?phi ?body) |- _ =>
    change (safe_constraint phi /\ check_tm raw_scope 0 1 body) in H
  | H : safe_tm (instantiate_tm _ _ (a_Var_f _)) |- _ =>
    apply (proj1 (safe_instantiate_tm _ _ _ (safe_var _))) in H
  | H : safe_co (instantiate_co _ _ (a_Var_f _)) |- _ =>
    apply (proj1 (safe_instantiate_co _ _ _ (safe_var _))) in H
  | H : safe_tm (open_tm_wrt_co _ (g_Var_f _)) |- _ =>
    apply (proj1 (safe_open_tm _ _ (safe_cov _))) in H
  | H : safe_co (open_co_wrt_co _ (g_Var_f _)) |- _ =>
    apply (proj1 (safe_open_co _ _ (safe_cov _))) in H
  end.

Lemma ann_scopes :
  (forall G phi, AnnPropWff G phi -> safe_context G /\ safe_constraint phi) /\
  (forall G a A, AnnTyping G a A -> safe_context G /\ safe_tm a /\ safe_tm A) /\
  (forall G D g p q, AnnIso G D g p q -> safe_context G /\ safe_co g /\ safe_constraint p /\ safe_constraint q) /\
  (forall G D g a b, AnnDefEq G D g a b -> safe_context G /\ safe_co g /\ safe_tm a /\ safe_tm b) /\
  (forall G, AnnCtx G -> safe_context G).
Proof.
  apply ann_ind; intros;
    try use_one_fresh;
    unpack_scope;
    repeat match goal with H : safe_context (_ :: _) |- _ =>
      inversion H; subst; clear H
    end;
    try solve [repeat split; assumption];
    try solve [repeat split; auto 5 with scope_judgment];
    try solve [repeat split; cbn in *; auto].
  all: repeat match goal with
    | H : safe_constraint (Eq ?a ?b ?A) |- _ =>
      change (safe_tm a /\ safe_tm b /\ safe_tm A) in H; destruct H as [? [? ?]]
    end.
  all: rewrite ?safe_pi_parts, ?safe_abs_parts, ?safe_pi_cong_parts, ?safe_abs_cong_parts.
  all: repeat split; cbn [safe_tm safe_co safe_constraint check_tm check_co check_constraint] in *;
    try rewrite (proj1 (raw_scope_ignore_term_depth 1 0));
    try rewrite (proj1 (raw_scope_ignore_term_depth 1 1));
    try rewrite (proj1 (proj2 (proj2 (raw_scope_ignore_term_depth 1 0))));
    eauto 8 with scope_judgment.
  all: try solve [constructor; assumption].
  all: try match goal with
    | H : binds ?x (Tm ?a) ?G |- safe_tm ?a =>
      exact (safe_bound_sort G x (Tm a) ltac:(assumption) H)
    | H : binds ?x (Co (Eq ?a ?b ?A)) ?G |- _ =>
      let Hphi := fresh "Hphi" in
      pose proof (safe_bound_sort G x (Co (Eq a b A)) ltac:(assumption) H) as Hphi;
      change (safe_tm a /\ safe_tm b /\ safe_tm A) in Hphi; tauto
    end.
  all: try match goal with
    | |- safe_tm (instantiate_tm ?x ?a ?u) =>
        apply (proj2 (safe_instantiate_tm x a u ltac:(assumption))); assumption
    | |- safe_tm (open_tm_wrt_co ?a ?g) =>
        apply (proj2 (safe_open_tm a g ltac:(assumption))); assumption
    end.
  match goal with
  | H : alpha_tm (instantiate_tm ?bn ?b (a_Var_f ?z)) ?rhs |- safe_tm ?b =>
    apply (proj1 (safe_instantiate_tm bn b (a_Var_f z) (safe_var z)));
    eapply safe_alpha_tm; [exact (alpha_tm_sym _ _ H)|]
  end.
  apply (proj2 (safe_instantiate_tm bn_b2 b2 (a_Conv (a_Var_f z) (g_Sym g1)) ltac:(cbn [safe_tm check_tm check_co]; auto))).
  assumption.
Qed.

Definition term_substitution (x : atom) (u : tm) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ y => if Atom.eq_dec y x then u else a_Var_f y;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition co_substitution (x : atom) (g : co) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ y => if Atom.eq_dec y x then g else g_Var_f y |}.

Definition close_term_code (x : atom) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun d _ y => if Atom.eq_dec y x then a_Dangling (d+d) else a_Var_f y;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition open_term_code (x : atom) : binder_edit :=
  {| edit_tm_slot := fun d _ n => if Nat.eqb n (d+d) then a_Var_f x else a_Dangling n;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition close_co_code (x : atom) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ k n => if n <? k then g_Var_b n else g_Var_b (S n);
     edit_co_free := fun _ k y => if Atom.eq_dec y x then g_Var_b k else g_Var_f y |}.

Definition open_scoped_co_code (arg : co) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ k i =>
       match Nat.compare i k with
       | Lt => g_Var_b i
       | Datatypes.Eq => arg
       | Gt => g_Var_b (Nat.pred i)
       end;
     edit_co_free := fun _ _ => g_Var_f |}.

Definition check_all : syntax_check :=
  {| check_tm_slot := fun _ _ _ => True;
     check_tm_free := fun _ _ _ => True;
     check_co_slot := fun _ _ _ => True;
     check_co_free := fun _ _ _ => True |}.

Lemma all_checks :
  (forall e d k, check_tm check_all d k e) /\
  (forall e d k, check_brs check_all d k e) /\
  (forall e d k, check_co check_all d k e) /\
  (forall e d k, check_constraint check_all d k e).
Proof. apply syntax_ind; intros; cbn; auto. Qed.

Lemma replace_term_equiv : forall x u,
  check_tm scoped_check 0 0 u ->
  pointwise_check check_all (edit_equal_on (replace_term_arg x u) (term_substitution x u)).
Proof.
  intros x u H.
  pose proof (proj1 check_monotonic _ _ _ _ _ scoped_no_exterior H) as Hext.
  unfold pointwise_check; cbn; repeat split; intros.
  destruct (Atom.eq_dec x0 x); auto. now apply (proj1 at_site_scoped_identity).
Qed.

Lemma open_co_equiv : forall g,
  check_co scoped_check 0 0 g ->
  pointwise_check check_all (edit_equal_on (open_co_code g) (open_scoped_co_code g)).
Proof.
  intros g H.
  pose proof (proj1 (proj2 (proj2 check_monotonic)) _ _ _ _ _ scoped_no_exterior H) as Hext.
  unfold pointwise_check; cbn; repeat split; intros.
  destruct (Nat.compare n k); auto.
  now apply (proj1 (proj2 (proj2 at_site_scoped_identity))).
Qed.

Ltac code_edit_rewrite local :=
  match goal with
  | |- edit_tm _ _ _ _ = _ =>
    apply (proj1 edit_congr); eapply (proj1 check_monotonic);
      [apply local; assumption|apply (proj1 all_checks)]
  | |- edit_co _ _ _ _ = _ =>
    apply (proj1 (proj2 (proj2 edit_congr))); eapply (proj1 (proj2 (proj2 check_monotonic)));
      [apply local; assumption|apply (proj1 (proj2 (proj2 all_checks)))]
  | |- edit_constraint _ _ _ _ = _ =>
    apply (proj2 (proj2 (proj2 edit_congr))); eapply (proj2 (proj2 (proj2 check_monotonic)));
      [apply local; assumption|apply (proj2 (proj2 (proj2 all_checks)))]
  end.

Lemma encode_simple_inst_tm : forall x u e, safe_tm u ->
  encode_tm nil (instantiate_tm x e u) = edit_tm (term_substitution x (encode_tm nil u)) 0 0 (encode_tm nil e).
Proof.
  intros; apply safe_arg_encode_tm in H. rewrite encode_instantiate_tm.
  code_edit_rewrite replace_term_equiv.
Qed.

Lemma encode_simple_inst_co : forall x u e, safe_tm u ->
  encode_co nil (instantiate_co x e u) = edit_co (term_substitution x (encode_tm nil u)) 0 0 (encode_co nil e).
Proof.
  intros; apply safe_arg_encode_tm in H. rewrite encode_instantiate_co.
  code_edit_rewrite replace_term_equiv.
Qed.

Lemma encode_simple_inst_constraint : forall x u e, safe_tm u ->
  encode_constraint nil (instantiate_constraint x e u) =
    edit_constraint (term_substitution x (encode_tm nil u)) 0 0 (encode_constraint nil e).
Proof.
  intros; apply safe_arg_encode_tm in H. rewrite encode_instantiate_constraint.
  code_edit_rewrite replace_term_equiv.
Qed.

Lemma encode_simple_open_tm : forall g e, safe_co g ->
  encode_tm nil (open_tm_wrt_co e g) = edit_tm (open_scoped_co_code (encode_co nil g)) 0 0 (encode_tm nil e).
Proof.
  intros; apply safe_arg_encode_co in H. rewrite encode_open_tm_co.
  code_edit_rewrite open_co_equiv.
Qed.

Lemma encode_simple_open_co : forall g e, safe_co g ->
  encode_co nil (open_co_wrt_co e g) = edit_co (open_scoped_co_code (encode_co nil g)) 0 0 (encode_co nil e).
Proof.
  intros; apply safe_arg_encode_co in H. rewrite encode_open_co_co.
  code_edit_rewrite open_co_equiv.
Qed.

Lemma commute_encode_close_co :
 (forall a sc c d k, encode_tm sc (edit_tm (close_co_code c) d k a) =
                         edit_tm (close_co_code c) d k (encode_tm sc a)) /\
 (forall a sc c d k, encode_brs sc (edit_brs (close_co_code c) d k a) =
                         edit_brs (close_co_code c) d k (encode_brs sc a)) /\
 (forall a sc c d k, encode_co sc (edit_co (close_co_code c) d k a) =
                         edit_co (close_co_code c) d k (encode_co sc a)) /\
 (forall a sc c d k, encode_constraint sc (edit_constraint (close_co_code c) d k a) =
                         edit_constraint (close_co_code c) d k (encode_constraint sc a)).
Proof.
  apply syntax_ind; intros; cbn; try reflexivity.
  { now destruct (binder_index x sc). }
  all: try solve [repeat match goal with |- context [if ?test then _ else _] => destruct test end; reflexivity].
  all: f_equal; auto.
Qed.

Lemma edit_open_close_co : forall c g,
  pointwise_check check_all
    (edit_equal_on (compose_edit (open_scoped_co_code g) (close_co_code c)) (co_substitution c g)).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.ltb Nat.compare]; repeat split; intros.
  - destruct (n <? k) eqn:Hcmp; cbn -[Nat.compare].
    + apply Nat.ltb_lt in Hcmp. now rewrite (proj2 (Nat.compare_lt_iff _ _) Hcmp).
    + apply Nat.ltb_ge in Hcmp. rewrite (proj2 (Nat.compare_gt_iff (S n) k) ltac:(lia)). reflexivity.
  - destruct (Atom.eq_dec x c); cbn -[Nat.compare]; auto. now rewrite Nat.compare_refl.
Qed.

Definition replace_co_tm c g a := open_tm_wrt_co (edit_tm (close_co_code c) 0 0 a) g.
Definition replace_co_co c g a := open_co_wrt_co (edit_co (close_co_code c) 0 0 a) g.
Definition replace_co_constraint c g a :=
  open_constraint_wrt_co (edit_constraint (close_co_code c) 0 0 a) g.

Lemma encode_replace_co_tm : forall c g a, safe_co g ->
  encode_tm nil (replace_co_tm c g a) = edit_tm (co_substitution c (encode_co nil g)) 0 0 (encode_tm nil a).
Proof.
  intros; unfold replace_co_tm. rewrite encode_simple_open_tm by assumption.
  rewrite (proj1 commute_encode_close_co), (proj1 edit_compose).
  apply (proj1 edit_congr); eapply (proj1 check_monotonic);
    [apply edit_open_close_co|apply (proj1 all_checks)].
Qed.

Lemma encode_replace_co_co : forall c g a, safe_co g ->
  encode_co nil (replace_co_co c g a) = edit_co (co_substitution c (encode_co nil g)) 0 0 (encode_co nil a).
Proof.
  intros; unfold replace_co_co. rewrite encode_simple_open_co by assumption.
  rewrite (proj1 (proj2 (proj2 commute_encode_close_co))), (proj1 (proj2 (proj2 edit_compose))).
  apply (proj1 (proj2 (proj2 edit_congr))); eapply (proj1 (proj2 (proj2 check_monotonic)));
    [apply edit_open_close_co|apply (proj1 (proj2 (proj2 all_checks)))].
Qed.

Lemma encode_replace_co_constraint : forall c g a, safe_co g ->
  encode_constraint nil (replace_co_constraint c g a) =
    edit_constraint (co_substitution c (encode_co nil g)) 0 0 (encode_constraint nil a).
Proof.
  intros; unfold replace_co_constraint. rewrite encode_open_constraint_co.
  apply safe_arg_encode_co in H.
  rewrite (proj2 (proj2 (proj2 commute_encode_close_co))).
  transitivity (edit_constraint (open_scoped_co_code (encode_co nil g)) 0 0
      (edit_constraint (close_co_code c) 0 0 (encode_constraint nil a))).
  - code_edit_rewrite open_co_equiv.
  - rewrite (proj2 (proj2 (proj2 edit_compose))).
    apply (proj2 (proj2 (proj2 edit_congr))); eapply (proj2 (proj2 (proj2 check_monotonic)));
      [apply edit_open_close_co|apply (proj2 (proj2 (proj2 all_checks)))].
Qed.

Lemma encode_term_close :
  (forall a inside x k,
    encode_tm (inside ++ x :: nil) a = edit_tm (close_term_code x) (length inside) k (encode_tm inside a)) /\
  (forall a inside x k,
    encode_brs (inside ++ x :: nil) a = edit_brs (close_term_code x) (length inside) k (encode_brs inside a)) /\
  (forall a inside x k,
    encode_co (inside ++ x :: nil) a = edit_co (close_term_code x) (length inside) k (encode_co inside a)) /\
  (forall a inside x k,
    encode_constraint (inside ++ x :: nil) a = edit_constraint (close_term_code x) (length inside) k (encode_constraint inside a)).
Proof.
  apply syntax_ind; intros; cbn; try reflexivity.
  { destruct (binder_index x inside) as [n|] eqn:Hindex.
    - rewrite (binder_index_some_app _ _ _ _ Hindex). reflexivity.
    - rewrite binder_index_none_app by assumption. cbn.
      destruct (Atom.eq_dec x x0); cbn; [now rewrite Nat.add_0_r|reflexivity]. }
  all: f_equal; auto.
  all: match goal with IH : forall _ _ _, _ |- _ => apply (IH (binder :: inside)) end.
Qed.

Lemma encode_term_open :
  (forall a inside b x k,
   edit_tm (open_term_code x) (length inside) k (encode_tm (inside ++ b :: nil) a) =
   edit_tm (term_substitution b (a_Var_f x)) (length inside) k (encode_tm inside a)) /\
  (forall a inside b x k,
   edit_brs (open_term_code x) (length inside) k (encode_brs (inside ++ b :: nil) a) =
   edit_brs (term_substitution b (a_Var_f x)) (length inside) k (encode_brs inside a)) /\
  (forall a inside b x k,
   edit_co (open_term_code x) (length inside) k (encode_co (inside ++ b :: nil) a) =
   edit_co (term_substitution b (a_Var_f x)) (length inside) k (encode_co inside a)) /\
  (forall a inside b x k,
   edit_constraint (open_term_code x) (length inside) k (encode_constraint (inside ++ b :: nil) a) =
   edit_constraint (term_substitution b (a_Var_f x)) (length inside) k (encode_constraint inside a)).
Proof.
  apply syntax_ind; intros; cbn -[Nat.eqb]; try reflexivity.
  { assert (Hneq : S (n+n) <> length inside + length inside) by lia.
    now rewrite (proj2 (Nat.eqb_neq _ _) Hneq). }
  { destruct (binder_index x inside) as [n|] eqn:Hindex.
    - rewrite (binder_index_some_app _ _ _ _ Hindex).
      cbn -[Nat.eqb]. apply binder_index_lt in Hindex.
      now rewrite (proj2 (Nat.eqb_neq (n+n) (length inside + length inside)) ltac:(lia)).
    - rewrite binder_index_none_app by assumption.
      cbn -[Nat.eqb].
      destruct (Atom.eq_dec x b) as [<-|]; cbn -[Nat.eqb].
      + now rewrite Nat.add_0_r, Nat.eqb_refl.
      + reflexivity. }
  all: f_equal; auto.
  all: match goal with IH : forall _ _ _ _, _ |- _ => apply (IH (binder :: inside)) end.
Qed.

Lemma encode_instantiate_var : forall b e x,
  encode_tm nil (instantiate_tm b e (a_Var_f x)) =
  edit_tm (open_term_code x) 0 0 (encode_tm (b :: nil) e).
Proof.
  intros. rewrite encode_simple_inst_tm by apply safe_var. symmetry.
  exact ((proj1 encode_term_open) e nil b x 0).
Qed.

Lemma encode_instantiate_co_var : forall b e x,
  encode_co nil (instantiate_co b e (a_Var_f x)) =
  edit_co (open_term_code x) 0 0 (encode_co (b :: nil) e).
Proof.
  intros. rewrite encode_simple_inst_co by apply safe_var. symmetry.
  exact ((proj1 (proj2 (proj2 encode_term_open))) e nil b x 0).
Qed.

Fixpoint support_tm  (e:tm) {struct e} : atoms := match e with
 | a_Star => empty
 | a_Dangling p0 => empty
 | a_Var_f p0 => singleton p0
 | a_Abs p0 p1 binder p2 => add binder (union (union empty (support_tm p1)) (support_tm p2))
 | a_UAbs p0 binder p1 => add binder (union empty (support_tm p1))
 | a_App p0 p1 p2 => (union (union empty (support_tm p0)) (support_tm p2))
 | a_Fam p0 => empty
 | a_Const p0 => empty
 | a_Pi p0 p1 binder p2 => add binder (union (union empty (support_tm p1)) (support_tm p2))
 | a_Conv p0 p1 => (union (union empty (support_tm p0)) (support_co p1))
 | a_CPi p0 p1 => (union (union empty (support_constraint p0)) (support_tm p1))
 | a_CAbs p0 p1 => (union (union empty (support_constraint p0)) (support_tm p1))
 | a_UCAbs p0 => (union empty (support_tm p0))
 | a_CApp p0 p1 => (union (union empty (support_tm p0)) (support_co p1))
 | a_Bullet => empty
 | a_DataCon p0 => empty
 | a_Case p0 p1 => (union (union empty (support_tm p0)) (support_brs p1))
 end
with support_brs  (e:brs) {struct e} : atoms := match e with
 | br_None => empty
 | br_One p0 p1 p2 => (union (union empty (support_tm p1)) (support_brs p2))
 end
with support_co  (e:co) {struct e} : atoms := match e with
 | g_Triv => empty
 | g_Var_b p0 => empty
 | g_Var_f p0 => singleton p0
 | g_Beta p0 p1 => (union (union empty (support_tm p0)) (support_tm p1))
 | g_Refl p0 => (union empty (support_tm p0))
 | g_Refl2 p0 p1 p2 => (union (union (union empty (support_tm p0)) (support_tm p1)) (support_co p2))
 | g_Sym p0 => (union empty (support_co p0))
 | g_Trans p0 p1 => (union (union empty (support_co p0)) (support_co p1))
 | g_PiCong p0 p1 binder p2 => add binder (union (union empty (support_co p1)) (support_co p2))
 | g_AbsCong p0 p1 binder p2 => add binder (union (union empty (support_co p1)) (support_co p2))
 | g_AppCong p0 p1 p2 => (union (union empty (support_co p0)) (support_co p2))
 | g_PiFst p0 => (union empty (support_co p0))
 | g_CPiFst p0 => (union empty (support_co p0))
 | g_IsoSnd p0 => (union empty (support_co p0))
 | g_PiSnd p0 p1 => (union (union empty (support_co p0)) (support_co p1))
 | g_CPiCong p0 p1 => (union (union empty (support_co p0)) (support_co p1))
 | g_CAbsCong p0 p1 p2 => (union (union (union empty (support_co p0)) (support_co p1)) (support_co p2))
 | g_CAppCong p0 p1 p2 => (union (union (union empty (support_co p0)) (support_co p1)) (support_co p2))
 | g_CPiSnd p0 p1 p2 => (union (union (union empty (support_co p0)) (support_co p1)) (support_co p2))
 | g_Cast p0 p1 => (union (union empty (support_co p0)) (support_co p1))
 | g_EqCong p0 p1 p2 => (union (union (union empty (support_co p0)) (support_tm p1)) (support_co p2))
 | g_IsoConv p0 p1 p2 => (union (union (union empty (support_constraint p0)) (support_constraint p1)) (support_co p2))
 | g_Eta p0 => (union empty (support_tm p0))
 | g_Left p0 p1 => (union (union empty (support_co p0)) (support_co p1))
 | g_Right p0 p1 => (union (union empty (support_co p0)) (support_co p1))
 end
with support_constraint  (e:constraint) {struct e} : atoms := match e with
 | Eq p0 p1 p2 => (union (union (union empty (support_tm p0)) (support_tm p1)) (support_tm p2))
 end.

Definition no_term_name (x : atom) : syntax_check :=
  {| check_tm_slot := fun _ _ _ => True;
     check_tm_free := fun _ _ y => x <> y;
     check_co_slot := fun _ _ _ => True;
     check_co_free := fun _ _ _ => True |}.

Definition no_co_name (x : atom) : syntax_check :=
  {| check_tm_slot := fun _ _ _ => True;
     check_tm_free := fun _ _ _ => True;
     check_co_slot := fun _ _ _ => True;
     check_co_free := fun _ _ y => x <> y |}.

Lemma fresh_encoded_names :
  (forall e sc x d k, x `notin` support_tm e ->
    check_tm (no_term_name x) d k (encode_tm sc e) /\ check_tm (no_co_name x) d k (encode_tm sc e)) /\
  (forall e sc x d k, x `notin` support_brs e ->
    check_brs (no_term_name x) d k (encode_brs sc e) /\ check_brs (no_co_name x) d k (encode_brs sc e)) /\
  (forall e sc x d k, x `notin` support_co e ->
    check_co (no_term_name x) d k (encode_co sc e) /\ check_co (no_co_name x) d k (encode_co sc e)) /\
  (forall e sc x d k, x `notin` support_constraint e ->
    check_constraint (no_term_name x) d k (encode_constraint sc e) /\ check_constraint (no_co_name x) d k (encode_constraint sc e)).
Proof.
  apply syntax_ind; intros; cbn in *; try solve [tauto].
  { destruct (binder_index x sc); cbn; split; auto; try fsetdec. }
  all: try solve [split; [exact I|fsetdec]].
  all: repeat split;
    match goal with
    | IH : forall sc x d k, _ -> ?F (no_term_name x) d k (?E sc ?e) /\
                                ?F (no_co_name x) d k (?E sc ?e)
      |- ?F (?P ?x) ?d ?k (?E ?sc ?e) =>
      first [apply (proj1 (IH sc x d k ltac:(fsetdec)))
            | apply (proj2 (IH sc x d k ltac:(fsetdec)))]
    end.
Qed.

Lemma index_none_iff : forall x sc,
  binder_index x sc = None <-> ~ In x sc.
Proof.
  intros x sc. split; [|apply binder_index_outside].
  induction sc as [|y sc IH]; cbn; auto.
  destruct (Atom.eq_dec x y) as [<-|Hneq]; [discriminate|].
  destruct (binder_index x sc); cbn; try discriminate.
  intuition.
Qed.

Lemma encoded_fv :
  (forall e sc x d k, check_tm (no_term_name x) d k (encode_tm sc e) <->
    x `notin` fv_tm_tm_tm e \/ In x sc) /\
  (forall e sc x d k, check_brs (no_term_name x) d k (encode_brs sc e) <->
    x `notin` fv_tm_tm_brs e \/ In x sc) /\
  (forall e sc x d k, check_co (no_term_name x) d k (encode_co sc e) <->
    x `notin` fv_tm_tm_co e \/ In x sc) /\
  (forall e sc x d k, check_constraint (no_term_name x) d k (encode_constraint sc e) <->
    x `notin` fv_tm_tm_constraint e \/ In x sc).
Proof.
  apply syntax_ind; intros; cbn in *; try solve [split; intros; [left; fsetdec|exact I]].
  { destruct (binder_index x sc) eqn:Hix; cbn.
    - split; intros; [|exact I]. destruct (Atom.eq_dec x x0) as [<-|]; [right|left; fsetdec].
      now apply binder_index_some_in in Hix.
    - apply index_none_iff in Hix.
      split; intros; [left; fsetdec|].
      intro Heq; subst. destruct H as [H|H]; [fsetdec|contradiction]. }
  all: repeat match goal with
    | IH : forall _ _ _ _, _ <-> _ |- _ =>
      progress (rewrite IH || rewrite (IH (binder :: sc)))
    end.
  all: cbn in *; try tauto;
    try match goal with |- context [remove ?b _] =>
      destruct (Atom.eq_dec b x) as [<-|]; (split; intuition fsetdec)
    end.
  all: split; intuition fsetdec.
Qed.

Lemma rho_alpha : forall rho x a b,
  alpha_tm a b -> RhoCheck rho x a -> RhoCheck rho x b.
Proof.
  intros rho x a b H Hcheck. destruct Hcheck; [now constructor|].
  constructor. apply alpha_tm_encode in H.
  pose proof ((proj1 encoded_fv) A nil x 0 0) as Ha.
  pose proof ((proj1 encoded_fv) b nil x 0 0) as Hb.
  cbn [In] in *. rewrite H in Ha. tauto.
Qed.

Record free_replacement := {
  term_image : atom -> tm;
  co_image : atom -> co;
}.

Definition variable_edit (f : free_replacement) : binder_edit :=
  {| edit_tm_slot := fun _ _ => a_Dangling;
     edit_tm_free := fun _ _ => term_image f;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => co_image f |}.

Definition safe_images (f : free_replacement) :=
  (forall x, check_tm scoped_check 0 0 (term_image f x)) /\
  (forall c, check_co scoped_check 0 0 (co_image f c)).

Definition fresh_term_image f y :=
  term_image f y = a_Var_f y /\
  (forall x, x <> y -> check_tm (no_term_name y) 0 0 (term_image f x)) /\
  (forall x, check_co (no_term_name y) 0 0 (co_image f x)).

Definition fresh_co_image f y :=
  co_image f y = g_Var_f y /\
  (forall x, check_tm (no_co_name y) 0 0 (term_image f x)) /\
  (forall x, x <> y -> check_co (no_co_name y) 0 0 (co_image f x)).

Lemma nonoccurrence_depth :
  (forall e d k x, check_tm (no_term_name x) 0 0 e -> check_tm (no_term_name x) d k e) /\
  (forall e d k x, check_co (no_term_name x) 0 0 e -> check_co (no_term_name x) d k e) /\
  (forall e d k x, check_tm (no_co_name x) 0 0 e -> check_tm (no_co_name x) d k e) /\
  (forall e d k x, check_co (no_co_name x) 0 0 e -> check_co (no_co_name x) d k e).
Proof.
  assert (HT : forall d k x, pointwise_check (no_term_name x) (shift_check (no_term_name x) d k)).
  { repeat split; cbn; auto. }
  assert (HC : forall d k x, pointwise_check (no_co_name x) (shift_check (no_co_name x) d k)).
  { repeat split; cbn; auto. }
  repeat split; intros;
    first [apply (proj1 ((proj1 check_shift) _ _ 0 0 d k));
           eapply (proj1 check_monotonic); [apply HT || apply HC | assumption]
          |apply (proj1 ((proj1 (proj2 (proj2 check_shift))) _ _ 0 0 d k));
           eapply (proj1 (proj2 (proj2 check_monotonic))); [apply HT || apply HC | assumption] ].
Qed.

Definition depth_edits :=
  (forall a f d k, check_tm scoped_check 0 0 a ->
    (forall dd dk, pointwise_check scoped_check (edit_equal_on (shift_edit f dd dk) keep_slots)) ->
    edit_tm f d k a = a) /\
  (forall a f d k, check_co scoped_check 0 0 a ->
    (forall dd dk, pointwise_check scoped_check (edit_equal_on (shift_edit f dd dk) keep_slots)) ->
    edit_co f d k a = a).

Lemma edit_on_closed : depth_edits.
Proof.
  unfold depth_edits; split; intros.
  - rewrite <- ((proj1 edit_shift) _ _ 0 0 d k). rewrite <- ((proj1 edit_identity) a 0 0) at 2.
    apply (proj1 edit_congr); eapply (proj1 check_monotonic); [apply H0|exact H].
  - rewrite <- ((proj1 (proj2 (proj2 edit_shift))) _ _ 0 0 d k).
    rewrite <- ((proj1 (proj2 (proj2 edit_identity))) a 0 0) at 2.
    apply (proj1 (proj2 (proj2 edit_congr))); eapply (proj1 (proj2 (proj2 check_monotonic)));
      [apply H0|exact H].
Qed.

Lemma open_term_closed : forall x dd dk,
  pointwise_check scoped_check (edit_equal_on (shift_edit (open_term_code x) dd dk) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.eqb]; repeat split; intros.
  destruct H as [_ Hn].
  destruct (n =? (d + dd + (d + dd))) eqn:Htest; [|reflexivity].
  apply Nat.eqb_eq in Htest. rewrite Htest, div2_double in Hn. lia.
Qed.

Lemma open_co_closed : forall g dd dk,
  pointwise_check scoped_check (edit_equal_on (shift_edit (open_scoped_co_code g) dd dk) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.compare]; repeat split; intros.
  rewrite (proj2 (Nat.compare_lt_iff n (k+dk)) ltac:(lia)). reflexivity.
Qed.

Lemma commute_term_opening : forall f x,
  safe_images f -> term_image f x = a_Var_f x ->
  pointwise_check check_all (edit_equal_on
    (compose_edit (open_term_code x) (variable_edit f))
    (compose_edit (variable_edit f) (open_term_code x))).
Proof.
  intros f x [HT HC] Hx. unfold pointwise_check; cbn -[Nat.eqb]; repeat split; intros.
  - destruct (n =? (d+d)); now cbn; rewrite ?Hx.
  - now apply (proj1 edit_on_closed); [apply HT|apply open_term_closed].
  - now apply (proj2 edit_on_closed); [apply HC|apply open_term_closed].
Qed.

Lemma commute_co_opening : forall f x,
  safe_images f -> co_image f x = g_Var_f x ->
  pointwise_check check_all (edit_equal_on
    (compose_edit (open_scoped_co_code (g_Var_f x)) (variable_edit f))
    (compose_edit (variable_edit f) (open_scoped_co_code (g_Var_f x)))).
Proof.
  intros f x [HT HC] Hx. unfold pointwise_check; cbn -[Nat.compare]; repeat split; intros.
  - now apply (proj1 edit_on_closed); [apply HT|apply open_co_closed].
  - destruct (Nat.compare n k); now cbn; rewrite ?Hx.
  - now apply (proj2 edit_on_closed); [apply HC|apply open_co_closed].
Qed.

Lemma close_term_opening : forall x,
  pointwise_check (no_term_name x)
    (edit_equal_on (compose_edit (close_term_code x) (open_term_code x)) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.eqb]; repeat split; intros.
  - destruct (n =? (d+d)) eqn:Hn; cbn; auto.
    apply Nat.eqb_eq in Hn. destruct (Atom.eq_dec x x); congruence.
  - destruct (Atom.eq_dec x0 x); congruence.
Qed.

Lemma close_co_opening : forall x,
  pointwise_check (no_co_name x)
    (edit_equal_on (compose_edit (close_co_code x) (open_scoped_co_code (g_Var_f x))) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.compare Nat.ltb]; repeat split; intros.
  - destruct (Nat.compare n k) eqn:Hcmp; cbn -[Nat.ltb].
    + apply Nat.compare_eq in Hcmp. destruct (Atom.eq_dec x x); congruence.
    + apply Nat.compare_lt_iff in Hcmp. now rewrite (proj2 (Nat.ltb_lt n k) Hcmp).
    + apply Nat.compare_gt_iff in Hcmp.
      rewrite (proj2 (Nat.ltb_ge (Nat.pred n) k) ltac:(lia)). f_equal. lia.
  - destruct (Atom.eq_dec x0 x); congruence.
Qed.

Lemma term_image_keeps_fresh : forall f x,
  fresh_term_image f x ->
  pointwise_check (no_term_name x) (check_preimage (no_term_name x) (variable_edit f)).
Proof.
  intros f x [Hx [HT HC]]. unfold pointwise_check; cbn; repeat split; intros;
    first [apply (proj1 nonoccurrence_depth), HT; congruence
          |apply (proj1 (proj2 nonoccurrence_depth)), HC].
Qed.

Lemma co_image_keeps_fresh : forall f x,
  fresh_co_image f x ->
  pointwise_check (no_co_name x) (check_preimage (no_co_name x) (variable_edit f)).
Proof.
  intros f x [Hx [HT HC]]. unfold pointwise_check; cbn; repeat split; intros;
    first [apply (proj1 (proj2 (proj2 nonoccurrence_depth))), HT
          |apply (proj2 (proj2 (proj2 nonoccurrence_depth))), HC; congruence].
Qed.

Ltac commute_edits local :=
  first
  [ rewrite !(proj1 edit_compose); apply (proj1 edit_congr); eapply (proj1 check_monotonic);
      [apply local; assumption|apply (proj1 all_checks)]
  | rewrite !(proj1 (proj2 (proj2 edit_compose))); apply (proj1 (proj2 (proj2 edit_congr)));
      eapply (proj1 (proj2 (proj2 check_monotonic))); [apply local; assumption|apply (proj1 (proj2 (proj2 all_checks)))] ].

Lemma open_term_commutes_tm : forall f x a d k,
  safe_images f -> term_image f x = a_Var_f x ->
  edit_tm (open_term_code x) d k (edit_tm (variable_edit f) d k a) =
  edit_tm (variable_edit f) d k (edit_tm (open_term_code x) d k a).
Proof. intros; commute_edits commute_term_opening. Qed.

Lemma open_term_commutes_co : forall f x a d k,
  safe_images f -> term_image f x = a_Var_f x ->
  edit_co (open_term_code x) d k (edit_co (variable_edit f) d k a) =
  edit_co (variable_edit f) d k (edit_co (open_term_code x) d k a).
Proof. intros; commute_edits commute_term_opening. Qed.

Lemma open_co_commutes_tm : forall f x a d k,
  safe_images f -> co_image f x = g_Var_f x ->
  edit_tm (open_scoped_co_code (g_Var_f x)) d k (edit_tm (variable_edit f) d k a) =
  edit_tm (variable_edit f) d k (edit_tm (open_scoped_co_code (g_Var_f x)) d k a).
Proof. intros; commute_edits commute_co_opening. Qed.

Lemma open_co_commutes_co : forall f x a d k,
  safe_images f -> co_image f x = g_Var_f x ->
  edit_co (open_scoped_co_code (g_Var_f x)) d k (edit_co (variable_edit f) d k a) =
  edit_co (variable_edit f) d k (edit_co (open_scoped_co_code (g_Var_f x)) d k a).
Proof. intros; commute_edits commute_co_opening. Qed.

Ltac close_reopened local :=
  first
  [ rewrite (proj1 edit_compose); etransitivity; [|apply (proj1 edit_identity)];
    apply (proj1 edit_congr); eapply (proj1 check_monotonic); [apply local|assumption]
  | rewrite (proj1 (proj2 (proj2 edit_compose))); etransitivity;
      [|apply (proj1 (proj2 (proj2 edit_identity)))];
    apply (proj1 (proj2 (proj2 edit_congr)));
    eapply (proj1 (proj2 (proj2 check_monotonic))); [apply local|assumption] ].

Lemma close_term_open_tm : forall x a d k, check_tm (no_term_name x) d k a ->
  edit_tm (close_term_code x) d k (edit_tm (open_term_code x) d k a) = a.
Proof. intros; close_reopened close_term_opening. Qed.
Lemma close_term_open_co : forall x a d k, check_co (no_term_name x) d k a ->
  edit_co (close_term_code x) d k (edit_co (open_term_code x) d k a) = a.
Proof. intros; close_reopened close_term_opening. Qed.
Lemma close_co_open_tm : forall x a d k, check_tm (no_co_name x) d k a ->
  edit_tm (close_co_code x) d k (edit_tm (open_scoped_co_code (g_Var_f x)) d k a) = a.
Proof. intros; close_reopened close_co_opening. Qed.
Lemma close_co_open_co : forall x a d k, check_co (no_co_name x) d k a ->
  edit_co (close_co_code x) d k (edit_co (open_scoped_co_code (g_Var_f x)) d k a) = a.
Proof. intros; close_reopened close_co_opening. Qed.

Lemma edit_independent_depth :
  (forall e f d k d' k', edit_tm (variable_edit f) d k e = edit_tm (variable_edit f) d' k' e) /\
  (forall e f d k d' k', edit_brs (variable_edit f) d k e = edit_brs (variable_edit f) d' k' e) /\
  (forall e f d k d' k', edit_co (variable_edit f) d k e = edit_co (variable_edit f) d' k' e) /\
  (forall e f d k d' k', edit_constraint (variable_edit f) d k e = edit_constraint (variable_edit f) d' k' e).
Proof. apply syntax_ind; intros; cbn; try reflexivity; f_equal; auto. Qed.

Definition open_term_with (arg : tm) : binder_edit :=
  {| edit_tm_slot := fun d _ n => if Nat.eqb n (d+d) then arg else a_Dangling n;
     edit_tm_free := fun _ _ => a_Var_f;
     edit_co_slot := fun _ _ => g_Var_b;
     edit_co_free := fun _ _ => g_Var_f |}.

Lemma encode_term_open_with :
  (forall a inside b u k,
   edit_tm (open_term_with u) (length inside) k (encode_tm (inside ++ b :: nil) a) =
   edit_tm (term_substitution b u) (length inside) k (encode_tm inside a)) /\
  (forall a inside b u k,
   edit_brs (open_term_with u) (length inside) k (encode_brs (inside ++ b :: nil) a) =
   edit_brs (term_substitution b u) (length inside) k (encode_brs inside a)) /\
  (forall a inside b u k,
   edit_co (open_term_with u) (length inside) k (encode_co (inside ++ b :: nil) a) =
   edit_co (term_substitution b u) (length inside) k (encode_co inside a)) /\
  (forall a inside b u k,
   edit_constraint (open_term_with u) (length inside) k (encode_constraint (inside ++ b :: nil) a) =
   edit_constraint (term_substitution b u) (length inside) k (encode_constraint inside a)).
Proof.
  apply syntax_ind; intros; cbn -[Nat.eqb]; try reflexivity.
  { assert (Hneq : S (n+n) <> length inside + length inside) by lia.
    now rewrite (proj2 (Nat.eqb_neq _ _) Hneq). }
  { destruct (binder_index x inside) as [n|] eqn:Hindex.
    - rewrite (binder_index_some_app _ _ _ _ Hindex).
      cbn -[Nat.eqb]. apply binder_index_lt in Hindex.
      now rewrite (proj2 (Nat.eqb_neq (n+n) (length inside + length inside)) ltac:(lia)).
    - rewrite binder_index_none_app by assumption.
      cbn -[Nat.eqb].
      destruct (Atom.eq_dec x b) as [<-|]; cbn -[Nat.eqb].
      + now rewrite Nat.add_0_r, Nat.eqb_refl.
      + reflexivity. }
  all: f_equal; auto.
  all: match goal with IH : forall _ _ _ _, _ |- _ => apply (IH (binder :: inside)) end.
Qed.

Lemma encode_inst_tm_with : forall b e u, safe_tm u ->
  encode_tm nil (instantiate_tm b e u) =
  edit_tm (open_term_with (encode_tm nil u)) 0 0 (encode_tm (b :: nil) e).
Proof.
  intros; rewrite encode_simple_inst_tm by assumption. symmetry.
  exact ((proj1 encode_term_open_with) e nil b (encode_tm nil u) 0).
Qed.

Lemma encode_inst_co_with : forall b e u, safe_tm u ->
  encode_co nil (instantiate_co b e u) =
  edit_co (open_term_with (encode_tm nil u)) 0 0 (encode_co (b :: nil) e).
Proof.
  intros; rewrite encode_simple_inst_co by assumption. symmetry.
  exact ((proj1 (proj2 (proj2 encode_term_open_with))) e nil b (encode_tm nil u) 0).
Qed.

Lemma open_term_with_closed : forall a dd dk,
  pointwise_check scoped_check
    (edit_equal_on (shift_edit (open_term_with a) dd dk) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.eqb]; repeat split; intros.
  destruct H as [_ Hn].
  destruct (n =? (d + dd + (d + dd))) eqn:Htest; [|reflexivity].
  apply Nat.eqb_eq in Htest. rewrite Htest, div2_double in Hn. lia.
Qed.

Lemma commute_term_with : forall f u,
  safe_images f ->
  pointwise_check check_all (edit_equal_on
    (compose_edit (open_term_with (edit_tm (variable_edit f) 0 0 u)) (variable_edit f))
    (compose_edit (variable_edit f) (open_term_with u))).
Proof.
  intros f u [HT HC]. unfold pointwise_check; cbn -[Nat.eqb]; repeat split; intros.
  - destruct (n =? (d+d)); cbn; auto. apply (proj1 edit_independent_depth).
  - now apply (proj1 edit_on_closed); [apply HT|apply open_term_with_closed].
  - now apply (proj2 edit_on_closed); [apply HC|apply open_term_with_closed].
Qed.

Lemma commute_co_with : forall f g,
  safe_images f ->
  pointwise_check check_all (edit_equal_on
    (compose_edit (open_scoped_co_code (edit_co (variable_edit f) 0 0 g)) (variable_edit f))
    (compose_edit (variable_edit f) (open_scoped_co_code g))).
Proof.
  intros f g [HT HC]. unfold pointwise_check; cbn -[Nat.compare]; repeat split; intros.
  - now apply (proj1 edit_on_closed); [apply HT|apply open_co_closed].
  - destruct (Nat.compare n k); cbn; auto. apply (proj1 (proj2 (proj2 edit_independent_depth))).
  - now apply (proj2 edit_on_closed); [apply HC|apply open_co_closed].
Qed.

Lemma open_term_with_tm : forall f u e,
  safe_images f ->
  edit_tm (open_term_with (edit_tm (variable_edit f) 0 0 u)) 0 0 (edit_tm (variable_edit f) 0 0 e) =
  edit_tm (variable_edit f) 0 0 (edit_tm (open_term_with u) 0 0 e).
Proof. intros; commute_edits commute_term_with. Qed.

Lemma open_term_with_co : forall f u e,
  safe_images f ->
  edit_co (open_term_with (edit_tm (variable_edit f) 0 0 u)) 0 0 (edit_co (variable_edit f) 0 0 e) =
  edit_co (variable_edit f) 0 0 (edit_co (open_term_with u) 0 0 e).
Proof. intros; commute_edits commute_term_with. Qed.

Lemma open_co_with_tm : forall f g e,
  safe_images f ->
  edit_tm (open_scoped_co_code (edit_co (variable_edit f) 0 0 g)) 0 0 (edit_tm (variable_edit f) 0 0 e) =
  edit_tm (variable_edit f) 0 0 (edit_tm (open_scoped_co_code g) 0 0 e).
Proof. intros; commute_edits commute_co_with. Qed.

Lemma open_co_with_co : forall f g e,
  safe_images f ->
  edit_co (open_scoped_co_code (edit_co (variable_edit f) 0 0 g)) 0 0 (edit_co (variable_edit f) 0 0 e) =
  edit_co (variable_edit f) 0 0 (edit_co (open_scoped_co_code g) 0 0 e).
Proof. intros; commute_edits commute_co_with. Qed.

Record syntax_map := {
  map_term : tm -> tm;
  map_coercion : co -> co;
  map_images : free_replacement;
  map_reserved : atoms;
  map_term_code : forall e, encode_tm nil (map_term e) =
    edit_tm (variable_edit map_images) 0 0 (encode_tm nil e);
  map_coercion_code : forall e, encode_co nil (map_coercion e) =
    edit_co (variable_edit map_images) 0 0 (encode_co nil e);
  map_scoped_images : safe_images map_images;
  map_fresh_term : forall x, x `notin` map_reserved -> fresh_term_image map_images x;
  map_fresh_co : forall x, x `notin` map_reserved -> fresh_co_image map_images x;
}.

Definition map_constraint f phi :=
  match phi with Eq a b A => Eq (map_term f a) (map_term f b) (map_term f A) end.

Lemma map_constraint_code : forall f e, encode_constraint nil (map_constraint f e) =
    edit_constraint (variable_edit (map_images f)) 0 0 (encode_constraint nil e).
Proof. intros f [a b A]; cbn. now rewrite !map_term_code. Qed.

Lemma map_term_alpha : forall f a b, alpha_tm a b -> alpha_tm (map_term f a) (map_term f b).
Proof. intros f a b. rewrite !alpha_tm_encode, !map_term_code. congruence. Qed.
Lemma map_coercion_alpha : forall f a b, alpha_co a b -> alpha_co (map_coercion f a) (map_coercion f b).
Proof. intros f a b. rewrite !alpha_co_encode, !map_coercion_code. congruence. Qed.
Lemma map_constraint_alpha : forall f a b,
  alpha_constraint a b -> alpha_constraint (map_constraint f a) (map_constraint f b).
Proof. intros f a b. rewrite !alpha_constraint_encode, !map_constraint_code. congruence. Qed.

Lemma safe_image_edit : forall f, safe_images f ->
  pointwise_check scoped_check (check_preimage scoped_check (variable_edit f)).
Proof.
  intros f [Ht Hc]. unfold pointwise_check; cbn; intuition.
  - now apply (proj1 lift_scope), Ht.
  - now apply (proj1 (proj2 (proj2 lift_scope))), Hc.
Qed.

Lemma map_safe_term : forall f a, safe_tm a -> safe_tm (map_term f a).
Proof.
  intros f a. rewrite !safe_arg_encode_tm, map_term_code, (proj1 checked_edit).
  eapply (proj1 check_monotonic). apply safe_image_edit, map_scoped_images.
Qed.

Lemma map_safe_coercion : forall f a, safe_co a -> safe_co (map_coercion f a).
Proof.
  intros f a. rewrite !safe_arg_encode_co, map_coercion_code, (proj1 (proj2 (proj2 checked_edit))).
  eapply (proj1 (proj2 (proj2 check_monotonic))). apply safe_image_edit, map_scoped_images.
Qed.

Definition map_term_body f binder a x :=
  map_term f (instantiate_tm binder a (a_Var_f x)).
Definition map_coercion_tm_body f binder a x :=
  map_coercion f (instantiate_co binder a (a_Var_f x)).
Definition map_cobody f a x :=
  edit_tm (close_co_code x) 0 0 (map_term f (open_tm_wrt_co a (g_Var_f x))).
Definition map_coercion_co_body f a x :=
  edit_co (close_co_code x) 0 0 (map_coercion f (open_co_wrt_co a (g_Var_f x))).

Lemma map_term_body_code : forall f b a x,
  x `notin` map_reserved f ->
  x `notin` support_tm a ->
  encode_tm (x :: nil) (map_term_body f b a x) =
  edit_tm (variable_edit (map_images f)) 0 0 (encode_tm (b :: nil) a).
Proof.
  intros f b a x Hf Ha. unfold map_term_body.
  pose proof ((proj1 encode_term_close) (map_term f (instantiate_tm b a (a_Var_f x))) nil x 0) as Hclose.
  cbn [app length] in Hclose. rewrite Hclose, map_term_code, encode_instantiate_var.
  rewrite <- open_term_commutes_tm by (apply map_scoped_images || apply (proj1 (map_fresh_term f x Hf))).
  apply close_term_open_tm. rewrite (proj1 checked_edit).
  eapply (proj1 check_monotonic).
  - now apply term_image_keeps_fresh, map_fresh_term.
  - apply ((proj1 ((proj1 fresh_encoded_names) a (b::nil) x 0 0 Ha))).
Qed.

Lemma map_coercion_tm_body_code : forall f b a x,
  x `notin` map_reserved f ->
  x `notin` support_co a ->
  encode_co (x :: nil) (map_coercion_tm_body f b a x) =
  edit_co (variable_edit (map_images f)) 0 0 (encode_co (b :: nil) a).
Proof.
  intros f b a x Hf Ha. unfold map_coercion_tm_body.
  pose proof ((proj1 (proj2 (proj2 encode_term_close))) (map_coercion f (instantiate_co b a (a_Var_f x))) nil x 0) as Hclose.
  cbn [app length] in Hclose. rewrite Hclose, map_coercion_code, encode_instantiate_co_var.
  rewrite <- open_term_commutes_co by (apply map_scoped_images || apply (proj1 (map_fresh_term f x Hf))).
  apply close_term_open_co. rewrite (proj1 (proj2 (proj2 checked_edit))).
  eapply (proj1 (proj2 (proj2 check_monotonic))).
  - now apply term_image_keeps_fresh, map_fresh_term.
  - apply (proj1 ((proj1 (proj2 (proj2 fresh_encoded_names))) a (b::nil) x 0 0 Ha)).
Qed.

Lemma map_cobody_code : forall f a x,
  x `notin` map_reserved f ->
  x `notin` support_tm a ->
  encode_tm nil (map_cobody f a x) =
  edit_tm (variable_edit (map_images f)) 0 0 (encode_tm nil a).
Proof.
  intros f a x Hf Ha; unfold map_cobody.
  rewrite (proj1 commute_encode_close_co), map_term_code, encode_simple_open_tm by apply safe_cov.
  change (encode_co nil (g_Var_f x)) with (g_Var_f x).
  rewrite <- open_co_commutes_tm by (apply map_scoped_images || apply (proj1 (map_fresh_co f x Hf))).
  apply close_co_open_tm. rewrite (proj1 checked_edit).
  eapply (proj1 check_monotonic).
  - now apply co_image_keeps_fresh, map_fresh_co.
  - apply (proj2 ((proj1 fresh_encoded_names) a nil x 0 0 Ha)).
Qed.

Lemma map_coercion_co_body_code : forall f a x,
  x `notin` map_reserved f ->
  x `notin` support_co a ->
  encode_co nil (map_coercion_co_body f a x) =
  edit_co (variable_edit (map_images f)) 0 0 (encode_co nil a).
Proof.
  intros f a x Hf Ha; unfold map_coercion_co_body.
  rewrite (proj1 (proj2 (proj2 commute_encode_close_co))), map_coercion_code, encode_simple_open_co by apply safe_cov.
  change (encode_co nil (g_Var_f x)) with (g_Var_f x).
  rewrite <- open_co_commutes_co by (apply map_scoped_images || apply (proj1 (map_fresh_co f x Hf))).
  apply close_co_open_co. rewrite (proj1 (proj2 (proj2 checked_edit))).
  eapply (proj1 (proj2 (proj2 check_monotonic))).
  - now apply co_image_keeps_fresh, map_fresh_co.
  - apply (proj2 ((proj1 (proj2 (proj2 fresh_encoded_names))) a nil x 0 0 Ha)).
Qed.

Lemma map_instantiate_tm : forall f b a u x,
  safe_tm u -> x `notin` map_reserved f -> x `notin` support_tm a ->
  alpha_tm (map_term f (instantiate_tm b a u))
    (instantiate_tm x (map_term_body f b a x) (map_term f u)).
Proof.
  intros. apply alpha_tm_encode.
  rewrite map_term_code, !encode_inst_tm_with by eauto using map_safe_term.
  rewrite map_term_body_code by assumption. rewrite map_term_code.
  symmetry. apply open_term_with_tm, map_scoped_images.
Qed.

Lemma map_open_tm : forall f a g x,
  safe_co g -> x `notin` map_reserved f -> x `notin` support_tm a ->
  alpha_tm (map_term f (open_tm_wrt_co a g))
    (open_tm_wrt_co (map_cobody f a x) (map_coercion f g)).
Proof.
  intros. apply alpha_tm_encode.
  rewrite map_term_code, !encode_simple_open_tm by eauto using map_safe_coercion.
  rewrite map_cobody_code by assumption. rewrite map_coercion_code.
  symmetry. apply open_co_with_tm, map_scoped_images.
Qed.

Lemma alpha_context_refl : forall (G : context), alpha_context G G.
Proof.
  induction G as [|[x [A|p]] G IH]; constructor; auto;
    split; cbn; try reflexivity;
    (apply alpha_tm_encode || apply alpha_constraint_encode); reflexivity.
Qed.

Lemma alpha_context_sym : forall G H, alpha_context G H -> alpha_context H G.
Proof.
  intros G H Ha. induction Ha as [|[x s] [y t] G H [Heq Hs] Ha IH].
  - constructor.
  - constructor; [|assumption]. cbn in *. split; [congruence|now apply alpha_sort_sym].
Qed.

Lemma alpha_context_dom : forall G H, alpha_context G H -> dom G = dom H.
Proof.
  intros G H Halpha.
  induction Halpha as [|[x s] [y t] G H [Heq _] Halpha IH]; cbn in *.
  - reflexivity.
  - now rewrite Heq, IH.
Qed.

Ltac alpha_reflexivity :=
  first [apply alpha_context_refl | unfold alpha_tm, alpha_constraint, alpha_co; reflexivity].

Lemma alpha_tm_trans : forall a b c, alpha_tm a b -> alpha_tm b c -> alpha_tm a c.
Proof. intros a b c; rewrite !alpha_tm_encode; congruence. Qed.

Lemma alpha_sort_refl : forall s, alpha_sort s s.
Proof. destruct s; cbn; alpha_reflexivity. Qed.

Lemma alpha_sort_trans : forall a b c,
  alpha_sort a b -> alpha_sort b c -> alpha_sort a c.
Proof.
  destruct a, b, c; cbn; try contradiction;
    rewrite !alpha_tm_encode || rewrite !alpha_constraint_encode; congruence.
Qed.

Lemma alpha_eq_components : forall a b A a' b' A',
  alpha_constraint (Eq a b A) (Eq a' b' A') ->
  alpha_tm a a' /\ alpha_tm b b' /\ alpha_tm A A'.
Proof.
  intros. rewrite alpha_constraint_encode in H. cbn in H.
  injection H; intros; repeat split; apply alpha_tm_encode; assumption.
Qed.

Lemma alpha_context_binds : forall G H,
  alpha_context G H ->
  forall x s, binds x s G -> exists t, binds x t H /\ alpha_sort s t.
Proof.
  intros G H Halpha.
  induction Halpha as [|[x s] [y t] G H [Heq Hsort] Halpha IH];
    intros z u Hbind; cbn in *; try contradiction.
  subst y. destruct Hbind as [Hbind | Hbind].
  - inversion Hbind; subst. exists t. now split; [left|].
  - destruct (IH _ _ Hbind) as [t' [Hbind' Hsort']].
    exists t'. now split; [right|].
Qed.

Definition includes_context (G H : context) :=
  forall x s, binds x s G -> exists t, binds x t H /\ alpha_sort s t.

Lemma includes_context_through_alpha : forall G H K,
  alpha_context G H -> includes_context G K -> includes_context H K.
Proof.
  unfold includes_context. intros G H K Hctx Hinc x t Hbind.
  apply alpha_context_sym in Hctx.
  destruct (alpha_context_binds _ _ Hctx _ _ Hbind) as [s [Hs Halpha]].
  destruct (Hinc _ _ Hs) as [u [Hu Halpha']].
  exists u. split; eauto using alpha_sort_trans.
Qed.

Lemma includes_context_cons : forall G H s x,
  includes_context G H -> includes_context ((x,s)::G) ((x,s)::H).
Proof.
  intros G H s x Hinc y t Hbind.
  cbn in Hbind. destruct Hbind as [Hhead|Htail].
  - inversion Hhead; subst. exists t. split; [now left | apply alpha_sort_refl].
  - destruct (Hinc _ _ Htail) as [t' [Hbind Halpha]].
    exists t'. split; [now right|assumption].
Qed.

Lemma includes_context_tail : forall x s G, includes_context G ((x,s)::G).
Proof.
  intros x s G z t Hbind. exists t. split; [now right|apply alpha_sort_refl].
Qed.

Local Hint Resolve An_PropCong An_CPiFst An_IsoSym An_IsoConv
  An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_AppCong
  An_PiFst An_PiSnd An_CAppCong An_CPiSnd An_Cast An_IsoSnd binds_In
  : ann_avail.

Ltac avail_binder :=
  match goal with
  | H : forall z, z `notin` ?L -> forall D', _ -> _, K : forall c, _ -> _ -> _
    |- forall z, z `notin` union ?L ?D -> _ =>
      intros z Hz;
      apply (H z ltac:(fsetdec)); intros c Hc Hdom;
      apply K; [exact Hc|]; cbn in Hdom;
      assert (c <> z) by (intro; subst; fsetdec); fsetdec
  end.

Lemma ann_available_dom :
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 ->
    forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') ->
    AnnIso G D' g phi1 phi2) /\
  (forall G D g a b, AnnDefEq G D g a b ->
    forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') ->
    AnnDefEq G D' g a b).
Proof.
  let P := constr:(fun (G : context) D (D' : atoms) =>
    forall c : atom, c `in` D -> c `in` dom G -> c `in` D') in
  destruct (ann_ind
    (fun _ _ _ => True)
    (fun _ _ _ _ => True)
    (fun G D g phi1 phi2 _ => forall D', P G D D' -> AnnIso G D' g phi1 phi2)
    (fun G D g a b _ => forall D', P G D D' -> AnnDefEq G D' g a b)
    (fun _ _ => True))
    as [_ [_ [Hiso [Hdeq _]]]];
    try (split; assumption); intros; try exact I;
    try solve [eauto 4 with ann_avail].
  - eapply AnnIso_alpha; eauto.
    eapply H; intros; eapply H0; eauto.
    erewrite alpha_context_dom; eauto.
  - eapply An_PiCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    avail_binder.
  - eapply An_AbsCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    avail_binder.
  - eapply An_CPiCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    intros c Hfresh. apply (H0 c ltac:(fsetdec)).
    intros x Hin Hdom. apply H4; auto. cbn in Hdom.
    assert (x <> c) by (intro; subst; fsetdec). fsetdec.
  - eapply An_CAbsCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    intros c Hfresh. apply (H0 c ltac:(fsetdec)).
    intros x Hin Hdom. apply H5; auto. cbn in Hdom.
    assert (x <> c) by (intro; subst; fsetdec). fsetdec.
  - eapply AnnDefEq_alpha; eauto.
    eapply H; intros; eapply H0; eauto.
    erewrite alpha_context_dom; eauto.
Qed.

Lemma ann_defeq_at_dom : forall G D g a b,
  AnnDefEq G D g a b -> AnnDefEq G (dom G) g a b.
Proof.
  intros. apply (proj2 ann_available_dom _ _ _ _ _ H). auto.
Qed.

Lemma ann_type_outer_classifiers : forall G a A,
  AnnTyping G a A ->
  match a with
  | a_Pi _ V _ _ => AnnTyping G V a_Star
  | a_CPi phi _ | a_CAbs phi _ => AnnPropWff G phi
  | _ => True
  end.
Proof.
  intros G a A H. induction H; cbn; auto.
  destruct v1; try exact I;
    apply alpha_tm_encode in H0;
    destruct w1; cbn in H0; try discriminate;
    cbn in IHAnnTyping; try (injection H0; intros).
  - eapply AnnTyping_alpha; [eassumption|apply alpha_tm_encode; eassumption|alpha_reflexivity|eassumption].
  - eapply AnnPropWff_alpha; [eassumption|apply alpha_constraint_encode; eassumption|eassumption].
  - eapply AnnPropWff_alpha; [eassumption|apply alpha_constraint_encode; eassumption|eassumption].
Qed.

Lemma ann_pi_domain : forall G r A x B T,
  AnnTyping G (a_Pi r A x B) T -> AnnTyping G A a_Star.
Proof. intros. exact (ann_type_outer_classifiers _ _ _ H). Qed.

Lemma ann_cpi_domain : forall G phi B T,
  AnnTyping G (a_CPi phi B) T -> AnnPropWff G phi.
Proof. intros. exact (ann_type_outer_classifiers _ _ _ H). Qed.

Lemma ann_cabs_domain : forall G phi B T,
  AnnTyping G (a_CAbs phi B) T -> AnnPropWff G phi.
Proof. intros. exact (ann_type_outer_classifiers _ _ _ H). Qed.

Local Hint Resolve An_Wff An_Star An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam
  An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Refl An_EraseEq An_Sym An_Trans An_Beta
  An_AppCong An_PiFst An_PiSnd An_CAppCong An_CPiSnd An_Cast An_IsoSnd
  ann_defeq_at_dom ann_pi_domain ann_cpi_domain ann_cabs_domain : ann_weak.

Ltac transfer_alpha :=
  eauto 4 using includes_context_through_alpha, alpha_context_refl;
  try alpha_reflexivity.

Ltac transfer_binder :=
  match goal with
  | H : forall z, z `notin` ?L -> forall C, AnnCtx C -> includes_context _ C -> _
     |- forall z, z `notin` union ?L (dom ?J) -> _ =>
    intros z Hz;
    apply (H z ltac:(fsetdec));
    [ eapply An_ConsTm || eapply An_ConsCo;
      [ assumption | solve [eauto 3 with ann_weak] | fsetdec ]
    | now apply includes_context_cons ]
  end.

Lemma ann_weaken :
  (forall G phi, AnnPropWff G phi ->
    forall H, AnnCtx H -> includes_context G H -> AnnPropWff H phi) /\
  (forall G a A, AnnTyping G a A ->
    forall H, AnnCtx H -> includes_context G H -> AnnTyping H a A) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 ->
    forall H, AnnCtx H -> includes_context G H -> AnnIso H D g phi1 phi2) /\
  (forall G D g a b, AnnDefEq G D g a b ->
    forall H, AnnCtx H -> includes_context G H -> AnnDefEq H D g a b).
Proof.
  destruct (ann_ind
    (fun G phi _ => forall H, AnnCtx H -> includes_context G H -> AnnPropWff H phi)
    (fun G a A _ => forall H, AnnCtx H -> includes_context G H -> AnnTyping H a A)
    (fun G D g phi1 phi2 _ => forall H, AnnCtx H -> includes_context G H -> AnnIso H D g phi1 phi2)
    (fun G D g a b _ => forall H, AnnCtx H -> includes_context G H -> AnnDefEq H D g a b)
    (fun _ _ => True))
    as [HW [HT [HI [HE _]]]];
    try (repeat split; assumption); intros; try exact I.
  all: repeat match goal with
       | IH : forall H, AnnCtx H -> includes_context ?G H -> _,
         Hctx : AnnCtx ?H, Hinc : includes_context ?G ?H |- _ =>
           specialize (IH H Hctx Hinc)
       end.
  all: try solve [eauto 5 with ann_weak].
  - eapply AnnPropWff_alpha; transfer_alpha.
  - destruct (H2 _ _ b) as [[B|phi] [Hbind Halpha]]; try contradiction.
    eapply AnnTyping_alpha with (w2 := B); [apply alpha_context_refl | alpha_reflexivity | exact Halpha |].
    now apply An_Var.
  - eapply An_Pi with (L := union L (dom H1)); try assumption.
    transfer_binder.
  - eapply An_Abs with (L := union L (dom H1)); try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    transfer_binder.
  - eapply An_CPi with (L := union L (dom H1)); try assumption.
    transfer_binder.
  - eapply An_CAbs with (L := union L (dom H1)); try assumption.
    transfer_binder.
  - eapply AnnTyping_alpha; transfer_alpha.
  - eapply AnnIso_alpha; transfer_alpha.
  - destruct (H2 _ _ b0) as [[T|[a' b' A']] [Hbind Halpha]]; try contradiction.
    destruct (alpha_eq_components _ _ _ _ _ _ Halpha) as [Ha [Hb _]].
    eapply AnnDefEq_alpha with (w0 := H0) (w2 := g_Var_f c) (w3 := a') (w4 := b');
      try eassumption; try alpha_reflexivity.
    eapply An_Assn; eauto.
  - eapply An_PiCong with (L := union L (dom H4));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    transfer_binder.
  - eapply An_AbsCong with (L := union L (dom H4));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    transfer_binder.
  - eapply An_CPiCong with (L := union L (dom H4));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    transfer_binder.
  - eapply An_CAbsCong with (L := union L (dom H5));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    transfer_binder. now apply ann_defeq_at_dom with (D := dom G).
  - eapply AnnDefEq_alpha; transfer_alpha.
Qed.

Lemma map_fresh_variable : forall f x, x `notin` map_reserved f ->
  alpha_tm (map_term f (a_Var_f x)) (a_Var_f x).
Proof.
  intros. apply alpha_tm_encode. rewrite map_term_code.
  exact (proj1 (map_fresh_term f x H)).
Qed.
Lemma map_fresh_covariable : forall f x, x `notin` map_reserved f ->
  alpha_co (map_coercion f (g_Var_f x)) (g_Var_f x).
Proof.
  intros. apply alpha_co_encode. rewrite map_coercion_code.
  exact (proj1 (map_fresh_co f x H)).
Qed.

Lemma open_co_alpha_co : forall a b g h,
  alpha_co a b -> alpha_co g h ->
  alpha_co (open_co_wrt_co a g) (open_co_wrt_co b h).
Proof. intros a b g h. rewrite !alpha_co_encode, !encode_open_co_co. congruence. Qed.

Lemma instantiate_alpha_co : forall binder a b u v,
  alpha_co a b -> alpha_tm u v ->
  alpha_co (instantiate_co binder a u) (instantiate_co binder b v).
Proof. intros binder a b u v. rewrite !alpha_co_encode, !alpha_tm_encode, !encode_instantiate_co. congruence. Qed.

Lemma alpha_co_trans : forall a b c, alpha_co a b -> alpha_co b c -> alpha_co a c.
Proof. intros a b c. rewrite !alpha_co_encode. congruence. Qed.

Lemma map_instantiate_co : forall f b a u x,
  safe_tm u -> x `notin` map_reserved f -> x `notin` support_co a ->
  alpha_co (map_coercion f (instantiate_co b a u))
    (instantiate_co x (map_coercion_tm_body f b a x) (map_term f u)).
Proof.
  intros. apply alpha_co_encode.
  rewrite map_coercion_code, !encode_inst_co_with by eauto using map_safe_term.
  rewrite map_coercion_tm_body_code by assumption. rewrite map_term_code.
  symmetry. apply open_term_with_co, map_scoped_images.
Qed.

Lemma map_open_co : forall f a g x,
  safe_co g -> x `notin` map_reserved f -> x `notin` support_co a ->
  alpha_co (map_coercion f (open_co_wrt_co a g))
    (open_co_wrt_co (map_coercion_co_body f a x) (map_coercion f g)).
Proof.
  intros. apply alpha_co_encode.
  rewrite map_coercion_code, !encode_simple_open_co by eauto using map_safe_coercion.
  rewrite map_coercion_co_body_code by assumption. rewrite map_coercion_code.
  symmetry. apply open_co_with_co, map_scoped_images.
Qed.

Lemma map_open_var_tm : forall f b a x y,
  x `notin` map_reserved f -> x `notin` support_tm a -> y `notin` map_reserved f ->
  alpha_tm (instantiate_tm x (map_term_body f b a x) (a_Var_f y))
    (map_term f (instantiate_tm b a (a_Var_f y))).
Proof.
  intros.
  eapply alpha_tm_trans with (b := instantiate_tm x (map_term_body f b a x) (map_term f (a_Var_f y))).
  - apply instantiate_alpha; [alpha_reflexivity|]. now apply alpha_tm_sym, map_fresh_variable.
  - apply alpha_tm_sym. now apply map_instantiate_tm; auto using safe_var.
Qed.

Lemma map_open_var_co : forall f b a x y,
  x `notin` map_reserved f -> x `notin` support_co a -> y `notin` map_reserved f ->
  alpha_co (instantiate_co x (map_coercion_tm_body f b a x) (a_Var_f y))
    (map_coercion f (instantiate_co b a (a_Var_f y))).
Proof.
  intros.
  eapply alpha_co_trans with (b := instantiate_co x (map_coercion_tm_body f b a x) (map_term f (a_Var_f y))).
  - apply instantiate_alpha_co; [alpha_reflexivity|]. now apply alpha_tm_sym, map_fresh_variable.
  - apply alpha_co_sym. now apply map_instantiate_co; auto using safe_var.
Qed.

Lemma map_open_cov_tm : forall f a x y,
  x `notin` map_reserved f -> x `notin` support_tm a -> y `notin` map_reserved f ->
  alpha_tm (open_tm_wrt_co (map_cobody f a x) (g_Var_f y))
    (map_term f (open_tm_wrt_co a (g_Var_f y))).
Proof.
  intros.
  eapply alpha_tm_trans with (b := open_tm_wrt_co (map_cobody f a x) (map_coercion f (g_Var_f y))).
  - apply open_co_alpha; [alpha_reflexivity|]. now apply alpha_co_sym, map_fresh_covariable.
  - apply alpha_tm_sym. now apply map_open_tm; auto using safe_cov.
Qed.

Lemma map_open_cov_co : forall f a x y,
  x `notin` map_reserved f -> x `notin` support_co a -> y `notin` map_reserved f ->
  alpha_co (open_co_wrt_co (map_coercion_co_body f a x) (g_Var_f y))
    (map_coercion f (open_co_wrt_co a (g_Var_f y))).
Proof.
  intros.
  eapply alpha_co_trans with (b := open_co_wrt_co (map_coercion_co_body f a x) (map_coercion f (g_Var_f y))).
  - apply open_co_alpha_co; [alpha_reflexivity|]. now apply alpha_co_sym, map_fresh_covariable.
  - apply alpha_co_sym. now apply map_open_co; auto using safe_cov.
Qed.

Ltac map_code :=
  first [apply alpha_tm_encode | apply alpha_co_encode | apply alpha_constraint_encode];
  rewrite ?map_term_code, ?map_coercion_code, ?map_constraint_code;
  cbn [encode_tm encode_co encode_constraint edit_tm edit_co edit_constraint];
  rewrite ?map_term_code, ?map_coercion_code, ?map_constraint_code;
  rewrite ?map_term_body_code, ?map_coercion_tm_body_code,
    ?map_cobody_code, ?map_coercion_co_body_code by (assumption || fsetdec);
  repeat match goal with
  | |- context [edit_tm (variable_edit ?f) ?d ?k ?a] =>
      first [constr_eq d 0; constr_eq k 0; fail 1 |
             rewrite ((proj1 edit_independent_depth) a f d k 0 0)]
  | |- context [edit_co (variable_edit ?f) ?d ?k ?a] =>
      first [constr_eq d 0; constr_eq k 0; fail 1 |
             rewrite ((proj1 (proj2 (proj2 edit_independent_depth))) a f d k 0 0)]
  end;
  reflexivity.

Lemma map_pi_shape : forall f rho A x B z,
  z `notin` map_reserved f -> z `notin` support_tm B ->
  alpha_tm (map_term f (a_Pi rho A x B))
    (a_Pi rho (map_term f A) z (map_term_body f x B z)).
Proof. intros; map_code. Qed.

Lemma map_cpi_shape : forall f phi B z,
  z `notin` map_reserved f -> z `notin` support_tm B ->
  alpha_tm (map_term f (a_CPi phi B))
    (a_CPi (map_constraint f phi) (map_cobody f B z)).
Proof. intros; map_code. Qed.

Definition erased_image (f : free_replacement) : free_replacement :=
  {| term_image := fun x => erase_tm (term_image f x);
     co_image := fun _ => g_Triv |}.

Lemma erased_variable_edit : forall f,
  erased_edit (variable_edit f) (variable_edit (erased_image f)).
Proof. intros. repeat split; reflexivity. Qed.

Lemma map_erase_code : forall f a,
  encode_tm nil (erase_tm (map_term f a)) =
  edit_tm (variable_edit (erased_image (map_images f))) 0 0 (encode_tm nil (erase_tm a)).
Proof.
  intros. rewrite !(proj1 encode_erase), map_term_code.
  apply (proj1 erase_edit), erased_variable_edit.
Qed.

Lemma map_erase_alpha : forall f a b,
  alpha_tm (erase_tm a) (erase_tm b) ->
  alpha_tm (erase_tm (map_term f a)) (erase_tm (map_term f b)).
Proof. intros f a b. rewrite !alpha_tm_encode, !map_erase_code. congruence. Qed.

Lemma erase_preserves_nonoccurrence :
  (forall a x d k, check_tm (no_term_name x) d k a -> check_tm (no_term_name x) d k (erase_tm a)) /\
  (forall a x d k, check_brs (no_term_name x) d k a -> check_brs (no_term_name x) d k (erase_brs a)) /\
  (forall a x d k, check_constraint (no_term_name x) d k a -> check_constraint (no_term_name x) d k (erase_constraint a)).
Proof.
  destruct (syntax_ind
    (fun a => forall x d k, check_tm (no_term_name x) d k a -> check_tm (no_term_name x) d k (erase_tm a))
    (fun a => forall x d k, check_brs (no_term_name x) d k a -> check_brs (no_term_name x) d k (erase_brs a))
    (fun _ => True)
    (fun a => forall x d k, check_constraint (no_term_name x) d k a -> check_constraint (no_term_name x) d k (erase_constraint a)))
    as [Ht [Hb [_ Hp]]]; try (repeat split; assumption); intros; cbn in *; auto;
    try destruct rho; cbn; intuition eauto.
Qed.

Lemma map_rho : forall f rho x a,
  x `notin` map_reserved f ->
  RhoCheck rho x (erase_tm a) ->
  RhoCheck rho x (erase_tm (map_term f a)).
Proof.
  intros f rho x a Hx H. inversion H; subst; [now constructor|].
  constructor.
  pose proof ((proj1 encoded_fv) (erase_tm (map_term f a)) nil x 0 0) as Hres.
  cbn [In] in Hres.
  assert (Hcheck : check_tm (no_term_name x) 0 0 (encode_tm nil (erase_tm (map_term f a)))).
  { rewrite map_erase_code, (proj1 checked_edit).
    eapply (proj1 check_monotonic).
    - apply term_image_keeps_fresh. destruct (map_fresh_term f x Hx) as [Hfix [Ht Hc]].
      split; [cbn; now rewrite Hfix|].
      split; cbn; [intros; apply (proj1 erase_preserves_nonoccurrence), Ht; assumption|intros; exact I].
    - apply ((proj2 ((proj1 encoded_fv) (erase_tm a) nil x 0 0))). now left. }
  tauto.
Qed.

Record maps_context (f : syntax_map) (G H : context) : Prop := {
  mapped_context_valid : AnnCtx H;
  mapped_context_tm : forall x A, binds x (Tm A) G ->
    AnnTyping H (map_term f (a_Var_f x)) (map_term f A);
  mapped_context_co : forall c a b A, binds c (Co (Eq a b A)) G ->
    AnnDefEq H (dom H) (map_coercion f (g_Var_f c)) (map_term f a) (map_term f b)
}.

Definition maps_available f G H D E :=
  forall c a b A, binds c (Co (Eq a b A)) G -> c `in` D ->
    AnnDefEq H E (map_coercion f (g_Var_f c)) (map_term f a) (map_term f b).

Lemma maps_full : forall f G H,
  maps_context f G H -> maps_available f G H (dom G) (dom H).
Proof. intros f G H M c a b A Hbind _. exact (mapped_context_co _ _ _ M _ _ _ _ Hbind). Qed.

Lemma maps_context_alpha : forall f G J H,
  alpha_context G J -> maps_context f G H -> maps_context f J H.
Proof.
  intros f G J H Halpha [Hctx Htm Hco].
  apply alpha_context_sym in Halpha.
  constructor; [assumption| |].
  - intros x A Hbind. destruct (alpha_context_binds _ _ Halpha _ _ Hbind) as [[B|p] [Hb Hsort]];
      try contradiction.
    eapply AnnTyping_alpha.
    + apply alpha_context_refl.
    + alpha_reflexivity.
    + apply map_term_alpha. exact Hsort.
    + now apply Htm.
  - intros c a b A Hbind. destruct (alpha_context_binds _ _ Halpha _ _ Hbind) as [[B|[a' b' B]] [Hb Hsort]];
      try contradiction.
    destruct (alpha_eq_components _ _ _ _ _ _ Hsort) as [Ha [Hab _]].
    apply AnnDefEq_alpha with (w0 := H) (w2 := map_coercion f (g_Var_f c))
      (w3 := map_term f a') (w4 := map_term f b');
      try (solve [alpha_reflexivity | now apply map_term_alpha]).
    eapply Hco. exact Hb.
Qed.

Lemma maps_available_alpha : forall f G J H D E,
  alpha_context G J -> maps_available f G H D E -> maps_available f J H D E.
Proof.
  intros f G J H D E Halpha Hav c a b A Hbind Hin.
  apply alpha_context_sym in Halpha.
  destruct (alpha_context_binds _ _ Halpha _ _ Hbind) as [[B|[a' b' B]] [Hb Hsort]];
    try contradiction.
  destruct (alpha_eq_components _ _ _ _ _ _ Hsort) as [Ha [Hab _]].
  apply AnnDefEq_alpha with (w0 := H) (w2 := map_coercion f (g_Var_f c))
    (w3 := map_term f a') (w4 := map_term f b');
    try (solve [alpha_reflexivity | now apply map_term_alpha]).
  eapply Hav; eassumption.
Qed.

Lemma maps_context_tm_cons : forall f G H x A,
  maps_context f G H ->
  x `notin` map_reserved f ->
  x `notin` dom H ->
  AnnTyping H (map_term f A) a_Star ->
  maps_context f ((x,Tm A)::G) ((x,Tm (map_term f A))::H).
Proof.
  intros f G H x A [Hctx Htm Hco] Hfresh Hdom Htype.
  assert (Hnew : AnnCtx ((x,Tm (map_term f A))::H)) by now apply An_ConsTm.
  constructor; [exact Hnew| |].
  - intros y B [Hhead|Htail].
    + inversion Hhead; subst.
      eapply AnnTyping_alpha; [apply alpha_context_refl|now apply map_fresh_variable|alpha_reflexivity|].
      apply An_Var; [assumption|now left].
    + eapply (proj1 (proj2 ann_weaken)); [now apply Htm|assumption|apply includes_context_tail].
  - intros c a b B [Hhead|Htail]; [discriminate|].
    apply ann_defeq_at_dom with (D := dom H).
    eapply (proj2 (proj2 (proj2 ann_weaken)));
      [eapply Hco; exact Htail|assumption|apply includes_context_tail].
Qed.

Lemma maps_context_co_cons : forall f G H x p,
  maps_context f G H ->
  x `notin` map_reserved f ->
  x `notin` dom H ->
  AnnPropWff H (map_constraint f p) ->
  maps_context f ((x,Co p)::G) ((x,Co (map_constraint f p))::H).
Proof.
  intros f G H x p [Hctx Htm Hco] Hfresh Hdom Htype.
  assert (Hnew : AnnCtx ((x,Co (map_constraint f p))::H)) by now apply An_ConsCo.
  constructor; [exact Hnew| |].
  - intros y B [Hhead|Htail]; [discriminate|].
    eapply (proj1 (proj2 ann_weaken)); [now apply Htm|assumption|apply includes_context_tail].
  - intros c a b B [Hhead|Htail].
    + inversion Hhead; subst.
      eapply AnnDefEq_alpha; [apply alpha_context_refl|now apply map_fresh_covariable|alpha_reflexivity|alpha_reflexivity|].
      eapply An_Assn; [exact Hnew|now left|cbn; fsetdec].
    + apply ann_defeq_at_dom with (D := dom H).
      eapply (proj2 (proj2 (proj2 ann_weaken)));
        [eapply Hco; exact Htail|assumption|apply includes_context_tail].
Qed.

Lemma maps_available_cons : forall f G H D E s t x,
  maps_available f G H D E ->
  x `notin` D ->
  AnnCtx ((x,t)::H) ->
  maps_available f ((x,s)::G) ((x,t)::H) D E.
Proof.
  intros f G H D E s t x Hav Hx Hctx c a b A [Hhead|Htail] Hin.
  - inversion Hhead; subst. contradiction.
  - eapply (proj2 (proj2 (proj2 ann_weaken)));
      [eapply Hav; eassumption|assumption|apply includes_context_tail].
Qed.

Definition map_beta_valid f :=
  forall a b, safe_tm a -> safe_tm b -> Beta (erase_tm a) (erase_tm b) ->
    Beta (erase_tm (map_term f a)) (erase_tm (map_term f b)).

Definition map_signature_valid f :=
  forall F a A, binds F (Ax a A) an_toplevel -> alpha_tm (map_term f A) A.

Ltac map_weak_alpha :=
  first [apply alpha_context_refl | now apply map_term_alpha | now apply map_coercion_alpha
    | now apply map_constraint_alpha | alpha_reflexivity].

Ltac map_typing_alpha :=
  eapply AnnTyping_alpha; [apply alpha_context_refl| | | ].
Ltac map_equality_alpha :=
  eapply AnnDefEq_alpha; [apply alpha_context_refl| | | | ].
Ltac map_iso_alpha :=
  eapply AnnIso_alpha; [apply alpha_context_refl| | | ].

Ltac annotation_scoped :=
  first [assumption | apply safe_var | apply safe_cov |
    match goal with
    | H : AnnTyping ?G ?a ?A |- safe_tm ?t =>
      pose proof ((proj1 (proj2 ann_scopes)) G a A H); tauto
    | H : AnnDefEq ?G ?D ?g ?a ?b |- safe_co ?g =>
      pose proof ((proj1 (proj2 (proj2 (proj2 ann_scopes)))) G D g a b H); tauto
    end].

Lemma ann_scope_typing : forall G a A, AnnTyping G a A -> safe_tm a /\ safe_tm A.
Proof.
  intros. pose proof (proj1 (proj2 ann_scopes) _ _ _ H). tauto.
Qed.

Lemma map_star_type : forall f H a,
  AnnTyping H (map_term f a) (map_term f a_Star) -> AnnTyping H (map_term f a) a_Star.
Proof.
  intros; eapply AnnTyping_alpha with (w2 := map_term f a_Star);
    [apply alpha_context_refl|alpha_reflexivity|apply alpha_tm_sym; map_code|eassumption].
Qed.

Lemma map_var_open_typing : forall f H b1 b2 t A x y,
  x `notin` map_reserved f -> y `notin` map_reserved f ->
  x `notin` support_tm t -> x `notin` support_tm A ->
  AnnTyping H (map_term f (instantiate_tm b1 t (a_Var_f y)))
    (map_term f (instantiate_tm b2 A (a_Var_f y))) ->
  AnnTyping H (instantiate_tm x (map_term_body f b1 t x) (a_Var_f y))
    (instantiate_tm x (map_term_body f b2 A x) (a_Var_f y)).
Proof.
  intros; map_typing_alpha;
    [apply map_open_var_tm; eassumption|apply map_open_var_tm; eassumption|eassumption].
Qed.

Lemma map_cov_open_typing : forall f H t A x y,
  x `notin` map_reserved f -> y `notin` map_reserved f ->
  x `notin` support_tm t -> x `notin` support_tm A ->
  AnnTyping H (map_term f (open_tm_wrt_co t (g_Var_f y)))
    (map_term f (open_tm_wrt_co A (g_Var_f y))) ->
  AnnTyping H (open_tm_wrt_co (map_cobody f t x) (g_Var_f y))
    (open_tm_wrt_co (map_cobody f A x) (g_Var_f y)).
Proof.
  intros; map_typing_alpha;
    [apply map_open_cov_tm; eassumption|apply map_open_cov_tm; eassumption|eassumption].
Qed.

Lemma binder_open_alpha : forall b1 b2 a1 a2 x,
  encode_tm (b1 :: nil) a1 = encode_tm (b2 :: nil) a2 ->
  alpha_tm (instantiate_tm b1 a1 (a_Var_f x)) (instantiate_tm b2 a2 (a_Var_f x)).
Proof. intros. apply alpha_tm_encode. now rewrite !encode_instantiate_var, H. Qed.

Lemma ann_pi_inv : forall G r A x B T,
  AnnTyping G (a_Pi r A x B) T ->
  alpha_tm T a_Star /\ AnnTyping G A a_Star /\
  exists L, forall y, y `notin` L ->
    AnnTyping ((y,Tm A)::G) (instantiate_tm x B (a_Var_f y)) a_Star.
Proof.
  intros G r A x B T H.
  remember (a_Pi r A x B) as M in H.
  revert r A x B HeqM.
  induction H; intros r A0 key B0 Heq; try discriminate.
  - injection Heq as <- <- <- <-. split; [alpha_reflexivity|].
    split; [assumption|eauto].
  - subst v1. apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate.
    injection H0 as Hr HA HB. subst.
    destruct (IHAnnTyping _ _ _ _ eq_refl) as [HT [Hdom [L Hbody]]].
    split; [eauto using alpha_tm_trans|].
    split.
    + eapply AnnTyping_alpha; [exact H|apply alpha_tm_encode; exact HA|alpha_reflexivity|exact Hdom].
    + exists L. intros y Hy.
      apply AnnTyping_alpha with
        (w0 := (y,Tm w1_1)::w0)
        (w1 := instantiate_tm binder w1_2 (a_Var_f y)) (w2 := a_Star).
      * constructor; [|assumption]. split; cbn; [reflexivity|]. now apply alpha_tm_encode.
      * now apply binder_open_alpha.
      * alpha_reflexivity.
      * now apply Hbody.
Qed.

Lemma ann_cpi_inv : forall G phi B T,
  AnnTyping G (a_CPi phi B) T ->
  alpha_tm T a_Star /\ AnnPropWff G phi /\
  exists L, forall c, c `notin` L ->
    AnnTyping ((c,Co phi)::G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  intros G phi B T H.
  remember (a_CPi phi B) as M in H.
  revert phi B HeqM.
  induction H; intros phi0 B0 Heq; try discriminate.
  - injection Heq as <- <-. split; [alpha_reflexivity|].
    split; [assumption|eauto].
  - subst v1. apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate.
    injection H0 as HP HB.
    destruct (IHAnnTyping _ _ eq_refl) as [HT [Hdom [L Hbody]]].
    split; [eauto using alpha_tm_trans|].
    split.
    + eapply AnnPropWff_alpha; [exact H|apply alpha_constraint_encode; exact HP|exact Hdom].
    + exists L. intros c Hc.
      apply AnnTyping_alpha with
        (w0 := (c,Co phi)::w0)
        (w1 := open_tm_wrt_co w1 (g_Var_f c)) (w2 := a_Star).
      * constructor; [|assumption]. split; cbn; [reflexivity|]. now apply alpha_constraint_encode.
      * apply open_co_alpha; [now apply alpha_tm_encode|alpha_reflexivity].
      * alpha_reflexivity.
      * now apply Hbody.
Qed.

Lemma ann_app_inv : forall G b r a T,
  AnnTyping G (a_App b r a) T ->
  exists x A B, AnnTyping G b (a_Pi r A x B) /\ AnnTyping G a A /\
    alpha_tm T (instantiate_tm x B a).
Proof.
  intros G b r a T H.
  remember (a_App b r a) as M in H.
  revert b r a HeqM.
  induction H; intros fn rel arg Heq; try discriminate.
  - injection Heq as <- <- <-.
    exists bn_B, A, B. repeat split; auto; alpha_reflexivity.
  - subst v1; apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate. injection H0 as Hb Hr Ha. subst.
    destruct (IHAnnTyping _ _ _ eq_refl) as [x [A [B [HT [HU HV]]]]].
    exists x, A, B. repeat split.
    + apply AnnTyping_alpha with (w0 := w0) (w1 := w1_1) (w2 := a_Pi rho A x B);
        [assumption|now apply alpha_tm_encode|alpha_reflexivity|assumption].
    + apply AnnTyping_alpha with (w0 := w0) (w1 := w1_2) (w2 := A);
        [assumption|now apply alpha_tm_encode|alpha_reflexivity|assumption].
    + eapply alpha_tm_trans; [exact H1 | eapply alpha_tm_trans; [exact HV|]].
      apply instantiate_alpha; [alpha_reflexivity|apply alpha_tm_sym, alpha_tm_encode; exact Ha].
Qed.

Lemma ann_capp_inv : forall G a g T,
  AnnTyping G (a_CApp a g) T ->
  exists a1 b1 A B,
    AnnTyping G a (a_CPi (Eq a1 b1 A) B) /\ AnnDefEq G (dom G) g a1 b1 /\
    alpha_tm T (open_tm_wrt_co B g).
Proof.
  intros G a g T H.
  remember (a_CApp a g) as M in H.
  revert a g HeqM.
  induction H; intros fn gc Heq; try discriminate.
  - injection Heq as <- <-.
    exists a, b, A1, B. repeat split; auto; alpha_reflexivity.
  - subst v1; apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate. injection H0 as Ha Hg.
    destruct (IHAnnTyping _ _ eq_refl) as [l [r [A [B [HT [HU HV]]]]]].
    exists l, r, A, B. repeat split.
    + apply AnnTyping_alpha with (w0 := w0) (w1 := w1) (w2 := a_CPi (Eq l r A) B);
        [assumption|now apply alpha_tm_encode|alpha_reflexivity|assumption].
    + rewrite (alpha_context_dom _ _ H).
      apply AnnDefEq_alpha with (w0 := w0) (w2 := g) (w3 := l) (w4 := r);
        [assumption|now apply alpha_co_encode|alpha_reflexivity|alpha_reflexivity|assumption].
    + eapply alpha_tm_trans; [exact H1 | eapply alpha_tm_trans; [exact HV|]].
      apply open_co_alpha; [alpha_reflexivity|apply alpha_co_sym, alpha_co_encode; exact Hg].
Qed.

Lemma erase_context_binding : forall (G : context) c t,
  binds c t G -> binds c (erase_sort t) (erase_context G).
Proof.
  induction G as [|[x s] G IH]; intros c t H; cbn in *; [contradiction|].
  destruct H as [H|H].
  - inversion H; subst. now left.
  - right. now apply IH.
Qed.

Lemma erase_context_dom : forall (G : context), dom (erase_context G) = dom G.
Proof.
  induction G as [|[x s] G IH]; [reflexivity|].
  change (add x (dom (erase_context G)) = add x (dom G)). now rewrite IH.
Qed.

Lemma erase_context_alpha : forall G H,
  alpha_context G H -> alpha_context (erase_context G) (erase_context H).
Proof.
  intros G H Halpha.
  induction Halpha as [|[x s] [y t] G H [Heq Hsort] Halpha IH].
  - constructor.
  - constructor; [|exact IH].
    split; cbn in *; [exact Heq|].
    destruct s, t; cbn in *; try contradiction;
      auto using erase_alpha_tm, erase_alpha_constraint.
Qed.

Lemma alpha_erase_binding_tm : forall (G H : context) x A,
  alpha_context (erase_context G) H ->
  binds x (Tm A) H ->
  exists A0, binds x (Tm A0) G /\ alpha_tm (erase_tm A0) A.
Proof.
  intros G H x A Hctx Hbind.
  apply alpha_context_sym in Hctx.
  destruct (alpha_context_binds _ _ Hctx _ _ Hbind) as [s [Hs Halpha]].
  apply alpha_sort_sym in Halpha.
  destruct s as [B|phi]; try contradiction.
  clear Hctx Hbind.
  induction G as [|[y s] G IH]; cbn in Hs; try contradiction.
  destruct Hs as [Hs|Hs].
  - destruct s as [A0|phi]; inversion Hs; subst. exists A0. now split; [left|].
  - apply IH in Hs. destruct Hs as [A0 [Hbind0 Ha]].
    exists A0. now split; [right|].
Qed.

Lemma annotate_variable : forall (G G0 : context) x A,
  binds x (Tm A) G -> alpha_context (erase_context G0) G -> AnnCtx G0 ->
  exists a0 A0, alpha_tm (erase_tm a0) (a_Var_f x) /\
    alpha_tm (erase_tm A0) A /\ AnnTyping G0 a0 A0.
Proof.
  intros G G0 x A Hbind Hctx Hvalid.
  destruct (alpha_erase_binding_tm G0 G x A Hctx Hbind) as [A0 [Hbind0 HA]].
  exists (a_Var_f x), A0. repeat split; auto using An_Var.
Qed.

Lemma ann_ctx_of_judgments :
  (forall G phi, AnnPropWff G phi -> AnnCtx G) /\
  (forall G a A, AnnTyping G a A -> AnnCtx G) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> AnnCtx G) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnCtx G).
Proof.
  destruct (ann_ind
    (fun G _ _ => AnnCtx G)
    (fun G _ _ _ => AnnCtx G)
    (fun G _ _ _ _ _ => AnnCtx G)
    (fun G _ _ _ _ _ => AnnCtx G)
    (fun G _ => AnnCtx G))
    as [HW [HT [HI [HE _]]]];
    try (repeat split; assumption);
    intros; eauto using AnnCtx_alpha, An_Empty, An_ConsTm, An_ConsCo.
Qed.

Lemma ann_binding_valid : forall G,
  AnnCtx G -> forall x s, binds x s G ->
  match s with Tm A => AnnTyping G A a_Star | Co phi => AnnPropWff G phi end.
Proof.
  intros G Hctx. induction Hctx; intros z s Hbind; cbn in Hbind.
  - contradiction.
  - destruct Hbind as [Hbind|Hbind].
    + inversion Hbind; subst. eapply (proj1 (proj2 ann_weaken)); eauto using An_ConsTm.
      apply includes_context_tail.
    + specialize (IHHctx _ _ Hbind).
      destruct s; [eapply (proj1 (proj2 ann_weaken)) | eapply (proj1 ann_weaken)];
        first [exact IHHctx | solve [eauto using An_ConsTm] | apply includes_context_tail].
  - destruct Hbind as [Hbind|Hbind].
    + inversion Hbind; subst. eapply (proj1 ann_weaken); eauto using An_ConsCo.
      apply includes_context_tail.
    + specialize (IHHctx _ _ Hbind).
      destruct s; [eapply (proj1 (proj2 ann_weaken)) | eapply (proj1 ann_weaken)];
        first [exact IHHctx | solve [eauto using An_ConsCo] | apply includes_context_tail].
  - destruct (alpha_context_binds _ _ H _ _ Hbind) as [t [Hbind' Halpha]].
    specialize (IHHctx _ _ Hbind').
    destruct s, t; cbn in *; try contradiction.
    + eapply AnnTyping_alpha; [exact H|exact Halpha|alpha_reflexivity|exact IHHctx].
    + eapply AnnPropWff_alpha; eauto.
Qed.

Lemma ann_wff_components : forall G a b A,
  AnnPropWff G (Eq a b A) ->
  AnnTyping G a A /\ exists B, AnnTyping G b B /\ alpha_tm (erase_tm A) (erase_tm B).
Proof.
  intros G a b A H.
  remember (Eq a b A) as phi eqn:Hphi in H.
  revert a b A Hphi.
  induction H; intros a0 b0 A0 Hphi.
  - injection Hphi as <- <- <-.
    split; [assumption|eauto].
  - destruct w1 as [a1 b1 A1]. subst v1.
    destruct (alpha_eq_components _ _ _ _ _ _ H0) as [Ha [Hb HA]].
    destruct (IHAnnPropWff _ _ _ eq_refl) as [Hleft [B [Hright HB]]].
    split.
    + eapply AnnTyping_alpha; eassumption.
    + exists B. split; [|].
      * eapply AnnTyping_alpha; [exact H|exact Hb|alpha_reflexivity|exact Hright].
      * apply erase_alpha_tm in HA. rewrite alpha_tm_encode in HA, HB. apply alpha_tm_encode. congruence.
Qed.

Lemma iso_symmetric : forall G D p q, Iso G D p q -> Iso G D q p.
Proof.
  intros G D p q H. induction H.
  - eapply E_PropCong; now apply E_Sym.
  - eapply E_IsoConv; auto using E_Sym.
  - apply E_CPiFst with (B1 := B2) (B2 := B1). now apply E_Sym.
  - eapply Iso_alpha; eassumption.
Qed.



Local Hint Resolve maps_full maps_context_alpha maps_available_alpha mapped_context_valid
  map_star_type map_erase_alpha : map_judgment.

Ltac specialize_mapped :=
  repeat match goal with
  | IH : forall H, maps_context ?f ?G H -> _, M : maps_context ?f ?G ?H |- _ =>
       specialize (IH H M)
  | IH : forall H E, maps_context ?f ?G H -> maps_available ?f ?G H ?D E -> _,
    M : maps_context ?f ?G ?H, N : maps_available ?f ?G ?H ?D ?E |- _ =>
       specialize (IH H E M N)
  | IH : forall H E, maps_context ?f ?G H -> maps_available ?f ?G H (dom ?G) E -> _,
    M : maps_context ?f ?G ?H |- _ =>
       specialize (IH H (dom H) M (maps_full _ _ _ M))
  end.

Ltac map_typing_shape :=
  match goal with
  | H : AnnTyping ?J (map_term ?f ?a) ?A |- AnnTyping ?J ?t ?A =>
    apply AnnTyping_alpha with (w0:=J) (w1:=map_term f a) (w2:=A);
    [alpha_reflexivity|apply alpha_tm_sym; map_code|alpha_reflexivity|exact H]
  end.

Ltac mapped_typing u v :=
  match goal with |- AnnTyping ?H _ _ =>
    apply AnnTyping_alpha with (w0:=H) (w1:=u) (w2:=v); [alpha_reflexivity| | | ]
  end.

Ltac mapped_equality p u v :=
  match goal with |- AnnDefEq ?H _ _ _ _ =>
    apply AnnDefEq_alpha with (w0:=H) (w2:=p) (w3:=u) (w4:=v); [alpha_reflexivity| | | | ]
  end.

Ltac mapped_iso p u v :=
  match goal with |- AnnIso ?H _ _ _ _ =>
    apply AnnIso_alpha with (w0:=H) (w2:=p) (w3:=u) (w4:=v); [alpha_reflexivity| | | | ]
  end.


Lemma map_cast_var : forall f x g,
  x `notin` map_reserved f ->
  alpha_tm (map_term f (a_Conv (a_Var_f x) (g_Sym g)))
    (a_Conv (a_Var_f x) (g_Sym (map_coercion f g))).
Proof.
  intros f x g Hx. apply alpha_tm_encode. rewrite map_term_code.
  cbn [encode_tm encode_co edit_tm edit_co binder_index variable_edit edit_tm_free edit_co_free].
  pose proof (proj1 (alpha_tm_encode _ _) (map_fresh_variable f x Hx)) as HF.
  rewrite map_term_code in HF.
  change (term_image (map_images f) x = a_Var_f x) in HF.
  now rewrite HF, map_coercion_code.
Qed.

Lemma map_cast_cov : forall f c g,
  c `notin` map_reserved f ->
  alpha_co (map_coercion f (g_Cast (g_Var_f c) (g_Sym g)))
    (g_Cast (g_Var_f c) (g_Sym (map_coercion f g))).
Proof.
  intros f c g Hc. apply alpha_co_encode. rewrite map_coercion_code.
  cbn [encode_tm encode_co edit_tm edit_co binder_index variable_edit edit_tm_free edit_co_free].
  pose proof (proj1 (alpha_co_encode _ _) (map_fresh_covariable f c Hc)) as HF.
  rewrite map_coercion_code in HF.
  change (co_image (map_images f) c = g_Var_f c) in HF.
  now rewrite HF, map_coercion_code.
Qed.

Lemma map_cast_open_tm : forall f x z k g B,
  z `notin` map_reserved f -> x `notin` map_reserved f ->
  z `notin` support_tm B -> safe_co g ->
  alpha_tm (map_term f (instantiate_tm k B (a_Conv (a_Var_f x) (g_Sym g))))
    (instantiate_tm z (map_term_body f k B z) (a_Conv (a_Var_f x) (g_Sym (map_coercion f g)))).
Proof.
  intros f x z k g B Hz Hx Hn Hs.
  eapply alpha_tm_trans with
    (b := instantiate_tm z (map_term_body f k B z) (map_term f (a_Conv (a_Var_f x) (g_Sym g)))).
  - apply map_instantiate_tm; auto. exact (conj I Hs).
  - apply instantiate_alpha; [alpha_reflexivity|now apply map_cast_var].
Qed.

Lemma map_cast_open_co : forall f c z g B,
  z `notin` map_reserved f -> c `notin` map_reserved f ->
  z `notin` support_tm B -> safe_co g ->
  alpha_tm (map_term f (open_tm_wrt_co B (g_Cast (g_Var_f c) (g_Sym g))))
    (open_tm_wrt_co (map_cobody f B z) (g_Cast (g_Var_f c) (g_Sym (map_coercion f g)))).
Proof.
  intros f c z g B Hz Hc Hn Hs.
  eapply alpha_tm_trans with
    (b := open_tm_wrt_co (map_cobody f B z) (map_coercion f (g_Cast (g_Var_f c) (g_Sym g)))).
  - apply map_open_tm; auto. exact (conj I Hs).
  - apply open_co_alpha; [alpha_reflexivity|now apply map_cast_cov].
Qed.

Ltac typing_shape_fresh :=
  match goal with
  | |- AnnTyping ?J (a_Pi ?r (map_term ?f ?A) ?z (map_term_body ?f ?k ?B ?z)) ?T =>
     eapply AnnTyping_alpha with (w0 := J) (w1 := map_term f (a_Pi r A k B)) (w2 := T);
     [alpha_reflexivity|apply alpha_tm_sym, map_pi_shape; fsetdec|alpha_reflexivity|assumption]
  | |- AnnTyping ?J (a_CPi (map_constraint ?f ?p) (map_cobody ?f ?B ?z)) ?T =>
     eapply AnnTyping_alpha with (w0 := J) (w1 := map_term f (a_CPi p B)) (w2 := T);
     [alpha_reflexivity|apply alpha_tm_sym, map_cpi_shape; fsetdec|alpha_reflexivity|assumption]
  | |- AnnTyping ?J (a_CAbs (map_constraint ?f ?p) (map_cobody ?f ?B ?z)) ?T =>
     eapply AnnTyping_alpha with (w0 := J) (w1 := map_term f (a_CAbs p B)) (w2 := T);
     [alpha_reflexivity|apply alpha_tm_sym; map_code|alpha_reflexivity|assumption]
  | |- AnnTyping ?J (a_Abs ?r (map_term ?f ?A) ?z (map_term_body ?f ?k ?B ?z)) ?T =>
     eapply AnnTyping_alpha with (w0 := J) (w1 := map_term f (a_Abs r A k B)) (w2 := T);
     [alpha_reflexivity|apply alpha_tm_sym; map_code|alpha_reflexivity|assumption]
  end.

Ltac typing_cabs_with_cpi f J p a B z :=
  eapply AnnTyping_alpha with (w0 := J) (w1 := map_term f (a_CAbs p a)) (w2 := map_term f (a_CPi p B));
  [alpha_reflexivity|apply alpha_tm_sym; map_code|apply alpha_tm_sym, map_cpi_shape; fsetdec|assumption].

Ltac mapped_pi_equality :=
  match goal with
  | |- AnnDefEq _ _ ?g (a_Pi ?r (map_term ?f ?A1) ?z1 (map_term_body ?f ?k1 ?B1 ?z1))
                      (a_Pi ?r (map_term ?f ?A2) ?z2 (map_term_body ?f ?k2 ?B2 ?z2)) =>
    mapped_equality g (map_term f (a_Pi r A1 k1 B1)) (map_term f (a_Pi r A2 k2 B2));
    [alpha_reflexivity|apply alpha_tm_sym, map_pi_shape; fsetdec
    |apply alpha_tm_sym, map_pi_shape; fsetdec|assumption]
  end.

Ltac mapped_cpi_equality :=
  match goal with
  | |- AnnDefEq _ _ ?g (a_CPi (map_constraint ?f ?p1) (map_cobody ?f ?B1 ?z1))
                      (a_CPi (map_constraint ?f ?p2) (map_cobody ?f ?B2 ?z2)) =>
    mapped_equality g (map_term f (a_CPi p1 B1)) (map_term f (a_CPi p2 B2));
    [alpha_reflexivity|apply alpha_tm_sym, map_cpi_shape; fsetdec
    |apply alpha_tm_sym, map_cpi_shape; fsetdec|assumption]
  end.

Ltac mapped_tm_binder_body f k1 k2 kg t1 t2 g y :=
  mapped_equality (map_coercion f (instantiate_co kg g (a_Var_f y)))
    (map_term f (instantiate_tm k1 t1 (a_Var_f y)))
    (map_term f (instantiate_tm k2 t2 (a_Var_f y)));
  [apply map_open_var_co; fsetdec|apply map_open_var_tm; fsetdec|apply map_open_var_tm; fsetdec|].

Ltac mapped_co_binder_body f t1 t2 g y :=
  mapped_equality (map_coercion f (open_co_wrt_co g (g_Var_f y)))
    (map_term f (open_tm_wrt_co t1 (g_Var_f y)))
    (map_term f (open_tm_wrt_co t2 (g_Var_f y)));
  [apply map_open_cov_co; fsetdec|apply map_open_cov_tm; fsetdec|apply map_open_cov_tm; fsetdec|].

Lemma map_star_kind : forall f H a,
  AnnTyping H a (map_term f a_Star) -> AnnTyping H a a_Star.
Proof.
  intros; apply AnnTyping_alpha with (w0 := H) (w1 := a) (w2 := map_term f a_Star);
    [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym; map_code|assumption].
Qed.

Lemma ann_mapped :
  forall f, map_beta_valid f -> map_signature_valid f ->
  (forall G phi, AnnPropWff G phi ->
    forall H, maps_context f G H -> AnnPropWff H (map_constraint f phi)) /\
  (forall G a A, AnnTyping G a A ->
    forall H, maps_context f G H -> AnnTyping H (map_term f a) (map_term f A)) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 ->
    forall H E, maps_context f G H -> maps_available f G H D E ->
    AnnIso H E (map_coercion f g) (map_constraint f phi1) (map_constraint f phi2)) /\
  (forall G D g a b, AnnDefEq G D g a b ->
    forall H E, maps_context f G H -> maps_available f G H D E ->
    AnnDefEq H E (map_coercion f g) (map_term f a) (map_term f b)).
Proof.
  intros f Hbeta Hsig.
  destruct (ann_ind
    (fun G phi _ => forall H, maps_context f G H -> AnnPropWff H (map_constraint f phi))
    (fun G a A _ => forall H, maps_context f G H -> AnnTyping H (map_term f a) (map_term f A))
    (fun G D g phi1 phi2 _ =>
      forall H E, maps_context f G H -> maps_available f G H D E ->
      AnnIso H E (map_coercion f g) (map_constraint f phi1) (map_constraint f phi2))
    (fun G D g a b _ =>
      forall H E, maps_context f G H -> maps_available f G H D E ->
      AnnDefEq H E (map_coercion f g) (map_term f a) (map_term f b))
    (fun _ _ => True)) as [Hw [Ht [Hi [He _]]]];
    try (repeat split; assumption); intros; try exact I.
  all: specialize_mapped.
  - cbn [map_constraint]; eapply An_Wff; eauto with map_judgment.
  - eapply AnnPropWff_alpha with (w0 := H0) (w1 := map_constraint f w1); [apply alpha_context_refl|now apply map_constraint_alpha|apply H; eauto with map_judgment].
  - mapped_typing a_Star a_Star; [map_code | map_code | eapply An_Star; eauto with map_judgment].
  - eapply mapped_context_tm; eassumption.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    mapped_typing (a_Pi rho (map_term f A) z (map_term_body f bn_B B z)) a_Star.
    + apply map_pi_shape; fsetdec.
    + map_code.
    + eapply An_Pi with (L := union L (union (map_reserved f) (dom H1))).
      * intros y Hy. mapped_typing (map_term f (instantiate_tm bn_B B (a_Var_f y))) (map_term f a_Star);
          [apply map_open_var_tm; fsetdec|apply alpha_tm_sym; map_code|].
        apply H; [fsetdec|]. apply maps_context_tm_cons; try fsetdec; auto with map_judgment.
      * auto with map_judgment.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm a) (support_tm B)))) as [z Hz].
    mapped_typing (a_Abs rho (map_term f A) z (map_term_body f bn_a a z))
      (a_Pi rho (map_term f A) z (map_term_body f bn_B B z)).
    + map_code.
    + apply map_pi_shape; fsetdec.
    + eapply An_Abs with (L := union L (union (map_reserved f) (dom H1))).
      * auto with map_judgment.
      * intros y Hy. eapply map_var_open_typing; try fsetdec.
        apply H0; [fsetdec|]. apply maps_context_tm_cons; try fsetdec; auto with map_judgment.
      * intros y Hy.
        eapply rho_alpha with (a := erase_tm (map_term f (instantiate_tm bn_a a (a_Var_f y)))).
        -- apply erase_alpha_tm, alpha_tm_sym, map_open_var_tm; fsetdec.
        -- apply map_rho; [fsetdec|eauto using AtomSetImpl.union_2].
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    mapped_typing (a_App (map_term f b) rho (map_term f a))
      (instantiate_tm z (map_term_body f bn_B B z) (map_term f a)).
    + map_code.
    + apply map_instantiate_tm; try fsetdec; annotation_scoped.
    + eapply An_App; [|eassumption].
      eapply AnnTyping_alpha with (w1:=map_term f b) (w2:=map_term f (a_Pi rho A bn_B B));
        [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym, map_pi_shape; fsetdec|eassumption].
  - mapped_typing (a_Conv (map_term f a) (map_coercion f g)) (map_term f B).
    + map_code.
    + alpha_reflexivity.
    + eapply An_Conv; eauto with map_judgment.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    mapped_typing (a_CPi (map_constraint f phi) (map_cobody f B z)) a_Star.
    + apply map_cpi_shape; fsetdec.
    + map_code.
    + eapply An_CPi with (L := union L (union (map_reserved f) (dom H1))); [assumption|].
      intros y Hy; mapped_typing (map_term f (open_tm_wrt_co B (g_Var_f y))) (map_term f a_Star);
        [apply map_open_cov_tm; fsetdec|apply alpha_tm_sym; map_code|].
      apply H0; [fsetdec|]. apply maps_context_co_cons; try fsetdec; assumption.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm a) (support_tm B)))) as [z Hz].
    mapped_typing (a_CAbs (map_constraint f phi) (map_cobody f a z))
      (a_CPi (map_constraint f phi) (map_cobody f B z)).
    + map_code.
    + apply map_cpi_shape; fsetdec.
    + eapply An_CAbs with (L := union L (union (map_reserved f) (dom H1))); [assumption|].
      intros y Hy; eapply map_cov_open_typing; try fsetdec.
      apply H0; [fsetdec|]. apply maps_context_co_cons; try fsetdec; assumption.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    mapped_typing (a_CApp (map_term f a1) (map_coercion f g))
      (open_tm_wrt_co (map_cobody f B z) (map_coercion f g)).
    + map_code.
    + apply map_open_tm; try fsetdec; annotation_scoped.
    + eapply An_CApp with (A1:=map_term f A1); [|eassumption].
      eapply AnnTyping_alpha with (w1:=map_term f a1) (w2:=map_term f (a_CPi (Eq a b A1) B));
        [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym, map_cpi_shape; fsetdec|eassumption].
  - mapped_typing (a_Fam F) A; [map_code|eapply Hsig; eassumption|eapply An_Fam; eauto with map_judgment].
  - mapped_typing (map_term f w1) (map_term f w2); [now apply map_term_alpha|now apply map_term_alpha|apply H; eauto with map_judgment].
  - mapped_iso (g_EqCong (map_coercion f g1) (map_term f A) (map_coercion f g2))
      (map_constraint f (Eq A1 B1 A)) (map_constraint f (Eq A2 B2 A)).
    + map_code.
    + alpha_reflexivity.
    + alpha_reflexivity.
    + eapply An_PropCong; eassumption.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm A2) (support_tm B2)))) as [z Hz].
    mapped_iso (g_CPiFst (map_coercion f g)) (map_constraint f phi1) (map_constraint f phi2).
    + map_code.
    + alpha_reflexivity.
    + alpha_reflexivity.
    + eapply An_CPiFst with (A2:=map_cobody f A2 z) (B2:=map_cobody f B2 z).
      mapped_equality (map_coercion f g) (map_term f (a_CPi phi1 A2)) (map_term f (a_CPi phi2 B2)).
      * alpha_reflexivity.
      * apply alpha_tm_sym, map_cpi_shape; fsetdec.
      * apply alpha_tm_sym, map_cpi_shape; fsetdec.
      * assumption.
  - mapped_iso (g_Sym (map_coercion f g)) (map_constraint f phi2) (map_constraint f phi1);
      [map_code|alpha_reflexivity|alpha_reflexivity|now apply An_IsoSym].
  - mapped_iso (g_IsoConv (map_constraint f (Eq a1 a2 A)) (map_constraint f (Eq a1' a2' B)) (map_coercion f g))
      (map_constraint f (Eq a1 a2 A)) (map_constraint f (Eq a1' a2' B));
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_IsoConv; eauto with map_judgment].
  - mapped_iso (map_coercion f w2) (map_constraint f w3) (map_constraint f w4);
      [now apply map_coercion_alpha|now apply map_constraint_alpha|now apply map_constraint_alpha|
       apply H; eauto with map_judgment].
  - match goal with Hav : maps_available _ _ _ _ _ |- _ => eapply Hav; eassumption end.
  - mapped_equality (g_Refl (map_term f a)) (map_term f a) (map_term f a);
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_Refl; eassumption].
  - mapped_equality (g_Refl2 (map_term f a) (map_term f b) (map_coercion f g)) (map_term f a) (map_term f b);
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_EraseEq; eauto with map_judgment].
  - mapped_equality (g_Sym (map_coercion f g)) (map_term f a) (map_term f b);
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_Sym; eassumption].
  - mapped_equality (g_Trans (map_coercion f g1) (map_coercion f g2)) (map_term f a) (map_term f b);
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_Trans; eassumption].
  - mapped_equality (g_Beta (map_term f a1) (map_term f a2)) (map_term f a1) (map_term f a2);
      [map_code|alpha_reflexivity|alpha_reflexivity|].
    eapply An_Beta; [eassumption|eassumption|now apply map_erase_alpha|apply Hbeta; annotation_scoped || assumption].
  - destruct (atom_fresh (union (map_reserved f)
      (union (support_co g2) (union (support_tm B1) (union (support_tm B2) (support_tm B3)))))) as [z Hz].
    assert (Hkind : AnnTyping H4 (map_term f A1) a_Star).
    { eapply ann_pi_domain with (r:=rho) (x:=z) (B:=map_term_body f bn_B1 B1 z) (T:=map_term f a_Star).
      typing_shape_fresh. }
    mapped_equality (g_PiCong rho (map_coercion f g1) z (map_coercion_tm_body f bn_g2 g2 z))
      (a_Pi rho (map_term f A1) z (map_term_body f bn_B1 B1 z))
      (a_Pi rho (map_term f A2) z (map_term_body f bn_B3 B3 z)).
    + map_code.
    + apply map_pi_shape; fsetdec.
    + apply map_pi_shape; fsetdec.
    + eapply An_PiCong with (bn_B2:=z) (B2:=map_term_body f bn_B2 B2 z)
          (L:=union L (union (map_reserved f) (union (dom H4) D))).
      * assumption.
      * intros y Hy; mapped_tm_binder_body f bn_B1 bn_B2 bn_g2 B1 B2 g2 y.
        assert (Hmaps : maps_context f ((y,Tm A1)::G) ((y,Tm (map_term f A1))::H4)).
        { apply maps_context_tm_cons; try fsetdec; assumption. }
        apply H0; [fsetdec|assumption|apply maps_available_cons; try fsetdec; eauto with map_judgment].
      * intros y Hy.
        eapply alpha_tm_trans with (b:=map_term f (instantiate_tm bn_B3 B3 (a_Var_f y))).
        -- apply map_open_var_tm; fsetdec.
        -- eapply alpha_tm_trans with (b:=map_term f (instantiate_tm bn_B2 B2 (a_Conv (a_Var_f y) (g_Sym g1)))).
           ++ apply map_term_alpha. eauto using AtomSetImpl.union_2.
           ++ apply map_cast_open_tm; try fsetdec; annotation_scoped.
      * apply (map_star_kind f). typing_shape_fresh.
      * apply (map_star_kind f). typing_shape_fresh.
      * apply (map_star_kind f). typing_shape_fresh.
  - destruct (atom_fresh (union (map_reserved f)
      (union (support_co g2) (union (support_tm b1) (union (support_tm b2) (support_tm b3)))))) as [z Hz].
    mapped_equality (g_AbsCong rho (map_coercion f g1) z (map_coercion_tm_body f bn_g2 g2 z))
      (a_Abs rho (map_term f A1) z (map_term_body f bn_b1 b1 z))
      (a_Abs rho (map_term f A2) z (map_term_body f bn_b3 b3 z)).
    + map_code.
    + map_code.
    + map_code.
    + eapply An_AbsCong with (bn_b2:=z) (b2:=map_term_body f bn_b2 b2 z) (B:=map_term f B)
          (L:=union L (union (map_reserved f) (union (dom H4) D))).
      * assumption.
      * intros y Hy; mapped_tm_binder_body f bn_b1 bn_b2 bn_g2 b1 b2 g2 y.
        assert (Hmaps : maps_context f ((y,Tm A1)::G) ((y,Tm (map_term f A1))::H4)).
        { apply maps_context_tm_cons; try fsetdec; auto with map_judgment. }
        apply H0; [fsetdec|assumption|apply maps_available_cons; try fsetdec; eauto with map_judgment].
      * intros y Hy.
        eapply alpha_tm_trans with (b:=map_term f (instantiate_tm bn_b3 b3 (a_Var_f y))).
        -- apply map_open_var_tm; fsetdec.
        -- eapply alpha_tm_trans with (b:=map_term f (instantiate_tm bn_b2 b2 (a_Conv (a_Var_f y) (g_Sym g1)))).
           ++ apply map_term_alpha. eauto using AtomSetImpl.union_2.
           ++ apply map_cast_open_tm; try fsetdec; annotation_scoped.
      * auto with map_judgment.
      * auto with map_judgment.
      * intros y Hy.
        eapply rho_alpha with (a:=erase_tm (map_term f (instantiate_tm bn_b1 b1 (a_Var_f y)))).
        -- apply erase_alpha_tm, alpha_tm_sym, map_open_var_tm; fsetdec.
        -- apply map_rho; [fsetdec|eauto using AtomSetImpl.union_2].
      * intros y Hy.
        eapply rho_alpha with (a:=erase_tm (map_term f (instantiate_tm bn_b3 b3 (a_Var_f y)))).
        -- apply erase_alpha_tm, alpha_tm_sym, map_open_var_tm; fsetdec.
        -- apply map_rho; [fsetdec|eauto using AtomSetImpl.union_2].
      * typing_shape_fresh.
  - mapped_equality (g_AppCong (map_coercion f g1) rho (map_coercion f g2))
      (a_App (map_term f a1) rho (map_term f a2)) (a_App (map_term f b1) rho (map_term f b2)).
    + map_code.
    + map_code.
    + map_code.
    + eapply An_AppCong with (A:=map_term f A) (B:=map_term f B);
        [eassumption|eassumption|map_typing_shape|map_typing_shape|eassumption].
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    mapped_equality (g_PiFst (map_coercion f g)) (map_term f A1) (map_term f A2).
    + map_code.
    + alpha_reflexivity.
    + alpha_reflexivity.
    + eapply An_PiFst with (bn_B1:=z) (bn_B2:=z) (rho:=rho)
        (B1:=map_term_body f bn_B1 B1 z) (B2:=map_term_body f bn_B2 B2 z).
      mapped_pi_equality.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    mapped_equality (g_PiSnd (map_coercion f g1) (map_coercion f g2))
      (instantiate_tm z (map_term_body f bn_B1 B1 z) (map_term f a1))
      (instantiate_tm z (map_term_body f bn_B2 B2 z) (map_term f a2)).
    + map_code.
    + apply map_instantiate_tm; try fsetdec; annotation_scoped.
    + apply map_instantiate_tm; try fsetdec; annotation_scoped.
    + eapply An_PiSnd with (rho:=rho) (A1:=map_term f A1) (A2:=map_term f A2).
      * mapped_pi_equality.
      * eassumption.
      * eassumption.
      * eassumption.
  - destruct (atom_fresh (union (map_reserved f)
      (union (support_co g3) (union (support_tm B1) (union (support_tm B2) (support_tm B3)))))) as [z Hz].
    assert (Hkind : AnnPropWff H4 (map_constraint f phi1)).
    { eapply ann_cpi_domain with (B:=map_cobody f B1 z) (T:=map_term f a_Star).
      typing_shape_fresh. }
    mapped_equality (g_CPiCong (map_coercion f g1) (map_coercion_co_body f g3 z))
      (a_CPi (map_constraint f phi1) (map_cobody f B1 z))
      (a_CPi (map_constraint f phi2) (map_cobody f B3 z)).
    + map_code.
    + apply map_cpi_shape; fsetdec.
    + apply map_cpi_shape; fsetdec.
    + eapply An_CPiCong with (B2:=map_cobody f B2 z)
          (L:=union L (union (map_reserved f) (union (dom H4) D))).
      * assumption.
      * intros y Hy; mapped_co_binder_body f B1 B2 g3 y.
        assert (Hmaps : maps_context f ((y,Co phi1)::G) ((y,Co (map_constraint f phi1))::H4)).
        { apply maps_context_co_cons; try fsetdec; assumption. }
        apply H0; [fsetdec|assumption|apply maps_available_cons; try fsetdec; eauto with map_judgment].
      * intros y Hy.
        eapply alpha_tm_trans with (b:=map_term f (open_tm_wrt_co B3 (g_Var_f y))).
        -- apply map_open_cov_tm; fsetdec.
        -- eapply alpha_tm_trans with (b:=map_term f (open_tm_wrt_co B2 (g_Cast (g_Var_f y) (g_Sym g1)))).
           ++ apply map_term_alpha. eauto using AtomSetImpl.union_2.
           ++ apply map_cast_open_co; try fsetdec;
              match goal with Hs : AnnIso ?G ?D g1 ?p ?q |- _ =>
                pose proof ((proj1 (proj2 (proj2 ann_scopes))) G D g1 p q Hs); tauto end.
      * apply (map_star_kind f). typing_shape_fresh.
      * apply (map_star_kind f). typing_shape_fresh.
      * apply (map_star_kind f). typing_shape_fresh.
  - destruct (atom_fresh (union (map_reserved f)
      (union (support_co g3) (union (support_tm a1) (union (support_tm a2) (union (support_tm a3)
        (union (support_tm B1) (support_tm B2)))))))) as [z Hz].
    assert (Hkind : AnnPropWff H5 (map_constraint f phi1)).
    { eapply ann_cabs_domain with (B:=map_cobody f a1 z) (T:=map_term f (a_CPi phi1 B1)).
      typing_shape_fresh. }
    mapped_equality (g_CAbsCong (map_coercion f g1) (map_coercion_co_body f g3 z) (map_coercion f g4))
      (a_CAbs (map_constraint f phi1) (map_cobody f a1 z))
      (a_CAbs (map_constraint f phi2) (map_cobody f a3 z)).
    + map_code.
    + map_code.
    + map_code.
    + eapply An_CAbsCong with (a2:=map_cobody f a2 z) (B:=map_term f B)
          (B1:=map_cobody f B1 z) (B2:=map_cobody f B2 z)
          (L:=union L (union (map_reserved f) (union (dom H5) D))).
      * assumption.
      * intros y Hy; mapped_co_binder_body f a1 a2 g3 y.
        assert (Hmaps : maps_context f ((y,Co phi1)::G) ((y,Co (map_constraint f phi1))::H5)).
        { apply maps_context_co_cons; try fsetdec; assumption. }
        apply H0; [fsetdec|assumption|apply maps_available_cons; try fsetdec; eauto with map_judgment].
      * intros y Hy.
        eapply alpha_tm_trans with (b:=map_term f (open_tm_wrt_co a3 (g_Var_f y))).
        -- apply map_open_cov_tm; fsetdec.
        -- eapply alpha_tm_trans with (b:=map_term f (open_tm_wrt_co a2 (g_Cast (g_Var_f y) (g_Sym g1)))).
           ++ apply map_term_alpha. eauto using AtomSetImpl.union_2.
           ++ apply map_cast_open_co; try fsetdec;
              match goal with Hs : AnnIso ?G ?D g1 ?p ?q |- _ =>
                pose proof ((proj1 (proj2 (proj2 ann_scopes))) G D g1 p q Hs); tauto end.
      * typing_cabs_with_cpi f H5 phi1 a1 B1 z.
      * typing_shape_fresh.
      * typing_cabs_with_cpi f H5 phi2 a3 B2 z.
      * mapped_cpi_equality.
  - mapped_equality (g_CAppCong (map_coercion f g1) (map_coercion f g2) (map_coercion f g3))
      (a_CApp (map_term f a1) (map_coercion f g2)) (a_CApp (map_term f b1) (map_coercion f g3)).
    + map_code.
    + map_code.
    + map_code.
    + eapply An_CAppCong with (A:=map_term f A) (B:=map_term f B);
        [eassumption|eassumption|eassumption|map_typing_shape|map_typing_shape|eassumption].
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    mapped_equality (g_CPiSnd (map_coercion f g1) (map_coercion f g2) (map_coercion f g3))
      (open_tm_wrt_co (map_cobody f B1 z) (map_coercion f g2))
      (open_tm_wrt_co (map_cobody f B2 z) (map_coercion f g3)).
    + map_code.
    + apply map_open_tm; try fsetdec; annotation_scoped.
    + apply map_open_tm; try fsetdec; annotation_scoped.
    + eapply An_CPiSnd with (a:=map_term f a) (a':=map_term f a') (A:=map_term f A)
        (b:=map_term f b) (b':=map_term f b') (B:=map_term f B).
      * apply (AnnDefEq_alpha H2 H2 E _ (map_coercion f g1) _
          (map_term f (a_CPi (Eq a a' A) B1)) _
          (map_term f (a_CPi (Eq b b' B) B2))); [alpha_reflexivity|alpha_reflexivity| | |assumption].
        -- exact (alpha_tm_sym _ _ (map_cpi_shape f (Eq a a' A) B1 z ltac:(fsetdec) ltac:(fsetdec))).
        -- exact (alpha_tm_sym _ _ (map_cpi_shape f (Eq b b' B) B2 z ltac:(fsetdec) ltac:(fsetdec))).
      * assumption.
      * assumption.
  - mapped_equality (g_Cast (map_coercion f g1) (map_coercion f g2)) (map_term f b) (map_term f b');
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_Cast; eassumption].
  - mapped_equality (g_IsoSnd (map_coercion f g)) (map_term f A) (map_term f B);
      [map_code|alpha_reflexivity|alpha_reflexivity|eapply An_IsoSnd; eassumption].
  - mapped_equality (map_coercion f w2) (map_term f w3) (map_term f w4);
      [now apply map_coercion_alpha|now apply map_term_alpha|now apply map_term_alpha|
       apply H; eauto with map_judgment].
Qed.

From Stdlib Require Import Lia Arith.Wf_nat.

Fixpoint size_tm (e:tm) {struct e} : nat := match e with
 | a_Star => 1
 | a_Dangling p0 => 1
 | a_Var_f p0 => 1
 | a_Abs p0 p1 binder p2 => S (size_tm p1 + size_tm p2)
 | a_UAbs p0 binder p1 => S (size_tm p1)
 | a_App p0 p1 p2 => S (size_tm p0 + size_tm p2)
 | a_Fam p0 => 1
 | a_Const p0 => 1
 | a_Pi p0 p1 binder p2 => S (size_tm p1 + size_tm p2)
 | a_Conv p0 p1 => S (size_tm p0 + size_co p1)
 | a_CPi p0 p1 => S (size_constraint p0 + size_tm p1)
 | a_CAbs p0 p1 => S (size_constraint p0 + size_tm p1)
 | a_UCAbs p0 => S (size_tm p0)
 | a_CApp p0 p1 => S (size_tm p0 + size_co p1)
 | a_Bullet => 1
 | a_DataCon p0 => 1
 | a_Case p0 p1 => S (size_tm p0 + size_brs p1)
 end
with size_brs (e:brs) {struct e} : nat := match e with
 | br_None => 1
 | br_One p0 p1 p2 => S (size_tm p1 + size_brs p2)
 end
with size_co (e:co) {struct e} : nat := match e with
 | g_Triv => 1
 | g_Var_b p0 => 1
 | g_Var_f p0 => 1
 | g_Beta p0 p1 => S (size_tm p0 + size_tm p1)
 | g_Refl p0 => S (size_tm p0)
 | g_Refl2 p0 p1 p2 => S (size_tm p0 + size_tm p1 + size_co p2)
 | g_Sym p0 => S (size_co p0)
 | g_Trans p0 p1 => S (size_co p0 + size_co p1)
 | g_PiCong p0 p1 binder p2 => S (size_co p1 + size_co p2)
 | g_AbsCong p0 p1 binder p2 => S (size_co p1 + size_co p2)
 | g_AppCong p0 p1 p2 => S (size_co p0 + size_co p2)
 | g_PiFst p0 => S (size_co p0)
 | g_CPiFst p0 => S (size_co p0)
 | g_IsoSnd p0 => S (size_co p0)
 | g_PiSnd p0 p1 => S (size_co p0 + size_co p1)
 | g_CPiCong p0 p1 => S (size_co p0 + size_co p1)
 | g_CAbsCong p0 p1 p2 => S (size_co p0 + size_co p1 + size_co p2)
 | g_CAppCong p0 p1 p2 => S (size_co p0 + size_co p1 + size_co p2)
 | g_CPiSnd p0 p1 p2 => S (size_co p0 + size_co p1 + size_co p2)
 | g_Cast p0 p1 => S (size_co p0 + size_co p1)
 | g_EqCong p0 p1 p2 => S (size_co p0 + size_tm p1 + size_co p2)
 | g_IsoConv p0 p1 p2 => S (size_constraint p0 + size_constraint p1 + size_co p2)
 | g_Eta p0 => S (size_tm p0)
 | g_Left p0 p1 => S (size_co p0 + size_co p1)
 | g_Right p0 p1 => S (size_co p0 + size_co p1)
 end
with size_constraint (e:constraint) {struct e} : nat := match e with
 | Eq p0 p1 p2 => S (size_tm p0 + size_tm p1 + size_tm p2)
 end.

Definition walk_size_preserved (free : atom -> list atom -> tm) (slot : nat -> list atom -> nat -> co) :=
  (forall x site, size_tm (free x site) = 1) /\
  (forall i site k, size_co (slot i site k) = 1).

Lemma walk_size :
  (forall a avoid ren site k free slot, walk_size_preserved free slot ->
    size_tm (walk_tm avoid ren site k free slot a) = size_tm a) /\
  (forall a avoid ren site k free slot, walk_size_preserved free slot ->
    size_brs (walk_brs avoid ren site k free slot a) = size_brs a) /\
  (forall a avoid ren site k free slot, walk_size_preserved free slot ->
    size_co (walk_co avoid ren site k free slot a) = size_co a) /\
  (forall a avoid ren site k free slot, walk_size_preserved free slot ->
    size_constraint (walk_constraint avoid ren site k free slot a) = size_constraint a).
Proof.
  apply syntax_ind; intros; cbn; try reflexivity.
  all: try (destruct H; solve [auto]).
  all: repeat match goal with
    | IH : forall _ _ _ _ _ _, walk_size_preserved _ _ -> _ |- _ => progress rewrite IH by assumption
    end; reflexivity.
Qed.

Lemma term_size_open_var : forall k a x, size_tm (instantiate_tm k a (a_Var_f x)) = size_tm a.
Proof.
  intros; unfold instantiate_tm. apply (proj1 walk_size).
  split; intros; cbn; [now destruct (Atom.eq_dec x0 k)|reflexivity].
Qed.
Lemma co_size_open_var : forall k a x, size_co (instantiate_co k a (a_Var_f x)) = size_co a.
Proof.
  intros; unfold instantiate_co. apply (proj1 (proj2 (proj2 walk_size))).
  split; intros; cbn; [now destruct (Atom.eq_dec x0 k)|reflexivity].
Qed.
Lemma term_size_open_cov : forall a x, size_tm (open_tm_wrt_co a (g_Var_f x)) = size_tm a.
Proof.
  intros; unfold open_tm_wrt_co. apply (proj1 walk_size).
  split; intros; cbn; [reflexivity|now destruct (Nat.compare i k)].
Qed.
Lemma co_size_open_cov : forall a x, size_co (open_co_wrt_co a (g_Var_f x)) = size_co a.
Proof.
  intros; unfold open_co_wrt_co. apply (proj1 (proj2 (proj2 walk_size))).
  split; intros; cbn; [reflexivity|now destruct (Nat.compare i k)].
Qed.

Definition safe_brs := check_brs raw_scope 0 0.

Lemma safe_lc_at_size : forall n,
  (forall a, size_tm a <= n -> safe_tm a -> lc_tm a) /\
  (forall a, size_brs a <= n -> safe_brs a -> lc_brs a) /\
  (forall a, size_co a <= n -> safe_co a -> lc_co a) /\
  (forall a, size_constraint a <= n -> safe_constraint a -> lc_constraint a).
Proof.
  induction n using lt_wf_ind.
  repeat split; intros [] Hsize Hsc;
    cbn [size_tm size_brs size_co size_constraint safe_tm safe_brs safe_co safe_constraint
         check_tm check_brs check_co check_constraint raw_scope check_tm_slot check_co_slot] in *;
    try contradiction; try lia; constructor;
    repeat match goal with Hs : _ /\ _ |- _ => destruct Hs end;
    try intro.
  all: try match goal with |- lc_tm (instantiate_tm ?k ?body (a_Var_f ?x)) =>
    apply ((proj1 (H (size_tm body) ltac:(lia))) (instantiate_tm k body (a_Var_f x)) ltac:(rewrite term_size_open_var; lia));
    apply (proj2 (safe_instantiate_tm k body (a_Var_f x) (safe_var x)));
    apply (proj1 ((proj1 (raw_scope_ignore_term_depth 1 0)) body)); assumption
  end.
  all: try match goal with |- lc_co (instantiate_co ?k ?body (a_Var_f ?x)) =>
    apply ((proj1 (proj2 (proj2 (H (size_co body) ltac:(lia))))) (instantiate_co k body (a_Var_f x)) ltac:(rewrite co_size_open_var; lia));
    apply (proj2 (safe_instantiate_co k body (a_Var_f x) (safe_var x)));
    apply (proj1 ((proj1 (proj2 (proj2 (raw_scope_ignore_term_depth 1 0)))) body)); assumption
  end.
  all: try match goal with |- lc_tm (open_tm_wrt_co ?body (g_Var_f ?x)) =>
    apply ((proj1 (H (size_tm body) ltac:(lia))) (open_tm_wrt_co body (g_Var_f x)) ltac:(rewrite term_size_open_cov; lia));
    apply (proj2 (safe_open_tm body (g_Var_f x) (safe_cov x))); assumption
  end.
  all: try match goal with |- lc_co (open_co_wrt_co ?body (g_Var_f ?x)) =>
    apply ((proj1 (proj2 (proj2 (H (size_co body) ltac:(lia))))) (open_co_wrt_co body (g_Var_f x)) ltac:(rewrite co_size_open_cov; lia));
    apply (proj2 (safe_open_co body (g_Var_f x) (safe_cov x))); assumption
  end.
  all: try match goal with
  | |- lc_tm ?a => apply ((proj1 (H (size_tm a) ltac:(lia))) _ (Nat.le_refl _)); assumption
  | |- lc_co ?a => apply ((proj1 (proj2 (proj2 (H (size_co a) ltac:(lia))))) _ (Nat.le_refl _)); assumption
  | |- lc_brs ?a => apply ((proj1 (proj2 (H (size_brs a) ltac:(lia)))) _ (Nat.le_refl _)); assumption
  | |- lc_constraint ?a => apply ((proj2 (proj2 (proj2 (H (size_constraint a) ltac:(lia))))) _ (Nat.le_refl _)); assumption
  end.
Qed.

Lemma safe_lc_tm : forall a, safe_tm a -> lc_tm a.
Proof. intros; apply (proj1 (safe_lc_at_size (size_tm a))); auto. Qed.
Lemma safe_lc_co : forall a, safe_co a -> lc_co a.
Proof. intros; apply (proj1 (proj2 (proj2 (safe_lc_at_size (size_co a))))); auto. Qed.
Lemma safe_lc_constraint : forall a, safe_constraint a -> lc_constraint a.
Proof. intros; apply (proj2 (proj2 (proj2 (safe_lc_at_size (size_constraint a))))); auto. Qed.

Scheme lc_constraint_mut := Induction for lc_constraint Sort Prop
with lc_co_mut := Induction for lc_co Sort Prop
with lc_brs_mut := Induction for lc_brs Sort Prop
with lc_tm_mut := Induction for lc_tm Sort Prop.
Combined Scheme lc_mut from lc_constraint_mut, lc_co_mut, lc_brs_mut, lc_tm_mut.

Lemma lc_safe :
  (forall a, lc_constraint a -> safe_constraint a) /\
  (forall a, lc_co a -> safe_co a) /\
  (forall a, lc_brs a -> safe_brs a) /\
  (forall a, lc_tm a -> safe_tm a).
Proof.
  apply lc_mut; intros;
  cbn [safe_tm safe_brs safe_co safe_constraint check_tm check_brs check_co check_constraint
       raw_scope check_tm_slot check_co_slot];
  repeat split; auto;
  first
  [ match goal with H : forall x, safe_tm (instantiate_tm ?k ?body (a_Var_f x)) |- _ =>
      apply (proj2 ((proj1 (raw_scope_ignore_term_depth 1 0)) body));
      apply (proj1 (safe_instantiate_tm k body (a_Var_f Fix) (safe_var Fix))), H end
  | match goal with H : forall x, safe_co (instantiate_co ?k ?body (a_Var_f x)) |- _ =>
      apply (proj2 ((proj1 (proj2 (proj2 (raw_scope_ignore_term_depth 1 0)))) body));
      apply (proj1 (safe_instantiate_co k body (a_Var_f Fix) (safe_var Fix))), H end
  | match goal with H : forall x, safe_tm (open_tm_wrt_co ?body (g_Var_f x)) |- _ =>
      apply (proj1 (safe_open_tm body (g_Var_f Fix) (safe_cov Fix))), H end
  | match goal with H : forall x, safe_co (open_co_wrt_co ?body (g_Var_f x)) |- _ =>
      apply (proj1 (safe_open_co body (g_Var_f Fix) (safe_cov Fix))), H end ].
Qed.

Lemma lc_safe_tm : forall a, lc_tm a -> safe_tm a.
Proof. exact (proj2 (proj2 (proj2 lc_safe))). Qed.
Lemma lc_safe_co : forall a, lc_co a -> safe_co a.
Proof. exact (proj1 (proj2 lc_safe)). Qed.

Lemma erase_idempotent :
  (forall a, erase_tm (erase_tm a) = erase_tm a) /\
  (forall bs, erase_brs (erase_brs bs) = erase_brs bs) /\
  (forall phi, erase_constraint (erase_constraint phi) = erase_constraint phi).
Proof.
  destruct (syntax_ind
    (fun a => erase_tm (erase_tm a) = erase_tm a)
    (fun a => erase_brs (erase_brs a) = erase_brs a)
    (fun _ => True)
    (fun a => erase_constraint (erase_constraint a) = erase_constraint a))
    as [Htm [Hb [_ Hp]]]; try (repeat split; assumption); intros;
    try (destruct rho); cbn; auto; f_equal; auto.
Qed.

Lemma erase_check_scope :
  forall check, (forall d k, check_co check d k g_Triv) ->
  (forall a d k, check_tm check d k a -> check_tm check d k (erase_tm a)) /\
  (forall a d k, check_brs check d k a -> check_brs check d k (erase_brs a)) /\
  (forall a d k, check_constraint check d k a -> check_constraint check d k (erase_constraint a)).
Proof.
  intros check Htriv.
  destruct (syntax_ind
    (fun a => forall d k, check_tm check d k a -> check_tm check d k (erase_tm a))
    (fun a => forall d k, check_brs check d k a -> check_brs check d k (erase_brs a))
    (fun _ => True)
    (fun a => forall d k, check_constraint check d k a -> check_constraint check d k (erase_constraint a)))
    as [Htm [Hb [_ Hp]]]; try (repeat split; assumption); intros;
    try destruct rho; cbn in *; intuition eauto.
Qed.

Lemma erase_safe_tm : forall a, safe_tm a -> safe_tm (erase_tm a).
Proof. intros. eapply (proj1 (erase_check_scope raw_scope ltac:(intros; exact I))). assumption. Qed.

Lemma erased_images_safe : forall f, safe_images f -> safe_images (erased_image f).
Proof.
  intros f [Ht Hc]; split; intro x; [|exact I].
  apply (proj1 (erase_check_scope scoped_check ltac:(intros; exact I))), Ht.
Qed.

Definition erased_term a := erase_tm (encode_tm nil a) = encode_tm nil a.

Lemma erased_term_erase : forall a, erased_term (erase_tm a).
Proof. unfold erased_term; intros; rewrite (proj1 encode_erase). apply (proj1 erase_idempotent). Qed.

Lemma erased_term_alpha : forall a b, alpha_tm a b -> erased_term a -> erased_term b.
Proof. intros a b. rewrite alpha_tm_encode; unfold erased_term; congruence. Qed.

Lemma erase_open_term_code : forall x a d k,
  erase_tm (edit_tm (open_term_code x) d k a) = edit_tm (open_term_code x) d k (erase_tm a).
Proof.
  intros; apply (proj1 erase_edit). unfold erased_edit; cbn -[Nat.eqb]; split; intros.
  - now destruct (n =? (d0+d0)).
  - reflexivity.
Qed.

Lemma encode_erase_instantiate_var : forall k a x,
  encode_tm nil (erase_tm (instantiate_tm k a (a_Var_f x))) =
  edit_tm (open_term_code x) 0 0 (erase_tm (encode_tm (k :: nil) a)).
Proof. intros; rewrite (proj1 encode_erase), encode_instantiate_var, erase_open_term_code. reflexivity. Qed.

Lemma erased_map_fresh_variable : forall f x, x `notin` map_reserved f ->
  term_image (erased_image (map_images f)) x = a_Var_f x.
Proof. intros. cbn. now rewrite (proj1 (map_fresh_term f x H)). Qed.

Lemma value_erased_map :
  forall f a, Value a -> erased_term a -> safe_tm a ->
  forall b, alpha_tm b (erase_tm (map_term f a)) -> Value b.
Proof.
  intros f a H; induction H; intros Hpure Hsafe result Hal.
  all: try solve [unfold erased_term in Hpure; cbn in Hpure; discriminate].
  all: pose proof (safe_alpha_tm _ _ (alpha_tm_sym _ _ Hal)
          (erase_safe_tm _ (map_safe_term f _ Hsafe))) as Hresult.
  all: apply alpha_tm_encode in Hal.
  all: rewrite map_erase_code in Hal.
  all: cbn [erase_tm encode_tm edit_tm] in Hal.
  all: destruct result; cbn in Hal; try discriminate.
  all: try solve [constructor; first [apply safe_lc_tm; assumption|apply safe_lc_constraint; exact (proj1 Hresult)]].
  all: try solve [constructor; [apply safe_lc_tm; exact (proj1 Hresult)|apply safe_lc_tm; assumption]].
  all: try solve [constructor].
  - assert (rho = Rel) by congruence. subst. constructor. now apply safe_lc_tm.
  - assert (rho = Irrel) by congruence. subst.
    assert (Hcode : erase_tm (encode_tm (bn_a::nil) a) = encode_tm (bn_a::nil) a).
    { unfold erased_term in Hpure. cbn in Hpure. congruence. }
    eapply Value_UAbsIrrel with (L:=union L (map_reserved f)). intros y Hy.
    apply (H0 y ltac:(fsetdec)).
    + unfold erased_term. rewrite encode_instantiate_var, erase_open_term_code, Hcode. reflexivity.
    + apply (proj2 (safe_instantiate_tm bn_a a (a_Var_f y) (safe_var y))).
      apply (proj1 ((proj1 (raw_scope_ignore_term_depth 1 0)) a)). exact Hsafe.
    + apply alpha_tm_encode.
      assert (Hbody : encode_tm (binder::nil) result =
        edit_tm (variable_edit (erased_image (map_images f))) 1 0 (encode_tm (bn_a::nil) (erase_tm a)))
        by congruence.
      rewrite encode_instantiate_var, map_erase_code, encode_erase_instantiate_var, Hbody.
      rewrite ((proj1 edit_independent_depth) (encode_tm (bn_a::nil) (erase_tm a)) _ 1 0 0 0).
      rewrite open_term_commutes_tm.
      * now rewrite (proj1 encode_erase).
      * apply erased_images_safe, map_scoped_images.
      * apply erased_map_fresh_variable; fsetdec.
Qed.

Lemma encode_erase_open : forall a g,
  encode_tm nil (erase_tm (open_tm_wrt_co a g)) = encode_tm nil (erase_tm a).
Proof.
  intros. rewrite !(proj1 encode_erase), encode_open_tm_co.
  transitivity (edit_tm keep_slots 0 0 (erase_tm (encode_tm nil a))).
  - apply (proj1 erase_edit). repeat split; reflexivity.
  - apply (proj1 edit_identity).
Qed.

Lemma open_erased_code : forall a g, erased_term a ->
  encode_tm nil (open_tm_wrt_co a g) = encode_tm nil a.
Proof.
  intros. rewrite encode_open_tm_co. unfold erased_term in H. rewrite <- H at 1.
  rewrite <- ((proj1 erase_edit) _ keep_slots (open_co_code (encode_co nil g))) by (repeat split; reflexivity).
  now rewrite (proj1 edit_identity).
Qed.

Definition runtime_map f a := erase_tm (map_term f a).

Lemma runtime_map_safe : forall f a, safe_tm a -> safe_tm (runtime_map f a).
Proof. unfold runtime_map; auto using map_safe_term, erase_safe_tm. Qed.

Lemma runtime_map_alpha : forall f a b,
  alpha_tm a b -> alpha_tm (runtime_map f a) (runtime_map f b).
Proof. unfold runtime_map; auto using map_term_alpha, erase_alpha_tm. Qed.

Lemma signature_ax : forall F a A, binds F (Ax a A) an_toplevel ->
  F = Fix /\ a = FixDef /\ A = FixTy.
Proof.
  intros F a A H. unfold an_toplevel, binds in H. cbn in H.
  destruct H as [H|[]]. inversion H; tauto.
Qed.

Lemma implicit_signature_ax : forall F a A, binds F (Ax a A) toplevel ->
  F = Fix /\ a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  intros F a A H. unfold toplevel, an_toplevel, erase_sig, binds in H. cbn in H.
  destruct H as [H|[]]. inversion H; tauto.
Qed.

Lemma fix_arg_distinct : Fix <> fix_arg.
Proof.
  intro H. pose proof (proj2_sig (atom_fresh (singleton Fix))) as Hn.
  apply Hn. change (fix_arg `in` singleton Fix). rewrite <- H. apply AtomSetImpl.singleton_2. reflexivity.
Qed.

Lemma fix_pi_arg_distinct : Fix <> fix_pi_arg.
Proof.
  intro H. pose proof (proj2_sig (atom_fresh (add fix_arg (singleton Fix)))) as Hn.
  apply Hn. change (fix_pi_arg `in` add fix_arg (singleton Fix)). rewrite <- H. apply AtomSetImpl.add_2, AtomSetImpl.singleton_2. reflexivity.
Qed.

Lemma map_fix_type : forall f, alpha_tm (map_term f FixTy) FixTy.
Proof.
  intro f. apply alpha_tm_encode. rewrite map_term_code.
  unfold FixTy. cbn [encode_tm binder_index].
  destruct (Atom.eq_dec Fix Fix) as [|Hneq]; [|exfalso; apply Hneq; reflexivity].
  destruct (Atom.eq_dec Fix fix_pi_arg) as [Heq|]; [exact (False_rect _ (fix_pi_arg_distinct Heq))|].
  destruct (Atom.eq_dec Fix fix_arg) as [Heq|]; [exact (False_rect _ (fix_arg_distinct Heq))|].
  reflexivity.
Qed.

Lemma map_signature : forall f, map_signature_valid f.
Proof.
  intros f F a A H. destruct (signature_ax _ _ _ H) as [_ [_ ->]]. apply map_fix_type.
Qed.

Lemma runtime_fix_def : forall f,
  alpha_tm (runtime_map f (erase_tm FixDef)) (erase_tm FixDef).
Proof.
  intro f. apply alpha_tm_encode. unfold runtime_map.
  rewrite map_erase_code, (proj1 erase_idempotent).
  unfold FixDef. cbn [erase_tm encode_tm binder_index].
  destruct (Atom.eq_dec fix_arg fix_arg); try contradiction.
  reflexivity.
Qed.

Lemma runtime_beta :
  forall a b, Beta a b ->
  forall f, erased_term a -> safe_tm a ->
  Beta (runtime_map f a) (runtime_map f b).
Proof.
  intros a b H. induction H; intros f Hpure Hsafe.
  - assert (Hlambda : erased_term (a_UAbs rho bn_v v)).
    { unfold erased_term in *. destruct rho; cbn in *; congruence. }
    assert (Harg : erase_tm (encode_tm nil b) = encode_tm nil b).
    { unfold erased_term in Hpure. destruct rho; cbn in Hpure; [congruence|].
      assert (Hbullet : encode_tm nil b = a_Bullet) by congruence. now rewrite Hbullet. }
    remember (runtime_map f (a_UAbs rho bn_v v)) as lam eqn:Hlam.
    assert (Hval : Value lam).
    { eapply value_erased_map; [exact H0|exact Hlambda|exact (proj1 Hsafe)|rewrite Hlam; alpha_reflexivity]. }
    assert (Hcode : encode_tm nil lam = a_UAbs rho Fix
      (edit_tm (variable_edit (erased_image (map_images f))) 1 0
        (encode_tm (bn_v::nil) (erase_tm v)))).
    { rewrite Hlam. unfold runtime_map. rewrite map_erase_code. reflexivity. }
    destruct lam; cbn in Hcode; try discriminate.
    assert (rho0 = rho) by congruence. subst rho0.
    assert (Hbody : encode_tm (binder::nil) lam =
        edit_tm (variable_edit (erased_image (map_images f))) 1 0 (encode_tm (bn_v::nil) (erase_tm v)))
      by congruence.
    pose proof (runtime_map_safe f b (lc_safe_tm b H)) as Harg_safe.
    eapply Beta_alpha with
      (w0:=a_App (a_UAbs rho binder lam) rho (runtime_map f b))
      (w1:=instantiate_tm binder lam (runtime_map f b)).
    + apply alpha_tm_encode. unfold runtime_map. rewrite map_erase_code.
      destruct rho; cbn [erase_tm encode_tm edit_tm] in *.
      * f_equal; [exact (eq_sym Hcode)|rewrite map_erase_code; reflexivity].
      * f_equal; [exact (eq_sym Hcode)|].
        rewrite map_erase_code. unfold erased_term in Hpure; cbn in Hpure.
        assert (Heb : encode_tm nil b = a_Bullet) by congruence.
        now rewrite (proj1 encode_erase), Heb.
    + apply alpha_tm_encode. unfold runtime_map in *.
      rewrite map_erase_code, encode_inst_tm_with by assumption.
      rewrite (proj1 (alpha_tm_encode _ _) (erase_instantiate bn_v v b)).
      rewrite encode_inst_tm_with by auto using erase_safe_tm, lc_safe_tm.
      rewrite map_erase_code, Hbody, (proj1 encode_erase).
      rewrite ((proj1 edit_independent_depth) (encode_tm (bn_v::nil) (erase_tm v)) _ 1 0 0 0).
      symmetry. apply open_term_with_tm, erased_images_safe, map_scoped_images.
    + apply Beta_AppAbs; [now apply safe_lc_tm|assumption].
  - remember (runtime_map f (a_UCAbs a')) as lam eqn:Hlam.
    assert (Hcode : encode_tm nil lam =
      a_UCAbs (edit_tm (variable_edit (erased_image (map_images f))) 0 1 (encode_tm nil (erase_tm a')))).
    { rewrite Hlam. unfold runtime_map. now rewrite map_erase_code. }
    assert (Hsafe_lam : safe_tm lam).
    { rewrite Hlam. auto using runtime_map_safe, lc_safe_tm. }
    assert (Hpure_lam : erased_term lam).
    { rewrite Hlam. apply erased_term_erase. }
    destruct lam; cbn in Hcode; try discriminate.
    eapply Beta_alpha with (w0:=a_CApp (a_UCAbs lam) g_Triv)
      (w1:=open_tm_wrt_co lam g_Triv).
    + apply alpha_tm_encode. unfold runtime_map. rewrite map_erase_code. cbn [erase_tm encode_tm edit_tm].
      now rewrite Hcode.
    + apply alpha_tm_encode. unfold runtime_map.
      rewrite map_erase_code, encode_erase_open, open_erased_code.
      * rewrite ((proj1 edit_independent_depth) (encode_tm nil (erase_tm a')) _ 0 0 0 1).
        congruence.
      * unfold erased_term in *. cbn in Hpure_lam. congruence.
    + apply Beta_CAppCAbs; now apply safe_lc_tm.
  - destruct (implicit_signature_ax _ _ _ H) as [-> [-> ->]].
    eapply Beta_alpha with (w0:=a_Fam Fix) (w1:=erase_tm FixDef).
    + apply alpha_tm_encode. unfold runtime_map. now rewrite map_erase_code.
    + apply runtime_fix_def.
    + eapply Beta_Axiom. unfold toplevel, erase_sig, an_toplevel. now left.
  - eapply Beta_alpha with (w0:=runtime_map f w0) (w1:=runtime_map f w1).
    + now apply runtime_map_alpha.
    + now apply runtime_map_alpha.
    + apply IHBeta.
      * exact (erased_term_alpha _ _ H Hpure).
      * eapply safe_alpha_tm; eassumption.
Qed.

Lemma map_beta : forall f, map_beta_valid f.
Proof.
  intros f a b Ha Hb Hbeta.
  change (Beta (runtime_map f a) (runtime_map f b)).
  eapply Beta_alpha with (w0:=runtime_map f (erase_tm a)) (w1:=runtime_map f (erase_tm b)).
  - unfold runtime_map. apply alpha_tm_encode. rewrite !map_erase_code, (proj1 erase_idempotent). reflexivity.
  - unfold runtime_map. apply alpha_tm_encode. rewrite !map_erase_code, (proj1 erase_idempotent). reflexivity.
  - eapply runtime_beta; eauto using erased_term_erase, erase_safe_tm.
Qed.


Definition term_map (x : atom) (u : tm) (Hu : safe_tm u) : syntax_map.
Proof.
  let image := constr:({|
    term_image := fun y => if Atom.eq_dec y x then encode_tm nil u else a_Var_f y;
    co_image := g_Var_f |}) in
  refine ({| map_term := fun a => instantiate_tm x a u;
             map_coercion := fun g => instantiate_co x g u;
             map_images := image;
             map_reserved := add x (support_tm u) |}).
  - intros. now apply encode_simple_inst_tm.
  - intros. now apply encode_simple_inst_co.
  - unfold safe_images; cbn; split; [|intro; exact I].
    intros y. destruct (Atom.eq_dec y x); [now apply safe_arg_encode_tm|exact I].
  - intros y Hy. unfold fresh_term_image; cbn.
    split; [destruct (Atom.eq_dec y x); [exfalso; fsetdec|reflexivity]|].
    split; [|intros; exact I]. intros z Hneq. destruct (Atom.eq_dec z x).
    + apply (proj1 ((proj1 fresh_encoded_names) u nil y 0 0 ltac:(fsetdec))).
    + cbn. congruence.
  - intros y Hy. unfold fresh_co_image; cbn. split; [reflexivity|].
    split; intros.
    + destruct (Atom.eq_dec x0 x); [|exact I].
      apply (proj2 ((proj1 fresh_encoded_names) u nil y 0 0 ltac:(fsetdec))).
    + congruence.
Defined.

Definition coercion_map (x : atom) (g : co) (Hg : safe_co g) : syntax_map.
Proof.
  let image := constr:({|
    term_image := a_Var_f;
    co_image := fun y => if Atom.eq_dec y x then encode_co nil g else g_Var_f y |}) in
  refine ({| map_term := replace_co_tm x g;
             map_coercion := replace_co_co x g;
             map_images := image;
             map_reserved := add x (support_co g) |}).
  - intros. now apply encode_replace_co_tm.
  - intros. now apply encode_replace_co_co.
  - unfold safe_images; cbn; split; [intro; exact I|].
    intros y. destruct (Atom.eq_dec y x); [now apply safe_arg_encode_co|exact I].
  - intros y Hy. unfold fresh_term_image; cbn. split; [reflexivity|].
    split; intros.
    + congruence.
    + destruct (Atom.eq_dec x0 x); [|exact I].
      apply (proj1 ((proj1 (proj2 (proj2 fresh_encoded_names))) g nil y 0 0 ltac:(fsetdec))).
  - intros y Hy. unfold fresh_co_image; cbn.
    split; [destruct (Atom.eq_dec y x); [exfalso; fsetdec|reflexivity]|].
    split; [intros; exact I|]. intros z Hneq. destruct (Atom.eq_dec z x).
    + apply (proj2 ((proj1 (proj2 (proj2 fresh_encoded_names))) g nil y 0 0 ltac:(fsetdec))).
    + cbn. congruence.
Defined.

Lemma term_substitution_fresh : forall x u,
  pointwise_check (no_term_name x) (edit_equal_on (term_substitution x u) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn; repeat split; intros.
  destruct (Atom.eq_dec x0 x); congruence.
Qed.
Lemma co_substitution_fresh : forall x g,
  pointwise_check (no_co_name x) (edit_equal_on (co_substitution x g) keep_slots).
Proof.
  intros. unfold pointwise_check; cbn; repeat split; intros.
  destruct (Atom.eq_dec x0 x); congruence.
Qed.

Ltac identity_under_fresh property first_projection names :=
  (apply alpha_tm_encode || apply alpha_co_encode);
  rewrite map_term_code || rewrite map_coercion_code;
  symmetry; etransitivity; [symmetry; apply first_projection |symmetry];
  first [
      eapply (proj1 edit_congr); eapply (proj1 check_monotonic);
      [apply property|apply names]
    | eapply (proj1 (proj2 (proj2 edit_congr))); eapply (proj1 (proj2 (proj2 check_monotonic)));
      [apply property|apply names] ].

Lemma term_map_fresh_tm : forall x u Hu a, x `notin` support_tm a ->
  alpha_tm (map_term (term_map x u Hu) a) a.
Proof.
  intros x u Hu a Hx. apply alpha_tm_encode. rewrite map_term_code.
  etransitivity; [|apply (proj1 edit_identity)].
  apply (proj1 edit_congr); eapply (proj1 check_monotonic);
    [apply term_substitution_fresh| exact (proj1 ((proj1 fresh_encoded_names) a nil x 0 0 Hx))].
Qed.
Lemma term_map_fresh_co : forall x u Hu a, x `notin` support_co a ->
  alpha_co (map_coercion (term_map x u Hu) a) a.
Proof.
  intros x u Hu a Hx. apply alpha_co_encode. rewrite map_coercion_code.
  etransitivity; [|apply (proj1 (proj2 (proj2 edit_identity)))].
  apply (proj1 (proj2 (proj2 edit_congr))); eapply (proj1 (proj2 (proj2 check_monotonic)));
    [apply term_substitution_fresh| exact (proj1 ((proj1 (proj2 (proj2 fresh_encoded_names))) a nil x 0 0 Hx))].
Qed.
Lemma coercion_map_fresh_tm : forall c g Hg a, c `notin` support_tm a ->
  alpha_tm (map_term (coercion_map c g Hg) a) a.
Proof.
  intros c g Hg a Hc. apply alpha_tm_encode. rewrite map_term_code.
  etransitivity; [|apply (proj1 edit_identity)].
  apply (proj1 edit_congr); eapply (proj1 check_monotonic);
    [apply co_substitution_fresh| exact (proj2 ((proj1 fresh_encoded_names) a nil c 0 0 Hc))].
Qed.
Lemma coercion_map_fresh_co : forall c g Hg a, c `notin` support_co a ->
  alpha_co (map_coercion (coercion_map c g Hg) a) a.
Proof.
  intros c g Hg a Hc. apply alpha_co_encode. rewrite map_coercion_code.
  etransitivity; [|apply (proj1 (proj2 (proj2 edit_identity)))].
  apply (proj1 (proj2 (proj2 edit_congr))); eapply (proj1 (proj2 (proj2 check_monotonic)));
    [apply co_substitution_fresh| exact (proj2 ((proj1 (proj2 (proj2 fresh_encoded_names))) a nil c 0 0 Hc))].
Qed.

Lemma term_map_variable : forall x u Hu, alpha_tm (map_term (term_map x u Hu) (a_Var_f x)) u.
Proof.
  intros. apply alpha_tm_encode. rewrite map_term_code. cbn. destruct (Atom.eq_dec x x); congruence.
Qed.
Lemma coercion_map_variable : forall x g Hg, alpha_co (map_coercion (coercion_map x g Hg) (g_Var_f x)) g.
Proof.
  intros. apply alpha_co_encode. rewrite map_coercion_code. cbn. destruct (Atom.eq_dec x x); congruence.
Qed.

Definition support_sort s :=
  match s with Tm a => support_tm a | Co p => support_constraint p end.

Fixpoint support_context (G : context) : atoms :=
  match G with nil => empty | (_,s)::H => union (support_sort s) (support_context H) end.

Lemma binding_support : forall G x s, binds x s G ->
  AtomSetImpl.Subset (support_sort s) (support_context G).
Proof.
  induction G as [|[y t] G IH]; intros x s H; cbn in H; [contradiction|].
  unfold AtomSetImpl.Subset; intros z Hz.
  cbn. destruct H as [H|H].
  - inversion H; subst; now apply AtomSetImpl.union_2.
  - apply AtomSetImpl.union_3. eapply IH; eassumption.
Qed.

Ltac scope_binding_support :=
  match goal with
  | Hb : In (_, _) ?G, Hx : ?x `notin` support_context ?G |- ?x `notin` _ =>
      intro Hin; apply Hx; apply (binding_support _ _ _ Hb); cbn; fsetdec
  end.

Lemma context_term_substitution : forall G x A u Hu,
  AnnCtx G -> AnnTyping G u A ->
  x `notin` dom G -> x `notin` support_context G -> x `notin` support_tm A ->
  maps_context (term_map x u Hu) ((x,Tm A)::G) G.
Proof.
  intros G x A u Hu Hctx Htype Hdom Hnames Htyp.
  constructor; [assumption| |].
  - intros y B [Hhead|Htail].
    + injection Hhead as Hy HB; subst y B.
      apply AnnTyping_alpha with (w0:=G) (w1:=u) (w2:=A);
        [alpha_reflexivity|apply term_map_variable|now apply term_map_fresh_tm|assumption].
    + apply AnnTyping_alpha with (w0:=G) (w1:=a_Var_f y) (w2:=B).
      * alpha_reflexivity.
      * apply term_map_fresh_tm. cbn. pose proof (@binds_In _ _ _ _ Htail). fsetdec.
      * apply term_map_fresh_tm. scope_binding_support.
      * now apply An_Var.
  - intros c a b B [Hhead|Htail]; [discriminate|].
    apply AnnDefEq_alpha with (w0:=G) (w2:=g_Var_f c) (w3:=a) (w4:=b).
    + alpha_reflexivity.
    + apply alpha_co_encode. now rewrite map_coercion_code.
    + apply term_map_fresh_tm. scope_binding_support.
    + apply term_map_fresh_tm. scope_binding_support.
    + eapply An_Assn; [assumption|exact Htail|exact (@binds_In _ _ _ _ Htail)].
Qed.

Lemma context_co_substitution : forall G x a b A g Hg,
  AnnCtx G -> AnnDefEq G (dom G) g a b ->
  x `notin` dom G -> x `notin` support_context G ->
  x `notin` support_tm a -> x `notin` support_tm b ->
  maps_context (coercion_map x g Hg) ((x,Co (Eq a b A))::G) G.
Proof.
  intros G x a b A g Hg Hctx Hco Hdom Hnames Ha Hb.
  constructor; [assumption| |].
  - intros y B [Hhead|Htail]; [discriminate|].
    apply AnnTyping_alpha with (w0:=G) (w1:=a_Var_f y) (w2:=B).
    + alpha_reflexivity.
    + apply coercion_map_fresh_tm. cbn. pose proof (@binds_In _ _ _ _ Htail). fsetdec.
    + apply coercion_map_fresh_tm. scope_binding_support.
    + now apply An_Var.
  - intros c l r T [Hhead|Htail].
    + injection Hhead as Hc Hl Hr HT; subst c l r T.
      apply AnnDefEq_alpha with (w0:=G) (w2:=g) (w3:=a) (w4:=b).
      * alpha_reflexivity.
      * apply coercion_map_variable.
      * now apply coercion_map_fresh_tm.
      * now apply coercion_map_fresh_tm.
      * assumption.
    + apply AnnDefEq_alpha with (w0:=G) (w2:=g_Var_f c) (w3:=l) (w4:=r).
      * alpha_reflexivity.
      * apply coercion_map_fresh_co. cbn. pose proof (@binds_In _ _ _ _ Htail). fsetdec.
      * apply coercion_map_fresh_tm. scope_binding_support.
      * apply coercion_map_fresh_tm. scope_binding_support.
      * eapply An_Assn; [assumption|exact Htail|exact (@binds_In _ _ _ _ Htail)].
Qed.

Lemma term_close_substitution_code : forall x u,
  pointwise_check (no_term_name x)
    (edit_equal_on (compose_edit (term_substitution x u) (open_term_code x))
                   (open_term_with u)).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.eqb]; repeat split; intros.
  - destruct (n =? (d+d)); cbn; auto.
    destruct (Atom.eq_dec x x); congruence.
  - destruct (Atom.eq_dec x0 x); congruence.
Qed.

Lemma co_close_substitution_code : forall x g,
  pointwise_check (no_co_name x)
    (edit_equal_on (compose_edit (co_substitution x g) (open_scoped_co_code (g_Var_f x)))
                   (open_scoped_co_code g)).
Proof.
  intros. unfold pointwise_check; cbn -[Nat.compare]; repeat split; intros.
  - destruct (Nat.compare n k); cbn; auto. destruct (Atom.eq_dec x x); congruence.
  - destruct (Atom.eq_dec x0 x); congruence.
Qed.

Lemma term_subst_opened : forall binder body x arg,
  safe_tm arg -> x `notin` support_tm body ->
  alpha_tm (instantiate_tm x (instantiate_tm binder body (a_Var_f x)) arg)
    (instantiate_tm binder body arg).
Proof.
  intros b B x u Hu Hfresh. apply alpha_tm_encode.
  rewrite encode_simple_inst_tm by assumption.
  rewrite (encode_inst_tm_with b B u Hu).
  rewrite encode_instantiate_var, (proj1 edit_compose).
  apply (proj1 edit_congr); eapply (proj1 check_monotonic).
  - apply term_close_substitution_code.
  - exact (proj1 ((proj1 fresh_encoded_names) B (b::nil) x 0 0 Hfresh)).
Qed.

Lemma co_subst_opened : forall body x g,
  safe_co g -> x `notin` support_tm body ->
  alpha_tm (replace_co_tm x g (open_tm_wrt_co body (g_Var_f x))) (open_tm_wrt_co body g).
Proof.
  intros B x g Hg Hfresh. apply alpha_tm_encode.
  rewrite encode_replace_co_tm by assumption.
  rewrite !encode_simple_open_tm by (assumption || apply safe_cov).
  change (encode_co nil (g_Var_f x)) with (g_Var_f x).
  rewrite (proj1 edit_compose).
  apply (proj1 edit_congr); eapply (proj1 check_monotonic).
  - apply co_close_substitution_code.
  - exact (proj2 ((proj1 fresh_encoded_names) B nil x 0 0 Hfresh)).
Qed.

Lemma ann_inst_kind : forall G r A binder B u,
  AnnTyping G (a_Pi r A binder B) a_Star -> AnnTyping G u A ->
  AnnTyping G (instantiate_tm binder B u) a_Star.
Proof.
  intros G r A binder B u Hpi Hu.
  destruct (ann_pi_inv _ _ _ _ _ _ Hpi) as [_ [_ [L Hbody]]].
  destruct (atom_fresh (union L (union (dom G) (union (support_context G)
    (union (support_tm A) (support_tm B)))))) as [x Hx].
  assert (HxL : x `notin` L) by fsetdec.
  pose proof (proj1 (ann_scope_typing _ _ _ Hu)) as Hsafe.
  pose (f := term_map x u Hsafe).
  assert (Hmap : maps_context f ((x,Tm A)::G) G).
  { unfold f. apply context_term_substitution; try fsetdec; [|assumption].
    exact ((proj1 (proj2 ann_ctx_of_judgments)) _ _ _ Hu). }
  pose proof ((proj1 (proj2 (ann_mapped f (map_beta f) (map_signature f))))
    _ _ _ (Hbody x HxL) _ Hmap) as HT.
  apply AnnTyping_alpha with (w0:=G) (w1:=map_term f (instantiate_tm binder B (a_Var_f x))) (w2:=map_term f a_Star).
  - alpha_reflexivity.
  - apply alpha_tm_sym. change (alpha_tm (instantiate_tm x (instantiate_tm binder B (a_Var_f x)) u) (instantiate_tm binder B u)).
    apply term_subst_opened; [assumption|fsetdec].
  - apply alpha_tm_sym; map_code.
  - assumption.
Qed.

Lemma ann_open_kind : forall G a b A B g,
  AnnTyping G (a_CPi (Eq a b A) B) a_Star -> AnnDefEq G (dom G) g a b ->
  AnnTyping G (open_tm_wrt_co B g) a_Star.
Proof.
  intros G a b A B g Hpi Hg.
  destruct (ann_cpi_inv _ _ _ _ Hpi) as [_ [_ [L Hbody]]].
  destruct (atom_fresh (union L (union (dom G) (union (support_context G)
    (union (support_tm a) (union (support_tm b) (support_tm B))))))) as [x Hx].
  assert (HxL : x `notin` L) by fsetdec.
  pose proof ((proj1 (proj2 (proj2 (proj2 ann_scopes)))) _ _ _ _ _ Hg) as [_ [Hsafe _]].
  pose (f := coercion_map x g Hsafe).
  assert (Hmap : maps_context f ((x,Co (Eq a b A))::G) G).
  { unfold f. apply context_co_substitution; try fsetdec; [|assumption].
    exact ((proj2 (proj2 (proj2 ann_ctx_of_judgments))) _ _ _ _ _ Hg). }
  pose proof ((proj1 (proj2 (ann_mapped f (map_beta f) (map_signature f))))
    _ _ _ (Hbody x HxL) _ Hmap) as HT.
  apply AnnTyping_alpha with (w0:=G) (w1:=map_term f (open_tm_wrt_co B (g_Var_f x))) (w2:=map_term f a_Star).
  - alpha_reflexivity.
  - apply alpha_tm_sym. change (alpha_tm (replace_co_tm x g (open_tm_wrt_co B (g_Var_f x))) (open_tm_wrt_co B g)).
    apply co_subst_opened; [assumption|fsetdec].
  - apply alpha_tm_sym; map_code.
  - assumption.
Qed.

Lemma ann_typing_kind : forall G a A,
  AnnTyping G a A -> AnnTyping G A a_Star.
Proof.
  intros G a A H. induction H.
  - now apply An_Star.
  - exact (ann_binding_valid _ H _ (Tm A) H0).
  - apply An_Star. exact ((proj1 (proj2 ann_ctx_of_judgments)) _ _ _ H1).
  - eapply An_Pi; eassumption.
  - eapply ann_inst_kind; eassumption.
  - assumption.
  - apply An_Star. exact ((proj1 ann_ctx_of_judgments) _ _ H).
  - eapply An_CPi; eassumption.
  - eapply ann_open_kind; eassumption.
  - eapply (proj1 (proj2 ann_weaken)); [eassumption|assumption|].
    intros x s Hbind. inversion Hbind.
  - apply AnnTyping_alpha with (w0:=w0) (w1:=w2) (w2:=a_Star);
      [assumption|assumption|alpha_reflexivity|assumption].
Qed.


Definition kind_head G a :=
  match a with
  | a_Pi _ _ _ _ | a_CPi _ _ => AnnTyping G a a_Star
  | _ => True
  end.

Lemma kind_if_head : forall G a A, AnnTyping G a A -> kind_head G a.
Proof.
  intros G a A H; destruct a; cbn; try exact I.
  - apply AnnTyping_alpha with (w0:=G) (w1:=a_Pi rho a1 binder a2) (w2:=A);
      try alpha_reflexivity; [|assumption].
    apply alpha_tm_sym. exact (proj1 (ann_pi_inv _ _ _ _ _ _ H)).
  - apply AnnTyping_alpha with (w0:=G) (w1:=a_CPi phi a) (w2:=A);
      try alpha_reflexivity; [|assumption].
    apply alpha_tm_sym. exact (proj1 (ann_cpi_inv _ _ _ _ H)).
Qed.

Lemma kind_head_alpha : forall G H a b,
  alpha_context G H -> alpha_tm a b -> kind_head H b -> kind_head G a.
Proof.
  intros G H a b Hctx Hab Hkind.
  apply alpha_tm_encode in Hab.
  destruct a; cbn; try exact I;
    destruct b; cbn in Hab; try discriminate;
    cbn in Hkind.
  all: eapply AnnTyping_alpha; [exact Hctx| | |exact Hkind].
  all: first [apply alpha_tm_encode; exact Hab|alpha_reflexivity].
Qed.

Lemma ann_prop_heads : forall G a b A,
  AnnPropWff G (Eq a b A) -> kind_head G a /\ kind_head G b /\ AnnTyping G A a_Star.
Proof.
  intros G a b A H.
  destruct (ann_wff_components _ _ _ _ H) as [Hleft [B [Hright Halpha]]].
  repeat split; eauto using kind_if_head, ann_typing_kind.
Qed.

Lemma ann_eq_head_kinds :
  (forall G D g p q, AnnIso G D g p q -> AnnPropWff G p /\ AnnPropWff G q) /\
  (forall G D g a b, AnnDefEq G D g a b -> kind_head G a /\ kind_head G b).
Proof.
  destruct (ann_ind
    (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun G _ _ p q _ => AnnPropWff G p /\ AnnPropWff G q)
    (fun G _ _ a b _ => kind_head G a /\ kind_head G b)
    (fun _ _ => True)) as [_ [_ [Hi [He _]]]];
    try (split; assumption); intros; try exact I; cbn in *;
    try solve [intuition eauto using kind_if_head, ann_cpi_domain, AnnPropWff_alpha, kind_head_alpha].
  { pose proof (ann_prop_heads G a b A (ann_binding_valid G a0 c (Co (Eq a b A)) b0)). tauto. }
  - destruct H as [Hleft Hright]. cbn [kind_head] in Hleft, Hright.
    split; [apply (kind_if_head _ _ _ (ann_pi_domain _ _ _ _ _ _ Hleft))
           |apply (kind_if_head _ _ _ (ann_pi_domain _ _ _ _ _ _ Hright))].
  - destruct H as [Hleft Hright]. cbn [kind_head] in Hleft, Hright.
    split; eapply kind_if_head;
      [exact (ann_inst_kind _ _ _ _ _ _ Hleft a3)
      |exact (ann_inst_kind _ _ _ _ _ _ Hright a4)].
  - destruct H as [Hleft Hright]. cbn [kind_head] in Hleft, Hright.
    split; eapply kind_if_head;
      [eapply ann_open_kind; [exact Hleft|eassumption]
      |eapply ann_open_kind; [exact Hright|eassumption]].
  - match goal with H : _ /\ AnnPropWff G (Eq b b' B) |- _ =>
      pose proof (ann_prop_heads _ _ _ _ (proj2 H)); tauto end.
  - match goal with H : AnnPropWff G (Eq a a' A) /\ AnnPropWff G (Eq b b' B) |- _ =>
      split; eapply kind_if_head;
      [exact (proj2 (proj2 (ann_prop_heads _ _ _ _ (proj1 H))))
      |exact (proj2 (proj2 (ann_prop_heads _ _ _ _ (proj2 H))))] end.
Qed.

Lemma ann_abs_inv : forall G r A k a T,
  AnnTyping G (a_Abs r A k a) T ->
  exists l B L, alpha_tm T (a_Pi r A l B) /\
    AnnTyping G A a_Star /\
    (forall y, y `notin` L ->
      AnnTyping ((y,Tm A)::G) (instantiate_tm k a (a_Var_f y)) (instantiate_tm l B (a_Var_f y))).
Proof.
  intros G r A k a T HT.
  remember (a_Abs r A k a) as M in HT.
  revert r A k a HeqM.
  induction HT; intros rel A0 key a0 Heq; try discriminate.
  - injection Heq as <- <- <- <-. exists bn_B, B,L. repeat split; auto; alpha_reflexivity.
  - subst v1; apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate. injection H0 as Hr HA Ha. subst.
    destruct (IHHT _ _ _ _ eq_refl) as [l [B [L [HB [Hdom Hbody]]]]].
    exists l,B,L. repeat split.
    + eapply alpha_tm_trans; [exact H1|]. eapply alpha_tm_trans; [exact HB|].
      apply alpha_tm_encode. cbn. now rewrite HA.
    + eapply AnnTyping_alpha with (w0:=w0) (w1:=w1_1) (w2:=a_Star);
        [exact H|now apply alpha_tm_encode|alpha_reflexivity|assumption].
    + intros y Hy. eapply AnnTyping_alpha with
        (w0:=(y,Tm w1_1)::w0) (w1:=instantiate_tm binder w1_2 (a_Var_f y))
        (w2:=instantiate_tm l B (a_Var_f y)).
      * constructor; [|assumption]. split; cbn; [reflexivity|]. now apply alpha_tm_encode.
      * now apply binder_open_alpha.
      * alpha_reflexivity.
      * now apply Hbody.
Qed.

Lemma ann_cabs_inv : forall G phi a T,
  AnnTyping G (a_CAbs phi a) T ->
  exists B L, alpha_tm T (a_CPi phi B) /\
    AnnPropWff G phi /\
    (forall y, y `notin` L ->
      AnnTyping ((y,Co phi)::G) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))).
Proof.
  intros G phi a T HT.
  remember (a_CAbs phi a) as M in HT.
  revert phi a HeqM.
  induction HT; intros phi0 a0 Heq; try discriminate.
  - injection Heq as <- <-. exists B,L. repeat split; auto; alpha_reflexivity.
  - subst v1; apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate. injection H0 as Hp Ha.
    destruct (IHHT _ _ eq_refl) as [B [L [HB [Hdom Hbody]]]].
    exists B,L. repeat split.
    + eapply alpha_tm_trans; [exact H1|]. eapply alpha_tm_trans; [exact HB|].
      apply alpha_tm_encode. cbn. now rewrite Hp.
    + eapply AnnPropWff_alpha with (w0:=w0) (w1:=phi);
        [exact H|now apply alpha_constraint_encode|assumption].
    + intros y Hy. eapply AnnTyping_alpha with
        (w0:=(y,Co phi)::w0) (w1:=open_tm_wrt_co w1 (g_Var_f y))
        (w2:=open_tm_wrt_co B (g_Var_f y)).
      * constructor; [|assumption]. split; cbn; [reflexivity|]. now apply alpha_constraint_encode.
      * apply open_co_alpha; [now apply alpha_tm_encode|alpha_reflexivity].
      * alpha_reflexivity.
      * now apply Hbody.
Qed.

Lemma erase_toplevel_binding : forall c a A,
  binds c (Ax a A) an_toplevel -> binds c (Ax (erase_tm a) (erase_tm A)) toplevel.
Proof.
  intros c a A H. unfold an_toplevel in H; cbn in H.
  destruct H as [Heq|[]]. inversion Heq; subst.
  unfold toplevel, erase_sig, an_toplevel. now left.
Qed.

Lemma erase_pi_open : forall x B y,
  alpha_tm (instantiate_tm x (erase_tm B) (a_Var_f y))
           (erase_tm (instantiate_tm x B (a_Var_f y))).
Proof. intros; apply alpha_tm_sym, erase_instantiate. Qed.

Lemma erase_co_open : forall B g,
  alpha_tm (open_tm_wrt_co (erase_tm B) g) (erase_tm (open_tm_wrt_co B g)).
Proof. intros; apply alpha_tm_sym, erase_open. Qed.

Lemma erase_cast_open : forall b2 b3 B2 B3 x g,
  alpha_tm (instantiate_tm b3 B3 (a_Var_f x))
    (instantiate_tm b2 B2 (a_Conv (a_Var_f x) (g_Sym g))) ->
  alpha_tm (instantiate_tm b3 (erase_tm B3) (a_Var_f x))
    (erase_tm (instantiate_tm b2 B2 (a_Var_f x))).
Proof.
  intros. eapply alpha_tm_trans with (b:=erase_tm (instantiate_tm b3 B3 (a_Var_f x)));
    [apply erase_pi_open|].
  eapply alpha_tm_trans with (b:=erase_tm (instantiate_tm b2 B2 (a_Conv (a_Var_f x) (g_Sym g)))); [now apply erase_alpha_tm|].
  eapply alpha_tm_trans with (b:=instantiate_tm b2 (erase_tm B2) (a_Var_f x)).
  - apply (erase_instantiate b2 B2 (a_Conv (a_Var_f x) (g_Sym g))).
  - apply erase_pi_open.
Qed.

Lemma erase_cov_cast_open : forall B2 B3 c g,
  alpha_tm (open_tm_wrt_co B3 (g_Var_f c))
    (open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g))) ->
  alpha_tm (open_tm_wrt_co (erase_tm B3) (g_Var_f c))
    (erase_tm (open_tm_wrt_co B2 (g_Var_f c))).
Proof.
  intros. eapply alpha_tm_trans with (b:=erase_tm (open_tm_wrt_co B3 (g_Var_f c)));
    [apply erase_co_open|].
  eapply alpha_tm_trans with (b:=erase_tm (open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g)))); [now apply erase_alpha_tm|].
  eapply alpha_tm_trans with (b:=open_tm_wrt_co (erase_tm B2) (g_Var_f c)).
  - apply erase_open.
  - apply erase_co_open.
Qed.

Lemma implicit_head_classifiers : forall G a A,
  Typing G a A ->
  match a with
  | a_Pi _ V _ _ => Typing G V a_Star
  | a_CPi phi _ => PropWff G phi
  | _ => True
  end.
Proof.
  intros G a A H. induction H; cbn; auto.
  destruct v1; try exact I;
    apply alpha_tm_encode in H0;
    destruct w1; cbn in H0; try discriminate;
    cbn in IHTyping; try (injection H0; intros).
  - eapply Typing_alpha; [eassumption|apply alpha_tm_encode; eassumption|alpha_reflexivity|eassumption].
  - eapply PropWff_alpha; [eassumption|apply alpha_constraint_encode; eassumption|eassumption].
Qed.

Definition erased_type_unique :=
  forall G a A B, AnnTyping G a A -> AnnTyping G a B ->
    alpha_tm (erase_tm A) (erase_tm B).

Definition annotated_equality_unique :=
  forall G D g a b a' b',
    AnnDefEq G D g a b -> AnnDefEq G D g a' b' ->
    alpha_tm a a' /\ alpha_tm b b'.

Lemma erased_eq_retype : forall G D a b A B,
  erased_type_unique ->
  AnnTyping G a A -> AnnTyping G a B ->
  DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm B) ->
  DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A).
Proof.
  intros G D a b A B Hu Ha Hb Hd.
  eapply DefEq_alpha with (w0:=erase_context G) (w2:=erase_tm a) (w3:=erase_tm b) (w4:=erase_tm B);
    try alpha_reflexivity; [eapply Hu; eassumption|exact Hd].
Qed.

Ltac implicit_typing_from H :=
  lazymatch type of H with Typing ?G ?u ?T =>
    apply Typing_alpha with (w0:=G) (w1:=u) (w2:=T);
    [alpha_reflexivity| | |exact H] end.

Ltac implicit_equality_from H :=
  lazymatch type of H with DefEq ?G _ ?u ?v ?T =>
    apply DefEq_alpha with (w0:=G) (w2:=u) (w3:=v) (w4:=T);
    [alpha_reflexivity| | | |exact H] end.

Ltac use_erased_kind H :=
  first [exact H| eapply kind_if_head in H; cbn [kind_head] in H; exact H].

Lemma erase_from_type_uniqueness :
  erased_type_unique -> annotated_equality_unique ->
  (forall G a A, Typing G a A -> Typing G A a_Star) ->
  (forall G D a b A, DefEq G D a b A -> Typing G a A) ->
  (forall G a A, AnnTyping G a A ->
          Typing (erase_context G) (erase_tm a) (erase_tm A)) /\
  (forall G phi, AnnPropWff G phi ->
          PropWff (erase_context G) (erase_constraint phi)) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
          Iso (erase_context G) D (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b,
      AnnDefEq G D g a b ->
      forall A, AnnTyping G a A ->
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) /\
  (forall G, AnnCtx G -> Ctx (erase_context G) /\
    forall c t, binds c t G -> binds c (erase_sort t) (erase_context G)).
Proof.
  intros Hunique Hequnique Hkind Hdeq.
  destruct (ann_ind
    (fun G phi _ => PropWff (erase_context G) (erase_constraint phi))
    (fun G a A _ => Typing (erase_context G) (erase_tm a) (erase_tm A))
    (fun G D g p q _ => Iso (erase_context G) D (erase_constraint p) (erase_constraint q))
    (fun G D g a b _ => forall A, AnnTyping G a A ->
       DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A))
    (fun G _ => Ctx (erase_context G) /\ forall c t, binds c t G -> binds c (erase_sort t) (erase_context G)))
    as [HW [HT [HI [HE HC]]]];
    try (repeat split; assumption); intros.
  - cbn. eapply E_Wff.
    + exact H.
    + implicit_typing_from H0; [alpha_reflexivity|assumption].
    + eapply Hkind. exact H.
  - eapply PropWff_alpha with (w0:=erase_context w0) (w1:=erase_constraint w1); [now apply erase_context_alpha|now apply erase_alpha_constraint|eassumption].
  - cbn. apply E_Star. tauto.
  - cbn. apply E_Var; [tauto|exact (erase_context_binding _ _ _ b)].
  - cbn. eapply E_Pi with (L:=L); [|assumption].
    intros x Hx. specialize (H x Hx). implicit_typing_from H; [apply erase_pi_open|alpha_reflexivity].
  - cbn. eapply E_Abs with (L:=L); [|assumption|].
    + intros x Hx. specialize (H0 x Hx).
      implicit_typing_from H0; apply erase_pi_open.
    + intros x Hx. eapply rho_alpha with (a:=erase_tm (instantiate_tm bn_a a (a_Var_f x)));
        [apply alpha_tm_sym, erase_pi_open|auto].
  - cbn. destruct rho.
    + eapply Typing_alpha with (w0:=erase_context G)
        (w1:=a_App (erase_tm b) Rel (erase_tm a)) (w2:=instantiate_tm bn_B (erase_tm B) (erase_tm a));
        [alpha_reflexivity|alpha_reflexivity|apply erase_instantiate|eapply E_App; eassumption].
    + eapply Typing_alpha with (w0:=erase_context G)
        (w1:=a_App (erase_tm b) Irrel a_Bullet) (w2:=instantiate_tm bn_B (erase_tm B) (erase_tm a));
        [alpha_reflexivity|alpha_reflexivity|apply erase_instantiate|eapply E_IApp; eassumption].
  - cbn. eapply E_Conv; [exact H| |exact H1].
    rewrite erase_context_dom. exact (H0 a_Star (ann_typing_kind _ _ _ a0)).
  - cbn. eapply E_CPi with (L:=L); [|assumption].
    intros c Hc. specialize (H0 c Hc). implicit_typing_from H0; [apply erase_co_open|alpha_reflexivity].
  - cbn. eapply E_CAbs with (L:=L); [|assumption].
    intros c Hc. specialize (H0 c Hc). implicit_typing_from H0; apply erase_co_open.
  - cbn. eapply Typing_alpha with (w0:=erase_context G)
      (w1:=a_CApp (erase_tm a1) g_Triv) (w2:=open_tm_wrt_co (erase_tm B) g_Triv);
      [alpha_reflexivity|alpha_reflexivity|apply erase_open|].
    eapply E_CApp; [exact H|]. rewrite erase_context_dom. apply (H0 A1).
    destruct (ann_cpi_inv _ _ _ _ (ann_typing_kind _ _ _ a0)) as [_ [Hp _]].
    exact (proj1 (ann_wff_components _ _ _ _ Hp)).
  - cbn. eapply E_Fam; [tauto|eapply erase_toplevel_binding; eassumption|eassumption].
  - eapply Typing_alpha with (w0:=erase_context w0) (w1:=erase_tm w1) (w2:=erase_tm w2); [now apply erase_context_alpha|now apply erase_alpha_tm|now apply erase_alpha_tm|eassumption].
  - cbn.
    destruct (ann_wff_components _ _ _ _ a1) as [Hleft [T [Hright Ha]]].
    apply E_PropCong.
    + now apply H.
    + specialize (H0 T Hright). implicit_equality_from H0.
      * alpha_reflexivity.
      * alpha_reflexivity.
      * exact Ha.
  - cbn.
    pose proof (proj1 ((proj2 ann_eq_head_kinds) _ _ _ _ _ a)) as Hleft.
    cbn [kind_head] in Hleft.
    eapply E_CPiFst. exact (H a_Star Hleft).
  - now apply iso_symmetric.
  - cbn.
    destruct (ann_prop_heads _ _ _ _ a0) as [_ [_ Htype]].
    apply Iso_alpha with (w0:=erase_context G)
      (w2:=Eq (erase_tm a1) (erase_tm a2) (erase_tm A))
      (w3:=Eq (erase_tm a1) (erase_tm a2) (erase_tm B)).
    + alpha_reflexivity.
    + alpha_reflexivity.
    + apply alpha_constraint_encode. cbn.
      match goal with P : alpha_tm (erase_tm a1) (erase_tm a1'),
                      Q : alpha_tm (erase_tm a2) (erase_tm a2') |- _ =>
        apply alpha_tm_encode in P,Q; now rewrite P,Q end.
    + eapply E_IsoConv; [exact (H a_Star Htype)|exact H0|].
      eapply PropWff_alpha; [alpha_reflexivity| |exact H1].
      apply alpha_constraint_encode. cbn.
      match goal with P : alpha_tm (erase_tm a1) (erase_tm a1'),
                      Q : alpha_tm (erase_tm a2) (erase_tm a2') |- _ =>
        apply alpha_tm_encode in P,Q; now rewrite P,Q end.
  - eapply Iso_alpha with (w0:=erase_context w0) (w2:=erase_constraint w3) (w3:=erase_constraint w4); [now apply erase_context_alpha|now apply erase_alpha_constraint|now apply erase_alpha_constraint|eassumption].
  - pose proof (ann_binding_valid G a0 c (Co (Eq a b A)) b0) as Hwff.
    destruct (ann_wff_components _ _ _ _ Hwff) as [Tleft _].
    eapply erased_eq_retype; [exact Hunique|eassumption|exact Tleft|].
    eapply E_Assn; [tauto|exact (erase_context_binding _ _ _ b0)|assumption].
  - eapply erased_eq_retype; [exact Hunique|eassumption|exact a0|]. now apply E_Refl.
  - apply DefEq_alpha with (w0:=erase_context G) (w2:=erase_tm a) (w3:=erase_tm a) (w4:=erase_tm A0);
      try alpha_reflexivity.
    + now apply alpha_tm_sym.
    + apply E_Refl. implicit_typing_from H; [alpha_reflexivity|].
      eapply Hunique; eassumption.
  - eapply erased_eq_retype; [exact Hunique|eassumption|exact a1|].
    eapply E_EqConv with (A:=erase_tm B).
    + apply E_Sym. exact (H2 B a0).
    + rewrite erase_context_dom.
      exact (H1 a_Star (ann_typing_kind _ _ _ a0)).
  - eapply erased_eq_retype; [exact Hunique|eassumption|exact a3|].
    eapply E_Trans with (a1:=erase_tm a1).
    + exact (H A a3).
    + eapply E_EqConv with (A:=erase_tm A1); [exact (H0 A1 a4)|].
      rewrite erase_context_dom. apply E_Sym.
      exact (H3 a_Star (ann_typing_kind _ _ _ a3)).
  - eapply erased_eq_retype; [exact Hunique|eassumption|exact a|].
    apply E_Beta; [assumption|implicit_typing_from H0; [alpha_reflexivity|assumption]|assumption].
  - eapply erased_eq_retype with (B:=a_Star); [exact Hunique|eassumption|exact a2|].
    destruct (ann_pi_inv _ _ _ _ _ _ a2) as [_ [Hdom [L0 Hbody]]].
    cbn. eapply E_PiCong with (L:=union L L0).
    + exact (H a_Star Hdom).
    + intros x Hx.
      pose proof (H0 x ltac:(fsetdec) a_Star (Hbody x ltac:(fsetdec))) as Heq.
      implicit_equality_from Heq.
      * apply erase_pi_open.
      * apply erase_cast_open with (g:=g1). eauto using AtomSetImpl.union_2.
      * alpha_reflexivity.
    + exact (implicit_head_classifiers _ _ _ H1).
    + assumption.
    + assumption.
  - destruct (ann_abs_inv _ _ _ _ _ _ H4) as [k [T [L0 [Halpha [Hdom Hbody]]]]].
    apply DefEq_alpha with (w0:=erase_context G) (w2:=a_UAbs rho bn_b1 (erase_tm b1))
      (w3:=a_UAbs rho bn_b3 (erase_tm b3)) (w4:=a_Pi rho (erase_tm A1) k (erase_tm T));
      try alpha_reflexivity.
    + now apply erase_alpha_tm in Halpha.
    + eapply E_AbsCong with (L:=union L L0); try assumption.
      * intros x Hx.
        pose proof (H0 x ltac:(fsetdec) _ (Hbody x ltac:(fsetdec))) as Heq.
        implicit_equality_from Heq.
        -- apply erase_pi_open.
        -- apply erase_cast_open with (g:=g1). eauto using AtomSetImpl.union_2.
        -- apply erase_pi_open.
      * intros x Hx.
        eapply rho_alpha with (a:=erase_tm (instantiate_tm bn_b1 b1 (a_Var_f x)));
          [apply alpha_tm_sym, erase_pi_open | eauto using AtomSetImpl.union_2].
      * intros x Hx.
        eapply rho_alpha with (a:=erase_tm (instantiate_tm bn_b3 b3 (a_Var_f x)));
          [apply alpha_tm_sym, erase_pi_open | eauto using AtomSetImpl.union_2].
  - destruct (ann_app_inv _ _ _ _ _ H4) as [k [T [V [Hfun [Harg Ha]]]]].
    assert (Htype : alpha_tm (erase_tm A0) (instantiate_tm k (erase_tm V) (erase_tm a2))).
    { eapply alpha_tm_trans with (b:=erase_tm (instantiate_tm k V a2)); [now apply erase_alpha_tm|apply erase_instantiate]. }
    cbn. destruct rho.
    + apply DefEq_alpha with (w0:=erase_context G)
        (w2:=a_App (erase_tm a1) Rel (erase_tm a2))
        (w3:=a_App (erase_tm b1) Rel (erase_tm b2))
        (w4:=instantiate_tm k (erase_tm V) (erase_tm a2));
        try alpha_reflexivity; [assumption|].
      apply E_AppCong with (A:=erase_tm T); [apply (H (a_Pi Rel T k V)); exact Hfun|now apply (H0 T)].
    + apply DefEq_alpha with (w0:=erase_context G)
        (w2:=a_App (erase_tm a1) Irrel a_Bullet)
        (w3:=a_App (erase_tm b1) Irrel a_Bullet)
        (w4:=instantiate_tm k (erase_tm V) (erase_tm a2));
        try alpha_reflexivity; [assumption|].
      eapply E_IAppCong with (A:=erase_tm T).
      * apply (H (a_Pi Irrel T k V)); exact Hfun.
      * exact (Hdeq _ _ _ _ _ (H0 T Harg)).
  - pose proof (proj1 ((proj2 ann_eq_head_kinds) _ _ _ _ _ a)) as Hty.
    cbn [kind_head] in Hty.
    eapply erased_eq_retype with (B:=a_Star); [exact Hunique|eassumption|exact (ann_pi_domain _ _ _ _ _ _ Hty)|].
    eapply E_PiFst. exact (H a_Star Hty).
  - pose proof (proj1 ((proj2 ann_eq_head_kinds) _ _ _ _ _ a)) as Hty.
    cbn [kind_head] in Hty.
    assert (Hv : AnnTyping G (instantiate_tm bn_B1 B1 a1) a_Star) by (eapply ann_inst_kind; eassumption).
    eapply erased_eq_retype with (B:=a_Star); [exact Hunique|eassumption|exact Hv|].
    apply DefEq_alpha with (w0:=erase_context G)
      (w2:=instantiate_tm bn_B1 (erase_tm B1) (erase_tm a1))
      (w3:=instantiate_tm bn_B2 (erase_tm B2) (erase_tm a2)) (w4:=a_Star);
      [alpha_reflexivity|apply erase_instantiate|apply erase_instantiate|alpha_reflexivity|].
    eapply E_PiSnd; [exact (H a_Star Hty)|]. now apply (H0 A1).
  - eapply erased_eq_retype with (B:=a_Star); [exact Hunique|eassumption|exact a2|].
    destruct (ann_cpi_inv _ _ _ _ a2) as [_ [_ [L0 Hbody]]].
    cbn. eapply E_CPiCong with (L:=union L L0); try assumption.
    + intros c Hc.
      pose proof (H0 c ltac:(fsetdec) a_Star (Hbody c ltac:(fsetdec))) as Heq.
      implicit_equality_from Heq.
      * apply erase_co_open.
      * apply erase_cov_cast_open with (g:=g1). eauto using AtomSetImpl.union_2.
      * alpha_reflexivity.
    + exact (implicit_head_classifiers _ _ _ H1).
  - destruct (ann_cabs_inv _ _ _ _ H5) as [T [L0 [Ha [Hw Hbody]]]].
    apply DefEq_alpha with (w0:=erase_context G) (w2:=a_UCAbs (erase_tm a1))
      (w3:=a_UCAbs (erase_tm a3)) (w4:=a_CPi (erase_constraint phi1) (erase_tm T));
      try alpha_reflexivity.
    + now apply erase_alpha_tm in Ha.
    + eapply E_CAbsCong with (L:=union L L0).
      * intros c Hc.
        pose proof (H0 c ltac:(fsetdec) _ (Hbody c ltac:(fsetdec))) as Heq.
        implicit_equality_from Heq.
        -- apply erase_co_open.
        -- apply erase_cov_cast_open with (g:=g1). eauto using AtomSetImpl.union_2.
        -- apply erase_co_open.
      * exact (implicit_head_classifiers _ _ _ (Hkind _ _ _ H1)).
  - destruct (ann_capp_inv _ _ _ _ H5) as [l [r [K [T [Hfun [Hco Ha]]]]]].
    destruct (ann_cpi_inv _ _ _ _ (ann_typing_kind _ _ _ Hfun)) as [_ [Hwff _]].
    destruct (Hequnique _ _ _ _ _ _ _ a0 Hco) as [Hal Har].
    assert (Harg : AnnTyping G a2 K).
    { apply AnnTyping_alpha with (w0:=G) (w1:=l) (w2:=K);
        [alpha_reflexivity|assumption|alpha_reflexivity|exact (proj1 (ann_wff_components _ _ _ _ Hwff))]. }
    assert (Htype : alpha_tm (erase_tm A0) (open_tm_wrt_co (erase_tm T) g_Triv)).
    { eapply alpha_tm_trans with (b:=erase_tm (open_tm_wrt_co T g2));
        [now apply erase_alpha_tm|apply erase_open]. }
    apply DefEq_alpha with (w0:=erase_context G) (w2:=a_CApp (erase_tm a1) g_Triv)
      (w3:=a_CApp (erase_tm b1) g_Triv) (w4:=open_tm_wrt_co (erase_tm T) g_Triv);
      try alpha_reflexivity; [assumption|].
    eapply E_CAppCong.
    + exact (H _ Hfun).
    + rewrite erase_context_dom.
      pose proof (H0 K Harg) as HargEq.
      implicit_equality_from HargEq.
      * now apply erase_alpha_tm, alpha_tm_sym.
      * now apply erase_alpha_tm, alpha_tm_sym.
      * alpha_reflexivity.
  - pose proof (proj1 ((proj2 ann_eq_head_kinds) _ _ _ _ _ a0)) as Hty.
    cbn [kind_head] in Hty.
    assert (Hv : AnnTyping G (open_tm_wrt_co B1 g2) a_Star)
      by (eapply ann_open_kind; eassumption).
    eapply erased_eq_retype with (B:=a_Star); [exact Hunique|eassumption|exact Hv|].
    apply DefEq_alpha with (w0:=erase_context G)
      (w2:=open_tm_wrt_co (erase_tm B1) g_Triv)
      (w3:=open_tm_wrt_co (erase_tm B2) g_Triv) (w4:=a_Star);
      [alpha_reflexivity|apply erase_open|apply erase_open|alpha_reflexivity|].
    destruct ((proj2 ann_eq_head_kinds) _ _ _ _ _ a0) as [_ HtyRight].
    eapply E_CPiSnd.
    + exact (H a_Star Hty).
    + rewrite erase_context_dom. apply (H0 A).
      exact (proj1 (ann_wff_components _ _ _ _ (ann_cpi_domain _ _ _ _ Hty))).
    + rewrite erase_context_dom. apply (H1 B).
      exact (proj1 (ann_wff_components _ _ _ _ (ann_cpi_domain _ _ _ _ HtyRight))).
  - match goal with
    | His : AnnIso _ _ _ (Eq _ _ A) (Eq _ _ B) |- _ =>
      destruct ((proj1 ann_eq_head_kinds) _ _ _ _ _ His) as [Hp Hq]
    end.
    eapply erased_eq_retype with (B:=B); [exact Hunique|eassumption|exact (proj1 (ann_wff_components _ _ _ _ Hq))|].
    eapply E_Cast; [|eassumption].
    apply (H A). exact (proj1 (ann_wff_components _ _ _ _ Hp)).
  - match goal with
    | His : AnnIso _ _ _ (Eq _ _ A) _ |- _ =>
      pose proof (proj2 (proj2 (ann_prop_heads _ _ _ _ (proj1 ((proj1 ann_eq_head_kinds) _ _ _ _ _ His))))) as HT
    end.
    eapply erased_eq_retype with (B:=a_Star); [exact Hunique|eassumption|exact HT|].
    eapply E_IsoSnd; eassumption.
  - apply DefEq_alpha with (w0:=erase_context w0) (w2:=erase_tm w3) (w3:=erase_tm w4)
      (w4:=erase_tm A); try (now apply erase_context_alpha || now apply erase_alpha_tm || alpha_reflexivity).
    apply (H A).
    apply AnnTyping_alpha with (w0:=v0) (w1:=v3) (w2:=A);
      [now apply alpha_context_sym|now apply alpha_tm_sym|alpha_reflexivity|assumption].
  - split; [constructor|intros; now apply erase_context_binding].
  - split; [|intros; now apply erase_context_binding].
    cbn. apply E_ConsTm; try tauto. now rewrite erase_context_dom.
  - split; [|intros; now apply erase_context_binding].
    cbn. apply E_ConsCo; try tauto. now rewrite erase_context_dom.
  - split; [|intros; now apply erase_context_binding].
    eapply Ctx_alpha with (w0:=erase_context w0); [now apply erase_context_alpha|tauto].
  - exact (conj HT (conj HW (conj HI (conj HE HC)))).
Qed.


Inductive BaseTyping : context -> tm -> tm -> Prop  :=

 | Base_Star : forall (G:context),
     AnnCtx G ->
     BaseTyping G a_Star a_Star

 | Base_Var : forall (G:context) (x:tmvar) (A:tm),
     AnnCtx G ->
      binds  x  (Tm  A )  G  ->
     BaseTyping G (a_Var_f x) A

 | Base_Pi : forall (bn_B:atom) (L:vars) (G:context) (rho:relflag) (A B:tm),
      ( forall x , x \notin  L  -> AnnTyping  (( x ~ Tm  A ) ++  G )   ( instantiate_tm bn_B B (a_Var_f x) )  a_Star )  ->
      ( AnnTyping G A a_Star )  ->
     BaseTyping G (a_Pi rho A bn_B B) a_Star

 | Base_Abs : forall (bn_a bn_B:atom) (L:vars) (G:context) (rho:relflag) (A a B:tm),
      ( AnnTyping G A a_Star )  ->
      ( forall x , x \notin  L  -> AnnTyping  (( x ~ Tm  A ) ++  G )   ( instantiate_tm bn_a a (a_Var_f x) )   ( instantiate_tm bn_B B (a_Var_f x) )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( instantiate_tm bn_a a (a_Var_f x) )  )  )  ->
     BaseTyping G (a_Abs rho A bn_a a) (a_Pi rho A bn_B B)

 | Base_App : forall (bn_B:atom) (G:context) (b:tm) (rho:relflag) (a B A:tm),
     AnnTyping G b (a_Pi rho A bn_B B) ->
     AnnTyping G a A ->
     BaseTyping G (a_App b rho a)  (instantiate_tm bn_B B   a )

 | Base_Conv : forall (G:context) (a:tm) (g:co) (B A:tm),
     AnnTyping G a A ->
     AnnDefEq G  (dom  G )  g A B ->
     AnnTyping G B a_Star ->
     BaseTyping G (a_Conv a g) B

 | Base_CPi : forall (L:vars) (G:context) (phi:constraint) (B:tm),
      ( AnnPropWff G phi )  ->
      ( forall c , c \notin  L  -> AnnTyping  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
     BaseTyping G (a_CPi phi B) a_Star

 | Base_CAbs : forall (L:vars) (G:context) (phi:constraint) (a B:tm),
      ( AnnPropWff G phi )  ->
      ( forall c , c \notin  L  -> AnnTyping  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
     BaseTyping G (a_CAbs phi a) (a_CPi phi B)

 | Base_CApp : forall (G:context) (a1:tm) (g:co) (B a b A1:tm),
     AnnTyping G a1 (a_CPi (Eq a b A1) B) ->
     AnnDefEq G  (dom  G )  g a b ->
     BaseTyping G (a_CApp a1 g)  (open_tm_wrt_co  B   g )

 | Base_Fam : forall (G:context) (F:tyfam) (A a:tm),
     AnnCtx G ->
      binds  F  (Ax  a A )   an_toplevel   ->
      ( AnnTyping  nil  A a_Star )  ->
     BaseTyping G (a_Fam F) A
.

Inductive BaseIso : context -> available_props -> co -> constraint -> constraint -> Prop  :=

 | Base_PropCong : forall (G:context) (D:available_props) (g1:co) (A:tm) (g2:co) (A1 B1 A2 B2:tm),
     AnnDefEq G D g1 A1 A2 ->
     AnnDefEq G D g2 B1 B2 ->
     AnnPropWff G (Eq A1 B1 A) ->
     AnnPropWff G (Eq A2 B2 A) ->
     BaseIso G D  ( (g_EqCong g1 A g2) )   ( (Eq A1 B1 A) )   ( (Eq A2 B2 A) )

 | Base_CPiFst : forall (G:context) (D:available_props) (g:co) (phi1 phi2:constraint) (A2 B2:tm),
     AnnDefEq G D g (a_CPi phi1 A2) (a_CPi phi2 B2) ->
     BaseIso G D (g_CPiFst g) phi1 phi2

 | Base_IsoSym : forall (G:context) (D:available_props) (g:co) (phi2 phi1:constraint),
     AnnIso G D g phi1 phi2 ->
     BaseIso G D (g_Sym g) phi2 phi1

 | Base_IsoConv : forall (G:context) (D:available_props) (a1 a2 A a1' a2' B:tm) (g:co),
     AnnDefEq G D g A B ->
     AnnPropWff G (Eq a1 a2 A) ->
     AnnPropWff G (Eq a1' a2' B) ->
      (alpha_tm (erase_tm  a1) (erase_tm  a1'))  ->
      (alpha_tm (erase_tm  a2) (erase_tm  a2'))  ->
     BaseIso G D (g_IsoConv  ( (Eq a1 a2 A) )   ( (Eq a1' a2' B) )  g)  ( (Eq a1 a2 A) )   ( (Eq a1' a2' B) )
.

Inductive BaseDefEq : context -> available_props -> co -> tm -> tm -> Prop  :=

 | Base_Assn : forall (G:context) (D:available_props) (c:covar) (a b A:tm),
     AnnCtx G ->
      binds  c  (Co  (Eq a b A) )  G  ->
      AtomSetImpl.In  c   D  ->
     BaseDefEq G D (g_Var_f c) a b

 | Base_Refl : forall (G:context) (D:available_props) (a A:tm),
     AnnTyping G a A ->
     BaseDefEq G D (g_Refl a) a a

 | Base_EraseEq : forall (G:context) (D:available_props) (a b:tm) (g:co) (A B:tm),
     AnnTyping G a A ->
     AnnTyping G b B ->
      (alpha_tm (erase_tm  a) (erase_tm  b))  ->
     AnnDefEq G  (dom  G )  g A B ->
     BaseDefEq G D (g_Refl2 a b g) a b

 | Base_Sym : forall (G:context) (D:available_props) (g:co) (a b B A:tm) (g1:co),
     AnnTyping G b B ->
     AnnTyping G a A ->
      ( AnnDefEq G  (dom  G )  g1 B A )  ->
     AnnDefEq G D g b a ->
     BaseDefEq G D (g_Sym g) a b

 | Base_Trans : forall (G:context) (D:available_props) (g1 g2:co) (a b a1 A A1:tm) (g3:co),
     AnnDefEq G D g1 a a1 ->
     AnnDefEq G D g2 a1 b ->
      ( AnnTyping G a A )  ->
      ( AnnTyping G a1 A1 )  ->
      ( AnnDefEq G  (dom  G )  g3 A A1 )  ->
     BaseDefEq G D  ( (g_Trans g1 g2) )  a b

 | Base_Beta : forall (G:context) (D:available_props) (a1 a2 B0 B1:tm),
     AnnTyping G a1 B0 ->
     AnnTyping G a2 B1 ->
      (alpha_tm (erase_tm  B0) (erase_tm  B1))  ->
     Beta  (erase_tm  a1 )   (erase_tm  a2 )  ->
     BaseDefEq G D (g_Beta a1 a2) a1 a2

 | Base_PiCong : forall (bn_B1 bn_B2 bn_B3 bn_g2:atom) (L:vars) (G:context) (D:available_props) (rho:relflag) (g1 g2:co) (A1 B1 A2 B3 B2:tm),
     AnnDefEq G D g1 A1 A2 ->
      ( forall x , x \notin  L  -> AnnDefEq  (( x ~ Tm  A1 ) ++  G )  D  ( instantiate_co bn_g2 g2 (a_Var_f x) )   ( instantiate_tm bn_B1 B1 (a_Var_f x) )    (instantiate_tm bn_B2 B2   (a_Var_f x) )   )  ->
      ( forall x , x \notin  L  ->  (alpha_tm (instantiate_tm bn_B3 B3 (a_Var_f x)) (instantiate_tm bn_B2 B2   (a_Conv (a_Var_f x) (g_Sym g1)))) )  ->
     AnnTyping G (a_Pi rho A1 bn_B1 B1) a_Star ->
     AnnTyping G (a_Pi rho A1 bn_B2 B2) a_Star ->
     AnnTyping G (a_Pi rho A2 bn_B3 B3) a_Star ->
     BaseDefEq G D (g_PiCong rho g1 bn_g2 g2)  ( (a_Pi rho A1 bn_B1 B1) )   ( (a_Pi rho A2 bn_B3 B3) )

 | Base_AbsCong : forall (bn_b2 bn_b1 bn_b3 bn_g2:atom) (L:vars) (G:context) (D:available_props) (rho:relflag) (g1 g2:co) (A1 b1 A2 b3 b2 B:tm),
     AnnDefEq G D g1 A1 A2 ->
      ( forall x , x \notin  L  -> AnnDefEq  (( x ~ Tm  A1 ) ++  G )  D  ( instantiate_co bn_g2 g2 (a_Var_f x) )   ( instantiate_tm bn_b1 b1 (a_Var_f x) )    (instantiate_tm bn_b2 b2   (a_Var_f x) )   )  ->
      ( forall x , x \notin  L  ->  (alpha_tm (instantiate_tm bn_b3 b3 (a_Var_f x)) (instantiate_tm bn_b2 b2   (a_Conv (a_Var_f x) (g_Sym g1)))) )  ->
      ( AnnTyping G A1 a_Star )  ->
     AnnTyping G A2 a_Star ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( instantiate_tm bn_b1 b1 (a_Var_f x) )  )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( instantiate_tm bn_b3 b3 (a_Var_f x) )  )  )  ->
      ( AnnTyping G  ( (a_Abs rho A1 bn_b2 b2) )  B )  ->
     BaseDefEq G D  ( (g_AbsCong rho g1 bn_g2 g2) )   ( (a_Abs rho A1 bn_b1 b1) )   ( (a_Abs rho A2 bn_b3 b3) )

 | Base_AppCong : forall (G:context) (D:available_props) (g1:co) (rho:relflag) (g2:co) (a1 a2 b1 b2 A B:tm) (g3:co),
     AnnDefEq G D g1 a1 b1 ->
     AnnDefEq G D g2 a2 b2 ->
     AnnTyping G (a_App a1 rho a2) A ->
     AnnTyping G (a_App b1 rho b2) B ->
      ( AnnDefEq G  (dom  G )  g3 A B )  ->
     BaseDefEq G D (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)

 | Base_PiFst : forall (bn_B1 bn_B2:atom) (G:context) (D:available_props) (g:co) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     AnnDefEq G D g (a_Pi rho A1 bn_B1 B1) (a_Pi rho A2 bn_B2 B2) ->
     BaseDefEq G D (g_PiFst g) A1 A2

 | Base_PiSnd : forall (bn_B1 bn_B2:atom) (G:context) (D:available_props) (g1 g2:co) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     AnnDefEq G D g1 (a_Pi rho A1 bn_B1 B1) (a_Pi rho A2 bn_B2 B2) ->
     AnnDefEq G D g2 a1 a2 ->
     AnnTyping G a1 A1 ->
     AnnTyping G a2 A2 ->
     BaseDefEq G D (g_PiSnd g1 g2)   (instantiate_tm bn_B1 B1   a1 )     (instantiate_tm bn_B2 B2   a2 )

 | Base_CPiCong : forall (L:vars) (G:context) (D:available_props) (g1 g3:co) (phi1:constraint) (B1:tm) (phi2:constraint) (B3 B2:tm),
     AnnIso G D g1 phi1 phi2 ->
      ( forall c , c \notin  L  -> AnnDefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co B1 (g_Var_f c) )    (open_tm_wrt_co  B2   (g_Var_f c) )   )  ->
      ( forall c , c \notin  L  ->  (alpha_tm (open_tm_wrt_co B3 (g_Var_f c)) (open_tm_wrt_co  B2   (g_Cast (g_Var_f c) (g_Sym g1)))) )  ->
     AnnTyping G (a_CPi phi1 B1) a_Star ->
      ( AnnTyping G (a_CPi phi2 B3) a_Star )  ->
     AnnTyping G (a_CPi phi1 B2) a_Star ->
     BaseDefEq G D  ( (g_CPiCong g1 g3) )   ( (a_CPi phi1 B1) )   ( (a_CPi phi2 B3) )

 | Base_CAbsCong : forall (L:vars) (G:context) (D:available_props) (g1 g3 g4:co) (phi1:constraint) (a1:tm) (phi2:constraint) (a3 a2 B1 B B2:tm),
     AnnIso G D g1 phi1 phi2 ->
      ( forall c , c \notin  L  -> AnnDefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co a1 (g_Var_f c) )    (open_tm_wrt_co  a2   (g_Var_f c) )   )  ->
      ( forall c , c \notin  L  ->  (alpha_tm (open_tm_wrt_co a3 (g_Var_f c)) (open_tm_wrt_co  a2   (g_Cast (g_Var_f c) (g_Sym g1)))) )  ->
     AnnTyping G  ( (a_CAbs phi1 a1) )  (a_CPi phi1 B1) ->
     AnnTyping G  ( (a_CAbs phi1 a2) )  B ->
     AnnTyping G  ( (a_CAbs phi2 a3) )  (a_CPi phi2 B2) ->
     AnnDefEq G  (dom  G )  g4 (a_CPi phi1 B1) (a_CPi phi2 B2) ->
     BaseDefEq G D  ( (g_CAbsCong g1 g3 g4) )   ( (a_CAbs phi1 a1) )   ( (a_CAbs phi2 a3) )

 | Base_CAppCong : forall (G:context) (D:available_props) (g1 g2 g3:co) (a1 b1 a2 b2 a3 b3 A B:tm) (g4:co),
     AnnDefEq G D g1 a1 b1 ->
     AnnDefEq G  (dom  G )  g2 a2 b2 ->
     AnnDefEq G  (dom  G )  g3 a3 b3 ->
     AnnTyping G (a_CApp a1 g2) A ->
     AnnTyping G (a_CApp b1 g3) B ->
      ( AnnDefEq G  (dom  G )  g4 A B )  ->
     BaseDefEq G D (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)

 | Base_CPiSnd : forall (G:context) (D:available_props) (g1 g2 g3:co) (B1 B2 a a' A b b' B:tm),
     AnnDefEq G D g1  ( (a_CPi (Eq a a' A) B1) )   ( (a_CPi (Eq b b' B) B2) )  ->
     AnnDefEq G  (dom  G )  g2 a a' ->
     AnnDefEq G  (dom  G )  g3 b b' ->
     BaseDefEq G D (g_CPiSnd g1 g2 g3)  (open_tm_wrt_co  B1   g2 )   (open_tm_wrt_co  B2   g3 )

 | Base_Cast : forall (G:context) (D:available_props) (g1 g2:co) (b b' a a' A B:tm),
     AnnDefEq G D g1 a a' ->
     AnnIso G D g2 (Eq a a' A) (Eq b b' B) ->
     BaseDefEq G D (g_Cast g1 g2) b b'

 | Base_IsoSnd : forall (G:context) (D:available_props) (g:co) (A B a a' b b':tm),
     AnnIso G D g  ( (Eq a a' A) )   ( (Eq b b' B) )  ->
     BaseDefEq G D (g_IsoSnd g) A B
.

Lemma alpha_context_trans : forall G H J, alpha_context G H -> alpha_context H J -> alpha_context G J.
Proof.
  intros G H J Hl. revert J.
  induction Hl as [|[x s] [y t] G H [Hx Hst] Hctx IH]; intros J Hr.
  - inversion Hr; constructor.
  - inversion Hr as [|p [z u] G' J' [Hy Htu] Hlast]; subst.
    constructor; [|now apply IH].
    split; [cbn in *; congruence|eapply alpha_sort_trans; eassumption].
Qed.

Lemma code_constraint_trans : forall a b c,
  alpha_constraint a b -> alpha_constraint b c -> alpha_constraint a c.
Proof. intros a b c; rewrite !alpha_constraint_encode; congruence. Qed.

Ltac code_alpha_chain alpha :=
  match alpha with
  | alpha_tm => solve [eapply alpha_tm_trans; eassumption | alpha_reflexivity]
  | alpha_co => solve [eapply alpha_co_trans; eassumption | alpha_reflexivity]
  | alpha_constraint => solve [eapply code_constraint_trans; eassumption | alpha_reflexivity]
  | alpha_context => solve [eapply alpha_context_trans; eassumption | alpha_reflexivity]
  end.

Local Hint Constructors BaseTyping BaseDefEq BaseIso : base_judgment.

Lemma typing_base : forall G a A, AnnTyping G a A ->
  exists H b B, alpha_context G H /\ alpha_tm a b /\ alpha_tm A B /\ BaseTyping H b B.
Proof.
  intros G a A HT; induction HT;
    try solve [do 3 eexists; repeat split; try alpha_reflexivity; eauto with base_judgment].
  destruct IHHT as [H0' [b' [B' [Hc [Ha [Htype Hv]]]]]].
  exists H0',b',B'. repeat split;
    eauto using alpha_context_trans, alpha_tm_trans.
Qed.

Lemma equality_base : forall G D g a b, AnnDefEq G D g a b ->
  exists H h c d, alpha_context G H /\ alpha_co g h /\ alpha_tm a c /\ alpha_tm b d /\ BaseDefEq H D h c d.
Proof.
  intros G D g a b HE; induction HE;
    try solve [do 4 eexists; repeat split; try alpha_reflexivity; eauto with base_judgment].
  destruct IHHE as [H0' [h' [c' [d' [Hc [Hg [Ha [Hb Hv]]]]]]]].
  exists H0',h',c',d'. repeat split;
    eauto using alpha_context_trans, alpha_co_trans, alpha_tm_trans.
Qed.

Lemma iso_base : forall G D g p q, AnnIso G D g p q ->
  exists H h r s, alpha_context G H /\ alpha_co g h /\ alpha_constraint p r /\ alpha_constraint q s /\ BaseIso H D h r s.
Proof.
  intros G D g p q HI; induction HI;
    try solve [do 4 eexists; repeat split; try alpha_reflexivity; eauto with base_judgment].
  destruct IHHI as [H0' [h' [r' [s' [Hc [Hg [Ha [Hb Hv]]]]]]]].
  exists H0',h',r',s'. repeat split;
    eauto using alpha_context_trans, alpha_co_trans, code_constraint_trans.
Qed.

Lemma ann_uniq_context : forall G, AnnCtx G -> uniq G.
Proof.
  intros G H; induction H.
  - constructor.
  - simpl. constructor; auto.
  - simpl. constructor; auto.
  - revert IHAnnCtx; clear H0. induction H as [|[x s] [y t] G H [Hkey Hal] Hctx IH]; intro Huniq.
    + constructor.
    + cbn in Hkey. subst y. inversion Huniq; subst.
      constructor; [apply IH; assumption|].
      rewrite (alpha_context_dom _ _ Hctx). assumption.
Qed.

Lemma alpha_annotated_binding : forall G H x s t,
  AnnCtx H -> alpha_context G H -> binds x s G -> binds x t H ->
  alpha_sort s t.
Proof.
  intros G H x s t Hwf Hal Hs Ht.
  destruct (alpha_context_binds _ _ Hal _ _ Hs) as [t' [Ht' Hal']].
  assert (t'=t) by (eapply binds_unique; [exact Ht'|exact Ht|apply ann_uniq_context; exact Hwf]).
  now subst.
Qed.

Lemma close_equal_tm_bodies : forall b1 b2 a1 a2 x,
  x `notin` support_tm a1 -> x `notin` support_tm a2 ->
  encode_tm nil (instantiate_tm b1 a1 (a_Var_f x)) =
  encode_tm nil (instantiate_tm b2 a2 (a_Var_f x)) ->
  encode_tm (b1::nil) a1 = encode_tm (b2::nil) a2.
Proof.
  intros b1 b2 a1 a2 x H1 H2 H.
  rewrite !encode_instantiate_var in H.
  apply (f_equal (edit_tm (close_term_code x) 0 0)) in H.
  rewrite !close_term_open_tm in H; auto.
  - exact (proj1 ((proj1 fresh_encoded_names) a2 (b2::nil) x 0 0 H2)).
  - exact (proj1 ((proj1 fresh_encoded_names) a1 (b1::nil) x 0 0 H1)).
Qed.

Lemma close_equal_co_bodies : forall a b x,
  x `notin` support_tm a -> x `notin` support_tm b ->
  encode_tm nil (open_tm_wrt_co a (g_Var_f x)) =
  encode_tm nil (open_tm_wrt_co b (g_Var_f x)) ->
  encode_tm nil a = encode_tm nil b.
Proof.
  intros a b x H1 H2 H.
  rewrite !encode_simple_open_tm in H by apply safe_cov.
  change (encode_co nil (g_Var_f x)) with (g_Var_f x) in H.
  apply (f_equal (edit_tm (close_co_code x) 0 0)) in H.
  rewrite !close_co_open_tm in H; auto.
  - exact (proj2 ((proj1 fresh_encoded_names) b nil x 0 0 H2)).
  - exact (proj2 ((proj1 fresh_encoded_names) a nil x 0 0 H1)).
Qed.

Lemma co_open_binder_view : forall b1 b2 g1 g2 x,
  encode_co (b1::nil) g1 = encode_co (b2::nil) g2 ->
  encode_co nil (instantiate_co b1 g1 (a_Var_f x)) =
  encode_co nil (instantiate_co b2 g2 (a_Var_f x)).
Proof. intros. rewrite !encode_instantiate_co_var, H. reflexivity. Qed.

Lemma co_open_cov_view : forall g1 g2 x,
  encode_co nil g1 = encode_co nil g2 ->
  encode_co nil (open_co_wrt_co g1 (g_Var_f x)) =
  encode_co nil (open_co_wrt_co g2 (g_Var_f x)).
Proof. intros. rewrite !encode_open_co_co, H. reflexivity. Qed.

Definition typing_functional G a A :=
  forall H t T, alpha_context G H -> encode_tm nil a = encode_tm nil t ->
    AnnTyping H t T -> encode_tm nil A = encode_tm nil T.

Definition equality_functional G g a b :=
  forall H E h l r, alpha_context G H -> encode_co nil g = encode_co nil h ->
    AnnDefEq H E h l r -> encode_tm nil a = encode_tm nil l /\ encode_tm nil b = encode_tm nil r.

Definition iso_functional G g a b :=
  forall H E h l r, alpha_context G H -> encode_co nil g = encode_co nil h ->
    AnnIso H E h l r ->
    encode_constraint nil a = encode_constraint nil l /\ encode_constraint nil b = encode_constraint nil r.

Ltac deterministic_alpha :=
  match goal with
  | Hctx : alpha_context ?G ?W, HR : alpha_context ?G ?J,
    IH : forall H t T, alpha_context ?W H -> _ -> AnnTyping H t T -> _,
    Hand : AnnTyping ?J ?t ?T |- _ =>
    let HWJ := fresh "HWJ" in
    assert (HWJ : alpha_context W J) by exact (alpha_context_trans W G J (alpha_context_sym G W Hctx) HR);
    repeat match goal with H : alpha_tm _ _ |- _ => apply alpha_tm_encode in H end;
    let HT := fresh in
    pose proof (IH J t T HWJ ltac:(congruence) Hand) as HT; congruence
  | Hctx : alpha_context ?G ?W, HR : alpha_context ?G ?J,
    IH : forall H E h l r, alpha_context ?W H -> _ -> AnnDefEq H E h l r -> _,
    Hand : AnnDefEq ?J ?E ?h ?l ?r |- _ =>
    let HWJ := fresh "HWJ" in
    assert (HWJ : alpha_context W J) by exact (alpha_context_trans W G J (alpha_context_sym G W Hctx) HR);
    repeat match goal with H : alpha_tm _ _ |- _ => apply alpha_tm_encode in H end;
    repeat match goal with H : alpha_co _ _ |- _ => apply alpha_co_encode in H end;
    destruct (IH J E h l r HWJ ltac:(congruence) Hand);
    split; congruence
  | Hctx : alpha_context ?G ?W, HR : alpha_context ?G ?J,
    IH : forall H E h l r, alpha_context ?W H -> _ -> AnnIso H E h l r -> _,
    Hand : AnnIso ?J ?E ?h ?l ?r |- _ =>
    let HWJ := fresh "HWJ" in
    assert (HWJ : alpha_context W J) by exact (alpha_context_trans W G J (alpha_context_sym G W Hctx) HR);
    repeat match goal with H : alpha_constraint _ _ |- _ => apply alpha_constraint_encode in H end;
    repeat match goal with H : alpha_co _ _ |- _ => apply alpha_co_encode in H end;
    destruct (IH J E h l r HWJ ltac:(congruence) Hand);
    split; congruence
  end.

Ltac typing_right_base :=
  match goal with
  | Hctx : alpha_context ?G ?J, Hcode : encode_tm nil ?s = encode_tm nil ?a,
    H : AnnTyping ?J ?a ?A |- _ =>
    let W := fresh "W" in let t := fresh "t" in let T := fresh "T" in
    let Hw := fresh "Hw" in let Ha := fresh "Ha" in let HA := fresh "HA" in
    let HV := fresh "HV" in let Gctx := fresh "Gctx" in let Hwf := fresh "Hwf" in
    destruct (typing_base _ _ _ H) as [W [t [T [Hw [Ha [HA HV]]]]]];
    pose proof (alpha_context_trans _ _ _ Hctx Hw) as Gctx;
    assert (Hwf : AnnCtx W) by (eapply AnnCtx_alpha; [exact (alpha_context_sym _ _ Hw) |
       exact ((proj1 (proj2 ann_ctx_of_judgments)) _ _ _ H)]);
    apply alpha_tm_encode in Ha, HA; rewrite Ha in Hcode; rewrite HA;
    clear Hctx H HA Ha Hw; destruct HV
  end.

Ltac equation_right_base :=
  match goal with
  | Hctx : alpha_context ?G ?J, Hcode : encode_co nil ?s = encode_co nil ?h,
    H : AnnDefEq ?J ?E ?h ?a ?b |- _ =>
    let W := fresh "W" in let g := fresh "g" in let l := fresh "l" in let r := fresh "r" in
    let Hw := fresh "Hw" in let Hg := fresh "Hg" in let Hl := fresh "Hl" in let Hr := fresh "Hr" in
    let HV := fresh "HV" in let Gctx := fresh "Gctx" in let Hwf := fresh "Hwf" in
    destruct (equality_base _ _ _ _ _ H) as [W [g [l [r [Hw [Hg [Hl [Hr HV]]]]]]]];
    pose proof (alpha_context_trans _ _ _ Hctx Hw) as Gctx;
    assert (Hwf : AnnCtx W) by (eapply AnnCtx_alpha; [exact (alpha_context_sym _ _ Hw) |
       exact ((proj2 (proj2 (proj2 ann_ctx_of_judgments))) _ _ _ _ _ H)]);
    apply alpha_co_encode in Hg; apply alpha_tm_encode in Hl,Hr;
    rewrite Hg in Hcode; rewrite Hl,Hr;
    clear Hctx H Hg Hl Hr Hw; destruct HV
  end.

Ltac iso_right_base :=
  match goal with
  | Hctx : alpha_context ?G ?J, Hcode : encode_co nil ?s = encode_co nil ?h,
    H : AnnIso ?J ?E ?h ?a ?b |- _ =>
    let W := fresh "W" in let g := fresh "g" in let l := fresh "l" in let r := fresh "r" in
    let Hw := fresh "Hw" in let Hg := fresh "Hg" in let Hl := fresh "Hl" in let Hr := fresh "Hr" in
    let HV := fresh "HV" in let Gctx := fresh "Gctx" in
    destruct (iso_base _ _ _ _ _ H) as [W [g [l [r [Hw [Hg [Hl [Hr HV]]]]]]]];
    pose proof (alpha_context_trans _ _ _ Hctx Hw) as Gctx;
    apply alpha_co_encode in Hg; apply alpha_constraint_encode in Hl,Hr;
    rewrite Hg in Hcode; rewrite Hl,Hr;
    clear Hctx H Hg Hl Hr Hw; destruct HV
  end.

Ltac add_compare eqproof :=
  let Tp := type of eqproof in
  lazymatch Tp with
  | _ = _ =>
    tryif (match goal with H : Tp |- _ => idtac end) then fail
    else let H := fresh "Hcompare" in pose proof eqproof as H
  | ?A /\ ?B =>
    tryif (match goal with H : A, I : B |- _ => idtac end) then fail
    else let H := fresh "Hcompare" in let I := fresh "Hcompare" in destruct eqproof as [H I]
  end.

Ltac compare_ordinary :=
  repeat match goal with
  | IH : forall J t T, alpha_context ?G J -> encode_tm nil ?l = encode_tm nil t ->
                          AnnTyping J t T -> _,
    Hctx : alpha_context ?G ?J, HT : AnnTyping ?J ?t ?T |- _ =>
    let proof := constr:(IH J t T Hctx ltac:(congruence) HT) in add_compare proof
  | IH : forall J E h l r, alpha_context ?G J -> encode_co nil ?g = encode_co nil h ->
                           AnnDefEq J E h l r -> _,
    Hctx : alpha_context ?G ?J, HT : AnnDefEq ?J ?E ?h ?l ?r |- _ =>
    let proof := constr:(IH J E h l r Hctx ltac:(congruence) HT) in add_compare proof
  | IH : forall J E h l r, alpha_context ?G J -> encode_co nil ?g = encode_co nil h ->
                           AnnIso J E h l r -> _,
    Hctx : alpha_context ?G ?J, HT : AnnIso ?J ?E ?h ?l ?r |- _ =>
    let proof := constr:(IH J E h l r Hctx ltac:(congruence) HT) in add_compare proof
  end.

Lemma aligned_cast_term_code : forall k j a b x g h,
  encode_tm (k::nil) a = encode_tm (j::nil) b ->
  encode_co nil g = encode_co nil h -> safe_co g -> safe_co h ->
  encode_tm nil (instantiate_tm k a (a_Conv (a_Var_f x) (g_Sym g))) =
  encode_tm nil (instantiate_tm j b (a_Conv (a_Var_f x) (g_Sym h))).
Proof.
  intros. rewrite !encode_inst_tm_with by (split; [exact I|assumption]).
  cbn [encode_tm encode_co binder_index]. congruence.
Qed.

Lemma aligned_cast_co_code : forall a b x g h,
  encode_tm nil a = encode_tm nil b ->
  encode_co nil g = encode_co nil h ->
  encode_tm nil (open_tm_wrt_co a (g_Cast (g_Var_f x) (g_Sym g))) =
  encode_tm nil (open_tm_wrt_co b (g_Cast (g_Var_f x) (g_Sym h))).
Proof. intros. rewrite !encode_open_tm_co. cbn [encode_co]. congruence. Qed.

Lemma ann_deterministic :
  (forall G a A, AnnTyping G a A -> typing_functional G a A) /\
  (forall G D g p q, AnnIso G D g p q -> iso_functional G g p q) /\
  (forall G D g a b, AnnDefEq G D g a b -> equality_functional G g a b).
Proof.
  destruct (ann_ind (fun _ _ _ => True)
    (fun G a A _ => typing_functional G a A)
    (fun G _ g p q _ => iso_functional G g p q)
    (fun G _ g a b _ => equality_functional G g a b)
    (fun _ _ => True)) as [_ [HT [HI [HE _]]]].
  all: try exact (conj HT (conj HI HE)).
  all: intros; try exact I.
  all: unfold typing_functional, iso_functional, equality_functional in *.
  all: intros; try solve [deterministic_alpha].
  all: try first [typing_right_base|equation_right_base|iso_right_base].
  all: cbn [encode_tm encode_co encode_constraint binder_index] in *; try discriminate.
  all: try match goal with H : _ = _ |- _ => injection H; intros; clear H end.
  all: subst.
  all: try solve [congruence|split; congruence].
  all: try (timeout 1 compare_ordinary).
  all: try solve [congruence|split; congruence].
  all: cbn [encode_tm encode_co encode_constraint binder_index] in *.
  all: try solve [congruence|split; congruence].
  all: try solve [rewrite !encode_inst_tm_with by annotation_scoped; congruence
                 |rewrite !encode_open_tm_co; congruence
                 |split; rewrite !encode_inst_tm_with by annotation_scoped; congruence
                 |split; rewrite !encode_open_tm_co; congruence].
  - match goal with Hs : binds ?x (Tm ?A) ?G, Ht : binds ?x (Tm ?B) ?J,
      Hc : alpha_context ?G ?J, Hv : AnnCtx ?J |- _ =>
      apply alpha_tm_encode; exact (alpha_annotated_binding _ _ _ _ _ Hv Hc Hs Ht)
    end.
  - destruct (atom_fresh (union L (union L0 (union (support_tm B) (support_tm B0))))) as [x Hx].
    f_equal; [assumption|].
    apply (close_equal_tm_bodies bn_B bn_B0 B B0 x); try fsetdec.
    eapply H0 with (H:=(x,Tm A0)::G0) (t:=instantiate_tm bn_a0 a2 (a_Var_f x)); try fsetdec.
    + constructor; [|assumption]. split; cbn; [reflexivity|now apply alpha_tm_encode].
    + apply alpha_tm_encode. now apply binder_open_alpha.
    + apply H4. fsetdec.
  - destruct (atom_fresh (union L (union L0 (union (support_tm B) (support_tm B0))))) as [x Hx].
    f_equal; [assumption|].
    apply (close_equal_co_bodies B B0 x); try fsetdec.
    eapply H0 with (H:=(x,Co phi0)::G0) (t:=open_tm_wrt_co a2 (g_Var_f x)); try fsetdec.
    + constructor; [|assumption]. split; cbn; [reflexivity|now apply alpha_constraint_encode].
    + rewrite !encode_open_tm_co. congruence.
    + apply H4. fsetdec.
  - repeat match goal with H : binds _ (Ax _ _) an_toplevel |- _ =>
      destruct (signature_ax _ _ _ H) as [_ [_ ?]]; clear H
    end; congruence.
  - match goal with Hs : binds ?x (Co (Eq ?a ?b ?T)) ?G, Ht : binds ?x (Co (Eq ?l ?r ?U)) ?J,
      Hc : alpha_context ?G ?J, Hv : AnnCtx ?J |- _ =>
      pose proof (alpha_annotated_binding _ _ _ _ _ Hv Hc Hs Ht) as Hal;
      cbn [alpha_sort] in Hal;
      apply alpha_constraint_encode in Hal; cbn [encode_constraint] in Hal;
      split; congruence
    end.
  - destruct (atom_fresh (union L (union L0
      (union (support_tm B1) (union (support_tm B2) (union (support_tm B3)
      (union (support_tm B0) (union (support_tm B5) (support_tm B4))))))))) as [x Hx].
    assert (Hctx' : alpha_context ((x,Tm A1)::G) ((x,Tm A0)::G0)).
    { constructor; [|assumption]. split; cbn; [reflexivity|now apply alpha_tm_encode]. }
    destruct (H0 x ltac:(fsetdec) _ _ _ _ _ Hctx' (co_open_binder_view _ _ _ _ x H12)
      (H7 x ltac:(fsetdec))) as [Hleft Hright].
    assert (Hinter : encode_tm (bn_B2::nil) B2 = encode_tm (bn_B4::nil) B5).
    { apply (close_equal_tm_bodies _ _ _ _ x); try fsetdec; assumption. }
    pose proof (a1 x ltac:(fsetdec)) as Hcast1.
    pose proof (H8 x ltac:(fsetdec)) as Hcast2.
    apply alpha_tm_encode in Hcast1,Hcast2.
    split; f_equal; try assumption.
    + apply (close_equal_tm_bodies _ _ _ _ x); try fsetdec; assumption.
    + apply (close_equal_tm_bodies _ _ _ _ x); try fsetdec.
      rewrite Hcast1,Hcast2. apply aligned_cast_term_code; try assumption; annotation_scoped.
  - destruct (atom_fresh (union L (union L0
      (union (support_tm b1) (union (support_tm b2) (union (support_tm b3)
      (union (support_tm b0) (union (support_tm b5) (support_tm b4))))))))) as [x Hx].
    assert (Hctx' : alpha_context ((x,Tm A1)::G) ((x,Tm A0)::G0)).
    { constructor; [|assumption]. split; cbn; [reflexivity|now apply alpha_tm_encode]. }
    destruct (H0 x ltac:(fsetdec) _ _ _ _ _ Hctx' (co_open_binder_view _ _ _ _ x H14)
      (H7 x ltac:(fsetdec))) as [Hleft Hright].
    assert (Hinter : encode_tm (bn_b2::nil) b2 = encode_tm (bn_b0::nil) b5).
    { apply (close_equal_tm_bodies _ _ _ _ x); try fsetdec; assumption. }
    pose proof (a1 x ltac:(fsetdec)) as Hcast1.
    pose proof (H8 x ltac:(fsetdec)) as Hcast2.
    apply alpha_tm_encode in Hcast1,Hcast2.
    split; f_equal; try assumption.
    + apply (close_equal_tm_bodies _ _ _ _ x); try fsetdec; assumption.
    + apply (close_equal_tm_bodies _ _ _ _ x); try fsetdec.
      rewrite Hcast1,Hcast2. apply aligned_cast_term_code; try assumption; annotation_scoped.
  - destruct (atom_fresh (union L (union L0
      (union (support_tm B1) (union (support_tm B2) (union (support_tm B3)
      (union (support_tm B0) (union (support_tm B5) (support_tm B4))))))))) as [x Hx].
    assert (Hctx' : alpha_context ((x,Co phi1)::G) ((x,Co phi0)::G0)).
    { constructor; [|assumption]. split; cbn; [reflexivity|now apply alpha_constraint_encode]. }
    destruct (H0 x ltac:(fsetdec) _ _ _ _ _ Hctx' (co_open_cov_view _ _ x H12)
      (H7 x ltac:(fsetdec))) as [Hleft Hright].
    assert (Hinter : encode_tm nil B2 = encode_tm nil B5).
    { apply (close_equal_co_bodies _ _ x); try fsetdec; assumption. }
    pose proof (a1 x ltac:(fsetdec)) as Hcast1.
    pose proof (H8 x ltac:(fsetdec)) as Hcast2.
    apply alpha_tm_encode in Hcast1,Hcast2.
    split; f_equal; try assumption.
    + apply (close_equal_co_bodies _ _ x); try fsetdec; assumption.
    + apply (close_equal_co_bodies _ _ x); try fsetdec.
      rewrite Hcast1,Hcast2. now apply aligned_cast_co_code.
  - destruct (atom_fresh (union L (union L0
      (union (support_tm a1) (union (support_tm a2) (union (support_tm a3)
      (union (support_tm a9) (union (support_tm a11) (support_tm a10))))))))) as [x Hx].
    assert (Hctx' : alpha_context ((x,Co phi1)::G) ((x,Co phi0)::G0)).
    { constructor; [|assumption]. split; cbn; [reflexivity|now apply alpha_constraint_encode]. }
    destruct (H0 x ltac:(fsetdec) _ _ _ _ _ Hctx' (co_open_cov_view _ _ x H15)
      (H8 x ltac:(fsetdec))) as [Hleft Hright].
    assert (Hinter : encode_tm nil a2 = encode_tm nil a11).
    { apply (close_equal_co_bodies _ _ x); try fsetdec; assumption. }
    pose proof (a4 x ltac:(fsetdec)) as Hcast1.
    pose proof (H9 x ltac:(fsetdec)) as Hcast2.
    apply alpha_tm_encode in Hcast1,Hcast2.
    split; f_equal; try assumption.
    + apply (close_equal_co_bodies _ _ x); try fsetdec; assumption.
    + apply (close_equal_co_bodies _ _ x); try fsetdec.
      rewrite Hcast1,Hcast2. now apply aligned_cast_co_code.
Qed.


Scheme implicit_prop_ind := Induction for PropWff Sort Prop
with implicit_typing_ind := Induction for Typing Sort Prop
with implicit_iso_ind := Induction for Iso Sort Prop
with implicit_eq_ind := Induction for DefEq Sort Prop
with implicit_ctx_ind := Induction for Ctx Sort Prop.
Combined Scheme implicit_ind from implicit_prop_ind, implicit_typing_ind, implicit_iso_ind, implicit_eq_ind, implicit_ctx_ind.

Local Hint Resolve E_PropCong E_IsoConv E_CPiFst E_Assn E_Refl E_Sym E_Trans E_Beta
  E_AppCong E_IAppCong E_PiFst E_PiSnd E_CAppCong E_CPiSnd E_Cast E_EqConv E_IsoSnd binds_In
  : implicit_avail.

Ltac implicit_available_binder :=
  match goal with
  | H : forall z, z `notin` ?L -> forall E, _ -> _,
    K : forall c, c `in` ?D -> c `in` dom ?G -> c `in` ?E
    |- forall z, z `notin` union ?L ?D -> _ =>
    let z := fresh "z" in let Hz := fresh "Hz" in
    intros z Hz; apply (H z ltac:(fsetdec) E);
    let c := fresh "c" in intros c ? ?;
    apply K; [assumption|]; cbn in *;
    assert (c <> z) by (intro; subst; fsetdec); fsetdec
  end.

Lemma implicit_available_dom :
  (forall G D phi1 phi2, Iso G D phi1 phi2 ->
    forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') ->
    Iso G D' phi1 phi2) /\
  (forall G D a b A, DefEq G D a b A ->
    forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') ->
    DefEq G D' a b A).
Proof.
  let P := constr:(fun (G : context) D (D' : atoms) =>
    forall c : atom, c `in` D -> c `in` dom G -> c `in` D') in
  destruct (implicit_ind
    (fun _ _ _ => True)
    (fun _ _ _ _ => True)
    (fun G D phi1 phi2 _ => forall D', P G D D' -> Iso G D' phi1 phi2)
    (fun G D a b A _ => forall D', P G D D' -> DefEq G D' a b A)
    (fun _ _ => True))
    as [_ [_ [Hiso [Hdeq _]]]];
    try (exact (conj Hiso Hdeq)); intros; try exact I;
    try solve [eauto 4 with implicit_avail].
  - eapply Iso_alpha; eauto.
    eapply H; intros; eapply H0; eauto.
    erewrite alpha_context_dom; eauto.
  - eapply E_PiCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    implicit_available_binder.
  - eapply E_AbsCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    implicit_available_binder.
  - eapply E_CPiCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    implicit_available_binder.
  - eapply E_CAbsCong with (L := union L D); try solve [eauto | intros; eauto using AtomSetImpl.union_2].
    implicit_available_binder.
  - eapply DefEq_alpha; eauto.
    eapply H; intros; eapply H0; eauto.
    erewrite alpha_context_dom; eauto.
Qed.

Lemma implicit_defeq_at_dom : forall G D a b A,
  DefEq G D a b A -> DefEq G (dom G) a b A.
Proof. intros. apply (proj2 implicit_available_dom _ _ _ _ _ H). auto. Qed.

Local Hint Resolve E_Wff E_Star E_Pi E_Abs E_App E_IApp E_Conv E_CPi E_CAbs E_CApp E_Fam
  E_PropCong E_CPiFst E_IsoConv E_Refl E_Sym E_Trans E_Beta E_AppCong E_IAppCong
  E_PiFst E_PiSnd E_CAppCong E_CPiSnd E_Cast E_IsoSnd E_EqConv
  implicit_defeq_at_dom : implicit_weak.

Ltac implicit_weak_binder :=
  match goal with
  | H : forall z, z `notin` ?L -> forall C, Ctx C -> includes_context _ C -> _
     |- forall z, z `notin` union ?L (dom ?J) -> _ =>
    intros z Hz;
    apply (H z ltac:(fsetdec));
    [ eapply E_ConsTm || eapply E_ConsCo;
      [ assumption | solve [eauto 3 with implicit_weak] | fsetdec ]
    | now apply includes_context_cons ]
  end.

Lemma implicit_weaken :
  (forall G phi, PropWff G phi ->
    forall H, Ctx H -> includes_context G H -> PropWff H phi) /\
  (forall G a A, Typing G a A ->
    forall H, Ctx H -> includes_context G H -> Typing H a A) /\
  (forall G D phi1 phi2, Iso G D phi1 phi2 ->
    forall H, Ctx H -> includes_context G H -> Iso H D phi1 phi2) /\
  (forall G D a b A, DefEq G D a b A ->
    forall H, Ctx H -> includes_context G H -> DefEq H D a b A).
Proof.
  destruct (implicit_ind
    (fun G phi _ => forall H, Ctx H -> includes_context G H -> PropWff H phi)
    (fun G a A _ => forall H, Ctx H -> includes_context G H -> Typing H a A)
    (fun G D phi1 phi2 _ => forall H, Ctx H -> includes_context G H -> Iso H D phi1 phi2)
    (fun G D a b A _ => forall H, Ctx H -> includes_context G H -> DefEq H D a b A)
    (fun _ _ => True))
    as [HW [HT [HI [HE _]]]];
    try exact (conj HW (conj HT (conj HI HE))); intros; try exact I.
  all: repeat match goal with
       | IH : forall H, Ctx H -> includes_context ?G H -> _,
         Hctx : Ctx ?H, Hinc : includes_context ?G ?H |- _ =>
           specialize (IH H Hctx Hinc)
       end.
  all: try solve [eauto 5 with implicit_weak].
  - eapply PropWff_alpha; transfer_alpha.
  - destruct (H2 _ _ b) as [[B|phi] [Hbind Halpha]]; try contradiction.
    eapply Typing_alpha with (w2 := B); [apply alpha_context_refl | alpha_reflexivity | exact Halpha |].
    now apply E_Var.
  - eapply E_Pi with (L := union L (dom H1)); try assumption. implicit_weak_binder.
  - eapply E_Abs with (L := union L (dom H1)); try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    implicit_weak_binder.
  - eapply E_CPi with (L := union L (dom H1)); try assumption. implicit_weak_binder.
  - eapply E_CAbs with (L := union L (dom H1)); try assumption. implicit_weak_binder.
  - eapply Typing_alpha; transfer_alpha.
  - eapply Iso_alpha; transfer_alpha.
  - destruct (H2 _ _ b0) as [[T|[a' b' A']] [Hbind Halpha]]; try contradiction.
    destruct (alpha_eq_components _ _ _ _ _ _ Halpha) as [Ha [Hb HA]].
    eapply DefEq_alpha with (w0 := H0) (w2 := a') (w3 := b') (w4 := A');
      try eassumption; try alpha_reflexivity.
    eapply E_Assn; eauto.
  - eapply E_PiCong with (L := union L (dom H4));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    implicit_weak_binder.
  - eapply E_AbsCong with (L := union L (dom H1));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    implicit_weak_binder.
  - eapply E_CPiCong with (L := union L (dom H4));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    implicit_weak_binder.
  - eapply E_CAbsCong with (L := union L (dom H1));
      try solve [assumption | intros; eauto using AtomSetImpl.union_2].
    implicit_weak_binder.
  - eapply DefEq_alpha; transfer_alpha.
Qed.

Lemma implicit_ctx_of_judgments :
  (forall G phi, PropWff G phi -> Ctx G) /\
  (forall G a A, Typing G a A -> Ctx G) /\
  (forall G D phi1 phi2, Iso G D phi1 phi2 -> Ctx G) /\
  (forall G D a b A, DefEq G D a b A -> Ctx G).
Proof.
  destruct (implicit_ind
    (fun G _ _ => Ctx G)
    (fun G _ _ _ => Ctx G)
    (fun G _ _ _ _ => Ctx G)
    (fun G _ _ _ _ _ => Ctx G)
    (fun G _ => Ctx G))
    as [HW [HT [HI [HE _]]]];
    try exact (conj HW (conj HT (conj HI HE)));
    intros; eauto using Ctx_alpha, E_Empty, E_ConsTm, E_ConsCo.
Qed.

Lemma implicit_binding_valid : forall G,
  Ctx G -> forall x s, binds x s G ->
  match s with Tm A => Typing G A a_Star | Co phi => PropWff G phi end.
Proof.
  intros G Hctx. induction Hctx; intros z s Hbind; cbn in Hbind.
  - contradiction.
  - destruct Hbind as [Hbind|Hbind].
    + inversion Hbind; subst. eapply (proj1 (proj2 implicit_weaken)); eauto using E_ConsTm.
      apply includes_context_tail.
    + specialize (IHHctx _ _ Hbind).
      destruct s; [eapply (proj1 (proj2 implicit_weaken)) | eapply (proj1 implicit_weaken)];
        first [exact IHHctx | solve [eauto using E_ConsTm] | apply includes_context_tail].
  - destruct Hbind as [Hbind|Hbind].
    + inversion Hbind; subst. eapply (proj1 implicit_weaken); eauto using E_ConsCo.
      apply includes_context_tail.
    + specialize (IHHctx _ _ Hbind).
      destruct s; [eapply (proj1 (proj2 implicit_weaken)) | eapply (proj1 implicit_weaken)];
        first [exact IHHctx | solve [eauto using E_ConsCo] | apply includes_context_tail].
  - destruct (alpha_context_binds _ _ H _ _ Hbind) as [t [Hbind' Halpha]].
    specialize (IHHctx _ _ Hbind').
    destruct s, t; cbn in *; try contradiction.
    + eapply Typing_alpha; [exact H|exact Halpha|alpha_reflexivity|exact IHHctx].
    + eapply PropWff_alpha; eauto.
Qed.

Definition implicit_tm a := safe_tm a /\ erased_term a.
Definition implicit_constraint p := match p with
  Eq a b A => implicit_tm a /\ implicit_tm b /\ implicit_tm A
  end.
Definition implicit_sort s := match s with Tm a => implicit_tm a | Co p => implicit_constraint p end.
Definition implicit_context (G : context) := Forall (fun b => implicit_sort (snd b)) G.

Lemma implicit_context_binds : forall G x s, implicit_context G -> binds x s G -> implicit_sort s.
Proof. intros G x s H Hbind. apply Forall_forall with (x:=(x,s)) in H. all: assumption. Qed.

Lemma implicit_tm_alpha : forall a b, alpha_tm a b -> implicit_tm a -> implicit_tm b.
Proof. unfold implicit_tm; intuition eauto using safe_alpha_tm, erased_term_alpha. Qed.

Lemma implicit_constraint_alpha : forall a b, alpha_constraint a b -> implicit_constraint a -> implicit_constraint b.
Proof.
  intros [x y A] [u v B] H. apply alpha_eq_components in H. cbn.
  intuition eauto using implicit_tm_alpha.
Qed.

Lemma implicit_context_alpha : forall G H, alpha_context G H -> implicit_context H -> implicit_context G.
Proof.
  intros G H Halpha. induction Halpha as [|[x [A|p]] [y [B|q]] G H [_ Hs] Hal IH];
    cbn in *; intros Hctx; try contradiction; constructor.
  all: inversion Hctx; cbn in *; eauto using implicit_tm_alpha, implicit_constraint_alpha,
    alpha_tm_sym, alpha_constraint_sym.
  all: apply IH; inversion Hctx; assumption.
Qed.

Lemma erase_close_term_code : forall x a d k,
  erase_tm (edit_tm (close_term_code x) d k a) = edit_tm (close_term_code x) d k (erase_tm a).
Proof.
  intros; apply (proj1 erase_edit). unfold erased_edit; cbn; split; intros.
  - reflexivity.
  - now destruct (Atom.eq_dec x0 x).
Qed.

Lemma erased_tm_binder_back : forall b a x,
  x `notin` support_tm a ->
  erased_term (instantiate_tm b a (a_Var_f x)) ->
  erase_tm (encode_tm (b::nil) a) = encode_tm (b::nil) a.
Proof.
  intros b a x Hx H. unfold erased_term in H.
  rewrite encode_instantiate_var in H.
  apply (f_equal (edit_tm (close_term_code x) 0 0)) in H.
  rewrite <- erase_close_term_code in H.
  rewrite !close_term_open_tm in H; auto;
    exact (proj1 ((proj1 fresh_encoded_names) a (b::nil) x 0 0 Hx)).
Qed.

Lemma erased_co_binder_back : forall a x,
  x `notin` support_tm a ->
  erased_term (open_tm_wrt_co a (g_Var_f x)) ->
  erased_term a.
Proof.
  intros a x Hx H. unfold erased_term in *.
  rewrite <- (proj1 encode_erase) in H. rewrite encode_erase_open in H. rewrite encode_simple_open_tm in H by apply safe_cov.
  change (encode_co nil (g_Var_f x)) with (g_Var_f x) in H.
  rewrite (proj1 encode_erase) in H.
  apply (f_equal (edit_tm (close_co_code x) 0 0)) in H.
  rewrite close_co_open_tm in H by
    exact (proj2 ((proj1 fresh_encoded_names) a nil x 0 0 Hx)).
  rewrite <- ((proj1 erase_edit) _ keep_slots (close_co_code x)) in H by (repeat split; reflexivity).
  now rewrite (proj1 edit_identity) in H.
Qed.

Lemma erased_term_instantiation : forall a b u,
  safe_tm u -> erased_term u ->
  erase_tm (encode_tm (b::nil) a) = encode_tm (b::nil) a ->
  erased_term (instantiate_tm b a u).
Proof.
  intros a b u Hsafe Hpure Hb. unfold erased_term in *.
  rewrite encode_inst_tm_with by assumption.
  rewrite ((proj1 erase_edit) _ (open_term_with (encode_tm nil u))
    (open_term_with (encode_tm nil u))) by
      (unfold erased_edit; cbn -[Nat.eqb]; split; intros;
        [destruct (Nat.eqb n (d+d)); cbn; auto|reflexivity]).
  now rewrite Hb.
Qed.

Lemma implicit_pi_domain_pure : forall r A k B,
  implicit_tm (a_Pi r A k B) -> implicit_tm A.
Proof.
  intros r A k B [Hsafe Hp]. split; [now apply safe_pi_parts in Hsafe|].
  unfold erased_term in *. cbn in Hp. congruence.
Qed.

Lemma implicit_instantiate_pi : forall r A k B u,
  implicit_tm (a_Pi r A k B) -> implicit_tm u ->
  implicit_tm (instantiate_tm k B u).
Proof.
  intros r A k B u [Hs Hp] [Hsafe Hpure]. split.
  - apply (proj2 (safe_instantiate_tm k B u Hsafe)).
    now apply safe_pi_parts in Hs.
  - apply erased_term_instantiation; auto. unfold erased_term in Hp. cbn in Hp. congruence.
Qed.

Lemma implicit_cpi_domain_pure : forall phi B,
  implicit_tm (a_CPi phi B) -> implicit_constraint phi.
Proof.
  intros [a b A] B [Hs Hp].
  change ((safe_tm a /\ safe_tm b /\ safe_tm A) /\ check_tm raw_scope 0 1 B) in Hs.
  unfold erased_term in *. cbn in Hp. unfold implicit_constraint, implicit_tm, erased_term.
  intuition congruence.
Qed.

Lemma implicit_open_cpi : forall phi B,
  implicit_tm (a_CPi phi B) -> implicit_tm (open_tm_wrt_co B g_Triv).
Proof.
  intros p B [Hs Hp]. split.
  - apply (proj2 (safe_open_tm B g_Triv I)). exact (proj2 Hs).
  - assert (erased_term B) by (unfold erased_term in *; cbn in Hp; congruence).
    unfold erased_term in *. rewrite open_erased_code; assumption.
Qed.

Lemma implicit_star : implicit_tm a_Star.
Proof. split; [exact I|reflexivity]. Qed.
Lemma implicit_var : forall x, implicit_tm (a_Var_f x).
Proof. intros; split; [exact I|reflexivity]. Qed.
Lemma implicit_fam : forall F, implicit_tm (a_Fam F).
Proof. intros; split; [exact I|reflexivity]. Qed.
Lemma implicit_app_rel : forall a b, implicit_tm a -> implicit_tm b -> implicit_tm (a_App a Rel b).
Proof. intros a b [Ha Hae] [Hb Hbe]; split; [now split|].
  unfold erased_term in *; cbn; now rewrite Hae,Hbe.
Qed.
Lemma implicit_app_irrel : forall a, implicit_tm a -> implicit_tm (a_App a Irrel a_Bullet).
Proof. intros a [Ha Hae]; split; [now split|]. unfold erased_term in *; cbn; now rewrite Hae. Qed.
Lemma implicit_capp : forall a, implicit_tm a -> implicit_tm (a_CApp a g_Triv).
Proof. intros a [Ha Hae]; split; [now split|]. unfold erased_term in *; cbn; now rewrite Hae. Qed.

Lemma implicit_form_pi : forall r A k B x, implicit_tm A ->
  x `notin` support_tm B -> implicit_tm (instantiate_tm k B (a_Var_f x)) ->
  implicit_tm (a_Pi r A k B).
Proof.
  intros r A k B x [Hs Hp] Hx [Hb Hbp]. split.
  - apply safe_pi_parts. split; [assumption|].
    now apply (proj1 (safe_instantiate_tm k B (a_Var_f x) (safe_var x))).
  - unfold erased_term in *. cbn. rewrite Hp, (erased_tm_binder_back _ _ _ Hx Hbp). reflexivity.
Qed.
Lemma implicit_form_abs : forall r k B x,
  x `notin` support_tm B -> implicit_tm (instantiate_tm k B (a_Var_f x)) ->
  implicit_tm (a_UAbs r k B).
Proof.
  intros r k B x Hx [Hb Hbp]; split.
  - apply (proj2 ((proj1 (raw_scope_ignore_term_depth 1 0)) B)).
    now apply (proj1 (safe_instantiate_tm k B (a_Var_f x) (safe_var x))).
  - unfold erased_term. cbn. now rewrite (erased_tm_binder_back _ _ _ Hx Hbp).
Qed.
Lemma implicit_form_cpi : forall phi B x, implicit_constraint phi ->
  x `notin` support_tm B -> implicit_tm (open_tm_wrt_co B (g_Var_f x)) ->
  implicit_tm (a_CPi phi B).
Proof.
  intros [a b A] B x [Ha [Hb HA]] Hx [Hbody Hbp].
  destruct Ha as [Hsa Hpa]. destruct Hb as [Hsb Hpb]. destruct HA as [HsA HpA].
  split.
  - split; [repeat split; assumption|].
    now apply (proj1 (safe_open_tm B (g_Var_f x) (safe_cov x))).
  - apply (erased_co_binder_back _ _ Hx) in Hbp.
    unfold erased_term in *. cbn. now rewrite Hpa,Hpb,HpA,Hbp.
Qed.
Lemma implicit_form_cabs : forall B x,
  x `notin` support_tm B -> implicit_tm (open_tm_wrt_co B (g_Var_f x)) ->
  implicit_tm (a_UCAbs B).
Proof.
  intros B x Hx [Hbody Hbp]. split.
  - now apply (proj1 (safe_open_tm B (g_Var_f x) (safe_cov x))).
  - apply (erased_co_binder_back _ _ Hx) in Hbp.
    unfold erased_term in *. cbn. now rewrite Hbp.
Qed.

Local Hint Resolve implicit_star implicit_var implicit_fam implicit_app_rel implicit_app_irrel implicit_capp
  implicit_tm_alpha implicit_constraint_alpha implicit_context_alpha alpha_tm_sym alpha_constraint_sym
  implicit_instantiate_pi implicit_open_cpi implicit_pi_domain_pure implicit_cpi_domain_pure
  : implicit_syntax.

Ltac split_implicit_facts :=
  repeat match goal with H : ?T |- _ =>
    lazymatch T with
    | implicit_tm _ => fail
    | implicit_constraint (Eq ?l ?r ?A) =>
      change (implicit_tm l /\ implicit_tm r /\ implicit_tm A) in H; destruct H
    | implicit_context (_::_) => inversion H; subst; clear H
    | _ /\ _ => destruct H
    end
  end.
Ltac split_implicit_goal :=
  repeat lazymatch goal with
  | |- implicit_tm _ => fail
  | |- implicit_constraint (Eq ?a ?b ?A) => change (implicit_tm a /\ implicit_tm b /\ implicit_tm A)
  | |- _ /\ _ => split
  end.

Lemma implicit_syntax_wellformed :
  (forall G p, PropWff G p -> implicit_context G /\ implicit_constraint p) /\
  (forall G a A, Typing G a A -> implicit_context G /\ implicit_tm a /\ implicit_tm A) /\
  (forall G D p q, Iso G D p q -> implicit_context G /\ implicit_constraint p /\ implicit_constraint q) /\
  (forall G D a b A, DefEq G D a b A ->
    implicit_context G /\ implicit_tm a /\ implicit_tm b /\ implicit_tm A) /\
  (forall G, Ctx G -> implicit_context G).
Proof.
  apply implicit_ind; intros; split_implicit_facts;
    try solve [split_implicit_goal; eauto 4 with implicit_syntax].
  - split; [assumption|]. split; [apply implicit_var|].
    exact (implicit_context_binds _ _ (Tm A) H b).
  - destruct (atom_fresh (union L (support_tm B))) as [z Hz].
    pose proof (H z ltac:(fsetdec)) as HB.
    split_implicit_facts. split_implicit_goal; auto with implicit_syntax.
    eapply implicit_form_pi with (x:=z); [assumption|fsetdec|assumption].
  - destruct (atom_fresh (union L (union (support_tm a) (support_tm B)))) as [z Hz].
    pose proof (H z ltac:(fsetdec)) as HB.
    split_implicit_facts. split_implicit_goal; auto with implicit_syntax.
    + eapply implicit_form_abs with (x:=z); [fsetdec|assumption].
    + eapply implicit_form_pi with (x:=z); [assumption|fsetdec|assumption].
  - destruct (atom_fresh (union L (support_tm B))) as [z Hz].
    pose proof (H z ltac:(fsetdec)) as HB.
    split_implicit_facts. split_implicit_goal; auto with implicit_syntax.
    eapply implicit_form_cpi with (x:=z); [assumption|fsetdec|assumption].
  - destruct (atom_fresh (union L (union (support_tm a) (support_tm B)))) as [z Hz].
    pose proof (H z ltac:(fsetdec)) as HB.
    split_implicit_facts. split_implicit_goal; auto with implicit_syntax.
    + eapply implicit_form_cabs with (x:=z); [fsetdec|assumption].
    + eapply implicit_form_cpi with (x:=z); [assumption|fsetdec|assumption].
  - split; [assumption|]. exact (implicit_context_binds _ _ (Co (Eq a b A)) H b0).
  - destruct (atom_fresh (union L (union (support_tm b1) (union (support_tm b2) (support_tm B))))) as [z Hz].
    pose proof (H z ltac:(fsetdec)) as HB.
    split_implicit_facts. split_implicit_goal; auto with implicit_syntax.
    + eapply implicit_form_abs with (x:=z); [fsetdec|assumption].
    + eapply implicit_form_abs with (x:=z); [fsetdec|assumption].
    + eapply implicit_form_pi with (x:=z); [assumption|fsetdec|assumption].
  - destruct (atom_fresh (union L (union (support_tm a) (union (support_tm b) (support_tm B))))) as [z Hz].
    pose proof (H z ltac:(fsetdec)) as HB.
    split_implicit_facts. split_implicit_goal; auto with implicit_syntax.
    + eapply implicit_form_cabs with (x:=z); [fsetdec|assumption].
    + eapply implicit_form_cabs with (x:=z); [fsetdec|assumption].
    + eapply implicit_form_cpi with (x:=z); [assumption|fsetdec|assumption].
  - constructor.
  - constructor; assumption.
  - constructor; assumption.
Qed.


Lemma implicit_pi_inv : forall G r A x B T,
  Typing G (a_Pi r A x B) T ->
  Typing G A a_Star /\ exists L, forall y, y `notin` L ->
    Typing ((y,Tm A)::G) (instantiate_tm x B (a_Var_f y)) a_Star.
Proof.
  intros G r A x B T H.
  remember (a_Pi r A x B) as M in H. revert r A x B HeqM.
  induction H; intros r A0 key B0 Heq; try discriminate.
  - injection Heq as <- <- <- <-. split; [assumption|eauto].
  - exact (IHTyping1 r A0 key B0 Heq).
  - subst v1. apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate.
    injection H0 as Hr HA HB. subst.
    destruct (IHTyping _ _ _ _ eq_refl) as [Hdom [L Hbody]].
    split.
    + eapply Typing_alpha; [exact H|apply alpha_tm_encode; exact HA|alpha_reflexivity|exact Hdom].
    + exists L. intros y Hy.
      apply Typing_alpha with (w0:=(y,Tm w1_1)::w0)
        (w1:=instantiate_tm binder w1_2 (a_Var_f y)) (w2:=a_Star).
      * constructor; [|assumption]. split; cbn; [reflexivity|]. now apply alpha_tm_encode.
      * now apply binder_open_alpha.
      * alpha_reflexivity.
      * now apply Hbody.
Qed.

Lemma implicit_cpi_inv : forall G phi B T,
  Typing G (a_CPi phi B) T ->
  PropWff G phi /\ exists L, forall c, c `notin` L ->
    Typing ((c,Co phi)::G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  intros G phi B T H.
  remember (a_CPi phi B) as M in H. revert phi B HeqM.
  induction H; intros phi0 B0 Heq; try discriminate.
  - exact (IHTyping1 phi0 B0 Heq).
  - injection Heq as <- <-. split; [assumption|eauto].
  - subst v1. apply alpha_tm_encode in H0.
    destruct w1; cbn in H0; try discriminate.
    injection H0 as HP HB.
    destruct (IHTyping _ _ eq_refl) as [Hdom [L Hbody]].
    split.
    + eapply PropWff_alpha; [exact H|apply alpha_constraint_encode; exact HP|exact Hdom].
    + exists L. intros c Hc.
      apply Typing_alpha with (w0:=(c,Co phi)::w0)
        (w1:=open_tm_wrt_co w1 (g_Var_f c)) (w2:=a_Star).
      * constructor; [|assumption]. split; cbn; [reflexivity|]. now apply alpha_constraint_encode.
      * apply open_co_alpha; [now apply alpha_tm_encode|alpha_reflexivity].
      * alpha_reflexivity.
      * now apply Hbody.
Qed.

Lemma implicit_wff_components : forall G a b A,
  PropWff G (Eq a b A) -> Typing G a A /\ Typing G b A /\ Typing G A a_Star.
Proof.
  intros G a b A H. remember (Eq a b A) as phi in H. revert a b A Heqphi.
  induction H; intros a0 b0 A0 Hphi.
  - injection Hphi as <- <- <-. tauto.
  - subst v1. destruct w1 as [a1 b1 A1].
    destruct (alpha_eq_components _ _ _ _ _ _ H0) as [Ha [Hb HA]].
    destruct (IHPropWff _ _ _ eq_refl) as [Ht1 [Ht2 Hki]].
    repeat split; eapply Typing_alpha; try eassumption; alpha_reflexivity.
Qed.

Definition implicit_instantiation_kind :=
  forall G r A k B a, Typing G (a_Pi r A k B) a_Star ->
    Typing G a A -> Typing G (instantiate_tm k B a) a_Star.
Definition implicit_opening_kind :=
  forall G a b A B, Typing G (a_CPi (Eq a b A) B) a_Star ->
    DefEq G (dom G) a b A -> Typing G (open_tm_wrt_co B g_Triv) a_Star.

Local Hint Resolve E_Star E_Pi E_CPi E_Abs E_CAbs E_App E_IApp E_CApp
  E_Wff Typing_alpha PropWff_alpha : implicit_regular.

Ltac decompose_props :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H as [? ?]
  | H : PropWff ?G (Eq ?a ?b ?A) |- _ =>
    let HT := fresh in let HU := fresh in let HK := fresh in
    destruct (implicit_wff_components _ _ _ _ H) as [HT [HU HK]]; clear H
  end.

Lemma implicit_regularity_from_substitution :
  implicit_instantiation_kind -> implicit_opening_kind ->
  (forall G a A, Typing G a A -> Typing G A a_Star) /\
  (forall G D p q, Iso G D p q -> PropWff G p /\ PropWff G q) /\
  (forall G D a b A, DefEq G D a b A ->
    Typing G a A /\ Typing G b A /\ Typing G A a_Star).
Proof.
  intros Hinst Hopen.
  destruct (implicit_ind (fun _ _ _ => True)
    (fun G a A _ => Typing G A a_Star)
    (fun G _ p q _ => PropWff G p /\ PropWff G q)
    (fun G _ a b A _ => Typing G a A /\ Typing G b A /\ Typing G A a_Star)
    (fun _ _ => True)) as [_ [HT [HI [HE _]]]];
    try exact (conj HT (conj HI HE)); intros; try exact I;
    decompose_props;
    try solve [repeat split; assumption].
  all: try match goal with
    | H : Typing ?G _ _ |- Typing ?G a_Star a_Star =>
      exact (E_Star G ((proj1 (proj2 implicit_ctx_of_judgments)) _ _ _ H))
    end.
  all: try solve [eapply Hinst; eassumption|eapply Hopen; eassumption].
  all: try solve [apply E_Star; assumption].
  all: try solve [
    match goal with P : PropWff ?G ?phi |- Typing ?G a_Star a_Star =>
      exact (E_Star G ((proj1 implicit_ctx_of_judgments) _ _ P))
    end].
  all: try solve [repeat split; eauto 3 using E_Wff].
  - exact (implicit_binding_valid _ c _ (Tm A) b).
  - eapply E_Pi with (L:=L); eassumption.
  - eapply E_CPi with (L:=L); eassumption.
  - eapply (proj1 (proj2 implicit_weaken)); [eassumption|assumption|].
    intros x s Hbind. inversion Hbind.
  - eapply Typing_alpha with (w0:=w0) (w1:=w2); [assumption|assumption|alpha_reflexivity|assumption].
  - split; [exact (implicit_head_classifiers _ _ _ H)|exact (implicit_head_classifiers _ _ _ H0)].
  - split; [eapply PropWff_alpha with (w0:=w0) (w1:=w2)|eapply PropWff_alpha with (w0:=w0) (w1:=w3)]; eassumption.
  - match goal with C : Ctx G, Hb : binds c (Co (Eq a b A)) G |- _ =>
      exact (implicit_wff_components _ _ _ _ (implicit_binding_valid _ C _ _ Hb))
    end.
  - repeat split.
    + eapply E_Abs with (L:=L); try assumption. intros x Hx.
      match goal with I : forall x, _ -> _ /\ _ |- _ => exact (proj1 (I x Hx)) end.
    + eapply E_Abs with (L:=L); try assumption. intros x Hx.
      match goal with I : forall x, _ -> _ /\ _ |- _ => exact (proj1 (proj2 (I x Hx))) end.
    + eapply E_Pi with (L:=L); try assumption. intros x Hx.
      match goal with I : forall x, _ -> _ /\ _ |- _ => exact (proj2 (proj2 (I x Hx))) end.
  - assert (HK : Typing G (instantiate_tm bn_B B a2) a_Star) by (eapply Hinst; eassumption).
    repeat split.
    + eapply E_App; eassumption.
    + eapply E_Conv with (A:=instantiate_tm bn_B B b2); [eapply E_App; eassumption| |exact HK].
      eapply E_PiSnd with (rho:=Rel) (A1:=A) (A2:=A).
      * apply E_Refl. assumption.
      * apply implicit_defeq_at_dom with (D:=D), E_Sym. assumption.
    + exact HK.
  - repeat split; [eapply E_IApp; eassumption|eapply E_IApp; eassumption|eapply Hinst; eassumption].
  - repeat split; [exact (implicit_head_classifiers _ _ _ H)
    |exact (implicit_head_classifiers _ _ _ H0)|assumption].
  - assert (Hdomain : Typing G A2 a_Star).
    { exact (implicit_head_classifiers _ _ _ H3). }
    assert (Harg : Typing G a2 A2).
    { eapply E_Conv with (A:=A1); [assumption| |assumption].
      apply implicit_defeq_at_dom with (D:=D). eapply E_PiFst; eassumption. }
    repeat split.
    + eapply Hinst; eassumption.
    + eapply Hinst; eassumption.
    + apply E_Star. eapply (proj1 (proj2 implicit_ctx_of_judgments)); eassumption.
  - repeat split.
    + eapply E_CAbs with (L:=L); try assumption. intros x Hx.
      exact (proj1 (H x Hx)).
    + eapply E_CAbs with (L:=L); try assumption. intros x Hx.
      exact (proj1 (proj2 (H x Hx))).
    + eapply E_CPi with (L:=L); try assumption. intros x Hx.
      exact (proj2 (proj2 (H x Hx))).
  - repeat split; [eapply E_CApp; eassumption|eapply E_CApp; eassumption|eapply Hopen; eassumption].
  - repeat split; [eapply E_Conv; eassumption|eapply E_Conv; eassumption|assumption].
  - repeat split; try assumption. apply E_Star.
    eapply (proj1 (proj2 implicit_ctx_of_judgments)); eassumption.
  - repeat split;
      eapply Typing_alpha with (w0:=w0); try eassumption; alpha_reflexivity.
Qed.

Lemma ann_erased_type_unique : erased_type_unique.
Proof.
  intros G a A B Ht Hu. apply erase_alpha_tm, alpha_tm_encode.
  exact ((proj1 ann_deterministic) G a A Ht G a B (alpha_context_refl G) eq_refl Hu).
Qed.

Lemma ann_endpoint_unique : annotated_equality_unique.
Proof.
  intros G D g a b a' b' Hleft Hright.
  destruct ((proj2 (proj2 ann_deterministic)) G D g a b Hleft G D g a' b'
    (alpha_context_refl G) eq_refl Hright) as [Ha Hb].
  split; now apply alpha_tm_encode.
Qed.

Lemma erase_from_implicit_substitution :
  implicit_instantiation_kind -> implicit_opening_kind ->
  (forall G a A, AnnTyping G a A ->
          Typing (erase_context G) (erase_tm a) (erase_tm A)) /\
  (forall G phi, AnnPropWff G phi ->
          PropWff (erase_context G) (erase_constraint phi)) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
          Iso (erase_context G) D
              (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b,
      AnnDefEq G D g a b ->
      forall A, AnnTyping G a A ->
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) /\
  (forall G, AnnCtx G -> Ctx (erase_context G) /\
    forall c t, binds c t G -> binds c (erase_sort t) (erase_context G)).
Proof.
  intros Htm Hco.
  destruct (implicit_regularity_from_substitution Htm Hco) as [Hkind [_ HE]].
  apply erase_from_type_uniqueness; [apply ann_erased_type_unique|apply ann_endpoint_unique|assumption|].
  intros G D a b A H. exact (proj1 (HE _ _ _ _ _ H)).
Qed.


Definition pure_images f :=
  forall x, erase_tm (term_image (map_images f) x) = term_image (map_images f) x.

Lemma map_pure_term : forall f a, pure_images f -> erased_term a -> erased_term (map_term f a).
Proof.
  intros f a Hf Ha. unfold erased_term in *.
  rewrite map_term_code, ((proj1 erase_edit) _ (variable_edit (map_images f)) (variable_edit (map_images f))).
  - now rewrite Ha.
  - unfold erased_edit; cbn. split; intros; auto.
Qed.

Lemma erased_term_absorbs : forall a, erased_term a -> alpha_tm (erase_tm a) a.
Proof. intros; apply alpha_tm_encode. rewrite (proj1 encode_erase). exact H. Qed.

Lemma implicit_mapped_beta : forall f G a b A,
  pure_images f -> Typing G a A -> Typing G b A ->
  Beta a b -> Beta (map_term f a) (map_term f b).
Proof.
  intros f G a b A Hf Ha Hb Hbeta.
  destruct ((proj1 (proj2 implicit_syntax_wellformed)) _ _ _ Ha) as [_ [[Hsafe Hplain] _]].
  destruct ((proj1 (proj2 implicit_syntax_wellformed)) _ _ _ Hb) as [_ [[_ Hplainb] _]].
  eapply Beta_alpha with (w0:=runtime_map f a) (w1:=runtime_map f b).
  - apply alpha_tm_sym, erased_term_absorbs. now apply map_pure_term.
  - apply alpha_tm_sym, erased_term_absorbs. now apply map_pure_term.
  - now apply runtime_beta.
Qed.

Lemma implicit_mapped_rho : forall f G rho x a A,
  pure_images f -> x `notin` map_reserved f ->
  Typing G a A -> RhoCheck rho x a -> RhoCheck rho x (map_term f a).
Proof.
  intros f G rho x a A Hf Hx Hty Hrho.
  destruct ((proj1 (proj2 implicit_syntax_wellformed)) _ _ _ Hty) as [_ [[_ Hplain] _]].
  eapply rho_alpha with (a:=erase_tm (map_term f a)).
  - apply erased_term_absorbs. now apply map_pure_term.
  - apply map_rho; [assumption|].
    eapply rho_alpha; [apply alpha_tm_sym, erased_term_absorbs; exact Hplain |assumption].
Qed.

Lemma implicit_mapped_fam : forall f F a A,
  binds F (Ax a A) toplevel -> alpha_tm (map_term f A) A.
Proof.
  intros f F a A H. destruct (implicit_signature_ax _ _ _ H) as [_ [_ ->]].
  apply alpha_tm_encode. rewrite map_term_code.
  unfold FixTy. cbn [encode_tm erase_tm binder_index].
  destruct (Atom.eq_dec Fix Fix) as [|Hneq]; [|exfalso; apply Hneq; reflexivity].
  destruct (Atom.eq_dec Fix fix_pi_arg) as [Heq|]; [exact (False_rect _ (fix_pi_arg_distinct Heq))|].
  destruct (Atom.eq_dec Fix fix_arg) as [Heq|]; [exact (False_rect _ (fix_arg_distinct Heq))|].
  reflexivity.
Qed.

Record implicit_maps_context (f : syntax_map) (G H : context) : Prop := {
  mapped_implicit_valid : Ctx H;
  mapped_implicit_tm : forall x A, binds x (Tm A) G ->
    Typing H (map_term f (a_Var_f x)) (map_term f A);
  mapped_implicit_co : forall c a b A, binds c (Co (Eq a b A)) G ->
    DefEq H (dom H) (map_term f a) (map_term f b) (map_term f A)
}.

Definition implicit_maps_available f G H D E :=
  forall c a b A, binds c (Co (Eq a b A)) G -> c `in` D ->
    DefEq H E (map_term f a) (map_term f b) (map_term f A).

Lemma implicit_maps_full : forall f G H,
  implicit_maps_context f G H -> implicit_maps_available f G H (dom G) (dom H).
Proof. intros f G H M c a b A Hbind _. exact (mapped_implicit_co _ _ _ M _ _ _ _ Hbind). Qed.

Lemma implicit_maps_context_alpha : forall f G J H,
  alpha_context G J -> implicit_maps_context f G H -> implicit_maps_context f J H.
Proof.
  intros f G J H Halpha [Hctx Htm Hco].
  apply alpha_context_sym in Halpha.
  constructor; [assumption| |].
  - intros x A Hbind. destruct (alpha_context_binds _ _ Halpha _ _ Hbind) as [[B|p] [Hb Hsort]];
      try contradiction.
    eapply Typing_alpha with (w0:=H) (w1:=map_term f (a_Var_f x)) (w2:=map_term f B);
      [alpha_reflexivity|alpha_reflexivity|now apply map_term_alpha|now apply Htm].
  - intros c a b A Hbind. destruct (alpha_context_binds _ _ Halpha _ _ Hbind) as [[B|[a' b' B]] [Hb Hsort]];
      try contradiction.
    destruct (alpha_eq_components _ _ _ _ _ _ Hsort) as [Ha [Hab HA]].
    apply DefEq_alpha with (w0:=H) (w2:=map_term f a') (w3:=map_term f b') (w4:=map_term f B);
      [alpha_reflexivity|now apply map_term_alpha|now apply map_term_alpha|now apply map_term_alpha|].
    eapply Hco. exact Hb.
Qed.

Lemma implicit_maps_available_alpha : forall f G J H D E,
  alpha_context G J -> implicit_maps_available f G H D E -> implicit_maps_available f J H D E.
Proof.
  intros f G J H D E Halpha Hav c a b A Hbind Hin.
  apply alpha_context_sym in Halpha.
  destruct (alpha_context_binds _ _ Halpha _ _ Hbind) as [[B|[a' b' B]] [Hb Hsort]];
    try contradiction.
  destruct (alpha_eq_components _ _ _ _ _ _ Hsort) as [Ha [Hab HA]].
  apply DefEq_alpha with (w0:=H) (w2:=map_term f a') (w3:=map_term f b') (w4:=map_term f B);
    [alpha_reflexivity|now apply map_term_alpha|now apply map_term_alpha|now apply map_term_alpha|].
  eapply Hav; eassumption.
Qed.

Lemma implicit_maps_context_tm_cons : forall f G H x A,
  implicit_maps_context f G H ->
  x `notin` map_reserved f ->
  x `notin` dom H ->
  Typing H (map_term f A) a_Star ->
  implicit_maps_context f ((x,Tm A)::G) ((x,Tm (map_term f A))::H).
Proof.
  intros f G H x A [Hctx Htm Hco] Hfresh Hdom Htype.
  assert (Hnew : Ctx ((x,Tm (map_term f A))::H)) by now apply E_ConsTm.
  constructor; [exact Hnew| |].
  - intros y B [Hhead|Htail].
    + inversion Hhead; subst.
      eapply Typing_alpha; [apply alpha_context_refl|now apply map_fresh_variable|alpha_reflexivity|].
      apply E_Var; [assumption|now left].
    + eapply (proj1 (proj2 implicit_weaken)); [now apply Htm|assumption|apply includes_context_tail].
  - intros c a b B [Hhead|Htail]; [discriminate|].
    apply implicit_defeq_at_dom with (D := dom H).
    eapply (proj2 (proj2 (proj2 implicit_weaken)));
      [eapply Hco; exact Htail|assumption|apply includes_context_tail].
Qed.

Lemma implicit_maps_context_co_cons : forall f G H x p,
  implicit_maps_context f G H ->
  x `notin` dom H ->
  PropWff H (map_constraint f p) ->
  implicit_maps_context f ((x,Co p)::G) ((x,Co (map_constraint f p))::H).
Proof.
  intros f G H x p [Hctx Htm Hco] Hdom Htype.
  assert (Hnew : Ctx ((x,Co (map_constraint f p))::H)) by now apply E_ConsCo.
  constructor; [exact Hnew| |].
  - intros y B [Hhead|Htail]; [discriminate|].
    eapply (proj1 (proj2 implicit_weaken)); [now apply Htm|assumption|apply includes_context_tail].
  - intros c a b B [Hhead|Htail].
    + inversion Hhead; subst. eapply E_Assn; [exact Hnew|now left|cbn; fsetdec].
    + apply implicit_defeq_at_dom with (D := dom H).
      eapply (proj2 (proj2 (proj2 implicit_weaken)));
        [eapply Hco; exact Htail|assumption|apply includes_context_tail].
Qed.

Lemma implicit_maps_available_cons : forall f G H D E s t x,
  implicit_maps_available f G H D E ->
  x `notin` D ->
  Ctx ((x,t)::H) ->
  implicit_maps_available f ((x,s)::G) ((x,t)::H) D E.
Proof.
  intros f G H D E s t x Hav Hx Hctx c a b A [Hhead|Htail] Hin.
  - inversion Hhead; subst. contradiction.
  - eapply (proj2 (proj2 (proj2 implicit_weaken)));
      [eapply Hav; eassumption|assumption|apply includes_context_tail].
Qed.

Lemma implicit_rho_by_purity : forall f rho x a,
  pure_images f -> x `notin` map_reserved f -> erased_term a ->
  RhoCheck rho x a -> RhoCheck rho x (map_term f a).
Proof.
  intros f rho x a Hf Hx Hp Hrho.
  eapply rho_alpha with (a:=erase_tm (map_term f a)).
  - apply erased_term_absorbs. now apply map_pure_term.
  - apply map_rho; [assumption|].
    eapply rho_alpha; [apply alpha_tm_sym, erased_term_absorbs; exact Hp |assumption].
Qed.

Lemma implicit_map_star : forall f H a, Typing H a (map_term f a_Star) -> Typing H a a_Star.
Proof.
  intros; apply Typing_alpha with (w0:=H) (w1:=a) (w2:=map_term f a_Star);
    [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym; map_code|assumption].
Qed.
Lemma implicit_map_eq_star : forall f H D a b, DefEq H D a b (map_term f a_Star) -> DefEq H D a b a_Star.
Proof.
  intros f H D a b He. apply DefEq_alpha with (w0:=H) (w2:=a) (w3:=b) (w4:=map_term f a_Star);
    try alpha_reflexivity; [apply alpha_tm_sym; map_code|exact He].
Qed.


Lemma map_open_triv_tm : forall f B z,
  z `notin` map_reserved f -> z `notin` support_tm B ->
  alpha_tm (map_term f (open_tm_wrt_co B g_Triv))
    (open_tm_wrt_co (map_cobody f B z) g_Triv).
Proof.
  intros. eapply alpha_tm_trans with (b:=open_tm_wrt_co (map_cobody f B z) (map_coercion f g_Triv)).
  - apply map_open_tm; [exact I|assumption|assumption].
  - apply open_co_alpha; [alpha_reflexivity|map_code].
Qed.

Ltac imp_map_typing u v :=
  match goal with |- Typing ?H _ _ =>
    apply Typing_alpha with (w0:=H) (w1:=u) (w2:=v); [alpha_reflexivity| | | ]
  end.
Ltac imp_map_eq u v T :=
  match goal with |- DefEq ?H _ _ _ _ =>
    apply DefEq_alpha with (w0:=H) (w2:=u) (w3:=v) (w4:=T); [alpha_reflexivity| | | | ]
  end.
Ltac imp_map_typing_body :=
  first [eapply map_open_var_tm; fsetdec|eapply map_open_cov_tm; fsetdec].
Ltac imp_map_pi_typing :=
  match goal with |- Typing _ (a_Pi ?r (map_term ?f ?A) ?z (map_term_body ?f ?k ?B ?z)) ?T =>
    imp_map_typing (map_term f (a_Pi r A k B)) T;
      [apply alpha_tm_sym, map_pi_shape; fsetdec|alpha_reflexivity|assumption]
  end.
Ltac imp_map_pi_type :=
  match goal with |- Typing _ ?u (a_Pi ?r (map_term ?f ?A) ?z (map_term_body ?f ?k ?B ?z)) =>
    imp_map_typing u (map_term f (a_Pi r A k B));
      [alpha_reflexivity|apply alpha_tm_sym, map_pi_shape; fsetdec|assumption]
  end.
Ltac imp_map_cpi_type :=
  match goal with
  | H : Typing _ ?u (map_term ?f (a_CPi ?p ?B))
    |- Typing _ ?u (a_CPi _ (map_cobody ?f ?B ?z)) =>
      imp_map_typing u (map_term f (a_CPi p B));
        [alpha_reflexivity|apply alpha_tm_sym, map_cpi_shape; fsetdec|exact H]
  end.

Ltac imp_map_cpi_typing :=
  match goal with |- Typing _ (a_CPi ?p (map_cobody ?f ?B ?z)) ?T =>
    match goal with HT : Typing _ (map_term f (a_CPi ?phi B)) T |- _ =>
      imp_map_typing (map_term f (a_CPi phi B)) T;
        [apply alpha_tm_sym; exact (map_cpi_shape f phi B z ltac:(fsetdec) ltac:(fsetdec))|alpha_reflexivity|exact HT]
    end
  end.

Local Hint Resolve implicit_maps_full implicit_maps_context_alpha implicit_maps_available_alpha
  mapped_implicit_valid implicit_map_star : implicit_mapping.

Ltac specialize_implicit_mapped :=
  repeat match goal with
  | IH : forall H, implicit_maps_context ?f ?G H -> _, M : implicit_maps_context ?f ?G ?H |- _ =>
       specialize (IH H M)
  | IH : forall H E, implicit_maps_context ?f ?G H -> implicit_maps_available ?f ?G H ?D E -> _,
    M : implicit_maps_context ?f ?G ?H, N : implicit_maps_available ?f ?G ?H ?D ?E |- _ =>
       specialize (IH H E M N)
  | IH : forall H E, implicit_maps_context ?f ?G H -> implicit_maps_available ?f ?G H (dom ?G) E -> _,
    M : implicit_maps_context ?f ?G ?H |- _ =>
       specialize (IH H (dom H) M (implicit_maps_full _ _ _ M))
  end.

Ltac implicit_scope_from_derivation :=
  first [apply safe_var | apply safe_cov | exact I
    | match goal with H : Typing ?G ?a ?A |- safe_tm _ =>
        let p := fresh in pose proof ((proj1 (proj2 implicit_syntax_wellformed)) G a A H) as p;
        unfold implicit_tm in p; tauto
      end
    | match goal with H : DefEq ?G ?D ?a ?b ?A |- safe_tm _ =>
        let p := fresh in pose proof ((proj1 (proj2 (proj2 (proj2 implicit_syntax_wellformed)))) G D a b A H) as p;
        unfold implicit_tm in p; tauto
      end].

Ltac imp_map_pi_eq :=
  match goal with
  | |- DefEq _ _ (a_Pi ?r (map_term ?f ?A1) ?z1 (map_term_body ?f ?k1 ?B1 ?z1))
                  (a_Pi ?r (map_term ?f ?A2) ?z2 (map_term_body ?f ?k2 ?B2 ?z2)) ?T =>
    imp_map_eq (map_term f (a_Pi r A1 k1 B1)) (map_term f (a_Pi r A2 k2 B2)) (map_term f a_Star);
    [apply alpha_tm_sym, map_pi_shape; fsetdec|apply alpha_tm_sym, map_pi_shape; fsetdec
    |apply alpha_tm_sym; map_code|assumption]
  end.

Ltac imp_map_cpi_eq :=
  match goal with
  | H : DefEq _ _ (map_term ?f (a_CPi ?p ?B1)) (map_term ?f (a_CPi ?q ?B2)) (map_term ?f a_Star)
    |- DefEq _ _ (a_CPi _ (map_cobody ?f ?B1 ?z1))
                 (a_CPi _ (map_cobody ?f ?B2 ?z2)) a_Star =>
    imp_map_eq (map_term f (a_CPi p B1)) (map_term f (a_CPi q B2)) (map_term f a_Star);
      [apply alpha_tm_sym; exact (map_cpi_shape f p B1 z1 ltac:(fsetdec) ltac:(fsetdec))
      |apply alpha_tm_sym; exact (map_cpi_shape f q B2 z2 ltac:(fsetdec) ltac:(fsetdec))
      |apply alpha_tm_sym; map_code|exact H]
  end.

Lemma implicit_mapped :
  forall f, pure_images f ->
  (forall G p, PropWff G p ->
    forall H, implicit_maps_context f G H -> PropWff H (map_constraint f p)) /\
  (forall G a A, Typing G a A ->
    forall H, implicit_maps_context f G H -> Typing H (map_term f a) (map_term f A)) /\
  (forall G D p q, Iso G D p q ->
    forall H E, implicit_maps_context f G H -> implicit_maps_available f G H D E ->
    Iso H E (map_constraint f p) (map_constraint f q)) /\
  (forall G D a b A, DefEq G D a b A ->
    forall H E, implicit_maps_context f G H -> implicit_maps_available f G H D E ->
    DefEq H E (map_term f a) (map_term f b) (map_term f A)).
Proof.
  intros f Hpure.
  destruct (implicit_ind
    (fun G p _ => forall H, implicit_maps_context f G H -> PropWff H (map_constraint f p))
    (fun G a A _ => forall H, implicit_maps_context f G H -> Typing H (map_term f a) (map_term f A))
    (fun G D p q _ => forall H E, implicit_maps_context f G H -> implicit_maps_available f G H D E ->
       Iso H E (map_constraint f p) (map_constraint f q))
    (fun G D a b A _ => forall H E, implicit_maps_context f G H -> implicit_maps_available f G H D E ->
       DefEq H E (map_term f a) (map_term f b) (map_term f A))
    (fun _ _ => True))
    as [HP [HT [HI [HE _]]]];
    try exact (conj HP (conj HT (conj HI HE))); intros; try exact I.
  all: specialize_implicit_mapped.
  - cbn [map_constraint]. apply E_Wff; eauto with implicit_mapping.
  - apply PropWff_alpha with (w0:=H0) (w1:=map_constraint f w1);
      [alpha_reflexivity|now apply map_constraint_alpha|apply H; eauto with implicit_mapping].
  - imp_map_typing a_Star a_Star; [map_code|map_code|apply E_Star; eauto with implicit_mapping].
  - eapply mapped_implicit_tm; eassumption.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_typing (a_Pi rho (map_term f A) z (map_term_body f bn_B B z)) a_Star.
    + apply map_pi_shape; fsetdec.
    + map_code.
    + eapply E_Pi with (L:=union L (union (map_reserved f) (dom H1))).
      * intros y Hy. imp_map_typing (map_term f (instantiate_tm bn_B B (a_Var_f y))) (map_term f a_Star).
        -- apply map_open_var_tm; fsetdec.
        -- apply alpha_tm_sym; map_code.
        -- apply H; [fsetdec|]. apply implicit_maps_context_tm_cons; try fsetdec; eauto with implicit_mapping.
      * eauto with implicit_mapping.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm a) (support_tm B)))) as [z Hz].
    imp_map_typing (a_UAbs rho z (map_term_body f bn_a a z)) (a_Pi rho (map_term f A) z (map_term_body f bn_B B z)).
    + map_code.
    + apply map_pi_shape; fsetdec.
    + eapply E_Abs with (L:=union L (union (map_reserved f) (dom H1))).
      * intros y Hy. imp_map_typing (map_term f (instantiate_tm bn_a a (a_Var_f y)))
          (map_term f (instantiate_tm bn_B B (a_Var_f y))).
        -- apply map_open_var_tm; fsetdec.
        -- apply map_open_var_tm; fsetdec.
        -- apply H; [fsetdec|]. apply implicit_maps_context_tm_cons; try fsetdec; eauto with implicit_mapping.
      * eauto with implicit_mapping.
      * intros y Hy.
        eapply rho_alpha with (a:=map_term f (instantiate_tm bn_a a (a_Var_f y))).
        -- apply alpha_tm_sym, map_open_var_tm; fsetdec.
        -- eapply implicit_mapped_rho; [assumption|fsetdec|eauto using AtomSetImpl.union_2|eauto using AtomSetImpl.union_2].
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_typing (a_App (map_term f b) Rel (map_term f a))
      (instantiate_tm z (map_term_body f bn_B B z) (map_term f a)).
    + map_code.
    + apply map_instantiate_tm; try fsetdec; implicit_scope_from_derivation.
    + eapply E_App with (A:=map_term f A); [imp_map_pi_type|eassumption].
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_typing (a_App (map_term f b) Irrel a_Bullet)
      (instantiate_tm z (map_term_body f bn_B B z) (map_term f a)).
    + map_code.
    + apply map_instantiate_tm; try fsetdec; implicit_scope_from_derivation.
    + eapply E_IApp with (A:=map_term f A); [imp_map_pi_type|eassumption].
  - eapply E_Conv with (A:=map_term f A); [eassumption|apply (implicit_map_eq_star f); assumption|apply (implicit_map_star f); assumption].
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_typing (a_CPi (map_constraint f phi) (map_cobody f B z)) a_Star.
    + apply map_cpi_shape; fsetdec.
    + map_code.
    + eapply E_CPi with (L:=union L (union (map_reserved f) (dom H1))); [|assumption].
      intros y Hy. imp_map_typing (map_term f (open_tm_wrt_co B (g_Var_f y))) (map_term f a_Star).
      * apply map_open_cov_tm; fsetdec.
      * apply alpha_tm_sym; map_code.
      * apply H; [fsetdec|]. apply implicit_maps_context_co_cons; try fsetdec; assumption.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm a) (support_tm B)))) as [z Hz].
    imp_map_typing (a_UCAbs (map_cobody f a z)) (a_CPi (map_constraint f phi) (map_cobody f B z)).
    + map_code.
    + apply map_cpi_shape; fsetdec.
    + eapply E_CAbs with (L:=union L (union (map_reserved f) (dom H1))); [|assumption].
      intros y Hy. imp_map_typing (map_term f (open_tm_wrt_co a (g_Var_f y)))
          (map_term f (open_tm_wrt_co B (g_Var_f y))).
      * apply map_open_cov_tm; fsetdec.
      * apply map_open_cov_tm; fsetdec.
      * apply H; [fsetdec|]. apply implicit_maps_context_co_cons; try fsetdec; assumption.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B1))) as [z Hz].
    imp_map_typing (a_CApp (map_term f a1) g_Triv) (open_tm_wrt_co (map_cobody f B1 z) g_Triv).
    + map_code.
    + apply map_open_triv_tm; fsetdec.
    + eapply E_CApp with (a:=map_term f a) (b:=map_term f b) (A:=map_term f A).
      * imp_map_cpi_type.
      * eassumption.
  - imp_map_typing (a_Fam F) A;
      [map_code|eapply implicit_mapped_fam; eassumption|eapply E_Fam; eauto with implicit_mapping].
  - imp_map_typing (map_term f w1) (map_term f w2);
      [now apply map_term_alpha|now apply map_term_alpha|apply H; eauto with implicit_mapping].
  - cbn [map_constraint]. apply E_PropCong; assumption.
  - cbn [map_constraint]. apply E_IsoConv; try assumption. now apply (implicit_map_eq_star f).
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    apply E_CPiFst with (B1:=map_cobody f B1 z) (B2:=map_cobody f B2 z).
    imp_map_eq (map_term f (a_CPi phi1 B1)) (map_term f (a_CPi phi2 B2)) (map_term f a_Star).
    + apply alpha_tm_sym, map_cpi_shape; fsetdec.
    + apply alpha_tm_sym, map_cpi_shape; fsetdec.
    + apply alpha_tm_sym; map_code.
    + assumption.
  - apply Iso_alpha with (w0:=H0) (w2:=map_constraint f w2) (w3:=map_constraint f w3);
      [alpha_reflexivity|now apply map_constraint_alpha|now apply map_constraint_alpha|apply H; eauto with implicit_mapping].
  - match goal with Hav : implicit_maps_available _ _ _ _ _ |- _ => eapply Hav; eassumption end.
  - now apply E_Refl.
  - now apply E_Sym.
  - eapply E_Trans; eassumption.
  - eapply E_Beta; [eassumption|eassumption|eapply implicit_mapped_beta; eassumption].
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    imp_map_eq (a_Pi rho (map_term f A1) z (map_term_body f bn_B1 B1 z))
      (a_Pi rho (map_term f A2) z (map_term_body f bn_B2 B2 z)) a_Star.
    + apply map_pi_shape; fsetdec.
    + apply map_pi_shape; fsetdec.
    + map_code.
    + eapply E_PiCong with (L:=union L (union (map_reserved f) (union (dom H4) D))).
      * imp_map_eq (map_term f A1) (map_term f A2) (map_term f a_Star);
          [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym; map_code|assumption].
      * intros y Hy.
        imp_map_eq (map_term f (instantiate_tm bn_B1 B1 (a_Var_f y)))
          (map_term f (instantiate_tm bn_B2 B2 (a_Var_f y))) (map_term f a_Star).
        -- apply map_open_var_tm; fsetdec.
        -- apply map_open_var_tm; fsetdec.
        -- apply alpha_tm_sym; map_code.
        -- assert (HM : implicit_maps_context f ((y,Tm A1)::G) ((y,Tm (map_term f A1))::H4)).
           { apply implicit_maps_context_tm_cons; try fsetdec; eauto with implicit_mapping. }
           apply H0; [fsetdec|assumption|apply implicit_maps_available_cons; try fsetdec; eauto with implicit_mapping].
      * eauto with implicit_mapping.
      * apply (implicit_map_star f). imp_map_pi_typing.
      * apply (implicit_map_star f). imp_map_pi_typing.
  - destruct (atom_fresh (union (map_reserved f)
       (union (support_tm b1) (union (support_tm b2) (support_tm B))))) as [z Hz].
    imp_map_eq (a_UAbs rho z (map_term_body f bn_b1 b1 z))
      (a_UAbs rho z (map_term_body f bn_b2 b2 z)) (a_Pi rho (map_term f A1) z (map_term_body f bn_B B z)).
    + map_code.
    + map_code.
    + apply map_pi_shape; fsetdec.
    + eapply E_AbsCong with (L:=union L (union (map_reserved f) (union (dom H1) D))).
      * intros y Hy.
        imp_map_eq (map_term f (instantiate_tm bn_b1 b1 (a_Var_f y)))
          (map_term f (instantiate_tm bn_b2 b2 (a_Var_f y)))
          (map_term f (instantiate_tm bn_B B (a_Var_f y))).
        -- apply map_open_var_tm; fsetdec.
        -- apply map_open_var_tm; fsetdec.
        -- apply map_open_var_tm; fsetdec.
        -- assert (HM : implicit_maps_context f ((y,Tm A1)::G) ((y,Tm (map_term f A1))::H1)).
           { apply implicit_maps_context_tm_cons; try fsetdec; eauto with implicit_mapping. }
           apply H; [fsetdec|assumption|apply implicit_maps_available_cons; try fsetdec; eauto with implicit_mapping].
      * eauto with implicit_mapping.
      * intros y Hy.
        eapply rho_alpha with (a:=map_term f (instantiate_tm bn_b1 b1 (a_Var_f y))).
        -- apply alpha_tm_sym, map_open_var_tm; fsetdec.
        -- eapply implicit_rho_by_purity; [assumption|fsetdec| |eauto using AtomSetImpl.union_2].
           pose proof ((proj1 (proj2 (proj2 (proj2 implicit_syntax_wellformed)))) _ _ _ _ _ (d y ltac:(fsetdec))) as Hw.
           unfold implicit_tm in Hw; tauto.
      * intros y Hy.
        eapply rho_alpha with (a:=map_term f (instantiate_tm bn_b2 b2 (a_Var_f y))).
        -- apply alpha_tm_sym, map_open_var_tm; fsetdec.
        -- eapply implicit_rho_by_purity; [assumption|fsetdec| |eauto using AtomSetImpl.union_2].
           pose proof ((proj1 (proj2 (proj2 (proj2 implicit_syntax_wellformed)))) _ _ _ _ _ (d y ltac:(fsetdec))) as Hw.
           unfold implicit_tm in Hw; tauto.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_eq (a_App (map_term f a1) Rel (map_term f a2))
      (a_App (map_term f b1) Rel (map_term f b2)) (instantiate_tm z (map_term_body f bn_B B z) (map_term f a2)).
    + map_code.
    + map_code.
    + apply map_instantiate_tm; try fsetdec; implicit_scope_from_derivation.
    + eapply E_AppCong with (A:=map_term f A).
      * imp_map_eq (map_term f a1) (map_term f b1) (map_term f (a_Pi Rel A bn_B B));
          [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym, map_pi_shape; fsetdec|assumption].
      * assumption.
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_eq (a_App (map_term f a1) Irrel a_Bullet)
      (a_App (map_term f b1) Irrel a_Bullet) (instantiate_tm z (map_term_body f bn_B B z) (map_term f a)).
    + map_code.
    + map_code.
    + apply map_instantiate_tm; try fsetdec; implicit_scope_from_derivation.
    + eapply E_IAppCong with (A:=map_term f A).
      * imp_map_eq (map_term f a1) (map_term f b1) (map_term f (a_Pi Irrel A bn_B B));
          [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym, map_pi_shape; fsetdec|assumption].
      * assumption.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    imp_map_eq (map_term f A1) (map_term f A2) a_Star.
    + alpha_reflexivity.
    + alpha_reflexivity.
    + map_code.
    + eapply E_PiFst with (rho:=rho) (bn_B1:=z) (bn_B2:=z)
        (B1:=map_term_body f bn_B1 B1 z) (B2:=map_term_body f bn_B2 B2 z).
      imp_map_pi_eq.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    imp_map_eq (instantiate_tm z (map_term_body f bn_B1 B1 z) (map_term f a1))
      (instantiate_tm z (map_term_body f bn_B2 B2 z) (map_term f a2)) a_Star.
    + apply map_instantiate_tm; try fsetdec; implicit_scope_from_derivation.
    + apply map_instantiate_tm; try fsetdec; implicit_scope_from_derivation.
    + map_code.
    + eapply E_PiSnd with (rho:=rho) (A1:=map_term f A1) (A2:=map_term f A2);
        [imp_map_pi_eq|assumption].
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm A) (support_tm B)))) as [z Hz].
    imp_map_eq (a_CPi (map_constraint f phi1) (map_cobody f A z))
      (a_CPi (map_constraint f phi2) (map_cobody f B z)) a_Star.
    + apply map_cpi_shape; fsetdec.
    + apply map_cpi_shape; fsetdec.
    + map_code.
    + eapply E_CPiCong with (L:=union L (union (map_reserved f) (union (dom H4) D))).
      * assumption.
      * intros y Hy.
        imp_map_eq (map_term f (open_tm_wrt_co A (g_Var_f y))) (map_term f (open_tm_wrt_co B (g_Var_f y)))
          (map_term f a_Star).
        -- apply map_open_cov_tm; fsetdec.
        -- apply map_open_cov_tm; fsetdec.
        -- apply alpha_tm_sym; map_code.
        -- assert (HM : implicit_maps_context f ((y,Co phi1)::G) ((y,Co (map_constraint f phi1))::H4)).
           { apply implicit_maps_context_co_cons; try fsetdec; assumption. }
           apply H0; [fsetdec|assumption|apply implicit_maps_available_cons; try fsetdec; eauto with implicit_mapping].
      * assumption.
      * apply (implicit_map_star f). imp_map_cpi_typing.
      * apply (implicit_map_star f). imp_map_cpi_typing.
  - destruct (atom_fresh (union (map_reserved f)
       (union (support_tm a) (union (support_tm b) (support_tm B))))) as [z Hz].
    imp_map_eq (a_UCAbs (map_cobody f a z)) (a_UCAbs (map_cobody f b z))
      (a_CPi (map_constraint f phi1) (map_cobody f B z)).
    + map_code.
    + map_code.
    + apply map_cpi_shape; fsetdec.
    + eapply E_CAbsCong with (L:=union L (union (map_reserved f) (union (dom H1) D))); [|assumption].
      intros y Hy.
      imp_map_eq (map_term f (open_tm_wrt_co a (g_Var_f y))) (map_term f (open_tm_wrt_co b (g_Var_f y)))
        (map_term f (open_tm_wrt_co B (g_Var_f y))).
      * apply map_open_cov_tm; fsetdec.
      * apply map_open_cov_tm; fsetdec.
      * apply map_open_cov_tm; fsetdec.
      * assert (HM : implicit_maps_context f ((y,Co phi1)::G) ((y,Co (map_constraint f phi1))::H1)).
        { apply implicit_maps_context_co_cons; try fsetdec; assumption. }
        apply H; [fsetdec|assumption|apply implicit_maps_available_cons; try fsetdec; eauto with implicit_mapping].
  - destruct (atom_fresh (union (map_reserved f) (support_tm B))) as [z Hz].
    imp_map_eq (a_CApp (map_term f a1) g_Triv) (a_CApp (map_term f b1) g_Triv)
      (open_tm_wrt_co (map_cobody f B z) g_Triv).
    + map_code.
    + map_code.
    + apply map_open_triv_tm; fsetdec.
    + eapply E_CAppCong with (a:=map_term f a) (b:=map_term f b) (A:=map_term f A).
      * imp_map_eq (map_term f a1) (map_term f b1) (map_term f (a_CPi (Eq a b A) B));
          [alpha_reflexivity|alpha_reflexivity|
           apply alpha_tm_sym; exact (map_cpi_shape f (Eq a b A) B z ltac:(fsetdec) ltac:(fsetdec))|assumption].
      * assumption.
  - destruct (atom_fresh (union (map_reserved f) (union (support_tm B1) (support_tm B2)))) as [z Hz].
    imp_map_eq (open_tm_wrt_co (map_cobody f B1 z) g_Triv) (open_tm_wrt_co (map_cobody f B2 z) g_Triv) a_Star.
    + apply map_open_triv_tm; fsetdec.
    + apply map_open_triv_tm; fsetdec.
    + map_code.
    + eapply E_CPiSnd with (A:=map_term f A) (A':=map_term f A');
        [imp_map_cpi_eq|eassumption|eassumption].
  - eapply E_Cast; eassumption.
  - eapply E_EqConv; [eassumption|].
    imp_map_eq (map_term f A) (map_term f B) (map_term f a_Star);
      [alpha_reflexivity|alpha_reflexivity|apply alpha_tm_sym; map_code|assumption].
  - imp_map_eq (map_term f A) (map_term f A') a_Star;
      [alpha_reflexivity|alpha_reflexivity|map_code|eapply E_IsoSnd; eassumption].
  - imp_map_eq (map_term f w2) (map_term f w3) (map_term f w4);
      [now apply map_term_alpha|now apply map_term_alpha|now apply map_term_alpha|apply H; eauto with implicit_mapping].
Qed.


Lemma pure_term_map : forall x u Hu, erased_term u -> pure_images (term_map x u Hu).
Proof. unfold pure_images; intros; cbn; now destruct (Atom.eq_dec x0 x). Qed.
Lemma pure_coercion_map : forall x g Hg, pure_images (coercion_map x g Hg).
Proof. intros; intro; reflexivity. Qed.

Lemma implicit_context_term_substitution : forall G x A u Hu,
  Ctx G -> Typing G u A ->
  x `notin` dom G -> x `notin` support_context G -> x `notin` support_tm A ->
  implicit_maps_context (term_map x u Hu) ((x,Tm A)::G) G.
Proof.
  intros G x A u Hu Hctx Htype Hdom Hnames Htyp.
  constructor; [assumption| |].
  - intros y B [Hhead|Htail].
    + injection Hhead as Hy HB; subst y B.
      apply Typing_alpha with (w0:=G) (w1:=u) (w2:=A);
        [alpha_reflexivity|apply term_map_variable|now apply term_map_fresh_tm|assumption].
    + apply Typing_alpha with (w0:=G) (w1:=a_Var_f y) (w2:=B).
      * alpha_reflexivity.
      * apply term_map_fresh_tm. cbn. pose proof (@binds_In _ _ _ _ Htail). fsetdec.
      * apply term_map_fresh_tm. scope_binding_support.
      * now apply E_Var.
  - intros c a b B [Hhead|Htail]; [discriminate|].
    apply DefEq_alpha with (w0:=G) (w2:=a) (w3:=b) (w4:=B).
    + alpha_reflexivity.
    + apply term_map_fresh_tm. scope_binding_support.
    + apply term_map_fresh_tm. scope_binding_support.
    + apply term_map_fresh_tm. scope_binding_support.
    + eapply E_Assn; [assumption|exact Htail|exact (@binds_In _ _ _ _ Htail)].
Qed.

Lemma implicit_context_co_substitution : forall G x a b A,
  Ctx G -> DefEq G (dom G) a b A ->
  x `notin` dom G -> x `notin` support_context G ->
  x `notin` support_tm a -> x `notin` support_tm b -> x `notin` support_tm A ->
  implicit_maps_context (coercion_map x g_Triv I) ((x,Co (Eq a b A))::G) G.
Proof.
  intros G x a b A Hctx Hco Hdom Hnames Ha Hb HA.
  constructor; [assumption| |].
  - intros y B [Hhead|Htail]; [discriminate|].
    apply Typing_alpha with (w0:=G) (w1:=a_Var_f y) (w2:=B).
    + alpha_reflexivity.
    + apply coercion_map_fresh_tm. cbn. pose proof (@binds_In _ _ _ _ Htail). fsetdec.
    + apply coercion_map_fresh_tm. scope_binding_support.
    + now apply E_Var.
  - intros c l r T [Hhead|Htail].
    + injection Hhead as Hc Hl Hr HT; subst c l r T.
      apply DefEq_alpha with (w0:=G) (w2:=a) (w3:=b) (w4:=A);
        [alpha_reflexivity|now apply coercion_map_fresh_tm|now apply coercion_map_fresh_tm
        |now apply coercion_map_fresh_tm|assumption].
    + apply DefEq_alpha with (w0:=G) (w2:=l) (w3:=r) (w4:=T).
      * alpha_reflexivity.
      * apply coercion_map_fresh_tm. scope_binding_support.
      * apply coercion_map_fresh_tm. scope_binding_support.
      * apply coercion_map_fresh_tm. scope_binding_support.
      * eapply E_Assn; [assumption|exact Htail|exact (@binds_In _ _ _ _ Htail)].
Qed.

Lemma implicit_inst_kind : implicit_instantiation_kind.
Proof.
  intros G r A binder B u Hpi Hu.
  destruct (implicit_pi_inv _ _ _ _ _ _ Hpi) as [_ [L Hbody]].
  destruct (atom_fresh (union L (union (dom G) (union (support_context G)
    (union (support_tm A) (support_tm B)))))) as [x Hx].
  assert (HxL : x `notin` L) by fsetdec.
  destruct ((proj1 (proj2 implicit_syntax_wellformed)) _ _ _ Hu) as [_ [[Hsafe Hplain] _]].
  pose (f := term_map x u Hsafe).
  assert (Hmap : implicit_maps_context f ((x,Tm A)::G) G).
  { unfold f. apply implicit_context_term_substitution; try fsetdec; [|assumption].
    exact ((proj1 (proj2 implicit_ctx_of_judgments)) _ _ _ Hu). }
  pose proof ((proj1 (proj2 (implicit_mapped f (pure_term_map _ _ _ Hplain))))
    _ _ _ (Hbody x HxL) _ Hmap) as HT.
  apply Typing_alpha with (w0:=G) (w1:=map_term f (instantiate_tm binder B (a_Var_f x))) (w2:=map_term f a_Star).
  - alpha_reflexivity.
  - apply alpha_tm_sym. change (alpha_tm (instantiate_tm x (instantiate_tm binder B (a_Var_f x)) u) (instantiate_tm binder B u)).
    apply term_subst_opened; [assumption|fsetdec].
  - apply alpha_tm_sym; map_code.
  - assumption.
Qed.

Lemma implicit_open_kind : implicit_opening_kind.
Proof.
  intros G a b A B Hpi Hg.
  destruct (implicit_cpi_inv _ _ _ _ Hpi) as [_ [L Hbody]].
  destruct (atom_fresh (union L (union (dom G) (union (support_context G)
    (union (support_tm a) (union (support_tm b) (union (support_tm A) (support_tm B)))))))) as [x Hx].
  assert (HxL : x `notin` L) by fsetdec.
  pose (f := coercion_map x g_Triv I).
  assert (Hmap : implicit_maps_context f ((x,Co (Eq a b A))::G) G).
  { unfold f. apply implicit_context_co_substitution; try fsetdec; [|assumption].
    exact ((proj2 (proj2 (proj2 implicit_ctx_of_judgments))) _ _ _ _ _ Hg). }
  pose proof ((proj1 (proj2 (implicit_mapped f (pure_coercion_map _ _ _))))
    _ _ _ (Hbody x HxL) _ Hmap) as HT.
  apply Typing_alpha with (w0:=G) (w1:=map_term f (open_tm_wrt_co B (g_Var_f x))) (w2:=map_term f a_Star).
  - alpha_reflexivity.
  - apply alpha_tm_sym. change (alpha_tm (replace_co_tm x g_Triv (open_tm_wrt_co B (g_Var_f x))) (open_tm_wrt_co B g_Triv)).
    apply co_subst_opened; [exact I|fsetdec].
  - apply alpha_tm_sym; map_code.
  - assumption.
Qed.

Definition implicit_regularity := implicit_regularity_from_substitution implicit_inst_kind implicit_open_kind.

Theorem erase_mutual :
  (forall G a A, AnnTyping G a A ->
          Typing (erase_context G) (erase_tm a) (erase_tm A)) /\
  (forall G phi, AnnPropWff G phi ->
          PropWff (erase_context G) (erase_constraint phi)) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
          Iso (erase_context G) D
              (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b,
      AnnDefEq G D g a b ->
      forall A, AnnTyping G a A ->
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) /\
  (forall G, AnnCtx G -> Ctx (erase_context G) /\
    forall c t, binds c t G -> binds c (erase_sort t) (erase_context G)).
Proof.
  exact (erase_from_implicit_substitution implicit_inst_kind implicit_open_kind).
Qed.


Lemma ann_equivalent_kinds : forall G D A B,
  AnnTyping G A a_Star -> AnnTyping G B a_Star ->
  alpha_tm (erase_tm A) (erase_tm B) ->
  AnnDefEq G D (g_Refl2 A B (g_Refl a_Star)) A B.
Proof.
  intros. eapply An_EraseEq; try eassumption.
  apply An_Refl with (A:=a_Star). apply An_Star.
  exact ((proj1 (proj2 ann_ctx_of_judgments)) _ _ _ H).
Qed.

Lemma ann_convert_erased : forall G a A B,
  AnnTyping G a A -> AnnTyping G B a_Star ->
  alpha_tm (erase_tm A) (erase_tm B) ->
  AnnTyping G (a_Conv a (g_Refl2 A B (g_Refl a_Star))) B.
Proof.
  intros; eapply An_Conv; [exact H| |exact H0].
  apply ann_equivalent_kinds; [exact (ann_typing_kind _ _ _ H)|assumption|assumption].
Qed.

Lemma ann_equal_erased : forall G D a b A B,
  AnnTyping G a A -> AnnTyping G b B ->
  alpha_tm (erase_tm a) (erase_tm b) ->
  alpha_tm (erase_tm A) (erase_tm B) ->
  exists g, AnnDefEq G D g a b.
Proof.
  intros; eexists; apply An_EraseEq with (A:=A) (B:=B);
    eauto 7 using ann_equivalent_kinds, ann_typing_kind.
Qed.

Lemma ann_eq_compose : forall G D g h a m b A M,
  AnnTyping G a A -> AnnTyping G m M ->
  alpha_tm (erase_tm A) (erase_tm M) ->
  AnnDefEq G D g a m -> AnnDefEq G D h m b ->
  exists k, AnnDefEq G D k a b.
Proof.
  intros. eexists; eapply An_Trans; eauto 7 using ann_equivalent_kinds, ann_typing_kind.
Qed.

Lemma ann_eq_reverse : forall G D g a b A B,
  AnnTyping G a A -> AnnTyping G b B ->
  alpha_tm (erase_tm A) (erase_tm B) ->
  AnnDefEq G D g a b -> AnnDefEq G D (g_Sym g) b a.
Proof.
  intros. eapply An_Sym; eauto 7 using ann_equivalent_kinds, ann_typing_kind.
Qed.

Lemma ann_eq_endpoints : forall G D g a b A B a' b' A' B',
  AnnDefEq G D g a b ->
  AnnTyping G a A -> AnnTyping G b B ->
  AnnTyping G a' A' -> AnnTyping G b' B' ->
  alpha_tm (erase_tm a') (erase_tm a) -> alpha_tm (erase_tm b) (erase_tm b') ->
  alpha_tm (erase_tm A') (erase_tm A) -> alpha_tm (erase_tm A) (erase_tm B) ->
  alpha_tm (erase_tm B) (erase_tm B') ->
  exists g', AnnDefEq G D g' a' b'.
Proof.
  intros G D g a b A B a' b' A' B' H Hab Hba Ha' Hb' Ha Hb HA HT HB.
  destruct (ann_equal_erased G D a' a A' A Ha' Hab Ha HA) as [g1 Hg1].
  destruct (ann_equal_erased G D b b' B B' Hba Hb' Hb HB) as [g2 Hg2].
  destruct (ann_eq_compose G D g g2 a b b' A B Hab Hba HT H Hg2) as [g3 Hg3].
  exact (ann_eq_compose G D g1 g3 a' a b' A' A Ha' Hab HA Hg1 Hg3).
Qed.


Definition type_annotation G a A :=
  forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
  exists a0 A0, alpha_tm (erase_tm a0) a /\ alpha_tm (erase_tm A0) A /\ AnnTyping G0 a0 A0.
Definition prop_annotation G p :=
  forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
  exists p0, alpha_constraint (erase_constraint p0) p /\ AnnPropWff G0 p0.
Definition iso_annotation G D p q :=
  forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
  exists g0 p0 q0, alpha_constraint (erase_constraint p0) p /\
    alpha_constraint (erase_constraint q0) q /\ AnnIso G0 D g0 p0 q0.
Definition eq_annotation G D a b A :=
  forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
  exists g a0 b0 A0, alpha_tm (erase_tm a0) a /\ alpha_tm (erase_tm b0) b /\
    alpha_tm (erase_tm A0) A /\ AnnDefEq G0 D g a0 b0 /\
    AnnTyping G0 a0 A0 /\ AnnTyping G0 b0 A0.


Lemma annotation_kind : forall G a, type_annotation G a a_Star ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  exists a0, alpha_tm (erase_tm a0) a /\ AnnTyping H a0 a_Star.
Proof.
  intros G a Hant H Hctx Hvalid.
  destruct (Hant H Hctx Hvalid) as [a0 [T [Ha [HT Htype]]]].
  exists (a_Conv a0 (g_Refl2 T a_Star (g_Refl a_Star))).
  split; [exact Ha|eauto using ann_convert_erased, An_Star].
Qed.

Lemma ann_eq_kind_annotated : forall G D a b, eq_annotation G D a b a_Star ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  exists g a0 b0, alpha_tm (erase_tm a0) a /\ alpha_tm (erase_tm b0) b /\
    AnnDefEq H D g a0 b0 /\ AnnTyping H a0 a_Star /\ AnnTyping H b0 a_Star.
Proof.
  intros G D a b Hant H Hctx Hvalid.
  destruct (Hant H Hctx Hvalid) as [g [a0 [b0 [T [Ha [Hb [HT [He [Hta Htb]]]]]]]]].
  pose (h := g_Refl2 T a_Star (g_Refl a_Star)).
  assert (Hta' : AnnTyping H (a_Conv a0 h) a_Star) by (apply ann_convert_erased; auto using An_Star).
  assert (Htb' : AnnTyping H (a_Conv b0 h) a_Star) by (apply ann_convert_erased; auto using An_Star).
  destruct (ann_eq_endpoints H D g a0 b0 T T _ _ a_Star a_Star He Hta Htb Hta' Htb')
    as [g' Hg']; try solve [apply alpha_tm_sym; assumption|assumption|alpha_reflexivity].
  exists g', (a_Conv a0 h), (a_Conv b0 h). tauto.
Qed.

Lemma alpha_erase_binding_co : forall G H c p,
  alpha_context (erase_context G) H -> binds c (Co p) H ->
  exists p0, binds c (Co p0) G /\ alpha_constraint (erase_constraint p0) p.
Proof.
  intros G H c p Hctx Hbind. apply alpha_context_sym in Hctx.
  destruct (alpha_context_binds _ _ Hctx _ _ Hbind) as [[A|phi] [Hfound Hrel]]; try contradiction.
  apply alpha_constraint_sym in Hrel. clear Hctx Hbind.
  induction G as [|[x [B|q]] G IH]; cbn in Hfound; try contradiction.
  - destruct Hfound as [Hhit|Hhit]; [discriminate|].
    destruct (IH Hhit) as [p0 [Hp Halpha]]. exists p0. auto.
  - destruct Hfound as [Hhit|Hhit].
    + injection Hhit as <- <-. exists q. auto.
    + destruct (IH Hhit) as [p0 [Hp Halpha]]. exists p0. auto.
Qed.

Lemma annotation_erase_context_cons : forall G H x s t,
  alpha_context (erase_context H) G -> alpha_sort (erase_sort t) s ->
  alpha_context (erase_context ((x,t)::H)) ((x,s)::G).
Proof. intros. constructor; [now split|assumption]. Qed.

Lemma annotation_context_dom : forall G H, alpha_context (erase_context H) G -> dom H = dom G.
Proof. intros; rewrite <- erase_context_dom. now apply alpha_context_dom. Qed.

Lemma annotation_type_pi_view : forall G r T A k B,
  forall K, AnnTyping G T K -> alpha_tm (erase_tm T) (a_Pi r A k B) ->
  exists A0 k0 B0,
    alpha_tm (erase_tm (a_Pi r A0 k0 B0)) (a_Pi r A k B) /\
    AnnTyping G (a_Pi r A0 k0 B0) a_Star.
Proof.
  intros G r T A k B K HT.
  induction HT; intros HA; try solve [destruct rho; apply alpha_tm_encode in HA; discriminate]; try solve [apply alpha_tm_encode in HA; discriminate].
  - pose proof (proj1 (alpha_tm_encode _ _) HA) as HE. cbn in HE. injection HE as Hr _ _. subst rho.
    exists A0,bn_B,B0. split; [assumption|eauto using An_Pi].
  - exact (IHHT1 HA).
  - destruct IHHT as [A0 [k0 [B0 [HP HQ]]]].
    { eapply alpha_tm_trans; [apply alpha_tm_sym, erase_alpha_tm; exact H0|exact HA]. }
    exists A0,k0,B0. split; [assumption|].
    eapply AnnTyping_alpha; [exact H|alpha_reflexivity|alpha_reflexivity|assumption].
Qed.

Lemma annotation_type_cpi_view : forall G T p B,
  forall K, AnnTyping G T K -> alpha_tm (erase_tm T) (a_CPi p B) ->
  exists p0 B0, alpha_tm (erase_tm (a_CPi p0 B0)) (a_CPi p B) /\
    AnnTyping G (a_CPi p0 B0) a_Star.
Proof.
  intros G T p B K HT.
  induction HT; intros HA; try solve [destruct rho; apply alpha_tm_encode in HA; discriminate]; try solve [apply alpha_tm_encode in HA; discriminate].
  - exact (IHHT1 HA).
  - exists phi,B0. split; [assumption|eauto using An_CPi].
  - destruct IHHT as [p0 [B0 [HP HQ]]].
    { eapply alpha_tm_trans; [apply alpha_tm_sym, erase_alpha_tm; exact H0|exact HA]. }
    exists p0,B0. split; [assumption|].
    eapply AnnTyping_alpha; [exact H|alpha_reflexivity|alpha_reflexivity|assumption].
Qed.

Lemma annotation_pi_components : forall r A k B A0 k0 B0,
  alpha_tm (a_Pi r A0 k0 B0) (a_Pi r A k B) ->
  alpha_tm A0 A /\ forall a a0, safe_tm a0 -> alpha_tm a0 a ->
    alpha_tm (instantiate_tm k0 B0 a0) (instantiate_tm k B a).
Proof.
  intros r A k B A0 k0 B0 H; apply alpha_tm_encode in H. cbn in H.
  injection H as Hd Hb. split; [now apply alpha_tm_encode|].
  intros a a0 Hsafe Ha. pose proof (safe_alpha_tm _ _ Ha Hsafe) as Hsafea.
  apply alpha_tm_encode. rewrite !encode_inst_tm_with by assumption. rewrite Hb.
  apply alpha_tm_encode in Ha. now rewrite Ha.
Qed.

Lemma annotation_cpi_components : forall p B p0 B0,
  alpha_tm (a_CPi p0 B0) (a_CPi p B) ->
  alpha_constraint p0 p /\ alpha_tm B0 B.
Proof.
  intros p B p0 B0 H; apply alpha_tm_encode in H. cbn in H.
  injection H as Hp Hb. split; [now apply alpha_constraint_encode|now apply alpha_tm_encode].
Qed.

Lemma annotation_pi_result : forall r A k B A0 k0 B0 u u0,
  alpha_tm (erase_tm (a_Pi r A0 k0 B0)) (a_Pi r A k B) ->
  safe_tm u0 -> alpha_tm (erase_tm u0) u ->
  alpha_tm (erase_tm (instantiate_tm k0 B0 u0)) (instantiate_tm k B u).
Proof.
  intros. eapply alpha_tm_trans; [apply erase_instantiate|].
  eapply (proj2 (annotation_pi_components _ _ _ _ _ _ _ H)); auto using erase_safe_tm.
Qed.

Lemma annotation_cpi_result : forall p B p0 B0 g,
  alpha_tm (erase_tm (a_CPi p0 B0)) (a_CPi p B) ->
  alpha_tm (erase_tm (open_tm_wrt_co B0 g)) (open_tm_wrt_co B g_Triv).
Proof.
  intros. eapply alpha_tm_trans; [apply erase_open|].
  apply open_co_alpha; [exact (proj2 (annotation_cpi_components _ _ _ _ H))|alpha_reflexivity].
Qed.

Lemma annotation_eq_finish : forall G D g a b A B a0 b0 T,
  AnnDefEq G D g a b -> AnnTyping G a A -> AnnTyping G b B ->
  alpha_tm (erase_tm a) a0 -> alpha_tm (erase_tm b) b0 ->
  alpha_tm (erase_tm A) T -> alpha_tm (erase_tm B) T ->
  exists g' a' b' T', alpha_tm (erase_tm a') a0 /\ alpha_tm (erase_tm b') b0 /\
    alpha_tm (erase_tm T') T /\ AnnDefEq G D g' a' b' /\
    AnnTyping G a' T' /\ AnnTyping G b' T'.
Proof.
  intros G D g a b A B a0 b0 T He Ha Hb Ha0 Hb0 HA HB.
  assert (HBA : alpha_tm (erase_tm B) (erase_tm A)) by (eapply alpha_tm_trans; [exact HB|now apply alpha_tm_sym]).
  pose (b' := a_Conv b (g_Refl2 B A (g_Refl a_Star))).
  assert (Hb' : AnnTyping G b' A) by (apply ann_convert_erased; eauto 7 using ann_typing_kind).
  destruct (ann_equal_erased G D b b' B A Hb Hb' ltac:(alpha_reflexivity) HBA) as [h Hh].
  destruct (ann_eq_compose G D g h a b b' A B Ha Hb (alpha_tm_sym _ _ HBA) He Hh) as [k Hk].
  exists k,a,b',A. tauto.
Qed.

Lemma annotation_eq_prop : forall G D g a b A a0 b0 T p,
  AnnDefEq G D g a b -> AnnTyping G a A -> AnnTyping G b A ->
  alpha_tm (erase_tm a) a0 -> alpha_tm (erase_tm b) b0 ->
  alpha_tm (erase_tm A) T -> AnnPropWff G p ->
  alpha_constraint (erase_constraint p) (Eq a0 b0 T) ->
  exists h, match p with Eq l r _ => AnnDefEq G D h l r end.
Proof.
  intros G D g a b A a0 b0 T [l r U] He Ha Hb Hal Har HAT Hp Halpha.
  destruct (alpha_eq_components _ _ _ _ _ _ Halpha) as [Hl [Hr HU]].
  destruct (ann_wff_components _ _ _ _ Hp) as [Hleft [V [Hright HV]]].
  eapply ann_eq_endpoints; [exact He|exact Ha|exact Hb|exact Hleft|exact Hright|..].
  - eapply alpha_tm_trans; [exact Hl|now apply alpha_tm_sym].
  - eapply alpha_tm_trans; [exact Har|now apply alpha_tm_sym].
  - eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym].
  - alpha_reflexivity.
  - eapply alpha_tm_trans with (b:=erase_tm U); [eapply alpha_tm_trans; [exact HAT|now apply alpha_tm_sym]|exact HV].
Qed.

Lemma annotation_app_alpha : forall r a b a0 b0,
  alpha_tm (erase_tm a0) a -> alpha_tm (erase_tm b0) b ->
  alpha_tm (erase_tm (a_App a0 r b0)) (a_App a r (match r with Rel => b | Irrel => a_Bullet end)).
Proof.
  intros. apply alpha_tm_encode in H, H0. apply alpha_tm_encode.
  destruct r; cbn; now rewrite H, ?H0.
Qed.

Lemma annotation_capp_alpha : forall a a0 g,
  alpha_tm (erase_tm a0) a -> alpha_tm (erase_tm (a_CApp a0 g)) (a_CApp a g_Triv).
Proof. intros; apply alpha_tm_encode in H; apply alpha_tm_encode; cbn; now rewrite H. Qed.

Lemma annotation_app_case : forall G r a b A k B,
  type_annotation G b (a_Pi r A k B) -> type_annotation G a A ->
  type_annotation G (a_App b r (match r with Rel => a | Irrel => a_Bullet end)) (instantiate_tm k B a).
Proof.
  intros G r a b A k B HF HA H Hctx Hvalid.
  destruct (HF H Hctx Hvalid) as [f [P [Hf [HP Htf]]]].
  destruct (HA H Hctx Hvalid) as [u [U [Hu [HU Htu]]]].
  destruct (annotation_type_pi_view H r P A k B a_Star (ann_typing_kind _ _ _ Htf) HP)
    as [A0 [k0 [B0 [HP0 HPk]]]].
  destruct (annotation_pi_components _ _ _ _ _ _ _ HP0) as [Hdom _].
  pose (f0 := a_Conv f (g_Refl2 P (a_Pi r A0 k0 B0) (g_Refl a_Star))).
  pose (u0 := a_Conv u (g_Refl2 U A0 (g_Refl a_Star))).
  assert (Hf0 : AnnTyping H f0 (a_Pi r A0 k0 B0)).
  { apply ann_convert_erased; try assumption. eapply alpha_tm_trans; [exact HP|now apply alpha_tm_sym]. }
  assert (Hu0 : AnnTyping H u0 A0).
  { apply ann_convert_erased; [exact Htu|exact (ann_pi_domain _ _ _ _ _ _ HPk)|].
    eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym]. }
  exists (a_App f0 r u0), (instantiate_tm k0 B0 u0). repeat split.
  - now apply annotation_app_alpha.
  - eapply annotation_pi_result; [exact HP0|exact (proj1 (ann_scope_typing _ _ _ Hu0))|exact Hu].
  - now apply An_App with (A:=A0).
Qed.

Lemma annotation_capp_case : forall G a1 a b A B,
  type_annotation G a1 (a_CPi (Eq a b A) B) -> eq_annotation G (dom G) a b A ->
  type_annotation G (a_CApp a1 g_Triv) (open_tm_wrt_co B g_Triv).
Proof.
  intros G a1 a b A B HF HE H Hctx Hvalid.
  destruct (HF H Hctx Hvalid) as [f [P [Hf [HP Htf]]]].
  destruct (HE H Hctx Hvalid) as [g [l [r [T [Hl [Hr [HT [Hg [Htl Htr]]]]]]]]].
  destruct (annotation_type_cpi_view H P (Eq a b A) B a_Star (ann_typing_kind _ _ _ Htf) HP) as [p [B0 [HP0 HPk]]].
  destruct (annotation_cpi_components _ _ _ _ HP0) as [Hphi _].
  pose proof (ann_cpi_domain _ _ _ _ HPk) as HPw.
  rewrite <- (annotation_context_dom _ _ Hctx) in Hg.
  destruct (annotation_eq_prop _ _ _ _ _ _ _ _ _ _ Hg Htl Htr Hl Hr HT HPw Hphi) as [g0 Hg0].
  pose (f0 := a_Conv f (g_Refl2 P (a_CPi p B0) (g_Refl a_Star))).
  assert (Hf0 : AnnTyping H f0 (a_CPi p B0)).
  { apply ann_convert_erased; try assumption. eapply alpha_tm_trans; [exact HP|now apply alpha_tm_sym]. }
  exists (a_CApp f0 g0),(open_tm_wrt_co B0 g0). repeat split.
  - now apply annotation_capp_alpha.
  - eapply annotation_cpi_result; exact HP0.
  - destruct p; eapply An_CApp; eassumption.
Qed.

Lemma annotation_term_body_code : forall x k B B0,
  x `notin` support_tm B ->
  alpha_tm (erase_tm B0) (instantiate_tm k B (a_Var_f x)) ->
  encode_tm (x::nil) (erase_tm B0) = encode_tm (k::nil) B.
Proof.
  intros x k B B0 Hx HE. apply alpha_tm_encode in HE. rewrite encode_instantiate_var in HE.
  change (encode_tm (nil ++ x::nil) (erase_tm B0) = encode_tm (k::nil) B).
  rewrite ((proj1 encode_term_close) (erase_tm B0) nil x 0), HE.
  apply close_term_open_tm. exact (proj1 ((proj1 fresh_encoded_names) B (k::nil) x 0 0 Hx)).
Qed.

Definition close_annotation_tm x a := edit_tm (close_co_code x) 0 0 a.
Definition close_annotation_co x g := edit_co (close_co_code x) 0 0 g.

Lemma annotation_co_body_code : forall x B B0,
  x `notin` support_tm B ->
  alpha_tm (erase_tm B0) (open_tm_wrt_co B (g_Var_f x)) ->
  alpha_tm (erase_tm (close_annotation_tm x B0)) B.
Proof.
  intros x B B0 Hx HE. apply alpha_tm_encode in HE. rewrite encode_simple_open_tm in HE by apply safe_cov.
  unfold close_annotation_tm. rewrite ((proj1 erase_edit) _ _ (close_co_code x)) by (split; reflexivity).
  apply alpha_tm_encode. rewrite (proj1 commute_encode_close_co), HE.
  apply close_co_open_tm. exact (proj2 ((proj1 fresh_encoded_names) B nil x 0 0 Hx)).
Qed.

Lemma annotation_pi_alpha : forall x r A k B A0 B0,
  x `notin` support_tm B -> alpha_tm (erase_tm A0) A ->
  alpha_tm (erase_tm B0) (instantiate_tm k B (a_Var_f x)) ->
  alpha_tm (erase_tm (a_Pi r A0 x B0)) (a_Pi r A k B).
Proof.
  intros. apply alpha_tm_encode. cbn. f_equal.
  - now apply alpha_tm_encode.
  - now apply annotation_term_body_code.
Qed.
Lemma annotation_abs_alpha : forall x r A k b b0,
  x `notin` support_tm b -> alpha_tm (erase_tm b0) (instantiate_tm k b (a_Var_f x)) ->
  alpha_tm (erase_tm (a_Abs r A x b0)) (a_UAbs r k b).
Proof. intros; apply alpha_tm_encode; cbn; f_equal; now apply annotation_term_body_code. Qed.
Lemma annotation_cpi_alpha : forall x p B p0 B0,
  x `notin` support_tm B -> alpha_constraint (erase_constraint p0) p ->
  alpha_tm (erase_tm B0) (open_tm_wrt_co B (g_Var_f x)) ->
  alpha_tm (erase_tm (a_CPi p0 (close_annotation_tm x B0))) (a_CPi p B).
Proof.
  intros. apply alpha_tm_encode; cbn; f_equal.
  - now apply alpha_constraint_encode.
  - apply alpha_tm_encode. now apply annotation_co_body_code.
Qed.
Lemma annotation_cabs_alpha : forall x p a a0,
  x `notin` support_tm a -> alpha_tm (erase_tm a0) (open_tm_wrt_co a (g_Var_f x)) ->
  alpha_tm (erase_tm (a_CAbs p (close_annotation_tm x a0))) (a_UCAbs a).
Proof.
  intros. apply alpha_tm_encode; cbn; f_equal. apply alpha_tm_encode. now apply annotation_co_body_code.
Qed.

Lemma annotation_rho : forall x y r k a a0,
  x `notin` support_tm a ->
  alpha_tm (erase_tm a0) (instantiate_tm k a (a_Var_f x)) ->
  RhoCheck r y (instantiate_tm k a (a_Var_f y)) ->
  RhoCheck r y (erase_tm (instantiate_tm x a0 (a_Var_f y))).
Proof.
  intros. eapply rho_alpha; [apply alpha_tm_sym|exact H1].
  eapply alpha_tm_trans with (b:=instantiate_tm x (erase_tm a0) (a_Var_f y)); [apply erase_instantiate|].
  apply alpha_tm_encode. rewrite !encode_instantiate_var.
  now rewrite (annotation_term_body_code _ _ _ _ H H0).
Qed.

Definition preserves_bindings (G H : context) :=
  forall x s, binds x s G -> binds x s H.

Lemma annotation_term_transport : forall G H x A u Hu,
  AnnCtx H -> AnnTyping H u A -> preserves_bindings G H ->
  x `notin` dom H -> x `notin` support_context G -> x `notin` support_tm A ->
  maps_context (term_map x u Hu) ((x,Tm A)::G) H /\
  forall D, maps_available (term_map x u Hu) ((x,Tm A)::G) H D D.
Proof.
  intros G H x A u Hu Hctx Htype Hinc Hdom Hnames Htyp. split.
  - constructor; [assumption| |].
    + intros y B [Hhead|Htail].
      * injection Hhead as Hy HB; subst y B.
        apply AnnTyping_alpha with (w0:=H) (w1:=u) (w2:=A);
          [alpha_reflexivity|apply term_map_variable|now apply term_map_fresh_tm|assumption].
      * apply AnnTyping_alpha with (w0:=H) (w1:=a_Var_f y) (w2:=B).
        -- alpha_reflexivity.
        -- apply term_map_fresh_tm. cbn. pose proof (@binds_In _ _ _ _ (Hinc _ _ Htail)). fsetdec.
        -- apply term_map_fresh_tm. scope_binding_support.
        -- apply An_Var; auto.
    + intros c a b B [Hhead|Htail]; [discriminate|].
      apply AnnDefEq_alpha with (w0:=H) (w2:=g_Var_f c) (w3:=a) (w4:=b).
      * alpha_reflexivity.
      * apply alpha_co_encode. now rewrite map_coercion_code.
      * apply term_map_fresh_tm. scope_binding_support.
      * apply term_map_fresh_tm. scope_binding_support.
      * eapply An_Assn; [assumption|exact (Hinc _ _ Htail)|exact (@binds_In _ _ _ _ (Hinc _ _ Htail))].
  - intros D c a b B [Hhead|Htail] Hin; [discriminate|].
    apply AnnDefEq_alpha with (w0:=H) (w2:=g_Var_f c) (w3:=a) (w4:=b).
    + alpha_reflexivity.
    + apply alpha_co_encode. now rewrite map_coercion_code.
    + apply term_map_fresh_tm. intro Hbad; apply Hnames; apply (binding_support G c (Co (Eq a b B)) Htail); cbn; fsetdec.
    + apply term_map_fresh_tm. intro Hbad; apply Hnames; apply (binding_support G c (Co (Eq a b B)) Htail); cbn; fsetdec.
    + eapply An_Assn; eauto.
Qed.

Lemma annotation_co_transport : forall G H x a b A g Hg,
  AnnCtx H -> AnnDefEq H (dom H) g a b -> preserves_bindings G H ->
  x `notin` dom H -> x `notin` support_context G ->
  x `notin` support_tm a -> x `notin` support_tm b ->
  maps_context (coercion_map x g Hg) ((x,Co (Eq a b A))::G) H /\
  forall D, x `notin` D -> maps_available (coercion_map x g Hg) ((x,Co (Eq a b A))::G) H D D.
Proof.
  intros G H x a b A g Hg Hctx Hco Hinc Hdom Hnames Ha Hb. split.
  - constructor; [assumption| |].
    + intros y B [Hhead|Htail]; [discriminate|].
      apply AnnTyping_alpha with (w0:=H) (w1:=a_Var_f y) (w2:=B).
      * alpha_reflexivity.
      * apply coercion_map_fresh_tm. cbn. pose proof (@binds_In _ _ _ _ (Hinc _ _ Htail)). fsetdec.
      * apply coercion_map_fresh_tm. scope_binding_support.
      * apply An_Var; auto.
    + intros c l r T [Hhead|Htail].
      * injection Hhead as Hc Hl Hr HT; subst c l r T.
        apply AnnDefEq_alpha with (w0:=H) (w2:=g) (w3:=a) (w4:=b).
        -- alpha_reflexivity.
        -- apply coercion_map_variable.
        -- now apply coercion_map_fresh_tm.
        -- now apply coercion_map_fresh_tm.
        -- assumption.
      * apply AnnDefEq_alpha with (w0:=H) (w2:=g_Var_f c) (w3:=l) (w4:=r).
        -- alpha_reflexivity.
        -- apply coercion_map_fresh_co. cbn. pose proof (@binds_In _ _ _ _ (Hinc _ _ Htail)). fsetdec.
        -- apply coercion_map_fresh_tm. scope_binding_support.
        -- apply coercion_map_fresh_tm. scope_binding_support.
        -- eapply An_Assn; [assumption|exact (Hinc _ _ Htail)|exact (@binds_In _ _ _ _ (Hinc _ _ Htail))].
  - intros D HD c l r T [Hhead|Htail] Hin.
    + injection Hhead as <- _ _ _. contradiction.
    + apply AnnDefEq_alpha with (w0:=H) (w2:=g_Var_f c) (w3:=l) (w4:=r).
      * alpha_reflexivity.
      * apply coercion_map_fresh_co. cbn. pose proof (@binds_In _ _ _ _ (Hinc _ _ Htail)). fsetdec.
      * apply coercion_map_fresh_tm. intro Hbad; apply Hnames; apply (binding_support G c (Co (Eq l r T)) Htail); cbn; fsetdec.
      * apply coercion_map_fresh_tm. intro Hbad; apply Hnames; apply (binding_support G c (Co (Eq l r T)) Htail); cbn; fsetdec.
      * eapply An_Assn; eauto.
Qed.

Definition mapped_annotation f := ann_mapped f (map_beta f) (map_signature f).
Definition annotation_map_typing f := proj1 (proj2 (mapped_annotation f)).
Definition annotation_map_eq f := proj2 (proj2 (proj2 (mapped_annotation f))).

Lemma annotation_bind_tm_typing : forall G x A a T,
  AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm A ->
  AnnTyping ((x,Tm A)::G) a T ->
  forall y, y `notin` add x (dom G) ->
  AnnTyping ((y,Tm A)::G) (instantiate_tm x a (a_Var_f y)) (instantiate_tm x T (a_Var_f y)).
Proof.
  intros G x A a T HC HA Hx Hnames Hsupp HT y Hy.
  assert (HC' : AnnCtx ((y,Tm A)::G)) by (apply An_ConsTm; try assumption; fsetdec).
  assert (HV : AnnTyping ((y,Tm A)::G) (a_Var_f y) A) by (apply An_Var; [assumption|now left]).
  destruct (annotation_term_transport G _ x A _ (safe_var y) HC' HV) as [HM _];
    try (red; intros; now right); try assumption; try (cbn; fsetdec).
  exact (annotation_map_typing _ _ _ _ HT _ HM).
Qed.

Lemma annotation_bind_tm_star : forall G x A a,
  AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm A ->
  AnnTyping ((x,Tm A)::G) a a_Star ->
  forall y, y `notin` add x (dom G) ->
  AnnTyping ((y,Tm A)::G) (instantiate_tm x a (a_Var_f y)) a_Star.
Proof.
  intros. eapply map_star_type with (f:=term_map x (a_Var_f y) (safe_var y)).
  exact (annotation_bind_tm_typing _ _ _ _ _ H H0 H1 H2 H3 H4 _ H5).
Qed.

Lemma annotation_bind_tm_equation : forall G x D A a b g,
  AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm A ->
  AnnDefEq ((x,Tm A)::G) D g a b ->
  forall y, y `notin` add x (dom G) ->
  AnnDefEq ((y,Tm A)::G) D (instantiate_co x g (a_Var_f y))
    (instantiate_tm x a (a_Var_f y)) (instantiate_tm x b (a_Var_f y)).
Proof.
  intros G x D A a b g HC HA Hx Hnames Hsupp HE y Hy.
  assert (HC' : AnnCtx ((y,Tm A)::G)) by (apply An_ConsTm; try assumption; fsetdec).
  assert (HV : AnnTyping ((y,Tm A)::G) (a_Var_f y) A) by (apply An_Var; [assumption|now left]).
  destruct (annotation_term_transport G _ x A _ (safe_var y) HC' HV) as [HM HD];
    try (red; intros; now right); try assumption; try (cbn; fsetdec).
  exact (annotation_map_eq _ _ _ _ _ _ HE _ _ HM (HD D)).
Qed.

Lemma annotation_bind_co_typing : forall G x a b A t T,
  AnnCtx G -> AnnPropWff G (Eq a b A) -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm a -> x `notin` support_tm b ->
  AnnTyping ((x,Co (Eq a b A))::G) t T ->
  forall y, y `notin` add x (dom G) ->
  AnnTyping ((y,Co (Eq a b A))::G) (open_tm_wrt_co (close_annotation_tm x t) (g_Var_f y))
    (open_tm_wrt_co (close_annotation_tm x T) (g_Var_f y)).
Proof.
  intros G x a b A t T HC HP Hx Hnames Ha Hb HT y Hy.
  assert (HC' : AnnCtx ((y,Co (Eq a b A))::G)) by (apply An_ConsCo; try assumption; fsetdec).
  assert (HV : AnnDefEq ((y,Co (Eq a b A))::G) (dom ((y,Co (Eq a b A))::G)) (g_Var_f y) a b).
  { eapply An_Assn with (A:=A); [assumption|now left|cbn; fsetdec]. }
  destruct (annotation_co_transport G _ x a b A _ (safe_cov y) HC' HV) as [HM _];
    try (red; intros; now right); try assumption; try (cbn; fsetdec).
  exact (annotation_map_typing _ _ _ _ HT _ HM).
Qed.

Lemma annotation_bind_co_star : forall G x a b A t,
  AnnCtx G -> AnnPropWff G (Eq a b A) -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm a -> x `notin` support_tm b ->
  AnnTyping ((x,Co (Eq a b A))::G) t a_Star ->
  forall y, y `notin` add x (dom G) ->
  AnnTyping ((y,Co (Eq a b A))::G) (open_tm_wrt_co (close_annotation_tm x t) (g_Var_f y)) a_Star.
Proof. intros. exact (annotation_bind_co_typing _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5 _ H6). Qed.

Lemma annotation_bind_co_equation : forall G x D a b A l r g,
  AnnCtx G -> AnnPropWff G (Eq a b A) -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm a -> x `notin` support_tm b ->
  x `notin` D -> AnnDefEq ((x,Co (Eq a b A))::G) D g l r ->
  forall y, y `notin` add x (dom G) ->
  AnnDefEq ((y,Co (Eq a b A))::G) D (open_co_wrt_co (close_annotation_co x g) (g_Var_f y))
    (open_tm_wrt_co (close_annotation_tm x l) (g_Var_f y)) (open_tm_wrt_co (close_annotation_tm x r) (g_Var_f y)).
Proof.
  intros G x D a b A l r g HC HP Hx Hnames Ha Hb HD HE y Hy.
  assert (HC' : AnnCtx ((y,Co (Eq a b A))::G)) by (apply An_ConsCo; try assumption; fsetdec).
  assert (HV : AnnDefEq ((y,Co (Eq a b A))::G) (dom ((y,Co (Eq a b A))::G)) (g_Var_f y) a b).
  { eapply An_Assn with (A:=A); [assumption|now left|cbn; fsetdec]. }
  destruct (annotation_co_transport G _ x a b A _ (safe_cov y) HC' HV) as [HM HDS];
    try (red; intros; now right); try assumption; try (cbn; fsetdec).
  exact (annotation_map_eq _ _ _ _ _ _ HE _ _ HM (HDS D HD)).
Qed.

Lemma annotation_pi_rule : forall G r A k B L,
  type_annotation G A a_Star ->
  (forall x, x `notin` L -> type_annotation ((x,Tm A)::G) (instantiate_tm k B (a_Var_f x)) a_Star) ->
  type_annotation G (a_Pi r A k B) a_Star.
Proof.
  intros G r A k B L HA HB H Hctx Hvalid.
  destruct (annotation_kind _ _ HA H Hctx Hvalid) as [A0 [Halpha HAK]].
  destruct (atom_fresh (union L (union (dom H) (union (support_context H) (union (support_tm A0) (support_tm B)))))) as [x Hx].
  assert (HC : alpha_context (erase_context ((x,Tm A0)::H)) ((x,Tm A)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV : AnnCtx ((x,Tm A0)::H)) by (apply An_ConsTm; try assumption; fsetdec).
  destruct (annotation_kind _ _ (HB x ltac:(fsetdec)) _ HC HV) as [B0 [HBody HBT]].
  exists (a_Pi r A0 x B0), a_Star. repeat split.
  - apply annotation_pi_alpha; try assumption; fsetdec.
  - apply An_Pi with (L:=add x (dom H)); [|assumption].
    apply annotation_bind_tm_star; try assumption; fsetdec.
Qed.

Lemma annotation_abs_rule : forall G r A k a l B L,
  type_annotation G A a_Star ->
  (forall x, x `notin` L -> type_annotation ((x,Tm A)::G) (instantiate_tm k a (a_Var_f x)) (instantiate_tm l B (a_Var_f x))) ->
  (forall x, x `notin` L -> RhoCheck r x (instantiate_tm k a (a_Var_f x))) ->
  type_annotation G (a_UAbs r k a) (a_Pi r A l B).
Proof.
  intros G r A k a l B L HA HB HR H Hctx Hvalid.
  destruct (annotation_kind _ _ HA H Hctx Hvalid) as [A0 [Halpha HAK]].
  destruct (atom_fresh (union L (union (dom H) (union (support_context H)
    (union (support_tm A0) (union (support_tm a) (support_tm B))))))) as [x Hx].
  assert (HC : alpha_context (erase_context ((x,Tm A0)::H)) ((x,Tm A)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV : AnnCtx ((x,Tm A0)::H)) by (apply An_ConsTm; try assumption; fsetdec).
  destruct (HB x ltac:(fsetdec) _ HC HV) as [a0 [B0 [HBody [HType HAnn]]]].
  exists (a_Abs r A0 x a0),(a_Pi r A0 x B0). repeat split.
  - apply annotation_abs_alpha; try assumption; fsetdec.
  - apply annotation_pi_alpha; try assumption; fsetdec.
  - apply An_Abs with (L:=union L (add x (dom H))); [assumption| |].
    + intros y Hy. apply annotation_bind_tm_typing; try assumption; fsetdec.
    + intros y Hy. eapply annotation_rho; [|exact HBody|apply HR]; fsetdec.
Qed.

Lemma annotation_cpi_rule : forall G p B L,
  prop_annotation G p ->
  (forall x, x `notin` L -> type_annotation ((x,Co p)::G) (open_tm_wrt_co B (g_Var_f x)) a_Star) ->
  type_annotation G (a_CPi p B) a_Star.
Proof.
  intros G p B L HP HB H Hctx Hvalid.
  destruct (HP H Hctx Hvalid) as [[a b A] [Hp HPw]].
  destruct (atom_fresh (union L (union (dom H) (union (support_context H)
    (union (support_tm a) (union (support_tm b) (support_tm B))))))) as [x Hx].
  assert (HC : alpha_context (erase_context ((x,Co (Eq a b A))::H)) ((x,Co p)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV : AnnCtx ((x,Co (Eq a b A))::H)) by (apply An_ConsCo; try assumption; fsetdec).
  destruct (annotation_kind _ _ (HB x ltac:(fsetdec)) _ HC HV) as [B0 [HBody HBT]].
  exists (a_CPi (Eq a b A) (close_annotation_tm x B0)), a_Star. repeat split.
  - apply annotation_cpi_alpha; try assumption; fsetdec.
  - apply An_CPi with (L:=add x (dom H)); [assumption|].
    apply annotation_bind_co_star; try assumption; fsetdec.
Qed.

Lemma annotation_cabs_rule : forall G p a B L,
  prop_annotation G p ->
  (forall x, x `notin` L -> type_annotation ((x,Co p)::G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))) ->
  type_annotation G (a_UCAbs a) (a_CPi p B).
Proof.
  intros G p a B L HP HB H Hctx Hvalid.
  destruct (HP H Hctx Hvalid) as [[l r A] [Hp HPw]].
  destruct (atom_fresh (union L (union (dom H) (union (support_context H)
    (union (support_tm l) (union (support_tm r) (union (support_tm a) (support_tm B)))))))) as [x Hx].
  assert (HC : alpha_context (erase_context ((x,Co (Eq l r A))::H)) ((x,Co p)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV : AnnCtx ((x,Co (Eq l r A))::H)) by (apply An_ConsCo; try assumption; fsetdec).
  destruct (HB x ltac:(fsetdec) _ HC HV) as [a0 [B0 [HBody [HType HAnn]]]].
  exists (a_CAbs (Eq l r A) (close_annotation_tm x a0)), (a_CPi (Eq l r A) (close_annotation_tm x B0)). repeat split.
  - apply annotation_cabs_alpha; try assumption; fsetdec.
  - apply annotation_cpi_alpha; try assumption; fsetdec.
  - apply An_CAbs with (L:=add x (dom H)); [assumption|].
    apply annotation_bind_co_typing; try assumption; fsetdec.
Qed.

Lemma annotation_conversion_rule : forall G a A B,
  type_annotation G a A -> eq_annotation G (dom G) A B a_Star ->
  type_annotation G a B.
Proof.
  intros G a A B HA HE H Hctx Hvalid.
  destruct (HA H Hctx Hvalid) as [a0 [A0 [Ha [HT Htype]]]].
  destruct (ann_eq_kind_annotated _ _ _ _ HE H Hctx Hvalid) as [g [A1 [B1 [HA1 [HB1 [Hg [HTA HTB]]]]]]].
  rewrite <- (annotation_context_dom _ _ Hctx) in Hg.
  assert (HA0 : AnnTyping H A0 a_Star) by exact (ann_typing_kind _ _ _ Htype).
  assert (Halpha : alpha_tm (erase_tm A0) (erase_tm A1)) by (eapply alpha_tm_trans; [exact HT|now apply alpha_tm_sym]).
  destruct (ann_equal_erased H (dom H) A0 A1 a_Star a_Star HA0 HTA Halpha ltac:(alpha_reflexivity)) as [h Hh].
  destruct (ann_eq_compose H (dom H) h g A0 A1 B1 a_Star a_Star HA0 HTA ltac:(alpha_reflexivity) Hh Hg) as [k Hk].
  exists (a_Conv a0 k),B1. repeat split; try assumption.
  eapply An_Conv; eassumption.
Qed.

Lemma annotation_assumption_rule : forall G D c a b A,
  binds c (Co (Eq a b A)) G -> c `in` D -> eq_annotation G D a b A.
Proof.
  intros G D c a b A Hbind HD H Hctx Hvalid.
  destruct (alpha_erase_binding_co _ _ _ _ Hctx Hbind) as [[l r U] [Hb Hp]].
  destruct (alpha_eq_components _ _ _ _ _ _ Hp) as [Hl [Hr HU]].
  pose proof (ann_binding_valid _ Hvalid _ _ Hb) as HW.
  destruct (ann_wff_components _ _ _ _ HW) as [Htl [V [Htr HT]]].
  eapply annotation_eq_finish with (g:=g_Var_f c) (A:=U) (B:=V); try eassumption.
  - eapply An_Assn; eassumption.
  - eapply alpha_tm_trans with (b:=erase_tm U); [now apply alpha_tm_sym|exact HU].
Qed.

Lemma annotation_transitivity_rule : forall G D a m b A,
  eq_annotation G D a m A -> eq_annotation G D m b A -> eq_annotation G D a b A.
Proof.
  intros G D a m b A Hleft Hright H HC HV.
  destruct (Hleft H HC HV) as [g [a0 [m0 [U [Ha [Hm [HU [Hg [Hta Htm]]]]]]]]].
  destruct (Hright H HC HV) as [h [m1 [b0 [V [Hm' [Hb [HV' [Hh [Htm' Htb]]]]]]]]].
  assert (Halpha_m : alpha_tm (erase_tm m0) (erase_tm m1)) by (eapply alpha_tm_trans; [exact Hm|now apply alpha_tm_sym]).
  assert (Halpha_T : alpha_tm (erase_tm U) (erase_tm V)) by (eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym]).
  destruct (ann_equal_erased H D m0 m1 U V Htm Htm' Halpha_m Halpha_T) as [j Hj].
  destruct (ann_eq_compose H D g j a0 m0 m1 U U Hta Htm ltac:(alpha_reflexivity) Hg Hj) as [k Hk].
  destruct (ann_eq_compose H D k h a0 m1 b0 U V Hta Htm' Halpha_T Hk Hh) as [e He].
  eapply annotation_eq_finish; eassumption.
Qed.

Lemma annotation_beta_rule : forall G D a b A,
  type_annotation G a A -> type_annotation G b A -> Beta a b ->
  eq_annotation G D a b A.
Proof.
  intros G D a b A HA HB HR H HC HV.
  destruct (HA H HC HV) as [a0 [U [Ha [HU Hta]]]].
  destruct (HB H HC HV) as [b0 [V [Hb [HV' Htb]]]].
  eapply annotation_eq_finish with (g:=g_Beta a0 b0) (a:=a0) (b:=b0) (A:=U) (B:=V); try eassumption.
  eapply An_Beta; try eassumption.
  - eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym].
  - eapply Beta_alpha; eassumption.
Qed.

Lemma annotation_iso_cong : forall G D l r A l' r',
  eq_annotation G D l l' A -> eq_annotation G D r r' A ->
  iso_annotation G D (Eq l r A) (Eq l' r' A).
Proof.
  intros G D l r A l' r' HL HR H HC HV.
  destruct (HL H HC HV) as [g [l0 [l1 [U [Hl [Hl' [HU [Hg [Htl Htl']]]]]]]]].
  destruct (HR H HC HV) as [h [r0 [r1 [V [Hr [Hr' [HV' [Hh [Htr Htr']]]]]]]]].
  assert (HUV : alpha_tm (erase_tm U) (erase_tm V)) by (eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym]).
  exists (g_EqCong g U h), (Eq l0 r0 U), (Eq l1 r1 U). repeat split.
  - apply alpha_constraint_encode; cbn. f_equal; now apply alpha_tm_encode.
  - apply alpha_constraint_encode; cbn. f_equal; now apply alpha_tm_encode.
  - apply An_PropCong; try assumption; eapply An_Wff; eassumption.
Qed.

Lemma annotation_iso_conv : forall G D l r A B,
  eq_annotation G D A B a_Star ->
  prop_annotation G (Eq l r A) -> prop_annotation G (Eq l r B) ->
  iso_annotation G D (Eq l r A) (Eq l r B).
Proof.
  intros G D l r A B HE HP HQ H HC HV.
  destruct (HP H HC HV) as [[l0 r0 U] [HP0 HPW]].
  destruct (HQ H HC HV) as [[l1 r1 V] [HQ0 HQW]].
  destruct (ann_eq_kind_annotated _ _ _ _ HE H HC HV) as [g [A0 [B0 [Ha [Hb [Hg [Hta Htb]]]]]]].
  destruct (alpha_eq_components _ _ _ _ _ _ HP0) as [Hl [Hr HU]].
  destruct (alpha_eq_components _ _ _ _ _ _ HQ0) as [Hl' [Hr' HV']].
  pose proof (ann_typing_kind _ _ _ (proj1 (ann_wff_components _ _ _ _ HPW))) as HUk.
  pose proof (ann_typing_kind _ _ _ (proj1 (ann_wff_components _ _ _ _ HQW))) as HVk.
  destruct (ann_eq_endpoints H D g A0 B0 a_Star a_Star U V a_Star a_Star Hg Hta Htb HUk HVk)
    as [h Hh]; try alpha_reflexivity.
  - eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym].
  - eapply alpha_tm_trans; [exact Hb|now apply alpha_tm_sym].
  - exists (g_IsoConv (Eq l0 r0 U) (Eq l1 r1 V) h), (Eq l0 r0 U), (Eq l1 r1 V). repeat split; try assumption.
    apply An_IsoConv; try assumption.
    + eapply alpha_tm_trans; [exact Hl|now apply alpha_tm_sym].
    + eapply alpha_tm_trans; [exact Hr|now apply alpha_tm_sym].
Qed.

Lemma annotation_eq_cast_rule : forall G D a b A a' b' B,
  eq_annotation G D a b A -> iso_annotation G D (Eq a b A) (Eq a' b' B) ->
  eq_annotation G D a' b' B.
Proof.
  intros G D a b A a' b' B HE HI H HC HV.
  destruct (HE H HC HV) as [g [u [v [T [Hu [Hv [HT [Hg [Htu Htv]]]]]]]]].
  destruct (HI H HC HV) as [h [[l r U] [[l' r' V] [HP [HQ Hh]]]]].
  destruct (proj1 ann_eq_head_kinds _ _ _ _ _ Hh) as [HPw HQw].
  destruct (annotation_eq_prop _ _ _ _ _ _ _ _ _ _ Hg Htu Htv Hu Hv HT HPw HP) as [k Hk].
  destruct (ann_wff_components _ _ _ _ HQw) as [Hl [V' [Hr HVV]]].
  destruct (alpha_eq_components _ _ _ _ _ _ HQ) as [He1 [He2 He3]].
  eapply annotation_eq_finish with (g:=g_Cast k h) (a:=l') (b:=r') (A:=V) (B:=V'); try eassumption.
  - eapply An_Cast; eassumption.
  - eapply alpha_tm_trans with (b:=erase_tm V); [now apply alpha_tm_sym|exact He3].
Qed.

Lemma annotation_eq_conv_rule : forall G D a b A B,
  eq_annotation G D a b A -> eq_annotation G (dom G) A B a_Star ->
  eq_annotation G D a b B.
Proof.
  intros G D a b A B HE HF H HC HV.
  destruct (HE H HC HV) as [g [a0 [b0 [U [Ha [Hb [HU [Hg [Hta Htb]]]]]]]]].
  destruct (ann_eq_kind_annotated _ _ _ _ HF H HC HV) as [h [T [V [HT [HV' [Hh [Htk Hvk]]]]]]].
  rewrite <- (annotation_context_dom _ _ HC) in Hh.
  pose proof (ann_typing_kind _ _ _ Hta) as Huk.
  assert (HUT : alpha_tm (erase_tm U) (erase_tm T)) by (eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym]).
  destruct (ann_equal_erased H (dom H) U T a_Star a_Star Huk Htk HUT ltac:(alpha_reflexivity)) as [j Hj].
  destruct (ann_eq_compose H (dom H) j h U T V a_Star a_Star Huk Htk ltac:(alpha_reflexivity) Hj Hh) as [k Hk].
  assert (Hta' : AnnTyping H (a_Conv a0 k) V) by (eapply An_Conv; eassumption).
  assert (Htb' : AnnTyping H (a_Conv b0 k) V) by (eapply An_Conv; eassumption).
  pose proof (ann_eq_reverse H (dom H) k U V a_Star a_Star Huk Hvk ltac:(alpha_reflexivity) Hk) as Hrev.
  assert (H1 : AnnDefEq H D (g_Refl2 (a_Conv a0 k) a0 (g_Sym k)) (a_Conv a0 k) a0).
  { eapply An_EraseEq; [exact Hta'|exact Hta|alpha_reflexivity|exact Hrev]. }
  assert (H2 : AnnDefEq H D (g_Refl2 b0 (a_Conv b0 k) k) b0 (a_Conv b0 k)).
  { eapply An_EraseEq; [exact Htb|exact Htb'|alpha_reflexivity|exact Hk]. }
  assert (H3 : AnnDefEq H D (g_Trans g (g_Refl2 b0 (a_Conv b0 k) k)) a0 (a_Conv b0 k)).
  { eapply An_Trans; [exact Hg|exact H2|exact Hta|exact Htb|eapply An_Refl; exact Huk]. }
  eexists (g_Trans _ _), (a_Conv a0 k), (a_Conv b0 k), V. repeat split; try assumption.
  eapply An_Trans; [exact H1|exact H3|exact Hta'|exact Hta|exact Hrev].
Qed.

Lemma annotation_eq_pi_views : forall G D r A k B A' k' B',
  eq_annotation G D (a_Pi r A k B) (a_Pi r A' k' B') a_Star ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  exists g U l T V m S,
    alpha_tm (erase_tm (a_Pi r U l T)) (a_Pi r A k B) /\
    alpha_tm (erase_tm (a_Pi r V m S)) (a_Pi r A' k' B') /\
    AnnTyping H (a_Pi r U l T) a_Star /\ AnnTyping H (a_Pi r V m S) a_Star /\
    AnnDefEq H D g (a_Pi r U l T) (a_Pi r V m S).
Proof.
  intros G D r A k B A' k' B' HE H HC HV.
  destruct (ann_eq_kind_annotated _ _ _ _ HE H HC HV) as [g [p [q [Hp [Hq [Hg [Htp Htq]]]]]]].
  destruct (annotation_type_pi_view H r p A k B _ Htp Hp) as [U [l [T [HP HTP]]]].
  destruct (annotation_type_pi_view H r q A' k' B' _ Htq Hq) as [V [m [S [HQ HTQ]]]].
  destruct (ann_eq_endpoints H D g p q a_Star a_Star _ _ a_Star a_Star Hg Htp Htq HTP HTQ)
    as [h Hh]; try alpha_reflexivity.
  - eapply alpha_tm_trans; [exact HP|now apply alpha_tm_sym].
  - eapply alpha_tm_trans; [exact Hq|now apply alpha_tm_sym].
  - exists h,U,l,T,V,m,S. tauto.
Qed.

Lemma annotation_eq_cpi_views : forall G D p B q C,
  eq_annotation G D (a_CPi p B) (a_CPi q C) a_Star ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  exists g p0 U q0 V,
    alpha_tm (erase_tm (a_CPi p0 U)) (a_CPi p B) /\
    alpha_tm (erase_tm (a_CPi q0 V)) (a_CPi q C) /\
    AnnTyping H (a_CPi p0 U) a_Star /\ AnnTyping H (a_CPi q0 V) a_Star /\
    AnnDefEq H D g (a_CPi p0 U) (a_CPi q0 V).
Proof.
  intros G D p B q C HE H HC HV.
  destruct (ann_eq_kind_annotated _ _ _ _ HE H HC HV) as [g [u [v [Hu [Hv [Hg [Htu Htv]]]]]]].
  destruct (annotation_type_cpi_view H u p B _ Htu Hu) as [p0 [U [HP HTP]]].
  destruct (annotation_type_cpi_view H v q C _ Htv Hv) as [q0 [V [HQ HTQ]]].
  destruct (ann_eq_endpoints H D g u v a_Star a_Star _ _ a_Star a_Star Hg Htu Htv HTP HTQ)
    as [h Hh]; try alpha_reflexivity.
  - eapply alpha_tm_trans; [exact HP|now apply alpha_tm_sym].
  - eapply alpha_tm_trans; [exact Hv|now apply alpha_tm_sym].
  - exists h,p0,U,q0,V. tauto.
Qed.

Lemma annotation_pi_fst_rule : forall G D r A k B A' k' B',
  eq_annotation G D (a_Pi r A k B) (a_Pi r A' k' B') a_Star -> eq_annotation G D A A' a_Star.
Proof.
  intros G D r A k B A' k' B' HE H HC HV.
  destruct (annotation_eq_pi_views _ _ _ _ _ _ _ _ _ HE H HC HV) as [g [U [l [T [V [m [S [HP [HQ [HTP [HTQ Hg]]]]]]]]]]].
  exists (g_PiFst g),U,V,a_Star. repeat split.
  - exact (proj1 (annotation_pi_components _ _ _ _ _ _ _ HP)).
  - exact (proj1 (annotation_pi_components _ _ _ _ _ _ _ HQ)).
  - eapply An_PiFst; exact Hg.
  - eapply ann_pi_domain; exact HTP.
  - eapply ann_pi_domain; exact HTQ.
Qed.

Lemma annotation_cpi_fst_rule : forall G D p B q C,
  eq_annotation G D (a_CPi p B) (a_CPi q C) a_Star -> iso_annotation G D p q.
Proof.
  intros G D p B q C HE H HC HV.
  destruct (annotation_eq_cpi_views _ _ _ _ _ _ HE H HC HV) as [g [p0 [U [q0 [V [HP [HQ [HTP [HTQ Hg]]]]]]]]].
  exists (g_CPiFst g),p0,q0. repeat split.
  - exact (proj1 (annotation_cpi_components _ _ _ _ HP)).
  - exact (proj1 (annotation_cpi_components _ _ _ _ HQ)).
  - eapply An_CPiFst; exact Hg.
Qed.

Lemma annotation_iso_snd_rule : forall G D a b A a' b' B,
  iso_annotation G D (Eq a b A) (Eq a' b' B) -> eq_annotation G D A B a_Star.
Proof.
  intros G D a b A a' b' B HI H HC HV.
  destruct (HI H HC HV) as [g [[l r U] [[l' r' V] [HP [HQ Hg]]]]].
  destruct (proj1 ann_eq_head_kinds _ _ _ _ _ Hg) as [HPw HQw].
  destruct (alpha_eq_components _ _ _ _ _ _ HP) as [_ [_ HU]].
  destruct (alpha_eq_components _ _ _ _ _ _ HQ) as [_ [_ HV']].
  exists (g_IsoSnd g),U,V,a_Star. repeat split; try assumption.
  - eapply An_IsoSnd; exact Hg.
  - exact (ann_typing_kind _ _ _ (proj1 (ann_wff_components _ _ _ _ HPw))).
  - exact (ann_typing_kind _ _ _ (proj1 (ann_wff_components _ _ _ _ HQw))).
Qed.

Lemma annotation_eq_functions : forall G D a b P,
  eq_annotation G D a b P ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  forall T, AnnTyping H T a_Star -> alpha_tm (erase_tm T) P ->
  exists g a0 b0, alpha_tm (erase_tm a0) a /\ alpha_tm (erase_tm b0) b /\
    AnnDefEq H D g a0 b0 /\ AnnTyping H a0 T /\ AnnTyping H b0 T.
Proof.
  intros G D a b P HE H HC HV T HT HP.
  destruct (HE H HC HV) as [g [a0 [b0 [U [Ha [Hb [HU [Hg [Hta Htb]]]]]]]]].
  assert (HUT : alpha_tm (erase_tm U) (erase_tm T)) by (eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym]).
  pose (k := g_Refl2 U T (g_Refl a_Star)).
  assert (Hta' : AnnTyping H (a_Conv a0 k) T) by (apply ann_convert_erased; assumption).
  assert (Htb' : AnnTyping H (a_Conv b0 k) T) by (apply ann_convert_erased; assumption).
  destruct (ann_eq_endpoints H D g a0 b0 U U _ _ T T Hg Hta Htb Hta' Htb') as [h Hh];
    try solve [assumption|now apply alpha_tm_sym|alpha_reflexivity].
  exists h,(a_Conv a0 k),(a_Conv b0 k). tauto.
Qed.

Lemma annotation_eq_pi_functions : forall G D r a b A k B,
  eq_annotation G D a b (a_Pi r A k B) ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  exists g a0 b0 U l T, alpha_tm (erase_tm a0) a /\ alpha_tm (erase_tm b0) b /\
    alpha_tm (erase_tm (a_Pi r U l T)) (a_Pi r A k B) /\
    AnnTyping H (a_Pi r U l T) a_Star /\ AnnDefEq H D g a0 b0 /\
    AnnTyping H a0 (a_Pi r U l T) /\ AnnTyping H b0 (a_Pi r U l T).
Proof.
  intros G D r a b A k B HE H HC HV.
  destruct (HE H HC HV) as [g [a0 [b0 [P [Ha [Hb [HP [Hg [Hta Htb]]]]]]]]].
  destruct (annotation_type_pi_view H r P A k B _ (ann_typing_kind _ _ _ Hta) HP) as [U [l [T [HP0 HPk]]]].
  destruct (annotation_eq_functions _ _ _ _ _ HE H HC HV _ HPk HP0) as [h [a1 [b1 [Ha' [Hb' [Hh [Hta' Htb']]]]]]].
  exists h,a1,b1,U,l,T. tauto.
Qed.

Lemma annotation_eq_cpi_functions : forall G D a b p B,
  eq_annotation G D a b (a_CPi p B) ->
  forall H, alpha_context (erase_context H) G -> AnnCtx H ->
  exists g a0 b0 p0 T, alpha_tm (erase_tm a0) a /\ alpha_tm (erase_tm b0) b /\
    alpha_tm (erase_tm (a_CPi p0 T)) (a_CPi p B) /\
    AnnTyping H (a_CPi p0 T) a_Star /\ AnnDefEq H D g a0 b0 /\
    AnnTyping H a0 (a_CPi p0 T) /\ AnnTyping H b0 (a_CPi p0 T).
Proof.
  intros G D a b p B HE H HC HV.
  destruct (HE H HC HV) as [g [a0 [b0 [P [Ha [Hb [HP [Hg [Hta Htb]]]]]]]]].
  destruct (annotation_type_cpi_view H P p B _ (ann_typing_kind _ _ _ Hta) HP) as [p0 [T [HP0 HPk]]].
  destruct (annotation_eq_functions _ _ _ _ _ HE H HC HV _ HPk HP0) as [h [a1 [b1 [Ha' [Hb' [Hh [Hta' Htb']]]]]]].
  exists h,a1,b1,p0,T. tauto.
Qed.

Lemma annotation_finish_left_cast : forall G D g h a b A B a0 b0 T,
  AnnDefEq G D g a b -> AnnTyping G a A -> AnnTyping G b B ->
  AnnDefEq G (dom G) h A B ->
  alpha_tm (erase_tm a) a0 -> alpha_tm (erase_tm b) b0 -> alpha_tm (erase_tm A) T ->
  exists g' a' b' T', alpha_tm (erase_tm a') a0 /\ alpha_tm (erase_tm b') b0 /\
    alpha_tm (erase_tm T') T /\ AnnDefEq G D g' a' b' /\
    AnnTyping G a' T' /\ AnnTyping G b' T'.
Proof.
  intros G D g h a b A B a0 b0 T Hg HTa HTb Hh Ha Hb HA.
  pose proof (ann_typing_kind _ _ _ HTa) as HAk.
  pose proof (ann_typing_kind _ _ _ HTb) as HBk.
  pose proof (ann_eq_reverse G (dom G) h A B a_Star a_Star HAk HBk ltac:(alpha_reflexivity) Hh) as Hrev.
  assert (HTb' : AnnTyping G (a_Conv b (g_Sym h)) A) by (eapply An_Conv; eassumption).
  assert (He : AnnDefEq G D (g_Refl2 b (a_Conv b (g_Sym h)) (g_Sym h)) b (a_Conv b (g_Sym h))).
  { eapply An_EraseEq; [exact HTb|exact HTb'|alpha_reflexivity|exact Hrev]. }
  eexists (g_Trans _ _), a, (a_Conv b (g_Sym h)), A. repeat split; try assumption.
  eapply An_Trans; eassumption.
Qed.

Lemma annotation_app_cong_rule : forall G D a b u v A k B,
  eq_annotation G D a b (a_Pi Rel A k B) -> eq_annotation G D u v A ->
  eq_annotation G D (a_App a Rel u) (a_App b Rel v) (instantiate_tm k B u).
Proof.
  intros G D a b u v A k B HF HE H HC HV.
  destruct (annotation_eq_pi_functions _ _ _ _ _ _ _ _ HF H HC HV)
    as [g [a0 [b0 [U [l [T [Ha [Hb [HP [HTP [Hg [Hta Htb]]]]]]]]]]]].
  pose proof (ann_pi_domain _ _ _ _ _ _ HTP) as HUk.
  pose proof (proj1 (annotation_pi_components _ _ _ _ _ _ _ HP)) as HU.
  destruct (annotation_eq_functions _ _ _ _ _ HE H HC HV _ HUk HU)
    as [h [u0 [v0 [Hu [Hv [Hh [Htu Htv]]]]]]].
  assert (HA : AnnTyping H (a_App a0 Rel u0) (instantiate_tm l T u0)) by (eapply An_App; eassumption).
  assert (HB : AnnTyping H (a_App b0 Rel v0) (instantiate_tm l T v0)) by (eapply An_App; eassumption).
  pose proof (An_PiSnd l l H (dom H) (g_Refl (a_Pi Rel U l T)) h T u0 T v0 Rel U U
    (An_Refl H (dom H) _ _ HTP) (ann_defeq_at_dom _ _ _ _ _ Hh) Htu Htv) as Hk.
  pose proof (An_AppCong _ _ g Rel h _ _ _ _ _ _ _ Hg Hh HA HB Hk) as HCg.
  eapply annotation_finish_left_cast with (g:=g_AppCong g Rel h) (h:=g_PiSnd (g_Refl (a_Pi Rel U l T)) h)
    (a:=a_App a0 Rel u0) (b:=a_App b0 Rel v0) (A:=instantiate_tm l T u0) (B:=instantiate_tm l T v0); try eassumption.
  - now apply (annotation_app_alpha Rel).
  - now apply (annotation_app_alpha Rel).
  - eapply annotation_pi_result; [exact HP|exact (proj1 (ann_scope_typing _ _ _ Htu))|exact Hu].
Qed.

Lemma annotation_iapp_cong_rule : forall G D a b u A k B,
  eq_annotation G D a b (a_Pi Irrel A k B) -> type_annotation G u A ->
  eq_annotation G D (a_App a Irrel a_Bullet) (a_App b Irrel a_Bullet) (instantiate_tm k B u).
Proof.
  intros G D a b u A k B HF HE H HC HV.
  destruct (annotation_eq_pi_functions _ _ _ _ _ _ _ _ HF H HC HV)
    as [g [a0 [b0 [U [l [T [Ha [Hb [HP [HTP [Hg [Hta Htb]]]]]]]]]]]].
  destruct (HE H HC HV) as [u0 [S [Hu [HS Htu]]]].
  pose proof (ann_pi_domain _ _ _ _ _ _ HTP) as HUk.
  pose proof (proj1 (annotation_pi_components _ _ _ _ _ _ _ HP)) as HU.
  pose (u1 := a_Conv u0 (g_Refl2 S U (g_Refl a_Star))).
  assert (Htu' : AnnTyping H u1 U).
  { apply ann_convert_erased; try assumption. eapply alpha_tm_trans; [exact HS|now apply alpha_tm_sym]. }
  assert (HA : AnnTyping H (a_App a0 Irrel u1) (instantiate_tm l T u1)) by (eapply An_App; eassumption).
  assert (HB : AnnTyping H (a_App b0 Irrel u1) (instantiate_tm l T u1)) by (eapply An_App; eassumption).
  exists (g_AppCong g Irrel (g_Refl u1)),(a_App a0 Irrel u1),(a_App b0 Irrel u1),(instantiate_tm l T u1).
  repeat split; try assumption.
  - eapply (annotation_app_alpha Irrel) with (b:=u); eassumption.
  - eapply (annotation_app_alpha Irrel) with (b:=u); eassumption.
  - eapply annotation_pi_result; [exact HP|exact (proj1 (ann_scope_typing _ _ _ Htu'))|exact Hu].
  - eapply An_AppCong; try eassumption; eapply An_Refl; eauto 6 using ann_typing_kind.
Qed.

Lemma annotation_capp_cong_rule : forall G D a b u v A B,
  eq_annotation G D a b (a_CPi (Eq u v A) B) -> eq_annotation G (dom G) u v A ->
  eq_annotation G D (a_CApp a g_Triv) (a_CApp b g_Triv) (open_tm_wrt_co B g_Triv).
Proof.
  intros G D a b u v A B HF HE H HC HV.
  destruct (annotation_eq_cpi_functions _ _ _ _ _ _ HF H HC HV)
    as [g [a0 [b0 [[l r U] [T [Ha [Hb [HP [HTP [Hg [Hta Htb]]]]]]]]]]].
  destruct (HE H HC HV) as [h [u0 [v0 [S [Hu [Hv [HS [Hh [Htu Htv]]]]]]]]].
  rewrite <- (annotation_context_dom _ _ HC) in Hh.
  pose proof (ann_cpi_domain _ _ _ _ HTP) as HW.
  pose proof (proj1 (annotation_cpi_components _ _ _ _ HP)) as Hphi.
  destruct (annotation_eq_prop _ _ _ _ _ _ _ _ _ _ Hh Htu Htv Hu Hv HS HW Hphi) as [k Hk].
  assert (HA : AnnTyping H (a_CApp a0 k) (open_tm_wrt_co T k)) by (eapply An_CApp; eassumption).
  assert (HB : AnnTyping H (a_CApp b0 k) (open_tm_wrt_co T k)) by (eapply An_CApp; eassumption).
  exists (g_CAppCong g k k),(a_CApp a0 k),(a_CApp b0 k),(open_tm_wrt_co T k).
  repeat split; try assumption.
  - now apply annotation_capp_alpha.
  - now apply annotation_capp_alpha.
  - eapply annotation_cpi_result; exact HP.
  - eapply An_CAppCong; try eassumption; eapply An_Refl; eauto 6 using ann_typing_kind.
Qed.

Lemma annotation_pi_snd_rule : forall G D r A k B A' k' B' u v,
  eq_annotation G D (a_Pi r A k B) (a_Pi r A' k' B') a_Star ->
  eq_annotation G D u v A ->
  eq_annotation G D (instantiate_tm k B u) (instantiate_tm k' B' v) a_Star.
Proof.
  intros G D r A k B A' k' B' u v HE HF H HC HV.
  destruct (annotation_eq_pi_views _ _ _ _ _ _ _ _ _ HE H HC HV) as [g [U [l [T [V [m [S [HP [HQ [HTP [HTQ Hg]]]]]]]]]]].
  pose proof (ann_pi_domain _ _ _ _ _ _ HTP) as HUk.
  pose proof (ann_pi_domain _ _ _ _ _ _ HTQ) as HVk.
  pose proof (proj1 (annotation_pi_components _ _ _ _ _ _ _ HP)) as HU.
  destruct (annotation_eq_functions _ _ _ _ _ HF H HC HV _ HUk HU)
    as [h [u0 [v0 [Hu [Hv [Hh [Htu Htv]]]]]]].
  assert (Hd : AnnDefEq H (dom H) (g_PiFst g) U V) by (apply ann_defeq_at_dom with (D:=D); eapply An_PiFst; exact Hg).
  pose (v1 := a_Conv v0 (g_PiFst g)).
  assert (Htv' : AnnTyping H v1 V) by (eapply An_Conv; eassumption).
  assert (Hj : AnnDefEq H D (g_Refl2 v0 v1 (g_PiFst g)) v0 v1).
  { eapply An_EraseEq; [exact Htv|exact Htv'|alpha_reflexivity|exact Hd]. }
  destruct (ann_eq_compose _ _ _ _ _ _ _ _ _ Htu Htv ltac:(alpha_reflexivity) Hh Hj) as [e He].
  exists (g_PiSnd g e),(instantiate_tm l T u0),(instantiate_tm m S v1),a_Star. repeat split.
  - eapply annotation_pi_result; [exact HP|exact (proj1 (ann_scope_typing _ _ _ Htu))|exact Hu].
  - eapply annotation_pi_result; [exact HQ|exact (proj1 (ann_scope_typing _ _ _ Htv'))|exact Hv].
  - eapply An_PiSnd; eassumption.
  - eapply ann_inst_kind; eassumption.
  - eapply ann_inst_kind; eassumption.
Qed.

Lemma annotation_cpi_snd_rule : forall G D l r A B l' r' A' B',
  eq_annotation G D (a_CPi (Eq l r A) B) (a_CPi (Eq l' r' A') B') a_Star ->
  eq_annotation G (dom G) l r A -> eq_annotation G (dom G) l' r' A' ->
  eq_annotation G D (open_tm_wrt_co B g_Triv) (open_tm_wrt_co B' g_Triv) a_Star.
Proof.
  intros G D l r A B l' r' A' B' HE HF HJ H HC HV.
  destruct (annotation_eq_cpi_views _ _ _ _ _ _ HE H HC HV) as [g [[u v U] [T [[u' v' V] [S [HP [HQ [HTP [HTQ Hg]]]]]]]]].
  destruct (HF H HC HV) as [h [l0 [r0 [W [Hl [Hr [HW [Hh [Htl Htr]]]]]]]]].
  destruct (HJ H HC HV) as [j [l1 [r1 [X [Hl' [Hr' [HX [Hj [Htl' Htr']]]]]]]]].
  rewrite <- (annotation_context_dom _ _ HC) in Hh,Hj.
  pose proof (ann_cpi_domain _ _ _ _ HTP) as HPW.
  pose proof (ann_cpi_domain _ _ _ _ HTQ) as HQW.
  pose proof (proj1 (annotation_cpi_components _ _ _ _ HP)) as Hphi.
  pose proof (proj1 (annotation_cpi_components _ _ _ _ HQ)) as Hpsi.
  destruct (annotation_eq_prop _ _ _ _ _ _ _ _ _ _ Hh Htl Htr Hl Hr HW HPW Hphi) as [k Hk].
  destruct (annotation_eq_prop _ _ _ _ _ _ _ _ _ _ Hj Htl' Htr' Hl' Hr' HX HQW Hpsi) as [e He].
  exists (g_CPiSnd g k e),(open_tm_wrt_co T k),(open_tm_wrt_co S e),a_Star. repeat split.
  - eapply annotation_cpi_result; exact HP.
  - eapply annotation_cpi_result; exact HQ.
  - eapply An_CPiSnd; eassumption.
  - eapply ann_open_kind; eassumption.
  - eapply ann_open_kind; eassumption.
Qed.

Definition term_binder_cast y g := a_Conv (a_Var_f y) (g_Sym g).
Definition co_binder_cast y g := g_Cast (g_Var_f y) (g_Sym g).

Lemma annotation_rename_cast_term : forall x z y b g,
  z `notin` support_tm b -> z `notin` support_co g -> safe_co g ->
  alpha_tm (instantiate_tm z (instantiate_tm x b (term_binder_cast z g)) (a_Var_f y))
    (instantiate_tm x b (term_binder_cast y g)).
Proof.
  intros x z y b g Hz Hzg Hg.
  pose (f := term_map z (a_Var_f y) (safe_var y)).
  change (alpha_tm (map_term f (instantiate_tm x b (term_binder_cast z g)))
    (instantiate_tm x b (term_binder_cast y g))).
  apply alpha_tm_encode. rewrite map_term_code, !encode_inst_tm_with by (exact (conj I Hg)).
  rewrite <- open_term_with_tm by apply map_scoped_images.
  assert (Hg0 : edit_co (variable_edit (map_images f)) 0 0 (encode_co nil g) = encode_co nil g).
  { pose proof (proj1 (alpha_co_encode _ _) (term_map_fresh_co z _ (safe_var y) g Hzg)) as H.
    rewrite map_coercion_code in H. exact H. }
  assert (Hb0 : edit_tm (variable_edit (map_images f)) 0 0 (encode_tm (x::nil) b) = encode_tm (x::nil) b).
  { etransitivity; [|apply (proj1 edit_identity)].
    apply (proj1 edit_congr); eapply (proj1 check_monotonic).
    - exact (term_substitution_fresh z (a_Var_f y)).
    - exact (proj1 ((proj1 fresh_encoded_names) b (x::nil) z 0 0 Hz)). }
  rewrite Hb0. unfold term_binder_cast.
  cbn [encode_tm encode_co edit_tm edit_co binder_index variable_edit edit_tm_free].
  change (term_image (map_images f) z) with
    (if Atom.eq_dec z z then a_Var_f y else a_Var_f z).
  destruct (Atom.eq_dec z z); [now rewrite Hg0|contradiction].
Qed.

Lemma annotation_rename_cast_co : forall z y B g,
  z `notin` support_tm B -> z `notin` support_co g -> safe_co g ->
  alpha_tm (open_tm_wrt_co (close_annotation_tm z (open_tm_wrt_co B (co_binder_cast z g))) (g_Var_f y))
    (open_tm_wrt_co B (co_binder_cast y g)).
Proof.
  intros z y B g Hz Hzg Hg.
  pose (f := coercion_map z (g_Var_f y) (safe_cov y)).
  change (alpha_tm (map_term f (open_tm_wrt_co B (co_binder_cast z g)))
    (open_tm_wrt_co B (co_binder_cast y g))).
  apply alpha_tm_encode. rewrite map_term_code, !encode_simple_open_tm by (exact (conj I Hg)).
  rewrite <- open_co_with_tm by apply map_scoped_images.
  assert (Hg0 : edit_co (variable_edit (map_images f)) 0 0 (encode_co nil g) = encode_co nil g).
  { pose proof (proj1 (alpha_co_encode _ _) (coercion_map_fresh_co z _ (safe_cov y) g Hzg)) as H.
    rewrite map_coercion_code in H. exact H. }
  assert (Hb0 : edit_tm (variable_edit (map_images f)) 0 0 (encode_tm nil B) = encode_tm nil B).
  { pose proof (proj1 (alpha_tm_encode _ _) (coercion_map_fresh_tm z _ (safe_cov y) B Hz)) as H.
    rewrite map_term_code in H. exact H. }
  rewrite Hb0. unfold co_binder_cast.
  cbn [encode_co edit_co variable_edit edit_co_free].
  change (co_image (map_images f) z) with
    (if Atom.eq_dec z z then g_Var_f y else g_Var_f z).
  destruct (Atom.eq_dec z z); [now rewrite Hg0|contradiction].
Qed.

Lemma annotation_right_term_body : forall G x A B g (Hg : safe_co g),
  AnnCtx G -> AnnTyping G A a_Star -> AnnTyping G B a_Star ->
  AnnDefEq G (dom G) g A B -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm A ->
  (forall y, y `notin` add x (dom G) ->
    maps_context (term_map x (term_binder_cast y g)
      (conj (safe_var y) Hg))
      ((x,Tm A)::G) ((y,Tm B)::G)).
Proof.
  intros G x A B g Hg HC HA HB HE Hx HG HAs y Hy.
  assert (HV : AnnCtx ((y,Tm B)::G)) by (apply An_ConsTm; try assumption; fsetdec).
  assert (Hinc : includes_context G ((y,Tm B)::G)) by apply includes_context_tail.
  pose proof ((proj1 (proj2 ann_weaken)) _ _ _ HA _ HV Hinc) as HAk.
  pose proof ((proj1 (proj2 ann_weaken)) _ _ _ HB _ HV Hinc) as HBk.
  pose proof ((proj2 (proj2 (proj2 ann_weaken))) _ _ _ _ _ HE _ HV Hinc) as HE'.
  pose proof (ann_defeq_at_dom _ _ _ _ _ HE') as HE''.
  assert (HVar : AnnTyping ((y,Tm B)::G) (a_Var_f y) B) by (apply An_Var; [assumption|now left]).
  assert (Htyped : AnnTyping ((y,Tm B)::G) (term_binder_cast y g) A).
  { unfold term_binder_cast. eapply An_Conv; [exact HVar| |exact HAk].
    apply ann_eq_reverse with (A:=a_Star) (B:=a_Star); try assumption; alpha_reflexivity. }
  destruct (annotation_term_transport G _ x A (term_binder_cast y g) (conj (safe_var y) Hg) HV Htyped) as [Hmap _];
    try (red; intros; now right); try assumption; try (cbn; fsetdec).
Qed.

Lemma annotation_right_co_body : forall G x l r A u v B g (Hg : safe_co g),
  AnnCtx G -> AnnPropWff G (Eq u v B) ->
  AnnIso G (dom G) g (Eq l r A) (Eq u v B) -> x `notin` dom G ->
  x `notin` support_context G -> x `notin` support_tm l -> x `notin` support_tm r ->
  forall y, y `notin` add x (dom G) ->
    maps_context (coercion_map x (co_binder_cast y g) (conj (safe_cov y) Hg))
      ((x,Co (Eq l r A))::G) ((y,Co (Eq u v B))::G).
Proof.
  intros G x l r A u v B g Hg HC HB HE Hx HG Hls Hrs y Hy.
  assert (HV : AnnCtx ((y,Co (Eq u v B))::G)) by (apply An_ConsCo; try assumption; fsetdec).
  assert (Hinc : includes_context G ((y,Co (Eq u v B))::G)) by apply includes_context_tail.
  pose proof ((proj1 (proj2 (proj2 ann_weaken))) _ _ _ _ _ HE _ HV Hinc) as HE'.
  pose proof (proj1 ann_available_dom _ _ _ _ _ HE' _ (fun _ _ Hin => Hin)) as HE''.
  assert (HVar : AnnDefEq ((y,Co (Eq u v B))::G) (dom ((y,Co (Eq u v B))::G)) (g_Var_f y) u v).
  { eapply An_Assn with (A:=B); [assumption|now left|cbn; fsetdec]. }
  assert (Htyped : AnnDefEq ((y,Co (Eq u v B))::G) (dom ((y,Co (Eq u v B))::G)) (co_binder_cast y g) l r).
  { unfold co_binder_cast. eapply An_Cast with (A:=B) (B:=A); [exact HVar|exact (An_IsoSym _ _ _ _ _ HE'')]. }
  destruct (annotation_co_transport G _ x l r A (co_binder_cast y g) (conj (safe_cov y) Hg) HV Htyped) as [Hmap _];
    try (red; intros; now right); try assumption; try (cbn; fsetdec).
Qed.

Lemma annotation_term_cast_code : forall x z b g,
  z `notin` support_tm b -> z `notin` support_co g -> safe_co g ->
  encode_tm (z::nil) (erase_tm (instantiate_tm x b (term_binder_cast z g))) =
  encode_tm (x::nil) (erase_tm b).
Proof.
  intros x z b g Hzb Hzg Hg.
  destruct (atom_fresh (union (support_tm (erase_tm (instantiate_tm x b (term_binder_cast z g))))
    (support_tm (erase_tm b)))) as [y Hy].
  eapply close_equal_tm_bodies with (x:=y); try fsetdec.
  apply alpha_tm_encode.
  eapply alpha_tm_trans with (b:=erase_tm (instantiate_tm x b (a_Var_f y))).
  - apply erase_cast_open with (g:=g). now apply annotation_rename_cast_term.
  - apply erase_instantiate.
Qed.

Lemma annotation_co_cast_code : forall x z b g,
  z `notin` support_tm (close_annotation_tm x b) -> z `notin` support_co g -> safe_co g ->
  alpha_tm (erase_tm (close_annotation_tm z (open_tm_wrt_co (close_annotation_tm x b) (co_binder_cast z g))))
    (erase_tm (close_annotation_tm x b)).
Proof.
  intros x z b g Hzb Hzg Hg.
  apply alpha_tm_encode.
  destruct (atom_fresh (union (support_tm (erase_tm (close_annotation_tm z
    (open_tm_wrt_co (close_annotation_tm x b) (co_binder_cast z g)))))
    (support_tm (erase_tm (close_annotation_tm x b))))) as [y Hy].
  eapply close_equal_co_bodies with (x:=y); try fsetdec.
  apply alpha_tm_encode.
  eapply alpha_tm_trans with (b:=erase_tm (open_tm_wrt_co (close_annotation_tm x b) (g_Var_f y))).
  - apply erase_cov_cast_open with (g:=g). now apply annotation_rename_cast_co.
  - apply erase_open.
Qed.

Lemma annotation_term_cast_typing : forall G x y A B a T g (Hg : safe_co g),
  AnnCtx G -> AnnTyping G A a_Star -> AnnTyping G B a_Star -> AnnDefEq G (dom G) g A B ->
  x `notin` dom G -> x `notin` support_context G -> x `notin` support_tm A ->
  y `notin` add x (dom G) -> AnnTyping ((x,Tm A)::G) a T ->
  AnnTyping ((y,Tm B)::G) (instantiate_tm x a (term_binder_cast y g)) (instantiate_tm x T (term_binder_cast y g)).
Proof.
  intros G x y A B a T g Hg HC HA HB HE Hx HG HAs Hy HT.
  exact (annotation_map_typing (term_map x (term_binder_cast y g) (conj (safe_var y) Hg)) _ _ _ HT _
    (annotation_right_term_body _ _ _ _ _ Hg HC HA HB HE Hx HG HAs y Hy)).
Qed.

Lemma annotation_co_cast_typing : forall G x y l r A u v B t T g (Hg : safe_co g),
  AnnCtx G -> AnnPropWff G (Eq u v B) -> AnnIso G (dom G) g (Eq l r A) (Eq u v B) ->
  x `notin` dom G -> x `notin` support_context G -> x `notin` support_tm l ->
  x `notin` support_tm r -> y `notin` add x (dom G) ->
  AnnTyping ((x,Co (Eq l r A))::G) t T ->
  AnnTyping ((y,Co (Eq u v B))::G) (open_tm_wrt_co (close_annotation_tm x t) (co_binder_cast y g))
    (open_tm_wrt_co (close_annotation_tm x T) (co_binder_cast y g)).
Proof.
  intros G x y l r A u v B t T g Hg HC HB HE Hx HG Hls Hrs Hy HT.
  exact (annotation_map_typing (coercion_map x (co_binder_cast y g) (conj (safe_cov y) Hg)) _ _ _ HT _
    (annotation_right_co_body _ _ _ _ _ _ _ _ _ Hg HC HB HE Hx HG Hls Hrs y Hy)).
Qed.

Ltac equation_scope :=
  match goal with
  | H : AnnDefEq ?G ?D ?g ?a ?b |- safe_co ?g =>
    exact (proj1 (proj2 ((proj1 (proj2 (proj2 (proj2 ann_scopes)))) G D g a b H)))
  | H : AnnIso ?G ?D ?g ?p ?q |- safe_co ?g =>
    exact (proj1 (proj2 ((proj1 (proj2 (proj2 ann_scopes))) G D g p q H)))
  end.

Lemma annotation_pi_cong_rule : forall G D r A1 k B1 A2 l B2 L,
  eq_annotation G D A1 A2 a_Star ->
  (forall x, x `notin` L -> eq_annotation ((x,Tm A1)::G) D
    (instantiate_tm k B1 (a_Var_f x)) (instantiate_tm l B2 (a_Var_f x)) a_Star) ->
  eq_annotation G D (a_Pi r A1 k B1) (a_Pi r A2 l B2) a_Star.
Proof.
  intros G D r A1 k B1 A2 l B2 L HE HF H HC HV.
  destruct (ann_eq_kind_annotated _ _ _ _ HE H HC HV) as [g [U [V [HU [HV' [Hg [HTU HTV]]]]]]].
  destruct (atom_fresh (union L (union (dom H) (union (support_context H)
    (union (support_tm U) (union (support_tm B1) (support_tm B2))))))) as [x Hx].
  assert (HC' : alpha_context (erase_context ((x,Tm U)::H)) ((x,Tm A1)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV0 : AnnCtx ((x,Tm U)::H)) by (apply An_ConsTm; try assumption; fsetdec).
  destruct (ann_eq_kind_annotated _ _ _ _ (HF x ltac:(fsetdec)) _ HC' HV0)
    as [h [S [T [HS [HT [Hh [HTS HTT]]]]]]].
  destruct (atom_fresh (union (add x (dom H)) (union (support_tm T) (support_co g)))) as [z Hz].
  assert (Hgs : safe_co g) by equation_scope.
  pose (R := instantiate_tm x T (term_binder_cast z g)).
  assert (HPS : AnnTyping H (a_Pi r U x S) a_Star).
  { apply An_Pi with (L:=add x (dom H)); [|assumption].
    apply annotation_bind_tm_star; try assumption; fsetdec. }
  assert (HPT : AnnTyping H (a_Pi r U x T) a_Star).
  { apply An_Pi with (L:=add x (dom H)); [|assumption].
    apply annotation_bind_tm_star; try assumption; fsetdec. }
  assert (HPR : AnnTyping H (a_Pi r V z R) a_Star).
  { apply An_Pi with (L:=union (add x (dom H)) (add z empty)); [|assumption].
    intros y Hy. eapply AnnTyping_alpha with (w0:=(y,Tm V)::H)
      (w1:=instantiate_tm x T (term_binder_cast y g)) (w2:=a_Star); try alpha_reflexivity.
    - unfold R. apply annotation_rename_cast_term; try assumption; fsetdec.
    - eapply (map_star_type (term_map x (term_binder_cast y g) (conj (safe_var y) Hgs))).
      exact (annotation_term_cast_typing H x y U V T a_Star g Hgs HV HTU HTV
        (ann_defeq_at_dom _ _ _ _ _ Hg) ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) HTT). }
  exists (g_PiCong r g x h), (a_Pi r U x S), (a_Pi r V z R), a_Star. repeat split; try assumption.
  - apply annotation_pi_alpha; try assumption; fsetdec.
  - apply alpha_tm_encode; cbn. f_equal.
    + now apply alpha_tm_encode.
    + unfold R. rewrite annotation_term_cast_code by (assumption || fsetdec).
      apply annotation_term_body_code; try assumption; fsetdec.
  - eapply An_PiCong with (L:=add x (dom H)) (bn_B2:=x) (B2:=T); try eassumption.
    + apply annotation_bind_tm_equation; try assumption; fsetdec.
    + intros y Hy. unfold R. apply annotation_rename_cast_term; try assumption; fsetdec.
Qed.

Lemma annotation_rho_from_code : forall k a x a0 y r,
  encode_tm (x::nil) (erase_tm a0) = encode_tm (k::nil) a ->
  RhoCheck r y (instantiate_tm k a (a_Var_f y)) ->
  RhoCheck r y (erase_tm (instantiate_tm x a0 (a_Var_f y))).
Proof.
  intros. eapply rho_alpha; [apply alpha_tm_sym|exact H0].
  eapply alpha_tm_trans with (b:=instantiate_tm x (erase_tm a0) (a_Var_f y)); [apply erase_instantiate|].
  apply alpha_tm_encode. now rewrite !encode_instantiate_var, H.
Qed.

Lemma annotation_abs_cong_rule : forall G D r A k a l b m B L,
  type_annotation G A a_Star ->
  (forall x, x `notin` L -> eq_annotation ((x,Tm A)::G) D
    (instantiate_tm k a (a_Var_f x)) (instantiate_tm l b (a_Var_f x)) (instantiate_tm m B (a_Var_f x))) ->
  (forall x, x `notin` L -> RhoCheck r x (instantiate_tm k a (a_Var_f x))) ->
  (forall x, x `notin` L -> RhoCheck r x (instantiate_tm l b (a_Var_f x))) ->
  eq_annotation G D (a_UAbs r k a) (a_UAbs r l b) (a_Pi r A m B).
Proof.
  intros G D r A k a l b m B L HA HE HR HS H HC HV.
  destruct (annotation_kind _ _ HA H HC HV) as [U [HU HTU]].
  destruct (atom_fresh (union L (union (dom H) (union (support_context H)
    (union (support_tm U) (union (support_tm a) (union (support_tm b) (support_tm B)))))))) as [x Hx].
  assert (HC' : alpha_context (erase_context ((x,Tm U)::H)) ((x,Tm A)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV0 : AnnCtx ((x,Tm U)::H)) by (apply An_ConsTm; try assumption; fsetdec).
  destruct (HE x ltac:(fsetdec) _ HC' HV0)
    as [h [a0 [b0 [T [Ha [Hb [HT [Hh [HTa HTb]]]]]]]]].
  pose (g := g_Refl U).
  assert (Hg : forall E, AnnDefEq H E g U U) by (intro; eapply An_Refl; exact HTU).
  destruct (atom_fresh (union (add x (dom H)) (union (support_tm b0) (union (support_tm T) (support_co g))))) as [z Hz].
  assert (Hgs : safe_co g) by (pose proof (Hg D); equation_scope).
  pose (b' := instantiate_tm x b0 (term_binder_cast z g)).
  pose (T' := instantiate_tm x T (term_binder_cast z g)).
  assert (HRa : forall y, y `notin` L -> RhoCheck r y (erase_tm (instantiate_tm x a0 (a_Var_f y)))).
  { intros. eapply annotation_rho; [|exact Ha|apply HR]; fsetdec. }
  assert (HRb : forall y, y `notin` L -> RhoCheck r y (erase_tm (instantiate_tm x b0 (a_Var_f y)))).
  { intros. eapply annotation_rho; [|exact Hb|apply HS]; fsetdec. }
  assert (Hbcode : encode_tm (z::nil) (erase_tm b') = encode_tm (l::nil) b).
  { unfold b'. rewrite annotation_term_cast_code by (assumption || fsetdec).
    apply annotation_term_body_code; try assumption; fsetdec. }
  assert (HTcode : encode_tm (z::nil) (erase_tm T') = encode_tm (m::nil) B).
  { unfold T'. rewrite annotation_term_cast_code by (assumption || fsetdec).
    apply annotation_term_body_code; try assumption; fsetdec. }
  assert (HRb' : forall y, y `notin` L -> RhoCheck r y (erase_tm (instantiate_tm z b' (a_Var_f y)))).
  { intros. eapply annotation_rho_from_code; [exact Hbcode|now apply HS]. }
  assert (HLa : AnnTyping H (a_Abs r U x a0) (a_Pi r U x T)).
  { apply An_Abs with (L:=union L (add x (dom H))); [assumption| |].
    - intros y Hy; apply annotation_bind_tm_typing; try assumption; fsetdec.
    - intros y Hy; apply HRa; fsetdec. }
  assert (HLb : AnnTyping H (a_Abs r U x b0) (a_Pi r U x T)).
  { apply An_Abs with (L:=union L (add x (dom H))); [assumption| |].
    - intros y Hy; apply annotation_bind_tm_typing; try assumption; fsetdec.
    - intros y Hy; apply HRb; fsetdec. }
  assert (HRbT : AnnTyping H (a_Abs r U z b') (a_Pi r U z T')).
  { apply An_Abs with (L:=union L (add x (dom H))); [assumption| |].
    - intros y Hy. eapply AnnTyping_alpha with (w0:=(y,Tm U)::H)
        (w1:=instantiate_tm x b0 (term_binder_cast y g)) (w2:=instantiate_tm x T (term_binder_cast y g)).
      + alpha_reflexivity.
      + unfold b'; apply annotation_rename_cast_term; try assumption; fsetdec.
      + unfold T'; apply annotation_rename_cast_term; try assumption; fsetdec.
      + exact (annotation_term_cast_typing H x y U U b0 T g Hgs HV HTU HTU (Hg (dom H))
          ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) HTb).
    - intros y Hy; apply HRb'; fsetdec. }
  assert (HCong : AnnDefEq H D (g_AbsCong r g x h) (a_Abs r U x a0) (a_Abs r U z b')).
  { eapply An_AbsCong with (L:=union L (add x (dom H))) (bn_b2:=x) (b2:=b0) (B:=a_Pi r U x T); try eassumption.
    - apply Hg.
    - intros y Hy. apply annotation_bind_tm_equation; try assumption; fsetdec.
    - intros y Hy. unfold b'. apply annotation_rename_cast_term; try assumption; fsetdec.
    - intros y Hy. apply HRa; fsetdec.
    - intros y Hy. apply HRb'; fsetdec. }
  eapply annotation_eq_finish with (g:=g_AbsCong r g x h) (a:=a_Abs r U x a0) (b:=a_Abs r U z b')
    (A:=a_Pi r U x T) (B:=a_Pi r U z T'); try eassumption.
  - apply annotation_abs_alpha; try assumption; fsetdec.
  - apply alpha_tm_encode; cbn; now rewrite Hbcode.
  - apply annotation_pi_alpha; try assumption; fsetdec.
  - apply alpha_tm_encode; cbn; rewrite HTcode; apply alpha_tm_encode in HU; now rewrite HU.
Qed.

Lemma annotation_cpi_cong_rule : forall G D p B q C L,
  iso_annotation G D p q ->
  (forall x, x `notin` L -> eq_annotation ((x,Co p)::G) D
    (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co C (g_Var_f x)) a_Star) ->
  eq_annotation G D (a_CPi p B) (a_CPi q C) a_Star.
Proof.
  intros G D p B q C L HE HF H HC HV.
  destruct (HE H HC HV) as [g [[l r A] [[u v U] [Hp [Hq Hg]]]]].
  destruct (proj1 ann_eq_head_kinds _ _ _ _ _ Hg) as [HPW HQW].
  pose proof (proj1 ann_available_dom _ _ _ _ _ Hg (dom H) (fun _ _ Hin => Hin)) as HG.
  destruct (atom_fresh (union L (union D (union (dom H) (union (support_context H)
    (union (support_tm l) (union (support_tm r) (union (support_tm B) (support_tm C))))))))) as [x Hx].
  assert (HC' : alpha_context (erase_context ((x,Co (Eq l r A))::H)) ((x,Co p)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV0 : AnnCtx ((x,Co (Eq l r A))::H)) by (apply An_ConsCo; try assumption; fsetdec).
  destruct (ann_eq_kind_annotated _ _ _ _ (HF x ltac:(fsetdec)) _ HC' HV0)
    as [h [S [T [HS [HT [Hh [HTS HTT]]]]]]].
  destruct (atom_fresh (union (add x (dom H)) (union (support_tm (close_annotation_tm x T)) (support_co g)))) as [z Hz].
  assert (Hgs : safe_co g) by equation_scope.
  pose (R := close_annotation_tm z (open_tm_wrt_co (close_annotation_tm x T) (co_binder_cast z g))).
  assert (HPS : AnnTyping H (a_CPi (Eq l r A) (close_annotation_tm x S)) a_Star).
  { apply An_CPi with (L:=add x (dom H)); [assumption|].
    apply annotation_bind_co_star; try assumption; fsetdec. }
  assert (HPT : AnnTyping H (a_CPi (Eq l r A) (close_annotation_tm x T)) a_Star).
  { apply An_CPi with (L:=add x (dom H)); [assumption|].
    apply annotation_bind_co_star; try assumption; fsetdec. }
  assert (HPR : AnnTyping H (a_CPi (Eq u v U) R) a_Star).
  { apply An_CPi with (L:=add x (dom H)); [assumption|].
    intros y Hy. eapply AnnTyping_alpha with (w0:=(y,Co (Eq u v U))::H)
      (w1:=open_tm_wrt_co (close_annotation_tm x T) (co_binder_cast y g)) (w2:=a_Star); try alpha_reflexivity.
    - unfold R. apply annotation_rename_cast_co; try assumption; fsetdec.
    - eapply (annotation_co_cast_typing _ _ _ l r A u v U T a_Star g Hgs); try eassumption; fsetdec. }
  exists (g_CPiCong g (close_annotation_co x h)), (a_CPi (Eq l r A) (close_annotation_tm x S)),
    (a_CPi (Eq u v U) R), a_Star. repeat split; try assumption.
  - apply annotation_cpi_alpha; try assumption; fsetdec.
  - apply alpha_tm_encode; cbn. f_equal.
    + exact (proj1 (alpha_constraint_encode _ _) Hq).
    + apply alpha_tm_encode. eapply alpha_tm_trans with (b:=erase_tm (close_annotation_tm x T)).
      * unfold R. apply annotation_co_cast_code; try assumption; fsetdec.
      * apply annotation_co_body_code; try assumption; fsetdec.
  - eapply An_CPiCong with (L:=add x (dom H)) (B2:=close_annotation_tm x T); try eassumption.
    + apply annotation_bind_co_equation; try assumption; fsetdec.
    + intros y Hy. unfold R. apply annotation_rename_cast_co; try assumption; fsetdec.
Qed.

Lemma annotation_cabs_cong_rule : forall G D p a b B L,
  prop_annotation G p ->
  (forall x, x `notin` L -> eq_annotation ((x,Co p)::G) D
    (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))) ->
  eq_annotation G D (a_UCAbs a) (a_UCAbs b) (a_CPi p B).
Proof.
  intros G D p a b B L HP HE H HC HV.
  destruct (HP H HC HV) as [[l r A] [Hp HPW]].
  destruct (ann_wff_components _ _ _ _ HPW) as [HTl [U [HTr HAU]]].
  pose (g := g_EqCong (g_Refl l) A (g_Refl r)).
  assert (Hg : forall E, AnnIso H E g (Eq l r A) (Eq l r A)).
  { intro; apply An_PropCong; try assumption; eapply An_Refl; eassumption. }
  destruct (atom_fresh (union L (union D (union (dom H) (union (support_context H)
    (union (support_tm l) (union (support_tm r) (union (support_tm a) (union (support_tm b) (support_tm B)))))))))) as [x Hx].
  assert (HC' : alpha_context (erase_context ((x,Co (Eq l r A))::H)) ((x,Co p)::G))
    by (apply annotation_erase_context_cons; assumption).
  assert (HV0 : AnnCtx ((x,Co (Eq l r A))::H)) by (apply An_ConsCo; try assumption; fsetdec).
  destruct (HE x ltac:(fsetdec) _ HC' HV0) as [h [a0 [b0 [T [Ha [Hb [HT [Hh [HTa HTb]]]]]]]]].
  destruct (atom_fresh (union (add x (dom H)) (union (support_tm (close_annotation_tm x b0))
    (union (support_tm (close_annotation_tm x T)) (support_co g))))) as [z Hz].
  assert (Hgs : safe_co g) by (pose proof (Hg D); equation_scope).
  pose (R := close_annotation_tm z (open_tm_wrt_co (close_annotation_tm x b0) (co_binder_cast z g))).
  pose (S := close_annotation_tm z (open_tm_wrt_co (close_annotation_tm x T) (co_binder_cast z g))).
  pose (P := a_CPi (Eq l r A) (close_annotation_tm x T)).
  pose (Q := a_CPi (Eq l r A) S).
  assert (HTA : AnnTyping H (a_CAbs (Eq l r A) (close_annotation_tm x a0)) P).
  { apply An_CAbs with (L:=add x (dom H)); [assumption|].
    apply annotation_bind_co_typing; try assumption; fsetdec. }
  assert (HTB : AnnTyping H (a_CAbs (Eq l r A) (close_annotation_tm x b0)) P).
  { apply An_CAbs with (L:=add x (dom H)); [assumption|].
    apply annotation_bind_co_typing; try assumption; fsetdec. }
  assert (HTR : AnnTyping H (a_CAbs (Eq l r A) R) Q).
  { apply An_CAbs with (L:=add x (dom H)); [assumption|].
    intros y Hy. eapply AnnTyping_alpha with (w0:=(y,Co (Eq l r A))::H)
      (w1:=open_tm_wrt_co (close_annotation_tm x b0) (co_binder_cast y g))
      (w2:=open_tm_wrt_co (close_annotation_tm x T) (co_binder_cast y g)).
    - alpha_reflexivity.
    - unfold R. apply annotation_rename_cast_co; try assumption; fsetdec.
    - unfold S. apply annotation_rename_cast_co; try assumption; fsetdec.
    - eapply (annotation_co_cast_typing _ _ _ l r A l r A b0 T g Hgs); try eassumption; try apply Hg; fsetdec. }
  assert (HTPQ : alpha_tm (erase_tm P) (erase_tm Q)).
  { unfold P,Q. apply alpha_tm_encode; cbn. f_equal.
    apply alpha_tm_encode, alpha_tm_sym. unfold S. apply annotation_co_cast_code; try assumption; fsetdec. }
  pose (e := g_Refl2 P Q (g_Refl a_Star)).
  assert (He : AnnDefEq H (dom H) e P Q).
  { apply ann_equivalent_kinds; [exact (ann_typing_kind _ _ _ HTA)|exact (ann_typing_kind _ _ _ HTR)|assumption]. }
  assert (HCong : AnnDefEq H D (g_CAbsCong g (close_annotation_co x h) e)
    (a_CAbs (Eq l r A) (close_annotation_tm x a0)) (a_CAbs (Eq l r A) R)).
  { eapply An_CAbsCong with (L:=add x (dom H)) (a2:=close_annotation_tm x b0) (B:=P);
      try eassumption; try apply Hg.
    - apply annotation_bind_co_equation; try assumption; fsetdec.
    - intros y Hy. unfold R. apply annotation_rename_cast_co; try assumption; fsetdec. }
  assert (HP0 : alpha_tm (erase_tm P) (a_CPi p B)).
  { unfold P. apply annotation_cpi_alpha; try assumption; fsetdec. }
  eapply annotation_eq_finish with (g:=g_CAbsCong g (close_annotation_co x h) e)
    (a:=a_CAbs (Eq l r A) (close_annotation_tm x a0)) (b:=a_CAbs (Eq l r A) R) (A:=P) (B:=Q); try eassumption.
  - apply annotation_cabs_alpha; try assumption; fsetdec.
  - apply alpha_tm_encode; cbn; f_equal. apply alpha_tm_encode.
    eapply alpha_tm_trans with (b:=erase_tm (close_annotation_tm x b0)).
    + unfold R. apply annotation_co_cast_code; try assumption; fsetdec.
    + apply annotation_co_body_code; try assumption; fsetdec.
  - eapply alpha_tm_trans with (b:=erase_tm P); [now apply alpha_tm_sym|exact HP0].
Qed.

Lemma annotation_constant_pi : forall G r A k B,
  AnnTyping G A a_Star -> AnnTyping G B a_Star -> k `notin` support_tm B ->
  AnnTyping G (a_Pi r A k B) a_Star.
Proof.
  intros G r A k B HA HB Hk.
  pose proof ((proj1 (proj2 ann_ctx_of_judgments)) _ _ _ HA) as HC.
  apply An_Pi with (L:=dom G); [|assumption].
  intros y Hy. eapply AnnTyping_alpha with (w0:=(y,Tm A)::G) (w1:=B) (w2:=a_Star).
  - alpha_reflexivity.
  - exact (term_map_fresh_tm k _ (safe_var y) B Hk).
  - alpha_reflexivity.
  - eapply (proj1 (proj2 ann_weaken)); [exact HB|apply An_ConsTm; assumption|apply includes_context_tail].
Qed.

Lemma annotation_fix_type : AnnTyping nil FixTy a_Star.
Proof.
  unfold FixTy. apply An_Pi with (L:=add fix_arg (singleton fix_pi_arg)).
  - intros x Hx.
    assert (H1 : x <> fix_arg) by (intro He; subst x; fsetdec).
    assert (H2 : x <> fix_pi_arg) by (intro He; subst x; fsetdec).
    assert (H3 : Fix <> fix_arg) by exact fix_arg_distinct.
    assert (H4 : Fix <> fix_pi_arg) by exact fix_pi_arg_distinct.
    eapply AnnTyping_alpha with
      (w0:=[(x,Tm a_Star)]) (w2:=a_Star)
      (w1:=a_Pi Rel (a_Pi Rel (a_Var_f x) fix_pi_arg (a_Var_f x)) fix_arg (a_Var_f x)).
    + alpha_reflexivity.
    + apply alpha_tm_encode. rewrite encode_instantiate_var.
      cbn [encode_tm binder_index].
      destruct (Atom.eq_dec Fix fix_arg); [contradiction|].
      destruct (Atom.eq_dec Fix fix_pi_arg); [contradiction|].
      destruct (Atom.eq_dec Fix Fix); [|contradiction].
      destruct (Atom.eq_dec x fix_arg); [contradiction|].
      destruct (Atom.eq_dec x fix_pi_arg); [contradiction|]. reflexivity.
    + alpha_reflexivity.
    + assert (HT : AnnTyping [(x,Tm a_Star)] (a_Var_f x) a_Star).
      { apply An_Var; [|now left]. apply An_ConsTm; [constructor|repeat constructor|cbn; fsetdec]. }
      apply annotation_constant_pi; [|assumption|cbn; fsetdec].
      apply annotation_constant_pi; try assumption. cbn; fsetdec.
  - repeat constructor.
Qed.

Lemma annotation_family_rule : forall G F a A,
  binds F (Ax a A) toplevel -> type_annotation G (a_Fam F) A.
Proof.
  intros G F a A Hb H HC HV.
  destruct (implicit_signature_ax _ _ _ Hb) as [-> [_ ->]].
  exists (a_Fam Fix),FixTy. repeat split; try alpha_reflexivity.
  apply An_Fam with (a:=FixDef); [assumption|now left|exact annotation_fix_type].
Qed.

Lemma annotate_implicit_judgments :
  (forall G a A, Typing G a A -> type_annotation G a A) /\
  (forall G p, PropWff G p -> prop_annotation G p) /\
  (forall G D p q, Iso G D p q -> iso_annotation G D p q) /\
  (forall G D a b A, DefEq G D a b A -> eq_annotation G D a b A) /\
  (forall G, Ctx G -> True).
Proof.
  destruct (implicit_ind
    (fun G p _ => prop_annotation G p)
    (fun G a A _ => type_annotation G a A)
    (fun G D p q _ => iso_annotation G D p q)
    (fun G D a b A _ => eq_annotation G D a b A)
    (fun _ _ => True)) as [HW [HT [HI [HE HC]]]]; try tauto;
    intros; try exact I.
  - intros J Hctx Hvalid.
    destruct (H J Hctx Hvalid) as [a0 [U [Ha [HU Hta]]]].
    destruct (H0 J Hctx Hvalid) as [b0 [V [Hb [HV Htb]]]].
    exists (Eq a0 b0 U). split.
    + apply alpha_constraint_encode; cbn; f_equal; now apply alpha_tm_encode.
    + eapply An_Wff; [exact Hta|exact Htb|].
      eapply alpha_tm_trans; [exact HU|now apply alpha_tm_sym].
  - intros J Hctx Hvalid.
    destruct (H J (alpha_context_trans _ _ _ Hctx a) Hvalid) as [p0 [Hp HP]].
    exists p0. split; [eapply code_constraint_trans; [exact Hp|exact (alpha_constraint_sym _ _ a0)]|assumption].
  - intros J Hctx Hvalid. exists a_Star,a_Star. repeat split; auto using An_Star.
  - intros J Hctx Hvalid. eapply annotate_variable; eassumption.
  - eapply annotation_pi_rule; eassumption.
  - eapply annotation_abs_rule; eassumption.
  - exact (annotation_app_case G Rel a b A bn_B B H H0).
  - exact (annotation_app_case G Irrel a b A bn_B B H H0).
  - eapply annotation_conversion_rule; eassumption.
  - eapply annotation_cpi_rule; eassumption.
  - eapply annotation_cabs_rule; eassumption.
  - eapply annotation_capp_case; eassumption.
  - eapply annotation_family_rule; eassumption.
  - intros J Hctx Hvalid.
    destruct (H J (alpha_context_trans _ _ _ Hctx a) Hvalid) as [m [T [Ha [HA HT]]]].
    exists m,T. repeat split; try assumption.
    + eapply alpha_tm_trans; [exact Ha|now apply alpha_tm_sym].
    + eapply alpha_tm_trans; [exact HA|now apply alpha_tm_sym].
  - eapply annotation_iso_cong; eassumption.
  - eapply annotation_iso_conv; eassumption.
  - eapply annotation_cpi_fst_rule; eassumption.
  - intros J Hctx Hvalid.
    destruct (H J (alpha_context_trans _ _ _ Hctx a) Hvalid) as [g [p [q [Hp [Hq Hi]]]]].
    exists g,p,q. repeat split; try assumption.
    + eapply code_constraint_trans; [exact Hp|now apply alpha_constraint_sym].
    + eapply code_constraint_trans; [exact Hq|now apply alpha_constraint_sym].
  - eapply annotation_assumption_rule; eassumption.
  - intros J Hctx Hvalid.
    destruct (H J Hctx Hvalid) as [a0 [U [Ha [HU HT]]]].
    exists (g_Refl a0),a0,a0,U. repeat split; try assumption.
    eapply An_Refl; eassumption.
  - intros J Hctx Hvalid.
    destruct (H J Hctx Hvalid) as [g [b0 [a0 [U [Hb [Ha [HU [Hg [HTb HTa]]]]]]]]].
    exists (g_Sym g),a0,b0,U. repeat split; try assumption.
    eapply ann_eq_reverse; [exact HTb|exact HTa|alpha_reflexivity|assumption].
  - eapply annotation_transitivity_rule; eassumption.
  - eapply annotation_beta_rule; eassumption.
  - eapply annotation_pi_cong_rule; eassumption.
  - eapply annotation_abs_cong_rule; eassumption.
  - eapply annotation_app_cong_rule; eassumption.
  - eapply annotation_iapp_cong_rule; eassumption.
  - eapply annotation_pi_fst_rule; eassumption.
  - eapply annotation_pi_snd_rule; eassumption.
  - eapply annotation_cpi_cong_rule; eassumption.
  - eapply annotation_cabs_cong_rule; eassumption.
  - eapply annotation_capp_cong_rule; eassumption.
  - eapply annotation_cpi_snd_rule; eassumption.
  - eapply annotation_eq_cast_rule; eassumption.
  - eapply annotation_eq_conv_rule; eassumption.
  - eapply annotation_iso_snd_rule; eassumption.
  - intros J Hctx Hvalid.
    destruct (H J (alpha_context_trans _ _ _ Hctx a) Hvalid) as [g [l [r [T [Ha [Hb [HA [He [Hta Htb]]]]]]]]].
    exists g,l,r,T. repeat split; try assumption.
    + eapply alpha_tm_trans; [exact Ha|now apply alpha_tm_sym].
    + eapply alpha_tm_trans; [exact Hb|now apply alpha_tm_sym].
    + eapply alpha_tm_trans; [exact HA|now apply alpha_tm_sym].
Qed.

Theorem annotation_mutual :
  (forall G a A, Typing G a A ->
     forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
     exists a0 A0,
         alpha_tm (erase_tm a0) a /\
         alpha_tm (erase_tm A0) A /\
         AnnTyping G0 a0 A0) /\
  (forall G phi, PropWff G phi ->
     forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
     exists phi0,
          alpha_constraint (erase_constraint phi0) phi /\
          AnnPropWff G0 phi0) /\
  (forall G D p1 p2, Iso G D p1 p2 ->
     forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
     exists g0 p1' p2',
       alpha_constraint (erase_constraint p1') p1 /\
       alpha_constraint (erase_constraint p2') p2 /\
       AnnIso G0 D g0 p1' p2') /\
  (forall G D a b A, DefEq G D a b A ->
     forall G0, alpha_context (erase_context G0) G -> AnnCtx G0 ->
     exists g a0 b0 A0,
       alpha_tm (erase_tm a0) a /\
       alpha_tm (erase_tm b0) b /\
       alpha_tm (erase_tm A0) A /\
       AnnDefEq G0 D g a0 b0 /\ AnnTyping G0 a0 A0 /\ AnnTyping G0 b0 A0) /\
  (forall G, Ctx G -> True).
Proof.
  exact annotate_implicit_judgments.
Qed.
