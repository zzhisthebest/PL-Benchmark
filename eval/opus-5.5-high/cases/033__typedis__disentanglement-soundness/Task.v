From Coq Require Import ssreflect.
From stdpp Require Import strings binders relations gmap sets fin_sets infinite.
From dislog.lang Require Import syntax semantics reducible disentangled.
From dislog.types Require Import substmap typing syntactical.

Module TypeDisSound.
(* ===== A ===== *)

(* ------------------------------------------------------------------ *)
(* Simultaneous substitution *)

Fixpoint ssubst (γ : gmap string val) (e : expr) : expr :=
  match e with
  | Val _ => e
  | Clo c => Clo (ssubst_clo γ c)
  | Var y => match γ !! y with Some v => Val v | None => e end
  | Call e ts => Call (ssubst γ e) (ssubst γ <$> ts)
  | CallPrim p e1 e2 => CallPrim p (ssubst γ e1) (ssubst γ e2)
  | If e1 e2 e3 => If (ssubst γ e1) (ssubst γ e2) (ssubst γ e3)
  | Let y e1 e2 => Let y (ssubst γ e1) (ssubst (bdelete y γ) e2)
  | Alloc e1 e2 => Alloc (ssubst γ e1) (ssubst γ e2)
  | Load e1 e2 => Load (ssubst γ e1) (ssubst γ e2)
  | Store e1 e2 e3 => Store (ssubst γ e1) (ssubst γ e2) (ssubst γ e3)
  | Length e1 => Length (ssubst γ e1)
  | Prod e1 e2 => Prod (ssubst γ e1) (ssubst γ e2)
  | Fst e1 => Fst (ssubst γ e1)
  | Snd e1 => Snd (ssubst γ e1)
  | InL e1 => InL (ssubst γ e1)
  | InR e1 => InR (ssubst γ e1)
  | Case e1 x2 e2 x3 e3 =>
      Case (ssubst γ e1) x2 (ssubst (bdelete x2 γ) e2) x3 (ssubst (bdelete x3 γ) e3)
  | Par e1 e2 => Par (ssubst γ e1) (ssubst γ e2)
  | RunPar e1 e2 => RunPar (ssubst γ e1) (ssubst γ e2)
  | CAS e1 e2 e3 e4 => CAS (ssubst γ e1) (ssubst γ e2) (ssubst γ e3) (ssubst γ e4)
  | Fold e1 => Fold (ssubst γ e1)
  | Unfold e1 => Unfold (ssubst γ e1)
  end
with ssubst_clo (γ : gmap string val) (c : function) : function :=
  match c with Lam f ys e => Lam f ys (ssubst (bdeletes (f::ys) γ) e) end.

Definition bunion (m : gmap string val) (b : binder) (v : val) :=
  match b with BAnon => m | BNamed x => m ∪ {[x:=v]} end.

Fixpoint substs_map (l : list (binder*val)) (γ : gmap string val) :=
  match l with [] => γ | (b,v)::l => bunion (substs_map l γ) b v end.

(* last binding wins *)
Fixpoint blookup {A} (bs : list binder) (ys : list A) (x : string) : option A :=
  match bs, ys with
  | b::bs', y::ys' =>
      match blookup bs' ys' x with
      | Some z => Some z
      | None => if bool_decide (b = BNamed x) then Some y else None end
  | _, _ => None end.

(* Nested induction principle for expr *)
Section expr_nind.
Variable P : expr -> Prop.
Hypothesis HVal : forall v, P (Val v).
Hypothesis HClo : forall f ys e, P e -> P (Clo (Lam f ys e)).
Hypothesis HVar : forall x, P (Var x).
Hypothesis HCall : forall e ts, P e -> Forall P ts -> P (Call e ts).
Hypothesis HCallPrim : forall p e1 e2, P e1 -> P e2 -> P (CallPrim p e1 e2).
Hypothesis HIf : forall e1 e2 e3, P e1 -> P e2 -> P e3 -> P (If e1 e2 e3).
Hypothesis HLet : forall x e1 e2, P e1 -> P e2 -> P (Let x e1 e2).
Hypothesis HProd : forall e1 e2, P e1 -> P e2 -> P (Prod e1 e2).
Hypothesis HFst : forall e1, P e1 -> P (Fst e1).
Hypothesis HSnd : forall e1, P e1 -> P (Snd e1).
Hypothesis HInL : forall e1, P e1 -> P (InL e1).
Hypothesis HInR : forall e1, P e1 -> P (InR e1).
Hypothesis HCase : forall e1 x2 e2 x3 e3, P e1 -> P e2 -> P e3 -> P (Case e1 x2 e2 x3 e3).
Hypothesis HAlloc : forall e1 e2, P e1 -> P e2 -> P (Alloc e1 e2).
Hypothesis HLoad : forall e1 e2, P e1 -> P e2 -> P (Load e1 e2).
Hypothesis HStore : forall e1 e2 e3, P e1 -> P e2 -> P e3 -> P (Store e1 e2 e3).
Hypothesis HLength : forall e1, P e1 -> P (Length e1).
Hypothesis HPar : forall e1 e2, P e1 -> P e2 -> P (Par e1 e2).
Hypothesis HRunPar : forall e1 e2, P e1 -> P e2 -> P (RunPar e1 e2).
Hypothesis HCAS : forall e1 e2 e3 e4, P e1 -> P e2 -> P e3 -> P e4 -> P (CAS e1 e2 e3 e4).
Hypothesis HFold : forall e1, P e1 -> P (Fold e1).
Hypothesis HUnfold : forall e1, P e1 -> P (Unfold e1).

Fixpoint expr_nind (e : expr) : P e :=
  match e with
  | Val v => HVal v
  | Clo (Lam f ys e) => HClo f ys e (expr_nind e)
  | Var x => HVar x
  | Call e ts => HCall e ts (expr_nind e)
      ((fix go (ts : list expr) : Forall P ts :=
          match ts with
          | [] => List.Forall_nil P
          | t :: ts => @List.Forall_cons _ P t ts (expr_nind t) (go ts)
          end) ts)
  | CallPrim p e1 e2 => HCallPrim p e1 e2 (expr_nind e1) (expr_nind e2)
  | If e1 e2 e3 => HIf e1 e2 e3 (expr_nind e1) (expr_nind e2) (expr_nind e3)
  | Let x e1 e2 => HLet x e1 e2 (expr_nind e1) (expr_nind e2)
  | Prod e1 e2 => HProd e1 e2 (expr_nind e1) (expr_nind e2)
  | Fst e1 => HFst e1 (expr_nind e1)
  | Snd e1 => HSnd e1 (expr_nind e1)
  | InL e1 => HInL e1 (expr_nind e1)
  | InR e1 => HInR e1 (expr_nind e1)
  | Case e1 x2 e2 x3 e3 => HCase e1 x2 e2 x3 e3 (expr_nind e1) (expr_nind e2) (expr_nind e3)
  | Alloc e1 e2 => HAlloc e1 e2 (expr_nind e1) (expr_nind e2)
  | Load e1 e2 => HLoad e1 e2 (expr_nind e1) (expr_nind e2)
  | Store e1 e2 e3 => HStore e1 e2 e3 (expr_nind e1) (expr_nind e2) (expr_nind e3)
  | Length e1 => HLength e1 (expr_nind e1)
  | Par e1 e2 => HPar e1 e2 (expr_nind e1) (expr_nind e2)
  | RunPar e1 e2 => HRunPar e1 e2 (expr_nind e1) (expr_nind e2)
  | CAS e1 e2 e3 e4 => HCAS e1 e2 e3 e4 (expr_nind e1) (expr_nind e2) (expr_nind e3) (expr_nind e4)
  | Fold e1 => HFold e1 (expr_nind e1)
  | Unfold e1 => HUnfold e1 (expr_nind e1)
  end.
End expr_nind.

Lemma lookup_bdelete {A} b (γ : gmap string A) x :
  bdelete b γ !! x = if bool_decide (b = BNamed x) then None else γ !! x.
Proof.
  destruct b as [|y]; simpl; [done|].
  case_bool_decide as Hb.
  - inversion Hb; subst. by rewrite lookup_delete_eq.
  - rewrite lookup_delete_ne //. congruence.
Qed.

Lemma lookup_bdeletes {A} bs (γ : gmap string A) x :
  bdeletes bs γ !! x = if bool_decide (BNamed x ∈ bs) then None else γ !! x.
Proof.
  induction bs as [|b bs IH]; simpl.
  - done.
  - rewrite lookup_bdelete IH.
    repeat case_bool_decide;
      subst; try done; set_solver.
Qed.

Lemma ssubst_ext γ1 γ2 e : γ1 = γ2 -> ssubst γ1 e = ssubst γ2 e.
Proof. by intros ->. Qed.

Lemma bdelete_empty {A} b : bdelete b (∅ : gmap string A) = ∅.
Proof. destruct b; simpl; [done|]. apply delete_empty. Qed.

Lemma bdeletes_empty {A} bs : bdeletes bs (∅ : gmap string A) = ∅.
Proof. induction bs as [|b bs IH]; simpl; [done|]. by rewrite IH bdelete_empty. Qed.

Lemma fmap_id_Forall {A} (f : A -> A) l : Forall (fun x => f x = x) l -> f <$> l = l.
Proof. induction 1 as [|x l Hx Hl IH]; [done|]. by rewrite fmap_cons Hx IH. Qed.

Lemma ssubst_empty e : ssubst ∅ e = e.
Proof.
  induction e using expr_nind; simpl; f_equal; rewrite ?bdeletes_empty ?bdelete_empty; try done.
  - by rewrite IHe.
  - by apply fmap_id_Forall.
Qed.

Lemma binders_elem x f ys :
  x ∈ binder_set f ∪ ⋃ (binder_set <$> ys) <-> BNamed x ∈ f :: ys.
Proof.
  rewrite elem_of_union elem_of_union_list elem_of_cons.
  assert (Hb : forall b, x ∈ binder_set b <-> b = BNamed x).
  { intros [|y]; simpl; [set_solver|]. rewrite elem_of_singleton. split; congruence. }
  rewrite Hb. split.
  - intros [?|(X&HX&Hx)]; [by left|]. right.
    apply list_elem_of_fmap in HX as (b&->&Hb'). apply Hb in Hx. by subst.
  - intros [?|?]; [by left|]. right. exists (binder_set (BNamed x)).
    split; [apply list_elem_of_fmap; eauto|]. simpl. set_solver.
Qed.

Lemma bdeletes_union_in bs (γ : gmap string val) x v :
  BNamed x ∈ bs -> bdeletes bs (γ ∪ {[x:=v]}) = bdeletes bs γ.
Proof.
  intros Hx. apply map_eq; intros y. rewrite !lookup_bdeletes lookup_union lookup_singleton.
  case_bool_decide; [done|]. case_decide; subst; [done|].
  by destruct (γ !! y).
Qed.

Lemma bdeletes_union_notin bs (γ : gmap string val) x v :
  BNamed x ∉ bs -> bdeletes bs (γ ∪ {[x:=v]}) = bdeletes bs γ ∪ {[x:=v]}.
Proof.
  intros Hx. apply map_eq; intros y.
  rewrite !lookup_bdeletes !lookup_union !lookup_bdeletes !lookup_singleton.
  case_bool_decide; [|done]. case_decide; subst; [contradiction|done].
Qed.

Lemma bdelete_union_in b (γ : gmap string val) x v :
  b = BNamed x -> bdelete b (γ ∪ {[x:=v]}) = bdelete b γ.
Proof. intros. apply (bdeletes_union_in [b]). set_solver. Qed.

Lemma bdelete_union_notin b (γ : gmap string val) x v :
  b ≠ BNamed x -> bdelete b (γ ∪ {[x:=v]}) = bdelete b γ ∪ {[x:=v]}.
Proof. intros. apply (bdeletes_union_notin [b]). set_solver. Qed.

Lemma subst_ssubst x v γ e :
  subst x v (ssubst γ e) = ssubst (γ ∪ {[x:=v]}) e.
Proof.
  revert γ; induction e using expr_nind; intros γ; simpl.
  all: try (f_equal; by auto).
  - (* Clo *)
    change (bdelete ?f (bdeletes ?ys ?m)) with (bdeletes (f::ys) m).
    case_decide as Hx; rewrite binders_elem in Hx.
    + by rewrite bdeletes_union_in.
    + by rewrite bdeletes_union_notin // IHe.
  - (* Var *)
    destruct (γ !! x0) eqn:Hg.
    + by rewrite (lookup_union_Some_l _ _ _ _ Hg).
    + rewrite lookup_union_r // lookup_singleton.
      case_decide; subst; simpl; [by rewrite decide_True|by rewrite decide_False].
  - (* Call *)
    f_equal; [done|]. rewrite -list_fmap_compose. apply Forall_fmap_ext_1.
    eapply Forall_impl; [done|]. intros ? ?; simpl; auto.
  - (* Let *)
    f_equal; [done|]. case_decide.
    + by rewrite bdelete_union_in.
    + rewrite IHe2. by rewrite bdelete_union_notin.
  - (* Case *)
    f_equal; [done|..]; case_decide.
    + by rewrite bdelete_union_in.
    + rewrite IHe2. rewrite bdelete_union_notin //; congruence.
    + by rewrite bdelete_union_in.
    + rewrite IHe3. rewrite bdelete_union_notin //; congruence.
Qed.

Lemma substs'_ssubst l γ e :
  substs' l (ssubst γ e) = ssubst (substs_map l γ) e.
Proof.
  induction l as [|[b v] l IH]; simpl; [done|].
  rewrite IH. destruct b; simpl; [done|]. apply subst_ssubst.
Qed.

Lemma subst'_ssubst_bdelete x v γ e :
  subst' x v (ssubst (bdelete x γ) e) = ssubst (binsert x v γ) e.
Proof.
  destruct x as [|x]; simpl; [done|]. rewrite subst_ssubst. apply ssubst_ext.
  apply map_eq; intros y.
  rewrite lookup_insert. case_decide; subst.
  - rewrite lookup_union_r; [apply lookup_singleton_eq|apply lookup_delete_eq].
  - rewrite lookup_union_l; [by rewrite lookup_delete_ne|by rewrite lookup_singleton decide_False].
Qed.

Lemma lookup_binsert {A} b (y : A) m x :
  binsert b y m !! x = if bool_decide (b = BNamed x) then Some y else m !! x.
Proof.
  destruct b as [|z]; simpl.
  - done.
  - rewrite lookup_insert. case_decide; case_bool_decide; congruence.
Qed.

Lemma extend_cons {A} b bs y (ys : list A) m :
  extend (b::bs) (y::ys) m = extend bs ys (binsert b y m).
Proof. rewrite /extend /= /binserts foldr_app //. Qed.

Lemma extend_lookup {A} bs (ys : list A) (m : gmap string A) x :
  extend bs ys m !! x = match blookup bs ys x with Some y => Some y | None => m !! x end.
Proof.
  revert ys m; induction bs as [|b bs IH]; intros [|y ys] m; try done.
  rewrite extend_cons IH /= lookup_binsert.
  destruct (blookup bs ys x); [done|]. by case_bool_decide.
Qed.

Lemma lookup_bunion m b (v : val) x :
  bunion m b v !! x = match m !! x with Some u => Some u
                      | None => if bool_decide (b = BNamed x) then Some v else None end.
Proof.
  destruct b as [|z]; simpl.
  - by destruct (m !! x).
  - destruct (m !! x) eqn:Hm.
    + by rewrite (lookup_union_Some_l _ _ _ _ Hm).
    + rewrite lookup_union_r // lookup_singleton.
      case_decide; case_bool_decide; congruence.
Qed.

Lemma substs_map_lookup_gen bs vs γ x :
  substs_map (zip bs vs) γ !! x =
    match γ !! x with Some u => Some u | None => blookup bs vs x end.
Proof.
  revert vs; induction bs as [|b bs IH]; intros [|v vs]; simpl;
    try by destruct (γ !! x).
  rewrite lookup_bunion IH.
  destruct (γ !! x); [done|]. by destruct (blookup bs vs x).
Qed.

Lemma blookup_notin {A} bs (vs : list A) x :
  BNamed x ∉ bs -> blookup bs vs x = None.
Proof.
  revert vs; induction bs as [|b bs IH]; intros [|v vs] Hx; simpl; try done.
  rewrite IH; [|set_solver]. case_bool_decide; [subst; set_solver|done].
Qed.

Lemma blookup_in {A} bs (vs : list A) x :
  length bs = length vs -> BNamed x ∈ bs -> exists v, blookup bs vs x = Some v.
Proof.
  revert vs; induction bs as [|b bs IH]; intros [|v vs] Hl Hx; simpl in *; try done.
  - by apply elem_of_nil in Hx.
  - destruct (blookup bs vs x) eqn:E; [eauto|].
    apply elem_of_cons in Hx as [->|Hx].
    + rewrite bool_decide_true //. eauto.
    + destruct (IH vs) as (?&?); [lia|done|congruence].
Qed.

Lemma substs_map_lookup bs vs γ x :
  length bs = length vs ->
  substs_map (zip bs vs) (bdeletes bs γ) !! x =
    match blookup bs vs x with Some v => Some v | None => γ !! x end.
Proof.
  intros Hl. rewrite substs_map_lookup_gen lookup_bdeletes.
  case_bool_decide as Hx.
  - destruct (blookup_in bs vs x Hl Hx) as (v&->). done.
  - rewrite blookup_notin //. by destruct (γ !! x).
Qed.

Lemma blookup_None_Forall2_aux {A B} (P : A -> B -> Prop) bs xs ys x :
  Forall2 P xs ys -> blookup bs xs x = None -> blookup bs ys x = None.
Proof.
  intros HF. revert bs; induction HF as [|x1 y1 xs ys Hxy HF IH]; intros [|b bs]; simpl; try done.
  destruct (blookup bs xs x) eqn:E; [done|].
  rewrite (IH bs E). by case_bool_decide.
Qed.

Lemma blookup_Forall2 {A B} (P : A -> B -> Prop) bs xs ys x a :
  Forall2 P xs ys -> blookup bs xs x = Some a ->
  exists b, blookup bs ys x = Some b /\ P a b.
Proof.
  intros HF. revert bs; induction HF as [|x1 y1 xs ys Hxy HF IH]; intros [|b bs]; simpl; try done.
  destruct (blookup bs xs x) eqn:E.
  - intros [= ->]. destruct (IH bs E) as (b'&->&?). eauto.
  - rewrite (blookup_None_Forall2_aux P bs xs ys x HF E).
    case_bool_decide; [|done]. intros [= ->]. eauto.
Qed.

Lemma blookup_None_Forall2 {A B} (P : A -> B -> Prop) bs xs ys x :
  Forall2 P xs ys -> blookup bs xs x = None -> blookup bs ys x = None.
Proof. apply blookup_None_Forall2_aux. Qed.

Lemma lookup_bdelete_Some {A} b (γ : gmap string A) x v :
  bdelete b γ !! x = Some v -> γ !! x = Some v.
Proof. rewrite lookup_bdelete. by case_bool_decide. Qed.

Lemma lookup_bdeletes_Some {A} bs (γ : gmap string A) x v :
  bdeletes bs γ !! x = Some v -> γ !! x = Some v.
Proof. rewrite lookup_bdeletes. by case_bool_decide. Qed.

Lemma lookup_bdelete_bdeletes_Some {A} b bs (γ : gmap string A) x v :
  bdelete b (bdeletes bs γ) !! x = Some v -> γ !! x = Some v.
Proof. apply (lookup_bdeletes_Some (b::bs)). Qed.

Lemma locs_ssubst_aux γ e l :
  l ∈ locs_expr (ssubst γ e) ->
  l ∈ locs_expr e \/ exists x v, γ !! x = Some v /\ l ∈ locs_val v.
Proof.
  revert γ; induction e using expr_nind; intros γ; simpl; intros Hl.
  all: rewrite ?elem_of_union in Hl.
  all: repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end.
  all: repeat match goal with
         | IH : forall γ, ?l ∈ locs_expr (ssubst γ ?e) -> _,
           H : ?l ∈ locs_expr (ssubst ?γ' ?e) |- _ =>
             destruct (IH γ' H) as [?|(?&?&?&?)]; clear H;
             [left; set_solver
             |right; eauto using lookup_bdelete_Some, lookup_bdelete_bdeletes_Some]
         end.
  - by left.
  - (* Var *)
            case_match; [|set_solver]. right; eauto.
  - (* Call *)
    apply elem_of_union_list in Hl as (X&HX&HlX).
    apply list_elem_of_fmap in HX as (e'&->&He').
    apply list_elem_of_fmap in He' as (t&->&Ht).
    rewrite Forall_forall in H.
    destruct (H t Ht γ HlX) as [?|?]; [|by right].
    left. apply elem_of_union; right. apply elem_of_union_list.
    exists (locs_expr t). split; [|done]. apply list_elem_of_fmap; eauto.
Qed.

Lemma locs_ssubst γ e l :
  l ∈ locs (ssubst γ e) ->
  l ∈ locs e \/ exists x v, γ !! x = Some v /\ l ∈ locs v.
Proof. apply locs_ssubst_aux. Qed.

Scheme typed_mut_ind := Induction for typed Sort Prop
  with Forall2_typed_mut_ind := Induction for Forall2_typed Sort Prop.

Lemma typed_no_locs δ Δ Ω Γ e ρ :
  typed δ Δ Ω Γ e ρ -> locs e = ∅.
Proof.
  revert δ Δ Ω Γ e ρ.
  apply (typed_mut_ind (fun _ _ _ _ e _ _ => locs_expr e = ∅)
           (fun _ _ _ _ es _ _ => ⋃ (locs_expr <$> es) = ∅)).
  all: intros; simpl in *; set_solver.
Qed.

(* ------------------------------------------------------------------ *)
(* Contexts *)

Lemma fill_item_not_val K e : is_val (fill_item K e) = false.
Proof. by destruct K. Qed.

Lemma vals_app_inj (vs vs' : list val) e e' ts ts' :
  (Val <$> vs) ++ e :: ts = (Val <$> vs') ++ e' :: ts' ->
  is_val e = false -> is_val e' = false ->
  vs = vs' /\ e = e' /\ ts = ts'.
Proof.
  revert vs'; induction vs as [|v vs IH]; intros [|v' vs'] H He He'; simpl in H;
    injection H; clear H; intros; subst; simpl in *; try discriminate; try done.
  destruct (IH vs') as (->&->&->); done.
Qed.

Lemma vals_app_val (vs vs' : list val) e ts :
  (Val <$> vs') ++ e :: ts = Val <$> vs -> is_val e = true.
Proof.
  intros H. assert (Hin : e ∈ Val <$> vs).
  { rewrite -H. apply elem_of_app. right. apply elem_of_cons. by left. }
  apply list_elem_of_fmap in Hin as (?&->&_). done.
Qed.

Lemma fill_item_inj K K' e e' :
  fill_item K e = fill_item K' e' -> is_val e = false -> is_val e' = false ->
  K = K' /\ e = e'.
Proof.
  intros H He He'.
  destruct K, K'; simpl in H; try discriminate H; injection H; clear H; intros; subst;
    simpl in *; try discriminate; try done.
  match goal with
  | H : (Val <$> _) ++ _ :: _ = _ |- _ =>
      destruct (vals_app_inj _ _ _ _ _ _ H He He') as (->&->&->)
  end; done.
Qed.

Lemma locs_fill_item K e l :
  l ∈ locs (fill_item K e) <-> l ∈ locs K \/ l ∈ locs e.
Proof.
  destruct K; simpl; try set_solver.
  unfold locs, location_expr, location_ctx, location_list, location_val; simpl.
  rewrite fmap_app union_list_app fmap_cons union_list_cons -list_fmap_compose.
  change ((locs_expr ∘ Val) <$> l0) with (locs_val <$> l0).
  set_solver.
Qed.

Ltac destruct_bools := repeat match goal with b : bool |- _ => destruct b end.

Lemma head_step_fill_false (G : graph) t σ α K e σ' α' e' :
  head_step G t σ α (fill_item K e) σ' α' e' -> is_val e = false -> False.
Proof.
  intros Hh He. remember (fill_item K e) as E eqn:HE.
  destruct Hh; destruct_bools; destruct K; simpl in HE; try discriminate HE;
    injection HE; clear HE; intros; subst; simpl in *; try discriminate.
  all: match goal with
       | H : _ = (Val <$> _) ++ _ :: _ |- _ => symmetry in H; apply vals_app_val in H
       end; congruence.
Qed.

Lemma head_step_val_false (G : graph) t σ α v σ' α' e' :
  head_step G t σ α (Val v) σ' α' e' -> False.
Proof.
  intros Hh. remember (Val v) as E eqn:HE.
  destruct Hh; destruct_bools; discriminate.
Qed.

Lemma head_step_runpar_false (G : graph) t σ α e1 e2 σ' α' e' :
  head_step G t σ α (RunPar e1 e2) σ' α' e' -> False.
Proof.
  intros Hh. remember (RunPar e1 e2) as E eqn:HE.
  destruct Hh; destruct_bools; discriminate.
Qed.

Lemma sched_step_fill_false σ α G T K e σ' α' G' T' e' :
  sched_step σ α G T (fill_item K e) σ' α' G' T' e' -> is_val e = false -> False.
Proof.
  intros Hs He. remember (fill_item K e) as E eqn:HE.
  destruct Hs.
  - subst. by eapply head_step_fill_false.
  - destruct K; simpl in HE; try discriminate HE; injection HE; intros; subst; done.
  - destruct K; discriminate HE.
Qed.

Lemma step_val σ α G T v σ' α' G' T' e' :
  ¬ step σ α G T (Val v) σ' α' G' T' e'.
Proof.
  intros Hs. remember (Val v) as E eqn:HE.
  destruct Hs as [σ α G T E σ' α' G' T' e' Hs| | |].
  - destruct Hs; subst; [by eapply head_step_val_false|discriminate|discriminate].
  - destruct K; discriminate HE.
  - discriminate.
  - discriminate.
Qed.

Lemma step_not_val σ α G T e σ' α' G' T' e' :
  step σ α G T e σ' α' G' T' e' -> is_val e = false.
Proof. intros Hs. destruct e; try done. exfalso. by eapply step_val. Qed.

Lemma step_fill_inv σ α G T K e σ' α' G' T' e' :
  step σ α G T (fill_item K e) σ' α' G' T' e' -> is_val e = false ->
  exists e'', step σ α G T e σ' α' G' T' e'' /\ e' = fill_item K e''.
Proof.
  intros Hs He. remember (fill_item K e) as E eqn:HE.
  destruct Hs as [σ α G T E σ' α' G' T' e' Hs|σ α G T e0 σ' α' G' T' e0' K0 Hs| |].
  - exfalso. subst. by eapply sched_step_fill_false.
  - assert (is_val e0 = false) by (by eapply step_not_val).
    destruct (fill_item_inj K0 K e0 e) as [-> ->]; [done..|].
    eexists; split; [exact Hs|done].
  - destruct K; discriminate HE.
  - destruct K; discriminate HE.
Qed.

Lemma step_leaf_inv σ α G t e σ' α' G' T' e' :
  step σ α G (Leaf t) e σ' α' G' T' e' ->
  (exists K e0 e0', e = fill_item K e0 /\ is_val e0 = false /\
     step σ α G (Leaf t) e0 σ' α' G' T' e0' /\ e' = fill_item K e0') \/
  sched_step σ α G (Leaf t) e σ' α' G' T' e'.

Proof.
  intros Hs. remember (Leaf t) as T eqn:HT.
  destruct Hs as [σ α G T E σ' α' G' T' e' Hs|σ α G T e0 σ' α' G' T' e0' K0 Hs| |].
  - right. by subst.
  - left. exists K0, e0, e0'. subst. repeat split; [|done].
    by eapply step_not_val.
  - discriminate.
  - discriminate.
Qed.

Lemma step_runpar_inv σ α G T e1 e2 σ' α' G' T' e' :
  step σ α G T (RunPar e1 e2) σ' α' G' T' e' ->
  (exists t T1 T2 T1' e1', T = Node t T1 T2 /\ step σ α G T1 e1 σ' α' G' T1' e1' /\
      T' = Node t T1' T2 /\ e' = RunPar e1' e2) \/
  (exists t T1 T2 T2' e2', T = Node t T1 T2 /\ step σ α G T2 e2 σ' α' G' T2' e2' /\
      T' = Node t T1 T2' /\ e' = RunPar e1 e2') \/
  (exists t1 t2 t3 (v1 v2 : val) (l : loc), T = Node t3 (Leaf t1) (Leaf t2) /\
      e1 = Val v1 /\ e2 = Val v2 /\ l ∉ dom σ /\ l ∉ dom α /\
      σ' = <[l:=SProd v1 v2]> σ /\ α' = <[l:=t3]> α /\ G' = graph_join G t1 t2 t3 /\
      T' = Leaf t3 /\ e' = Val (VLoc l)).
Proof.
  intros Hs. remember (RunPar e1 e2) as E eqn:HE.
  destruct Hs as [σ α G T E σ' α' G' T' e' Hs|σ α G T e0 σ' α' G' T' e0' K0 Hs
                 |σ α G G' e1' e2' T1 T2 σ' α' T1' e1'' t Hs
                 |σ α G G' e1' e2' T1 T2 σ' α' T2' e2'' t Hs].
  - destruct Hs as [σ α G t E σ' α' E' Hh| |σ α G G' t1 t2 t3 v1 v2 σ' α' l].
    + subst. exfalso. by eapply head_step_runpar_false.
    + discriminate.
    + injection HE; intros; subst. right; right.
      exists t1, t2, t3, v1, v2, l. by repeat split.
  - destruct K0; discriminate HE.
  - injection HE; intros; subst. left. eexists _, _, _, _, _. by repeat split.
  - injection HE; intros; subst. right; left. eexists _, _, _, _, _. by repeat split.
Qed.

(* ------------------------------------------------------------------ *)
(* Freshness and graphs *)

#[local] Instance loc_infinite : Infinite loc :=
  inj_infinite to_loc (fun l => Some (of_loc l)) (fun _ => eq_refl).
#[local] Instance timestamp_infinite : Infinite timestamp :=
  inj_infinite to_timestamp (fun t => Some (of_timestamp t)) (fun _ => eq_refl).

Lemma fresh_loc (σ : store) (α : amap) : exists l, l ∉ dom σ /\ l ∉ dom α.
Proof.
  exists (fresh (dom σ ∪ dom α)).
  pose proof (is_fresh (dom σ ∪ dom α)). set_solver.
Qed.

Lemma fresh_ts2 (G : graph) : exists t1 t2, t1 ∉ vertices G /\ t2 ∉ vertices G /\ t1 ≠ t2.
Proof.
  pose proof (is_fresh (vertices G)) as H1.
  remember (fresh (vertices G)) as t1 eqn:E1; clear E1.
  pose proof (is_fresh ({[t1]} ∪ vertices G)) as H2.
  remember (fresh ({[t1]} ∪ vertices G)) as t2 eqn:E2; clear E2.
  exists t1, t2. set_solver.
Qed.

Lemma reachable_mono (G G' : graph) a b :
  G ⊆ G' -> reachable G a b -> reachable G' a b.
Proof.
  intros HG Hr. induction Hr as [|x y z Hxy Hyz IH]; [apply rtc_refl|].
  eapply rtc_l; [|done]. unfold edge in *. set_solver.
Qed.

Lemma graph_fork_sub (G : graph) t0 t1 t2 : G ⊆ graph_fork G t0 t1 t2.
Proof. unfold graph_fork, graph_upd, edges. set_solver. Qed.
Lemma graph_fork_edge1 (G : graph) t0 t1 t2 : (t0,t1) ∈ graph_fork G t0 t1 t2.
Proof. unfold graph_fork, graph_upd, edges. set_solver. Qed.
Lemma graph_fork_edge2 (G : graph) t0 t1 t2 : (t0,t2) ∈ graph_fork G t0 t1 t2.
Proof. unfold graph_fork, graph_upd, edges. set_solver. Qed.
Lemma graph_join_sub (G : graph) t1 t2 t3 : G ⊆ graph_join G t1 t2 t3.
Proof. unfold graph_join, graph_upd, edges. set_solver. Qed.
Lemma graph_join_edge1 (G : graph) t1 t2 t3 : (t1,t3) ∈ graph_join G t1 t2 t3.
Proof. unfold graph_join, graph_upd, edges. set_solver. Qed.
Lemma graph_join_edge2 (G : graph) t1 t2 t3 : (t2,t3) ∈ graph_join G t1 t2 t3.
Proof. unfold graph_join, graph_upd, edges. set_solver. Qed.
(* ===== B ===== *)

Notation tenv := (string -> timestamp).

Inductive sclo := SC : typ -> tenv -> (string -> option sclo) -> sclo.
Notation senv := (string -> option sclo).

Definition cty (c : sclo) := match c with SC ρ _ _ => ρ end.
Definition ceta (c : sclo) := match c with SC _ η _ => η end.
Definition cxi (c : sclo) := match c with SC _ _ ξ => ξ end.

Definition bins (b : binder) (t : timestamp) (η : tenv) : tenv :=
  match b with BAnon => η | BNamed x => fun y => if bool_decide (y = x) then t else η y end.
Definition binsx (b : binder) (c : sclo) (ξ : senv) : senv :=
  match b with BAnon => ξ | BNamed x => fun y => if bool_decide (y = x) then Some c else ξ y end.
Definition ext (δs : list binder) (ts : list timestamp) (η : tenv) : tenv :=
  fun y => match blookup δs ts y with Some t => t | None => η y end.

Inductive info :=
| IArr : sclo -> info
| IProd : val -> val -> info
| IInL : val -> info
| IInR : val -> info
| IClo : binder -> list binder -> expr -> info.

Record world := mkW { wM : gmap loc (timestamp * info); wG : graph }.
Definition wle (W1 W2 : world) := wM W1 ⊆ wM W2 /\ wG W1 ⊆ wG W2.

Definition reach (G : graph) a b := graph.reachable G a b.
Definition eqv (G : graph) a b := reach G a b /\ reach G b a.
Definition validates (G : graph) (η : tenv) (Δ : constraints) :=
  forall a b, (a,b) ∈ Δ -> reach G (η a) (η b).

(* value relations are indexed by the holder's timestamp [b] *)
Notation VT := (timestamp -> typ -> tenv -> senv -> list timestamp -> world -> val -> Prop).
Notation ET := (typ -> tenv -> senv -> world -> timestamp -> task_tree -> expr -> Prop).

Record lvl := mkL { LV : VT ; LE : ET }.
Definition Ptop : lvl := mkL (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True).

(* [hb] is the holder used for the contents of immutable blocks: the root timestamp *)
Definition guarded (P : lvl) (σ : typat) (η : tenv) (ξ : senv) (W : world) (l : loc)
  (tl : timestamp) (i : info) (hb : timestamp) : Prop :=
  match σ with
  | TArray ρ => exists c, i = IArr c /\
      forall W' b, wle W W' -> forall v,
        LV P b (cty c) (ceta c) (cxi c) [] W' v <-> LV P b ρ η ξ [] W' v
  | TProd ρ1 ρ2 => exists v1 v2, i = IProd v1 v2 /\ LV P hb ρ1 η ξ [] W v1 /\ LV P hb ρ2 η ξ [] W v2
  | TSum ρ1 ρ2 => exists v, (i = IInL v /\ LV P hb ρ1 η ξ [] W v) \/ (i = IInR v /\ LV P hb ρ2 η ξ [] W v)
  | TArrow δs Δf δf ρs ρ => exists f xs body, i = IClo f xs body /\ length xs = length ρs /\
      forall W' ts t, wle W W' -> length ts = length δs -> reach (wG W') tl t ->
        Forall (fun t' => reach (wG W') t' t) ts ->
        eqv (wG W') (ext δs ts η δf) t -> validates (wG W') (ext δs ts η) Δf ->
        forall vs, Forall2 (fun ρ v => LV P t ρ (ext δs ts η) ξ [] W' v) ρs vs ->
        LE P ρ (ext δs ts η) ξ W' t (Leaf t) (substs' (zip (f::xs) (VLoc l::vs)) body)
  end.

Inductive VI (P : lvl) : VT :=
| VIvar b x η ξ c a W v :
    ξ x = Some c -> VI P b (cty c) (ceta c) (cxi c) a W v -> VI P b (TVar x) η ξ a W v
| VIunit b η ξ a W : VI P b (TBase TBUnit) η ξ a W VUnit
| VIint b η ξ a W (i : Z) : VI P b (TBase TBInt) η ξ a W (VInt i)
| VIbool b η ξ a W (bo : bool) : VI P b (TBase TBBool) η ξ a W (VBool bo)
| VItypat b σ δ η ξ a W l tl i :
    wM W !! l = Some (tl, i) -> reach (wG W) tl (η δ) -> reach (wG W) (η δ) b ->
    LV P b (TTypat σ δ) η ξ a W (VLoc l) -> guarded P σ η ξ W l tl i (η δ) ->
    VI P b (TTypat σ δ) η ξ a W (VLoc l)
| VIlam b x ρ η ξ t a W v :
    VI P b ρ (bins x t η) ξ a W v -> VI P b (TLam x ρ) η ξ (t::a) W v
| VIapp b ρ δ η ξ a W v :
    VI P b ρ η ξ (η δ :: a) W v -> VI P b (TApp ρ δ) η ξ a W v
| VIforall b x k ρ η ξ a W v :
    (forall c, VI P b ρ η (binsx x c ξ) a W v) -> VI P b (TForall x k ρ) η ξ a W v
| VIrec b x σ δ η ξ a W v :
    VI P b (TTypat σ δ) η (binsx (BNamed x) (SC (TRec x σ δ) η ξ) ξ) a W v ->
    VI P b (TRec x σ δ) η ξ a W (VFold v).

(* array elements are valid for every reader that can see the array *)
Definition info_ok (V : VT) (W : world) (tl : timestamp) (s : option storable) (i : info) : Prop :=
  match i with
  | IArr c => exists bs, s = Some (SBlock bs) /\ bs ≠ [] /\
      Forall (V tl (cty c) (ceta c) (cxi c) [] W) bs
  | IProd v1 v2 => s = Some (SProd v1 v2)
  | IInL v => s = Some (SInL v)
  | IInR v => s = Some (SInR v)
  | IClo f xs e => s = Some (SClo f xs e)
  end.

Definition Inv (V : VT) (W : world) (σ : store) (α : amap) (G : graph) : Prop :=
  wG W = G /\
  forall l, match wM W !! l with
       | None => σ !! l = None /\ α !! l = None
       | Some (tl, i) => α !! l = Some tl /\ info_ok V W tl (σ !! l) i end.

Definition troot (T : task_tree) := match T with Leaf t => t | Node t _ _ => t end.
Definition rooted (G : graph) t (T : task_tree) :=
  troot T = t /\ set_Forall (fun t' => reach G t t') (frontier T).

Definition Edef (P : lvl) (V : VT) : ET := fun ρ η ξ W t T e =>
  LE P ρ η ξ W t T e /\
  forall W' σ α G, wle W W' -> Inv V W' σ α G ->
    rooted G t T /\ disentangled G α T e /\
    match e with
    | Val v => T = Leaf t /\ V t ρ η ξ [] W' v
    | _ => reducible true σ α G T e /\
        forall σ' α' G' T' e', step σ α G T e σ' α' G' T' e' ->
          exists W'', wle W' W'' /\ Inv (LV P) W'' σ' α' G' /\ LE P ρ η ξ W'' t T' e'
    end.

Definition build (P : lvl) : lvl := mkL (VI P) (Edef P (VI P)).
Fixpoint lvlb (n : nat) : lvl := match n with 0 => Ptop | S m => build (lvlb m) end.
Definition Vn n : VT := VI (lvlb n).
Definition En n : ET := Edef (lvlb n) (Vn n).
Lemma lvlb_S n : lvlb (S n) = mkL (Vn n) (En n).
Proof. reflexivity. Qed.

(* locations bounded by a timestamp *)
Definition locs_le (W : world) t (L : gset loc) :=
  forall l, l ∈ L -> exists tl i, wM W !! l = Some (tl, i) /\ reach (wG W) tl t.

Definition env_ok n W t η ξ (Γ : env) (γ : gmap string val) :=
  (forall x ρ, Γ !! x = Some ρ -> exists v, γ !! x = Some v /\ Vn n t ρ η ξ [] W v) /\
  (forall x v, γ !! x = Some v -> locs_le W t (locs v)).

Definition sem_typed (δ : stimestamp) (Δ : constraints) (Ω : kinds) (Γ : env) e ρ :=
  forall n W t η ξ γ,
    eqv (wG W) (η δ) t -> (forall y, reach (wG W) (η y) t) ->
    validates (wG W) η Δ -> env_ok n W t η ξ Γ γ ->
    En n ρ η ξ W t (Leaf t) (ssubst γ e).
(* ===== B2 ===== *)

Lemma wle_refl W : wle W W.
Proof. split; done. Qed.
Lemma wle_trans W1 W2 W3 : wle W1 W2 -> wle W2 W3 -> wle W1 W3.
Proof. intros [] []; split; etrans; eauto. Qed.

Lemma reach_refl G a : reach G a a.
Proof. unfold reach, reachable. apply rtc_refl. Qed.
Lemma reach_trans G a b c : reach G a b -> reach G b c -> reach G a c.
Proof. unfold reach, reachable. intros. eapply rtc_trans; eauto. Qed.
Lemma reach_edge G a b : (a,b) ∈ G -> reach G a b.
Proof. unfold reach, reachable. intros. apply rtc_once. done. Qed.
Lemma reach_mono G G' a b : G ⊆ G' -> reach G a b -> reach G' a b.
Proof. apply reachable_mono. Qed.
Lemma eqv_refl G a : eqv G a a.
Proof. split; apply reach_refl. Qed.
Lemma eqv_sym G a b : eqv G a b -> eqv G b a.
Proof. intros []; split; done. Qed.
Lemma eqv_trans G a b c : eqv G a b -> eqv G b c -> eqv G a c.
Proof. intros [] []; split; eapply reach_trans; eauto. Qed.
Lemma eqv_mono G G' a b : G ⊆ G' -> eqv G a b -> eqv G' a b.
Proof. intros ? []; split; eapply reach_mono; eauto. Qed.
Lemma validates_mono G G' η Δ : G ⊆ G' -> validates G η Δ -> validates G' η Δ.
Proof. intros ? Hv a b Hab. eapply reach_mono; eauto. Qed.

Lemma locs_le_mono W W' t L : wle W W' -> locs_le W t L -> locs_le W' t L.
Proof.
  intros [HM HG] H l Hl. destruct (H l Hl) as (tl&i&?&?).
  exists tl, i. split; [eapply lookup_weaken; eauto | eapply reach_mono; eauto].
Qed.
Lemma locs_le_reach W t t' L : reach (wG W) t t' -> locs_le W t L -> locs_le W t' L.
Proof.
  intros ? H l Hl. destruct (H l Hl) as (tl&i&?&?). exists tl, i. split; [done|].
  eapply reach_trans; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Monotonicity *)

Definition mono_lvl (P : lvl) :=
  (forall b b' ρ η ξ a W W' v, wle W W' -> reach (wG W') b b' ->
     LV P b ρ η ξ a W v -> LV P b' ρ η ξ a W' v) /\
  (forall ρ η ξ W W' t T e, wle W W' -> LE P ρ η ξ W t T e -> LE P ρ η ξ W' t T e).

Lemma guarded_mono P σ η ξ W W' l tl i hb :
  mono_lvl P -> wle W W' -> guarded P σ η ξ W l tl i hb -> guarded P σ η ξ W' l tl i hb.
Proof.
  intros [HV HE] HW. destruct σ; simpl.
  - intros (c&->&Hc). exists c. split; [done|]. intros W'' b ? v. apply Hc. eapply wle_trans; eauto.
  - intros (v1&v2&->&?&?). exists v1, v2. split; [done|].
    split; eapply HV; eauto; apply reach_refl.
  - intros (v&[[-> ?]|[-> ?]]); exists v; [left|right]; split; try done; eapply HV; eauto; apply reach_refl.
  - intros (f&xs&body&->&?&Hc). exists f, xs, body. do 2 (split; [done|]).
    intros. eapply Hc; eauto. eapply wle_trans; eauto.
Qed.

Lemma VI_mono P b b' ρ η ξ a W W' v :
  mono_lvl P -> wle W W' -> reach (wG W') b b' -> VI P b ρ η ξ a W v -> VI P b' ρ η ξ a W' v.
Proof.
  intros HP HW Hb H. revert b' Hb. induction H; intros b' Hb; try by econstructor; eauto.
  pose proof HW as [HM HG].
  eapply VItypat.
  - eapply lookup_weaken; eauto.
  - eapply reach_mono; eauto.
  - eapply reach_trans; [eapply reach_mono; eauto|done].
  - eapply HP; eauto.
  - eapply guarded_mono; eauto.
Qed.

Lemma Edef_mono P V ρ η ξ W W' t T e :
  mono_lvl P -> wle W W' -> Edef P V ρ η ξ W t T e -> Edef P V ρ η ξ W' t T e.
Proof.
  intros HP HW [H1 H2]. split.
  - eapply HP; eauto.
  - intros W'' ????. apply H2. eapply wle_trans; eauto.
Qed.

Lemma mono_lvlb n : mono_lvl (lvlb n).
Proof.
  induction n; simpl.
  - split; done.
  - split; intros.
    + eapply VI_mono; eauto.
    + eapply Edef_mono; eauto.
Qed.

Lemma Vn_mono n b ρ η ξ a W W' v : wle W W' -> Vn n b ρ η ξ a W v -> Vn n b ρ η ξ a W' v.
Proof. intros. eapply VI_mono; eauto using mono_lvlb, reach_refl. Qed.
Lemma Vn_mono_b n b b' ρ η ξ a W W' v :
  wle W W' -> reach (wG W') b b' -> Vn n b ρ η ξ a W v -> Vn n b' ρ η ξ a W' v.
Proof. intros. eapply VI_mono; eauto using mono_lvlb. Qed.
Lemma En_mono n ρ η ξ W W' t T e : wle W W' -> En n ρ η ξ W t T e -> En n ρ η ξ W' t T e.
Proof. intros. eapply Edef_mono; eauto using mono_lvlb. Qed.

(* ------------------------------------------------------------------ *)
(* Downward closure *)

Lemma VI_down P b ρ η ξ a W v : VI (build P) b ρ η ξ a W v -> VI P b ρ η ξ a W v.
Proof.
  induction 1; try by econstructor; eauto.
  simpl in *. done.
Qed.

Lemma Vn_down n b ρ η ξ a W v : Vn (S n) b ρ η ξ a W v -> Vn n b ρ η ξ a W v.
Proof. apply VI_down. Qed.
Lemma Vn_le m n b ρ η ξ a W v : m <= n -> Vn n b ρ η ξ a W v -> Vn m b ρ η ξ a W v.
Proof. induction 1; eauto using Vn_down. Qed.
Lemma En_down n ρ η ξ W t T e : En (S n) ρ η ξ W t T e -> En n ρ η ξ W t T e.
Proof. intros [H _]. exact H. Qed.
Lemma En_le m n ρ η ξ W t T e : m <= n -> En n ρ η ξ W t T e -> En m ρ η ξ W t T e.
Proof. induction 1; eauto using En_down. Qed.

Lemma info_ok_impl (V V' : VT) W tl s i :
  (forall ρ η ξ v, V tl ρ η ξ [] W v -> V' tl ρ η ξ [] W v) -> info_ok V W tl s i -> info_ok V' W tl s i.
Proof.
  intros HV. destruct i; simpl; try done.
  intros (bs&->&?&Hbs). exists bs. split; [done|]. split; [done|]. eapply Forall_impl; eauto.
Qed.

Lemma Inv_impl (V V' : VT) W σ α G :
  (forall b ρ η ξ v, V b ρ η ξ [] W v -> V' b ρ η ξ [] W v) -> Inv V W σ α G -> Inv V' W σ α G.
Proof.
  intros HV [HG H]. split; [done|]. intros l. specialize (H l).
  destruct (wM W !! l) as [[tl i]|]; [|done]. destruct H. split; [done|].
  eapply info_ok_impl; [|eauto]. intros. by apply HV.
Qed.

Lemma Inv_down n W σ α G : Inv (Vn (S n)) W σ α G -> Inv (Vn n) W σ α G.
Proof. apply Inv_impl. intros. by apply Vn_down. Qed.

Lemma Inv_lvlb n W σ α G : Inv (Vn n) W σ α G -> Inv (LV (lvlb n)) W σ α G.
Proof.
  destruct n; simpl.
  - apply Inv_impl. done.
  - apply Inv_impl. intros. by apply Vn_down.
Qed.

(* ------------------------------------------------------------------ *)
(* Postcondition monotonicity *)

Lemma En_post n ρ1 η1 ξ1 ρ2 η2 ξ2 W t T e :
  (forall m W' v, m <= n -> wle W W' -> Vn m t ρ1 η1 ξ1 [] W' v -> Vn m t ρ2 η2 ξ2 [] W' v) ->
  En n ρ1 η1 ξ1 W t T e -> En n ρ2 η2 ξ2 W t T e.
Proof.
  revert W T e. induction n; intros W T e HV [H1 H2]; split.
  - done.
  - intros W' σ α G HW HI. destruct (H2 W' σ α G HW HI) as (?&?&H3). do 2 (split; [done|]).
    destruct e; try (destruct H3 as [? H3]; split; [done|]; intros; edestruct H3 as (W''&?&?&?); eauto).
    destruct H3. split; [done|]. eapply HV; eauto.
  - simpl in *. apply IHn; [|done]. intros. eapply HV; eauto.
  - intros W' σ α G HW HI. destruct (H2 W' σ α G HW HI) as (?&?&H3). do 2 (split; [done|]).
    destruct e; try (destruct H3 as [? H3]; split; [done|]; intros;
                     edestruct H3 as (W''&?&?&?); eauto;
                     exists W''; split; [done|]; split; [done|];
                     simpl in *; eapply IHn; [|eauto]; intros; eapply HV; [lia|eapply wle_trans;[|eauto]; eapply wle_trans; eauto|]; eauto).
    destruct H3. split; [done|]. eapply HV; eauto.
Qed.

(* values are disentangled for their holder *)
Lemma Vn_locs n b ρ η ξ a W v : Vn n b ρ η ξ a W v -> locs_le W b (locs v).
Proof.
  induction 1.
  all: try done.
  all: try (intros ? Hl; unfold locs, location_val in Hl; simpl in Hl; set_solver).
  - intros l' Hl'. unfold locs, location_val in Hl'. simpl in Hl'. apply elem_of_singleton in Hl' as ->.
    exists tl, i. split; [done|]. eapply reach_trans; eauto.
  - apply (H0 (SC (TBase TBUnit) η ξ)).
Qed.

(* the holder of a value can be lowered to any holder for which some value of the
   same type is valid: validity only depends on the holder through the roots *)
Definition wit_lvl (P : lvl) :=
  forall b b0 ρ η ξ a W v v0, LV P b ρ η ξ a W v -> LV P b0 ρ η ξ a W v0 -> LV P b0 ρ η ξ a W v.

Lemma VI_witness P b b0 ρ η ξ a W v v0 :
  wit_lvl P -> VI P b ρ η ξ a W v -> VI P b0 ρ η ξ a W v0 -> VI P b0 ρ η ξ a W v.
Proof.
  intros HP H. revert v0. induction H; intros v0 Hw; inversion Hw; subst; try by econstructor.
  - match goal with H1 : ξ x = Some _, H2 : ξ x = Some _ |- _ => rewrite H1 in H2; injection H2 as <- end.
    econstructor; eauto.
  - eapply VItypat; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor. intros c. eauto.
  - econstructor; eauto.
Qed.

Lemma wit_lvlb n : wit_lvl (lvlb n).
Proof.
  induction n; [done|]. intros ? ? ? ? ? ? ? ? ?. simpl. eapply VI_witness; eauto.
Qed.

Lemma Vn_witness n b b0 ρ η ξ a W v v0 :
  Vn n b ρ η ξ a W v -> Vn n b0 ρ η ξ a W v0 -> Vn n b0 ρ η ξ a W v.
Proof. apply VI_witness, wit_lvlb. Qed.
(* ===== C ===== *)

(* Semantic equivalence of two type closures, in all worlds extending graph G,
   for pointwise-equivalent argument lists. *)
Definition SEG (G : graph) ρ1 η1 ξ1 ρ2 η2 ξ2 :=
  forall n W hb b1 b2 v, G ⊆ wG W -> Forall2 (eqv (wG W)) b1 b2 ->
    (Vn n hb ρ1 η1 ξ1 b1 W v <-> Vn n hb ρ2 η2 ξ2 b2 W v).

Definition Hadd (H : sclo -> sclo -> Prop) c1 c2 : sclo -> sclo -> Prop :=
  fun d1 d2 => H d1 d2 \/ (d1 = c1 /\ d2 = c2).
Definition Hnil : sclo -> sclo -> Prop := fun _ _ => False.

Inductive R (G : graph) : (sclo -> sclo -> Prop) ->
  typ -> tenv -> senv -> list timestamp -> typ -> tenv -> senv -> list timestamp -> Prop :=
| RvarL H x η1 ξ1 a1 c ρ2 η2 ξ2 a2 :
    ξ1 x = Some c -> R G H (cty c) (ceta c) (cxi c) a1 ρ2 η2 ξ2 a2 ->
    R G H (TVar x) η1 ξ1 a1 ρ2 η2 ξ2 a2
| RvarR H ρ1 η1 ξ1 a1 y c η2 ξ2 a2 :
    ξ2 y = Some c -> R G H ρ1 η1 ξ1 a1 (cty c) (ceta c) (cxi c) a2 ->
    R G H ρ1 η1 ξ1 a1 (TVar y) η2 ξ2 a2
| RvarH H x η1 ξ1 a1 y η2 ξ2 a2 c1 c2 :
    ξ1 x = Some c1 -> ξ2 y = Some c2 -> H c1 c2 -> Forall2 (eqv G) a1 a2 ->
    R G H (TVar x) η1 ξ1 a1 (TVar y) η2 ξ2 a2
| RvarN H x η1 ξ1 a1 y η2 ξ2 a2 :
    ξ1 x = None -> ξ2 y = None -> R G H (TVar x) η1 ξ1 a1 (TVar y) η2 ξ2 a2
| Rbase H b η1 ξ1 a1 η2 ξ2 a2 :
    R G H (TBase b) η1 ξ1 a1 (TBase b) η2 ξ2 a2
| Rtypat H σ1 δ1 η1 ξ1 a1 σ2 δ2 η2 ξ2 a2 :
    eqv G (η1 δ1) (η2 δ2) -> Rat G H σ1 η1 ξ1 σ2 η2 ξ2 ->
    R G H (TTypat σ1 δ1) η1 ξ1 a1 (TTypat σ2 δ2) η2 ξ2 a2
| RlamL H x ρ1 η1 ξ1 t a1 ρ2 η2 ξ2 a2 :
    R G H ρ1 (bins x t η1) ξ1 a1 ρ2 η2 ξ2 a2 -> R G H (TLam x ρ1) η1 ξ1 (t::a1) ρ2 η2 ξ2 a2
| RlamR H ρ1 η1 ξ1 a1 y ρ2 η2 ξ2 t a2 :
    R G H ρ1 η1 ξ1 a1 ρ2 (bins y t η2) ξ2 a2 -> R G H ρ1 η1 ξ1 a1 (TLam y ρ2) η2 ξ2 (t::a2)
| RlamN H x ρ1 η1 ξ1 y ρ2 η2 ξ2 :
    R G H (TLam x ρ1) η1 ξ1 [] (TLam y ρ2) η2 ξ2 []
| RappL H ρ1 δ η1 ξ1 a1 ρ2 η2 ξ2 a2 :
    R G H ρ1 η1 ξ1 (η1 δ :: a1) ρ2 η2 ξ2 a2 -> R G H (TApp ρ1 δ) η1 ξ1 a1 ρ2 η2 ξ2 a2
| RappR H ρ1 η1 ξ1 a1 ρ2 δ η2 ξ2 a2 :
    R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 (η2 δ :: a2) -> R G H ρ1 η1 ξ1 a1 (TApp ρ2 δ) η2 ξ2 a2
| Rforall H x k1 ρ1 η1 ξ1 a1 y k2 ρ2 η2 ξ2 a2 :
    (forall c, R G (Hadd H c c) ρ1 η1 (binsx x c ξ1) a1 ρ2 η2 (binsx y c ξ2) a2) ->
    R G H (TForall x k1 ρ1) η1 ξ1 a1 (TForall y k2 ρ2) η2 ξ2 a2
| Rrec H x σ1 δ1 η1 ξ1 a1 y σ2 δ2 η2 ξ2 a2 :
    eqv G (η1 δ1) (η2 δ2) ->
    Rat G (Hadd H (SC (TRec x σ1 δ1) η1 ξ1) (SC (TRec y σ2 δ2) η2 ξ2))
      σ1 η1 (binsx (BNamed x) (SC (TRec x σ1 δ1) η1 ξ1) ξ1)
      σ2 η2 (binsx (BNamed y) (SC (TRec y σ2 δ2) η2 ξ2) ξ2) ->
    R G H (TRec x σ1 δ1) η1 ξ1 a1 (TRec y σ2 δ2) η2 ξ2 a2
| Rsem H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 :
    SEG G ρ1 η1 ξ1 ρ2 η2 ξ2 -> Forall2 (eqv G) a1 a2 ->
    R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2
with Rat (G : graph) : (sclo -> sclo -> Prop) -> typat -> tenv -> senv -> typat -> tenv -> senv -> Prop :=
| RAarr H ρ1 η1 ξ1 ρ2 η2 ξ2 :
    R G H ρ1 η1 ξ1 [] ρ2 η2 ξ2 [] -> Rat G H (TArray ρ1) η1 ξ1 (TArray ρ2) η2 ξ2
| RAprod H ρ1 ρ1' η1 ξ1 ρ2 ρ2' η2 ξ2 :
    R G H ρ1 η1 ξ1 [] ρ2 η2 ξ2 [] -> R G H ρ1' η1 ξ1 [] ρ2' η2 ξ2 [] ->
    Rat G H (TProd ρ1 ρ1') η1 ξ1 (TProd ρ2 ρ2') η2 ξ2
| RAsum H ρ1 ρ1' η1 ξ1 ρ2 ρ2' η2 ξ2 :
    R G H ρ1 η1 ξ1 [] ρ2 η2 ξ2 [] -> R G H ρ1' η1 ξ1 [] ρ2' η2 ξ2 [] ->
    Rat G H (TSum ρ1 ρ1') η1 ξ1 (TSum ρ2 ρ2') η2 ξ2
| RAarrow H δs1 Δ1 δf1 ρs1 ρ1 η1 ξ1 δs2 Δ2 δf2 ρs2 ρ2 η2 ξ2 :
    length δs1 = length δs2 -> length ρs1 = length ρs2 ->
    (forall ts, length ts = length δs1 ->
       (forall G', G ⊆ G' -> (validates G' (ext δs1 ts η1) Δ1 <-> validates G' (ext δs2 ts η2) Δ2)) /\
       eqv G (ext δs1 ts η1 δf1) (ext δs2 ts η2 δf2)) ->
    (forall ts, length ts = length δs1 -> forall i ρa ρb, ρs1 !! i = Some ρa -> ρs2 !! i = Some ρb ->
       R G H ρa (ext δs1 ts η1) ξ1 [] ρb (ext δs2 ts η2) ξ2 []) ->
    (forall ts, length ts = length δs1 -> R G H ρ1 (ext δs1 ts η1) ξ1 [] ρ2 (ext δs2 ts η2) ξ2 []) ->
    Rat G H (TArrow δs1 Δ1 δf1 ρs1 ρ1) η1 ξ1 (TArrow δs2 Δ2 δf2 ρs2 ρ2) η2 ξ2.

Definition selfjust (G : graph) (H : sclo -> sclo -> Prop) :=
  forall c1 c2, H c1 c2 -> forall b1 b2, Forall2 (eqv G) b1 b2 ->
    R G H (cty c1) (ceta c1) (cxi c1) b1 (cty c2) (ceta c2) (cxi c2) b2.

Definition EnvR (G : graph) (H : sclo -> sclo -> Prop) (ξ1 ξ2 : senv) (S : gset string) :=
  forall z, z ∈ S -> (ξ1 z = None /\ ξ2 z = None) \/
    exists d1 d2, ξ1 z = Some d1 /\ ξ2 z = Some d2 /\
      (H d1 d2 \/ forall b1 b2, Forall2 (eqv G) b1 b2 ->
          R G H (cty d1) (ceta d1) (cxi d1) b1 (cty d2) (ceta d2) (cxi d2) b2).

(* ---------------- helpers ---------------- *)

Section typ_nind.
Variables (P : typ -> Prop) (Q : typat -> Prop).
Hypothesis HVar : forall x, P (TVar x).
Hypothesis HBase : forall b, P (TBase b).
Hypothesis HTypat : forall σ δ, Q σ -> P (TTypat σ δ).
Hypothesis HLam : forall x ρ, P ρ -> P (TLam x ρ).
Hypothesis HApp : forall ρ δ, P ρ -> P (TApp ρ δ).
Hypothesis HForall : forall x k ρ, P ρ -> P (TForall x k ρ).
Hypothesis HRec : forall x σ δ, Q σ -> P (TRec x σ δ).
Hypothesis HArray : forall ρ, P ρ -> Q (TArray ρ).
Hypothesis HProd : forall ρ1 ρ2, P ρ1 -> P ρ2 -> Q (TProd ρ1 ρ2).
Hypothesis HSum : forall ρ1 ρ2, P ρ1 -> P ρ2 -> Q (TSum ρ1 ρ2).
Hypothesis HArrow : forall δs Δ δf ρs ρ, Forall P ρs -> P ρ -> Q (TArrow δs Δ δf ρs ρ).

Fixpoint typ_nind (ρ : typ) : P ρ :=
  match ρ with
  | TVar x => HVar x
  | TBase b => HBase b
  | TTypat σ δ => HTypat σ δ (typat_nind σ)
  | TLam x ρ => HLam x ρ (typ_nind ρ)
  | TApp ρ δ => HApp ρ δ (typ_nind ρ)
  | TForall x k ρ => HForall x k ρ (typ_nind ρ)
  | TRec x σ δ => HRec x σ δ (typat_nind σ)
  end
with typat_nind (σ : typat) : Q σ :=
  match σ with
  | TArray ρ => HArray ρ (typ_nind ρ)
  | TProd ρ1 ρ2 => HProd ρ1 ρ2 (typ_nind ρ1) (typ_nind ρ2)
  | TSum ρ1 ρ2 => HSum ρ1 ρ2 (typ_nind ρ1) (typ_nind ρ2)
  | TArrow δs Δ δf ρs ρ => HArrow δs Δ δf ρs ρ
      ((fix go (l : list typ) : Forall P l :=
          match l with
          | [] => List.Forall_nil P
          | r :: l => @List.Forall_cons _ P r l (typ_nind r) (go l)
          end) ρs)
      (typ_nind ρ)
  end.

Lemma typ_typat_nind : (forall ρ, P ρ) /\ (forall σ, Q σ).
Proof. split; [apply typ_nind|apply typat_nind]. Qed.
End typ_nind.

Scheme R_ind' := Induction for R Sort Prop with Rat_ind' := Induction for Rat Sort Prop.
Combined Scheme R_Rat_ind from R_ind', Rat_ind'.

Lemma Forall2_eqv_sym G a1 a2 : Forall2 (eqv G) a1 a2 -> Forall2 (eqv G) a2 a1.
Proof. induction 1; constructor; eauto using eqv_sym. Qed.
Lemma Forall2_eqv_refl G a : Forall2 (eqv G) a a.
Proof. induction a; constructor; eauto using eqv_refl. Qed.
Lemma Forall2_eqv_trans G a1 a2 a3 :
  Forall2 (eqv G) a1 a2 -> Forall2 (eqv G) a2 a3 -> Forall2 (eqv G) a1 a3.
Proof.
  intros H1. revert a3. induction H1; intros a3 H2; inversion H2; subst; constructor;
    eauto using eqv_trans.
Qed.
Lemma Forall2_eqv_mono G G' a1 a2 : G ⊆ G' -> Forall2 (eqv G) a1 a2 -> Forall2 (eqv G') a1 a2.
Proof. intros ?. induction 1; constructor; eauto using eqv_mono. Qed.

Lemma SEG_sym' G ρ1 η1 ξ1 ρ2 η2 ξ2 : SEG G ρ1 η1 ξ1 ρ2 η2 ξ2 -> SEG G ρ2 η2 ξ2 ρ1 η1 ξ1.
Proof.
  intros HS n W hb b1 b2 v HG Hb. symmetry. apply HS; [done|]. by apply Forall2_eqv_sym.
Qed.

Lemma Hadd_mono (H H' : sclo -> sclo -> Prop) d1 d2 :
  (forall c1 c2, H c1 c2 -> H' c1 c2) -> forall c1 c2, Hadd H d1 d2 c1 c2 -> Hadd H' d1 d2 c1 c2.
Proof. intros HH c1 c2 [?|?]; [left; eauto|right; done]. Qed.
Lemma Hadd_sym (H H' : sclo -> sclo -> Prop) d1 d2 :
  (forall c1 c2, H c1 c2 -> H' c2 c1) -> forall c1 c2, Hadd H d1 d2 c1 c2 -> Hadd H' d2 d1 c2 c1.
Proof. intros HH c1 c2 [?|[-> ->]]; [left; eauto|right; done]. Qed.

Lemma R_mono_mut G :
  (forall H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2, R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 ->
     forall H', (forall c1 c2, H c1 c2 -> H' c1 c2) -> R G H' ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2) /\
  (forall H σ1 η1 ξ1 σ2 η2 ξ2, Rat G H σ1 η1 ξ1 σ2 η2 ξ2 ->
     forall H', (forall c1 c2, H c1 c2 -> H' c1 c2) -> Rat G H' σ1 η1 ξ1 σ2 η2 ξ2).
Proof.
  apply R_Rat_ind; intros; try by (econstructor; eauto using Hadd_mono).
Qed.

Lemma R_sym_mut G :
  (forall H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2, R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 ->
     forall H', (forall c1 c2, H c1 c2 -> H' c2 c1) -> R G H' ρ2 η2 ξ2 a2 ρ1 η1 ξ1 a1) /\
  (forall H σ1 η1 ξ1 σ2 η2 ξ2, Rat G H σ1 η1 ξ1 σ2 η2 ξ2 ->
     forall H', (forall c1 c2, H c1 c2 -> H' c2 c1) -> Rat G H' σ2 η2 ξ2 σ1 η1 ξ1).
Proof.
  apply R_Rat_ind; intros.
  - eapply RvarR; eauto.
  - eapply RvarL; eauto.
  - eapply RvarH; eauto using Forall2_eqv_sym.
  - eapply RvarN; eauto.
  - eapply Rbase.
  - eapply Rtypat; eauto using eqv_sym.
  - eapply RlamR; eauto.
  - eapply RlamL; eauto.
  - eapply RlamN.
  - eapply RappR; eauto.
  - eapply RappL; eauto.
  - eapply Rforall; intros c. eauto using Hadd_sym.
  - eapply Rrec; eauto using eqv_sym, Hadd_sym.
  - eapply Rsem; eauto using SEG_sym', Forall2_eqv_sym.
  - eapply RAarr; eauto.
  - eapply RAprod; eauto.
  - eapply RAsum; eauto.
  - eapply RAarrow; [lia|lia| | |].
    + intros ts Hts. destruct (a ts) as [Hv He]; [lia|]. split; [|by apply eqv_sym].
      intros G' HG'. symmetry. by apply Hv.
    + intros ts Hts i ρa ρb Ha Hb. eapply H0; eauto. lia.
    + intros ts Hts. eapply H1; eauto. lia.
Qed.

(* binders / ext *)
Lemma binders_set_cons b δs : binders_set (b :: δs) = binder_set b ∪ binders_set δs.
Proof. reflexivity. Qed.

Lemma blookup_None_notin {A} δs (ts : list A) y :
  length δs = length ts -> blookup δs ts y = None -> y ∉ binders_set δs.
Proof.
  revert ts. induction δs as [|b δs IH]; intros ts Hl Hb.
  - unfold binders_set. simpl. set_solver.
  - destruct ts as [|t ts]; simpl in *; [lia|].
    destruct (blookup δs ts y) eqn:E; [done|].
    rewrite binders_set_cons. apply not_elem_of_union. split.
    + destruct b; simpl; [set_solver|]. case_bool_decide; [done|].
      apply not_elem_of_singleton. intros ->. done.
    + apply (IH ts); [lia|done].
Qed.

Lemma blookup_notin' {A} δs (ts : list A) y : y ∉ binders_set δs -> blookup δs ts y = None.
Proof.
  revert ts. induction δs as [|b δs IH]; intros ts Hy; [done|].
  destruct ts as [|t ts]; [done|]. simpl. rewrite binders_set_cons in Hy.
  rewrite IH; [|set_solver]. case_bool_decide; [|done]. subst. simpl in Hy. set_solver.
Qed.

Lemma ext_notin δs ts η y : y ∉ binders_set δs -> ext δs ts η y = η y.
Proof. intros. unfold ext. by rewrite blookup_notin'. Qed.

Lemma ext_eqv G δs ts η1 η2 (S : gset string) y :
  length ts = length δs ->
  (forall y, y ∈ S -> y ∉ binders_set δs -> eqv G (η1 y) (η2 y)) ->
  y ∈ S -> eqv G (ext δs ts η1 y) (ext δs ts η2 y).
Proof.
  intros Hl HS Hy. unfold ext. destruct (blookup δs ts y) eqn:E; [apply eqv_refl|].
  apply HS; [done|]. eapply blookup_None_notin; [|done]. lia.
Qed.

Lemma ext_eqv_all G δs ts η1 η2 y :
  (forall y, eqv G (η1 y) (η2 y)) -> eqv G (ext δs ts η1 y) (ext δs ts η2 y).
Proof. intros HS. unfold ext. destruct (blookup δs ts y); [apply eqv_refl|apply HS]. Qed.

Lemma elem_of_fv_constraints a b Δ :
  (a, b) ∈ Δ -> a ∈ fv_constraints Δ /\ b ∈ fv_constraints Δ.
Proof.
  unfold fv_constraints. revert a b.
  apply (set_fold_ind_L (fun (r : gset string) (X : constraints) =>
    forall a b, (a, b) ∈ X -> a ∈ r /\ b ∈ r)).
  - intros a b. set_solver.
  - intros [p q] X r _ IH a b Hab. apply elem_of_union in Hab as [Hab|Hab].
    + apply elem_of_singleton in Hab. simplify_eq. set_solver.
    + destruct (IH a b Hab). set_solver.
Qed.

Lemma validates_fv G G' f1 f2 Δ :
  (forall y, y ∈ fv_constraints Δ -> eqv G (f1 y) (f2 y)) -> G ⊆ G' ->
  validates G' f1 Δ <-> validates G' f2 Δ.
Proof.
  intros Hf HG. split; intros Hv a b Hab; destruct (elem_of_fv_constraints a b Δ Hab) as [Ha Hb];
    specialize (Hv a b Hab); destruct (Hf a Ha) as [Ha1 Ha2]; destruct (Hf b Hb) as [Hb1 Hb2];
    eapply reach_trans; (eapply reach_trans; [|exact Hv]) || idtac; eapply reach_mono; eauto.
Qed.

Lemma validates_all G G' f1 f2 Δ :
  (forall y, eqv G (f1 y) (f2 y)) -> G ⊆ G' ->
  validates G' f1 Δ <-> validates G' f2 Δ.
Proof. intros. eapply validates_fv; eauto. Qed.

Lemma union_list_fmap_lookup {A} (f : A -> gset string) l i x y :
  l !! i = Some x -> y ∈ f x -> y ∈ ⋃ (f <$> l).
Proof.
  intros Hi Hy. apply elem_of_union_list. exists (f x). split; [|done].
  apply list_elem_of_fmap_2. by eapply list_elem_of_lookup_2.
Qed.

(* EnvR helpers *)
Lemma EnvR_sub G H ξ1 ξ2 (S S' : gset string) :
  (forall z, z ∈ S' -> z ∈ S) -> EnvR G H ξ1 ξ2 S -> EnvR G H ξ1 ξ2 S'.
Proof. intros HS HE z Hz. apply HE. auto. Qed.

(* ---------------- structural lemmas ---------------- *)

Lemma R_mono_H G H H' ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 :
  (forall c1 c2, H c1 c2 -> H' c1 c2) ->
  R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 -> R G H' ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2.
Proof. intros HH HR. eapply (proj1 (R_mono_mut G)); eauto. Qed.

Lemma Rat_mono_H G H H' σ1 η1 ξ1 σ2 η2 ξ2 :
  (forall c1 c2, H c1 c2 -> H' c1 c2) ->
  Rat G H σ1 η1 ξ1 σ2 η2 ξ2 -> Rat G H' σ1 η1 ξ1 σ2 η2 ξ2.
Proof. intros HH HR. eapply (proj2 (R_mono_mut G)); eauto. Qed.

Lemma R_sym G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 :
  R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 -> R G (fun c1 c2 => H c2 c1) ρ2 η2 ξ2 a2 ρ1 η1 ξ1 a1.
Proof. intros HR. eapply (proj1 (R_sym_mut G)); eauto. Qed.

Lemma EnvR_mono_H G H H' ξ1 ξ2 S :
  (forall c1 c2, H c1 c2 -> H' c1 c2) -> EnvR G H ξ1 ξ2 S -> EnvR G H' ξ1 ξ2 S.
Proof.
  intros HH HE z Hz. destruct (HE z Hz) as [?|(d1&d2&?&?&[?|HR])]; [by left|..];
    right; exists d1, d2; do 2 (split; [done|]).
  - left. eauto.
  - right. intros. eapply R_mono_H; eauto.
Qed.

Lemma EnvR_ext G H ξ1 ξ2 (S : gset string) b c1 c2 :
  EnvR G H ξ1 ξ2 (S ∖ binder_set b) ->
  EnvR G (Hadd H c1 c2) (binsx b c1 ξ1) (binsx b c2 ξ2) S.
Proof.
  intros HE. assert (HE' : EnvR G (Hadd H c1 c2) ξ1 ξ2 (S ∖ binder_set b)).
  { eapply EnvR_mono_H; [|done]. intros; by left. }
  intros z Hz. destruct b as [|x]; simpl.
  - apply HE'. set_solver.
  - case_bool_decide.
    + subst. right. exists c1, c2. do 2 (split; [done|]). left. by right.
    + apply HE'. set_solver.
Qed.

Lemma type_refl_mut :
  (forall ρ G H η1 ξ1 η2 ξ2 a1 a2,
     (forall y, y ∈ fv_typ ρ -> eqv G (η1 y) (η2 y)) ->
     EnvR G H ξ1 ξ2 (fvv_typ ρ) -> Forall2 (eqv G) a1 a2 ->
     R G H ρ η1 ξ1 a1 ρ η2 ξ2 a2) /\
  (forall σ G H η1 ξ1 η2 ξ2,
     (forall y, y ∈ fv_typat σ -> eqv G (η1 y) (η2 y)) ->
     EnvR G H ξ1 ξ2 (fvv_typat σ) -> Rat G H σ η1 ξ1 σ η2 ξ2).
Proof.
  apply typ_typat_nind.
  - intros x G H η1 ξ1 η2 ξ2 a1 a2 Hη HE Ha. simpl in HE.
    destruct (HE x) as [[E1 E2]|(d1&d2&E1&E2&[Hd|Hd])]; [set_solver| | |].
    + by eapply RvarN.
    + by eapply RvarH.
    + eapply RvarL; [done|]. eapply RvarR; [done|]. by apply Hd.
  - intros. apply Rbase.
  - intros σ δ IH G H η1 ξ1 η2 ξ2 a1 a2 Hη HE Ha. simpl in *.
    apply Rtypat; [apply Hη; set_solver|]. apply IH; [intros; apply Hη; set_solver|done].
  - intros x ρ IH G H η1 ξ1 η2 ξ2 a1 a2 Hη HE Ha.
    destruct Ha as [|t1 t2 a1 a2 Ht Ha]; [apply RlamN|].
    apply RlamL, RlamR. apply IH; [|done|done]. intros y Hy.
    destruct x as [|x]; simpl; [apply Hη; simpl; set_solver|].
    case_bool_decide; [done|]. apply Hη. simpl. set_solver.
  - intros ρ δ IH G H η1 ξ1 η2 ξ2 a1 a2 Hη HE Ha. simpl in *.
    apply RappL, RappR. apply IH; [intros; apply Hη; set_solver|done|].
    constructor; [apply Hη; set_solver|done].
  - intros x k ρ IH G H η1 ξ1 η2 ξ2 a1 a2 Hη HE Ha. simpl in *.
    apply Rforall. intros c. apply IH; [done| |done]. by apply EnvR_ext.
  - intros x σ δ IH G H η1 ξ1 η2 ξ2 a1 a2 Hη HE Ha. simpl in *.
    apply Rrec; [apply Hη; set_solver|]. apply IH; [intros; apply Hη; set_solver|].
    by apply (EnvR_ext G H ξ1 ξ2 _ (BNamed x)).
  - intros ρ IH G H η1 ξ1 η2 ξ2 Hη HE. simpl in *. apply RAarr. apply IH; auto.
  - intros ρ1 ρ2 IH1 IH2 G H η1 ξ1 η2 ξ2 Hη HE. simpl in *. apply RAprod.
    + apply IH1; [intros; apply Hη; set_solver|eapply EnvR_sub; [|done]; set_solver|constructor].
    + apply IH2; [intros; apply Hη; set_solver|eapply EnvR_sub; [|done]; set_solver|constructor].
  - intros ρ1 ρ2 IH1 IH2 G H η1 ξ1 η2 ξ2 Hη HE. simpl in *. apply RAsum.
    + apply IH1; [intros; apply Hη; set_solver|eapply EnvR_sub; [|done]; set_solver|constructor].
    + apply IH2; [intros; apply Hη; set_solver|eapply EnvR_sub; [|done]; set_solver|constructor].
  - intros δs Δ δf ρs ρ HF IH G H η1 ξ1 η2 ξ2 Hη HE. simpl in *.
    apply RAarrow; [done|done| | |].
    + intros ts Hts. split.
      * intros G' HG'. eapply validates_fv; [|done]. intros y Hy.
        eapply (ext_eqv _ _ _ _ _ (fv_constraints Δ)); [done| |done].
        intros; apply Hη; set_solver.
      * eapply (ext_eqv _ _ _ _ _ {[δf]}); [done| |set_solver].
        intros; apply Hη; set_solver.
    + intros ts Hts i ρa ρb Ha Hb. assert (ρb = ρa) as -> by congruence.
      eapply (Forall_lookup_1 _ _ _ _ HF Ha); [| |constructor].
      * intros y Hy. eapply (ext_eqv _ _ _ _ _ (fv_typ ρa)); [done| |done].
        intros z Hz Hz'. apply Hη.
        pose proof (union_list_fmap_lookup fv_typ ρs i ρa z Ha Hz). set_solver.
      * eapply EnvR_sub; [|done]. intros z Hz.
        pose proof (union_list_fmap_lookup fvv_typ ρs i ρa z Ha Hz). set_solver.
    + intros ts Hts. apply IH; [|eapply EnvR_sub; [|done]; set_solver|constructor].
      intros y Hy. eapply (ext_eqv _ _ _ _ _ (fv_typ ρ)); [done| |done].
      intros; apply Hη; set_solver.
Qed.

Lemma type_refl G H ρ η1 ξ1 η2 ξ2 a1 a2 :
  (forall y, y ∈ fv_typ ρ -> eqv G (η1 y) (η2 y)) ->
  EnvR G H ξ1 ξ2 (fvv_typ ρ) -> Forall2 (eqv G) a1 a2 ->
  R G H ρ η1 ξ1 a1 ρ η2 ξ2 a2.
Proof. apply type_refl_mut. Qed.

Lemma type_refl_at G H σ η1 ξ1 η2 ξ2 :
  (forall y, y ∈ fv_typat σ -> eqv G (η1 y) (η2 y)) ->
  EnvR G H ξ1 ξ2 (fvv_typat σ) -> Rat G H σ η1 ξ1 σ η2 ξ2.
Proof. apply type_refl_mut. Qed.

Definition clo_self (G : graph) (H : sclo -> sclo -> Prop) (d : sclo) : Prop :=
  forall b1 b2, Forall2 (eqv G) b1 b2 ->
    R G H (cty d) (ceta d) (cxi d) b1 (cty d) (ceta d) (cxi d) b2.

Lemma EnvR_of G H ξ S :
  (forall z, match ξ z with Some d => clo_self G H d | None => True end) -> EnvR G H ξ ξ S.
Proof.
  intros Hz z _. specialize (Hz z). destruct (ξ z) as [d|].
  - right. exists d, d. auto.
  - left. auto.
Qed.

Fixpoint clo_refl_aux G H (c : sclo) {struct c} : clo_self G H c :=
  match c as c0 return clo_self G H c0 with
  | SC ρ η ξ => fun b1 b2 Hb =>
      type_refl G H ρ η ξ η ξ b1 b2 (fun y _ => eqv_refl G (η y))
        (EnvR_of G H ξ (fvv_typ ρ)
           (fun z => match ξ z as o return (match o with Some d => clo_self G H d | None => True end) with
                     | Some d => clo_refl_aux G H d
                     | None => I end)) Hb
  end.

Lemma clo_refl G H c b1 b2 :
  Forall2 (eqv G) b1 b2 -> R G H (cty c) (ceta c) (cxi c) b1 (cty c) (ceta c) (cxi c) b2.
Proof. apply clo_refl_aux. Qed.

Lemma EnvR_refl G H ξ S : EnvR G H ξ ξ S.
Proof.
  apply EnvR_of. intros z. destruct (ξ z) as [d|]; [|done]. intros b1 b2 Hb. by apply clo_refl.
Qed.

Lemma EnvR_eq G H ξ1 ξ2 (S : gset string) :
  (forall z, z ∈ S -> ξ1 z = ξ2 z) -> EnvR G H ξ1 ξ2 S.
Proof.
  intros Heq z Hz. rewrite -(Heq z Hz). destruct (ξ1 z) as [d|].
  - right. exists d, d. do 2 (split; [done|]). right. intros. by apply clo_refl.
  - left. done.
Qed.

(* ---------------- semantic helpers ---------------- *)

Definition VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 :=
  forall m, m < n -> forall W hb v, G ⊆ wG W ->
    (Vn m hb ρ1 η1 ξ1 [] W v <-> Vn m hb ρ2 η2 ξ2 [] W v).

Definition GEQ n G (σ1 : typat) η1 ξ1 (σ2 : typat) η2 ξ2 : Prop :=
  match σ1, σ2 with
  | TArray ρ1, TArray ρ2 => VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2
  | TProd ρ1 ρ1', TProd ρ2 ρ2' => VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 /\ VEQ n G ρ1' η1 ξ1 ρ2' η2 ξ2
  | TSum ρ1 ρ1', TSum ρ2 ρ2' => VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 /\ VEQ n G ρ1' η1 ξ1 ρ2' η2 ξ2
  | TArrow δs1 Δ1 δf1 ρs1 ρ1, TArrow δs2 Δ2 δf2 ρs2 ρ2 =>
      length δs1 = length δs2 /\ length ρs1 = length ρs2 /\
      (forall ts, length ts = length δs1 ->
         (forall G', G ⊆ G' -> (validates G' (ext δs1 ts η1) Δ1 <-> validates G' (ext δs2 ts η2) Δ2)) /\
         eqv G (ext δs1 ts η1 δf1) (ext δs2 ts η2 δf2)) /\
      (forall ts, length ts = length δs1 -> forall i ρa ρb, ρs1 !! i = Some ρa -> ρs2 !! i = Some ρb ->
         VEQ n G ρa (ext δs1 ts η1) ξ1 ρb (ext δs2 ts η2) ξ2) /\
      (forall ts, length ts = length δs1 -> VEQ n G ρ1 (ext δs1 ts η1) ξ1 ρ2 (ext δs2 ts η2) ξ2)
  | _, _ => False
  end.

Lemma VEQ_sym n G ρ1 η1 ξ1 ρ2 η2 ξ2 : VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 -> VEQ n G ρ2 η2 ξ2 ρ1 η1 ξ1.
Proof. intros HV m Hm W hb v HG. symmetry. by apply HV. Qed.

Lemma wle_G W W' : wle W W' -> wG W ⊆ wG W'.
Proof. by intros []. Qed.

Lemma LV_VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 W hb v :
  VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 -> G ⊆ wG W ->
  LV (lvlb n) hb ρ1 η1 ξ1 [] W v -> LV (lvlb n) hb ρ2 η2 ξ2 [] W v.
Proof. destruct n; [done|]. rewrite lvlb_S /=. intros HV HG. apply HV; [lia|done]. Qed.

Lemma LE_VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 W t T e :
  VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 -> G ⊆ wG W ->
  LE (lvlb n) ρ1 η1 ξ1 W t T e -> LE (lvlb n) ρ2 η2 ξ2 W t T e.
Proof.
  destruct n; [done|]. rewrite lvlb_S /=. intros HV HG. apply En_post.
  intros m W' v Hm HW. apply HV; [lia|]. apply wle_G in HW. set_solver.
Qed.

Lemma LV_mono_b n b b' ρ η ξ a W v :
  reach (wG W) b b' -> LV (lvlb n) b ρ η ξ a W v -> LV (lvlb n) b' ρ η ξ a W v.
Proof. intros. eapply (proj1 (mono_lvlb n)); eauto using wle_refl. Qed.

Lemma LV_VEQ_eqv n G ρ1 η1 ξ1 ρ2 η2 ξ2 W hb1 hb2 v :
  VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2 -> G ⊆ wG W -> eqv (wG W) hb1 hb2 ->
  LV (lvlb n) hb1 ρ1 η1 ξ1 [] W v -> LV (lvlb n) hb2 ρ2 η2 ξ2 [] W v.
Proof. intros HV HG [Hr _] Hl. eapply LV_VEQ; [exact HV|done|]. by eapply LV_mono_b. Qed.

Lemma guarded_GEQ n G σ1 η1 ξ1 σ2 η2 ξ2 W l tl i hb1 hb2 :
  GEQ n G σ1 η1 ξ1 σ2 η2 ξ2 -> G ⊆ wG W -> eqv (wG W) hb1 hb2 ->
  guarded (lvlb n) σ1 η1 ξ1 W l tl i hb1 -> guarded (lvlb n) σ2 η2 ξ2 W l tl i hb2.
Proof.
  destruct σ1 as [ρ1|ρ1 ρ1'|ρ1 ρ1'|δs1 Δ1 δf1 ρs1 ρ1],
           σ2 as [ρ2|ρ2 ρ2'|ρ2 ρ2'|δs2 Δ2 δf2 ρs2 ρ2]; simpl; try done.
  - intros HV HG Hhb (c&->&Hc). exists c. split; [done|]. intros W' b HW' v.
    pose proof (Hc W' b HW' v) as Hcv. apply wle_G in HW'.
    assert (G ⊆ wG W') by set_solver.
    split; intros Hl.
    + eapply LV_VEQ; [exact HV|done|]. by apply Hcv.
    + apply Hcv. eapply LV_VEQ; [apply VEQ_sym; exact HV|done|done].
  - intros [HV1 HV2] HG Hhb (v1&v2&->&H1&H2). exists v1, v2. eauto 10 using LV_VEQ_eqv.
  - intros [HV1 HV2] HG Hhb (v&[[-> H1]|[-> H1]]); exists v; eauto 10 using LV_VEQ_eqv.
  - intros (Hl1&Hl2&Hts&Hargs&Hres) HG Hhb (f&xs&body&->&Hxs&Hc).
    exists f, xs, body. split; [done|]. split; [lia|].
    intros W' ts t HW' Hlen Hreach Hall Heqv Hval vs Hvs.
    assert (Hlen1 : length ts = length δs1) by lia.
    assert (HG' : G ⊆ wG W') by (apply wle_G in HW'; set_solver).
    destruct (Hts ts Hlen1) as [Hv He].
    eapply LE_VEQ; [apply (Hres ts Hlen1)|done|]. apply Hc; try done.
    + eapply eqv_trans; [|exact Heqv]. eapply eqv_mono; [exact HG'|exact He].
    + by apply (Hv (wG W')).
    + apply Forall2_same_length_lookup in Hvs as [Hl Hvs'].
      apply Forall2_same_length_lookup. split; [lia|].
      intros j ρa v Ha Hv'.
      destruct (lookup_lt_is_Some_2 ρs2 j) as [ρb Hb].
      { apply lookup_lt_Some in Ha. lia. }
      eapply LV_VEQ; [apply VEQ_sym, (Hargs ts Hlen1 j ρa ρb Ha Hb)|done|].
      by apply (Hvs' j ρb v Hb).
Qed.

Lemma GEQ_sym n G σ1 η1 ξ1 σ2 η2 ξ2 : GEQ n G σ1 η1 ξ1 σ2 η2 ξ2 -> GEQ n G σ2 η2 ξ2 σ1 η1 ξ1.
Proof.
  destruct σ1 as [ρ1|ρ1 ρ1'|ρ1 ρ1'|δs1 Δ1 δf1 ρs1 ρ1],
           σ2 as [ρ2|ρ2 ρ2'|ρ2 ρ2'|δs2 Δ2 δf2 ρs2 ρ2]; simpl; try done.
  - apply VEQ_sym.
  - intros []; split; by apply VEQ_sym.
  - intros []; split; by apply VEQ_sym.
  - intros (Hl1&Hl2&Hts&Hargs&Hres). split; [lia|]. split; [lia|]. split; [|split].
    + intros ts Hts'. destruct (Hts ts) as [Hv He]; [lia|]. split; [|by apply eqv_sym].
      intros G' HG'. symmetry. by apply Hv.
    + intros ts Hts' i ρa ρb Ha Hb. apply VEQ_sym. eapply (Hargs ts); [lia|done|done].
    + intros ts Hts'. apply VEQ_sym. apply Hres. lia.
Qed.

(* ---------------- the fundamental soundness of R ---------------- *)

Definition RS n := forall G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2,
  selfjust G H -> R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 ->
  forall W hb v, G ⊆ wG W -> Vn n hb ρ1 η1 ξ1 a1 W v -> Vn n hb ρ2 η2 ξ2 a2 W v.

Lemma selfjust_flip G H : selfjust G H -> selfjust G (fun c1 c2 => H c2 c1).
Proof.
  intros Hsj c1 c2 Hc b1 b2 Hb. apply R_sym. apply Hsj; [done|]. by apply Forall2_eqv_sym.
Qed.

Lemma selfjust_Hadd_refl G H c : selfjust G H -> selfjust G (Hadd H c c).
Proof.
  intros Hsj d1 d2 [Hd|[-> ->]] b1 b2 Hb.
  - eapply R_mono_H; [|by apply Hsj]. intros; by left.
  - by apply clo_refl.
Qed.

Lemma selfjust_rec G H x σ1 δ1 η1 ξ1 y σ2 δ2 η2 ξ2 :
  selfjust G H -> eqv G (η1 δ1) (η2 δ2) ->
  Rat G (Hadd H (SC (TRec x σ1 δ1) η1 ξ1) (SC (TRec y σ2 δ2) η2 ξ2))
      σ1 η1 (binsx (BNamed x) (SC (TRec x σ1 δ1) η1 ξ1) ξ1)
      σ2 η2 (binsx (BNamed y) (SC (TRec y σ2 δ2) η2 ξ2) ξ2) ->
  selfjust G (Hadd H (SC (TRec x σ1 δ1) η1 ξ1) (SC (TRec y σ2 δ2) η2 ξ2)).
Proof.
  intros Hsj He HR d1 d2 [Hd|[-> ->]] b1 b2 Hb.
  - eapply R_mono_H; [|by apply Hsj]. intros; by left.
  - simpl. apply Rrec; [done|]. eapply Rat_mono_H; [|exact HR].
    intros c1 c2 [?|?]; [left; by left|by right].
Qed.

Lemma VEQ_of_R n G H ρ1 η1 ξ1 ρ2 η2 ξ2 :
  (forall m, m < n -> RS m) -> selfjust G H -> R G H ρ1 η1 ξ1 [] ρ2 η2 ξ2 [] ->
  VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2.
Proof.
  intros IH Hsj HR m Hm W hb v HG. split; intros Hv.
  - eapply IH; eauto.
  - eapply (IH m Hm G (fun c1 c2 => H c2 c1)); [by apply selfjust_flip|by apply R_sym|done|done].
Qed.

Lemma GEQ_of_Rat n G H σ1 η1 ξ1 σ2 η2 ξ2 :
  (forall m, m < n -> RS m) -> Rat G H σ1 η1 ξ1 σ2 η2 ξ2 -> selfjust G H ->
  GEQ n G σ1 η1 ξ1 σ2 η2 ξ2.
Proof.
  intros IH HR. destruct HR; intros Hsj; simpl.
  - eauto using VEQ_of_R.
  - eauto using VEQ_of_R.
  - eauto using VEQ_of_R.
  - split; [done|]. split; [done|]. split; [done|]. split.
    + intros ts Hts i ρa ρb Ha Hb. eapply VEQ_of_R; eauto.
    + intros ts Hts. eapply VEQ_of_R; eauto.
Qed.

Lemma LV_R n G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 W hb v :
  (forall m, m < n -> RS m) -> selfjust G H -> R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 -> G ⊆ wG W ->
  LV (lvlb n) hb ρ1 η1 ξ1 a1 W v -> LV (lvlb n) hb ρ2 η2 ξ2 a2 W v.
Proof. destruct n; [done|]. rewrite lvlb_S /=. intros IH ???. eapply IH; eauto. Qed.

Lemma R_sound_aux n G :
  (forall m, m < n -> RS m) ->
  forall hb ρ1 η1 ξ1 a1 W v, Vn n hb ρ1 η1 ξ1 a1 W v -> Vn n hb ρ1 η1 ξ1 a1 W v -> G ⊆ wG W ->
  forall H ρ1' η1' ξ1' a1' ρ2 η2 ξ2 a2, R G H ρ1' η1' ξ1' a1' ρ2 η2 ξ2 a2 ->
  ρ1' = ρ1 -> η1' = η1 -> ξ1' = ξ1 -> a1' = a1 -> selfjust G H -> Vn n hb ρ2 η2 ξ2 a2 W v.
Proof.
  intros IHn hb ρ1 η1 ξ1 a1 W v Hv. unfold Vn at 1 in Hv.
  induction Hv; intros Hv0 HG Hrel ρ1' η1' ξ1' a1' ρ2 η2 ξ2 a2 HR;
    induction HR; intros E1 E2 E3 E4 Hsj; simplify_eq;
    try (eapply VIvar; [eassumption|]; by apply IHHR);
    try (apply VIlam; by apply IHHR);
    try (apply VIapp; by apply IHHR);
    try (match goal with Hs : SEG _ _ _ _ _ _ _ |- _ =>
           eapply Hs; [done|by eapply Forall2_eqv_mono|exact Hv0] end).
  all: repeat match goal with H1 : ?f ?x = Some ?a, H2 : ?f ?x = Some ?b |- _ =>
         assert (a = b) by congruence; subst; clear H2 end.
  - eapply IHHv; try eassumption; done.
  - eapply VIvar; [eassumption|]. eapply IHHv; try eassumption; try done.
    apply Hsj; [done|]. by eapply Forall2_eqv_mono.
  - constructor.
  - constructor.
  - constructor.
  - eapply VItypat; [eassumption| | | |].
    + eapply reach_trans; [eassumption|]. eapply reach_mono; [eassumption|]. match goal with He : eqv _ _ _ |- _ => by destruct He end.
    + eapply reach_trans; [|eassumption]. eapply reach_mono; [eassumption|]. match goal with He : eqv _ _ _ |- _ => by destruct He end.
    + eapply LV_R; [exact IHn|exact Hsj|eapply Rtypat; eassumption|done|eassumption].
    + eapply guarded_GEQ; [eapply GEQ_of_Rat; eassumption|done|eapply eqv_mono; eassumption|eassumption].
  - eapply IHHv; try eassumption; done.
  - eapply IHHv; try eassumption; done.
  - apply VIforall. intros c.
    eapply (H0 c); [apply H|done|apply H2|done|done|done|done|by apply selfjust_Hadd_refl].
  - apply VIrec. eapply IHHv; [eassumption|done|eapply Rtypat; eassumption|done|done|done|done|].
    eapply selfjust_rec; eassumption.
Qed.

Lemma R_sound_lvl n : RS n.
Proof.
  induction n as [n IHn] using lt_wf_ind.
  intros G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 Hsj HR W hb v HG Hv.
  eapply (R_sound_aux n G IHn); eauto.
Qed.

Lemma R_sound G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 :
  selfjust G H -> R G H ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2 ->
  forall n W hb v, G ⊆ wG W -> Vn n hb ρ1 η1 ξ1 a1 W v -> Vn n hb ρ2 η2 ξ2 a2 W v.
Proof. intros Hsj HR n. eapply R_sound_lvl; eauto. Qed.
Lemma R_SE G ρ1 η1 ξ1 ρ2 η2 ξ2 :
  (forall G' a1 a2, G ⊆ G' -> Forall2 (eqv G') a1 a2 -> R G' Hnil ρ1 η1 ξ1 a1 ρ2 η2 ξ2 a2) ->
  SEG G ρ1 η1 ξ1 ρ2 η2 ξ2.
Proof.
  intros HR n W hb b1 b2 v HG Hb. split; intros Hv.
  - eapply (R_sound (wG W) Hnil); [intros ?? []|apply HR; done|done|done].
  - eapply (R_sound (wG W) (fun c1 c2 => Hnil c2 c1)); [intros ?? []|apply R_sym, HR; done|done|done].
Qed.

Lemma SEG_sym G ρ1 η1 ξ1 ρ2 η2 ξ2 : SEG G ρ1 η1 ξ1 ρ2 η2 ξ2 -> SEG G ρ2 η2 ξ2 ρ1 η1 ξ1.
Proof. apply SEG_sym'. Qed.
Lemma SEG_trans G ρ1 η1 ξ1 ρ2 η2 ξ2 ρ3 η3 ξ3 :
  SEG G ρ1 η1 ξ1 ρ2 η2 ξ2 -> SEG G ρ2 η2 ξ2 ρ3 η3 ξ3 -> SEG G ρ1 η1 ξ1 ρ3 η3 ξ3.
Proof.
  intros H12 H23 n W hb b1 b2 v HG Hb. etrans; [by apply H12|].
  apply H23; [done|apply Forall2_eqv_refl].
Qed.
Lemma SEG_mono G G' ρ1 η1 ξ1 ρ2 η2 ξ2 : G ⊆ G' -> SEG G ρ1 η1 ξ1 ρ2 η2 ξ2 -> SEG G' ρ1 η1 ξ1 ρ2 η2 ξ2.
Proof. intros HG HS n W hb b1 b2 v HW Hb. apply HS; [set_solver|done]. Qed.

(* ---------------- instances ---------------- *)

(* free-variable irrelevance / timestamp equivalence *)
Lemma SE_fv G ρ η1 ξ1 η2 ξ2 :
  (forall y, y ∈ fv_typ ρ -> eqv G (η1 y) (η2 y)) ->
  (forall z, z ∈ fvv_typ ρ -> ξ1 z = ξ2 z) ->
  SEG G ρ η1 ξ1 ρ η2 ξ2.
Proof.
  intros Hη Hξ. apply R_SE. intros G' a1 a2 HG Ha. apply type_refl; [|by apply EnvR_eq|done].
  intros y Hy. eapply eqv_mono; [exact HG|]. auto.
Qed.

(* substitution helpers *)
Lemma bins_notin b t η y : y ∉ binder_set b -> bins b t η y = η y.
Proof. destruct b; simpl; [done|]. intros. case_bool_decide; [subst; set_solver|done]. Qed.
Lemma binsx_notin b c ξ y : y ∉ binder_set b -> binsx b c ξ y = ξ y.
Proof. destruct b; simpl; [done|]. intros. case_bool_decide; [subst; set_solver|done]. Qed.

Lemma bdelete_lookup_Some b (m : gmap string string) k y :
  bdelete b m !! k = Some y -> m !! k = Some y.
Proof.
  destruct b as [|s]; simpl; [done|]. intros Hk. destruct (decide (s = k)).
  - subst. by rewrite lookup_delete_eq in Hk.
  - by rewrite lookup_delete_ne in Hk.
Qed.

Lemma bdeletes_lookup_Some δs (m : gmap string string) k y :
  bdeletes δs m !! k = Some y -> m !! k = Some y.
Proof.
  induction δs as [|b δs IH]; simpl; [done|]. intros Hk. apply IH. by eapply bdelete_lookup_Some.
Qed.

Lemma bdeletes_lookup_in δs (m : gmap string string) y :
  y ∈ binders_set δs -> bdeletes δs m !! y = None.
Proof.
  induction δs as [|b δs IH]; simpl.
  - unfold binders_set. simpl. set_solver.
  - rewrite binders_set_cons. intros Hy. destruct b as [|s]; simpl in *.
    + apply IH. set_solver.
    + destruct (decide (s = y)).
      * subst. by rewrite lookup_delete_eq.
      * rewrite lookup_delete_ne; [apply IH; set_solver|done].
Qed.

Lemma bdeletes_lookup_notin δs (m : gmap string string) y :
  y ∉ binders_set δs -> bdeletes δs m !! y = m !! y.
Proof.
  induction δs as [|b δs IH]; simpl; [done|].
  rewrite binders_set_cons. intros Hy. destruct b as [|s]; simpl in *.
  - apply IH. set_solver.
  - rewrite lookup_delete_ne; [apply IH; set_solver|set_solver].
Qed.

Lemma blookup_Some_in {A} δs (ts : list A) y t :
  blookup δs ts y = Some t -> y ∈ binders_set δs.
Proof.
  revert ts. induction δs as [|b δs IH]; intros ts; [done|].
  destruct ts as [|t' ts]; [done|]. simpl. rewrite binders_set_cons.
  destruct (blookup δs ts y) as [a|] eqn:E; intros Heq.
  - apply elem_of_union_r. apply (IH ts). rewrite E. exact Heq.
  - case_bool_decide; [|done]. subst. simpl. set_solver.
Qed.

Lemma arrow_env G δs ts η1 η2 (m : gmap string string) (S : gset string) y :
  length ts = length δs ->
  (forall k z, m !! k = Some z -> z ∉ binders_set δs) ->
  (forall y, y ∈ S -> y ∉ binders_set δs -> eqv G (η1 (find_opt m y)) (η2 y)) ->
  y ∈ S -> eqv G (ext δs ts η1 (find_opt (bdeletes δs m) y)) (ext δs ts η2 y).
Proof.
  intros Hl Hm Hη Hy. unfold ext at 2. destruct (blookup δs ts y) as [t|] eqn:E.
  - pose proof (blookup_Some_in _ _ _ _ E) as Hin.
    unfold find_opt. rewrite bdeletes_lookup_in; [|done]. simpl. unfold ext. rewrite E.
    apply eqv_refl.
  - assert (Hn : y ∉ binders_set δs) by (eapply blookup_None_notin; [|done]; lia).
    unfold find_opt at 1. rewrite bdeletes_lookup_notin; [|done].
    rewrite ext_notin; [by apply Hη|].
    unfold find_opt. destruct (m !! y) eqn:Ey; simpl; [by eapply Hm|done].
Qed.

Lemma validates_tsubst' G m η Δ :
  validates G η (tsubst_constraints m Δ) <-> validates G (fun y => η (find_opt m y)) Δ.
Proof.
  unfold validates, tsubst_constraints. split.
  - intros Hv a b Hab. apply (Hv (find_opt m a) (find_opt m b)). apply elem_of_map.
    exists (a, b). done.
  - intros Hv a b Hab. apply elem_of_map in Hab as ([a' b']&Heq&Hin). simpl in Heq.
    simplify_eq. by apply Hv.
Qed.

Lemma tsubst_R_mut :
  (forall ρ m G H η1 ξ1 η2 ξ2 a1 a2,
     (forall k y, m !! k = Some y -> y ∉ bv_typ ρ) ->
     (forall y, y ∈ fv_typ ρ -> eqv G (η1 (find_opt m y)) (η2 y)) ->
     EnvR G H ξ1 ξ2 (fvv_typ ρ) -> Forall2 (eqv G) a1 a2 ->
     R G H (tsubst_typ m ρ) η1 ξ1 a1 ρ η2 ξ2 a2) /\
  (forall σ m G H η1 ξ1 η2 ξ2,
     (forall k y, m !! k = Some y -> y ∉ bv_typat σ) ->
     (forall y, y ∈ fv_typat σ -> eqv G (η1 (find_opt m y)) (η2 y)) ->
     EnvR G H ξ1 ξ2 (fvv_typat σ) ->
     Rat G H (tsubst_typat m σ) η1 ξ1 σ η2 ξ2).
Proof.
  apply typ_typat_nind.
  - intros x m G H η1 ξ1 η2 ξ2 a1 a2 Hm Hη HE Ha. simpl.
    apply type_refl; [simpl; set_solver|done|done].
  - intros. apply Rbase.
  - intros σ δ IH m G H η1 ξ1 η2 ξ2 a1 a2 Hm Hη HE Ha. simpl in *.
    apply Rtypat; [apply Hη; set_solver|]. apply IH; [done|intros; apply Hη; set_solver|done].
  - intros b ρ IH m G H η1 ξ1 η2 ξ2 a1 a2 Hm Hη HE Ha. simpl in *.
    destruct Ha as [|t1 t2 a1 a2 Ht Ha]; [apply RlamN|].
    apply RlamL, RlamR. apply IH; [| |done|done].
    + intros k y Hk. apply bdelete_lookup_Some in Hk. specialize (Hm k y Hk). set_solver.
    + intros y Hy. destruct b as [|x]; simpl; [apply Hη; set_solver|].
      destruct (decide (y = x)) as [->|Hne].
      * assert (Hf : find_opt (delete x m) x = x).
        { unfold find_opt. by rewrite lookup_delete_eq. }
        rewrite Hf. rewrite !bool_decide_eq_true_2; done.
      * assert (Hf : find_opt (delete x m) y = find_opt m y).
        { unfold find_opt. by rewrite lookup_delete_ne. }
        assert (Hf2 : find_opt m y ≠ x).
        { unfold find_opt. destruct (m !! y) eqn:Ey; simpl; [|done].
          specialize (Hm y s Ey). set_solver. }
        rewrite Hf. rewrite (bool_decide_eq_false_2 (y = x)); [|done].
        rewrite (bool_decide_eq_false_2 (find_opt m y = x)); [|done].
        apply Hη. set_solver.
  - intros ρ δ IH m G H η1 ξ1 η2 ξ2 a1 a2 Hm Hη HE Ha. simpl in *.
    apply RappL, RappR. apply IH; [done|intros; apply Hη; set_solver|done|].
    constructor; [apply Hη; set_solver|done].
  - intros x k ρ IH m G H η1 ξ1 η2 ξ2 a1 a2 Hm Hη HE Ha. simpl in *.
    apply Rforall. intros c. apply IH; [done|done| |done]. by apply EnvR_ext.
  - intros x σ δ IH m G H η1 ξ1 η2 ξ2 a1 a2 Hm Hη HE Ha. simpl in *.
    apply Rrec; [apply Hη; set_solver|]. apply IH; [done|intros; apply Hη; set_solver|].
    by apply (EnvR_ext G H ξ1 ξ2 _ (BNamed x)).
  - intros ρ IH m G H η1 ξ1 η2 ξ2 Hm Hη HE. simpl in *. apply RAarr. apply IH; auto.
  - intros ρ1 ρ2 IH1 IH2 m G H η1 ξ1 η2 ξ2 Hm Hη HE. simpl in *. apply RAprod.
    + apply IH1; [intros k y Hk; specialize (Hm k y Hk); set_solver|intros; apply Hη; set_solver
                 |eapply EnvR_sub; [|done]; set_solver|constructor].
    + apply IH2; [intros k y Hk; specialize (Hm k y Hk); set_solver|intros; apply Hη; set_solver
                 |eapply EnvR_sub; [|done]; set_solver|constructor].
  - intros ρ1 ρ2 IH1 IH2 m G H η1 ξ1 η2 ξ2 Hm Hη HE. simpl in *. apply RAsum.
    + apply IH1; [intros k y Hk; specialize (Hm k y Hk); set_solver|intros; apply Hη; set_solver
                 |eapply EnvR_sub; [|done]; set_solver|constructor].
    + apply IH2; [intros k y Hk; specialize (Hm k y Hk); set_solver|intros; apply Hη; set_solver
                 |eapply EnvR_sub; [|done]; set_solver|constructor].
  - intros δs Δ δf ρs ρ HF IH m G H η1 ξ1 η2 ξ2 Hm Hη HE. simpl in *.
    assert (Hm' : forall k z, m !! k = Some z -> z ∉ binders_set δs).
    { intros k z Hk. specialize (Hm k z Hk). set_solver. }
    apply RAarrow; [done|by rewrite length_fmap| | |].
    + intros ts Hts. split.
      * intros G' HG'. rewrite validates_tsubst'. eapply validates_fv; [|done].
        intros y Hy. eapply (arrow_env _ _ _ _ _ _ (fv_constraints Δ)); [done|done| |done].
        intros; apply Hη; set_solver.
      * eapply (arrow_env _ _ _ _ _ _ {[δf]}); [done|done| |set_solver].
        intros; apply Hη; set_solver.
    + intros ts Hts i ρa ρb Ha Hb. rewrite list_lookup_fmap Hb in Ha. simpl in Ha.
      simplify_eq.
      eapply (Forall_lookup_1 _ _ _ _ HF Hb); [| | |constructor].
      * intros k z Hk. apply bdeletes_lookup_Some in Hk. specialize (Hm k z Hk).
        intros Hz. apply Hm. pose proof (union_list_fmap_lookup bv_typ ρs i ρb z Hb Hz). set_solver.
      * intros y Hy. eapply (arrow_env _ _ _ _ _ _ (fv_typ ρb)); [done|done| |done].
        intros z Hz Hz'. apply Hη.
        pose proof (union_list_fmap_lookup fv_typ ρs i ρb z Hb Hz). set_solver.
      * eapply EnvR_sub; [|done]. intros z Hz.
        pose proof (union_list_fmap_lookup fvv_typ ρs i ρb z Hb Hz). set_solver.
    + intros ts Hts. apply IH; [| |eapply EnvR_sub; [|done]; set_solver|constructor].
      * intros k z Hk. apply bdeletes_lookup_Some in Hk. specialize (Hm k z Hk). set_solver.
      * intros y Hy. eapply (arrow_env _ _ _ _ _ _ (fv_typ ρ)); [done|done| |done].
        intros; apply Hη; set_solver.
Qed.

Lemma SE_tsubst m ρ η ξ :
  (forall k y, m !! k = Some y -> y ∉ bv_typ ρ) ->
  SEG ∅ (tsubst_typ m ρ) η ξ ρ (fun y => η (find_opt m y)) ξ.
Proof.
  intros Hm. apply R_SE. intros G' a1 a2 _ Ha.
  apply tsubst_R_mut; [done|intros; apply eqv_refl|apply EnvR_refl|done].
Qed.

Lemma validates_tsubst G m η Δ :
  validates G η (tsubst_constraints m Δ) <-> validates G (fun y => η (find_opt m y)) Δ.
Proof. apply validates_tsubst'. Qed.

Section vsubst.
Variables (x : string) (ρ' : typ) (η0 : tenv) (ξ0 : senv).

Lemma vsubst_R_mut :
  (forall ρ G H η1 ξ1 η2 ξ2 a1 a2,
     fv_typ ρ' ## bv_typ ρ -> fvv_typ ρ' ## bvv_typ ρ ->
     (forall y, y ∈ fv_typ ρ -> eqv G (η1 y) (η2 y)) ->
     (forall y, y ∈ fv_typ ρ' -> eqv G (η1 y) (η0 y)) ->
     (forall z, z ∈ fvv_typ ρ' -> ξ1 z = ξ0 z) ->
     ξ2 x = Some (SC ρ' η0 ξ0) ->
     EnvR G H ξ1 ξ2 (fvv_typ ρ ∖ {[x]}) -> Forall2 (eqv G) a1 a2 ->
     R G H (vsubst_typ x ρ' ρ) η1 ξ1 a1 ρ η2 ξ2 a2) /\
  (forall σ G H η1 ξ1 η2 ξ2,
     fv_typ ρ' ## bv_typat σ -> fvv_typ ρ' ## bvv_typat σ ->
     (forall y, y ∈ fv_typat σ -> eqv G (η1 y) (η2 y)) ->
     (forall y, y ∈ fv_typ ρ' -> eqv G (η1 y) (η0 y)) ->
     (forall z, z ∈ fvv_typ ρ' -> ξ1 z = ξ0 z) ->
     ξ2 x = Some (SC ρ' η0 ξ0) ->
     EnvR G H ξ1 ξ2 (fvv_typat σ ∖ {[x]}) ->
     Rat G H (vsubst_typat x ρ' σ) η1 ξ1 σ η2 ξ2).
Proof.
  apply typ_typat_nind.
  - intros z G H η1 ξ1 η2 ξ2 a1 a2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE Ha. simpl.
    destruct (decide (x = z)) as [<-|Hne].
    + eapply RvarR; [exact Hx|]. simpl. apply type_refl; [done|by apply EnvR_eq|done].
    + apply type_refl; [simpl; set_solver| |done].
      eapply EnvR_sub; [|exact HE]. simpl. set_solver.
  - intros. apply Rbase.
  - intros σ δ IH G H η1 ξ1 η2 ξ2 a1 a2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE Ha. simpl in *.
    apply Rtypat; [apply Hη; set_solver|]. apply IH; auto. intros; apply Hη; set_solver.
  - intros b ρ IH G H η1 ξ1 η2 ξ2 a1 a2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE Ha. simpl in *.
    destruct Ha as [|t1 t2 a1 a2 Ht Ha]; [apply RlamN|].
    apply RlamL, RlamR. apply IH; [set_solver|done| | |done|done|done|done].
    + intros y Hy. destruct b as [|s]; simpl; [apply Hη; set_solver|].
      case_bool_decide; [done|]. apply Hη. set_solver.
    + intros y Hy. rewrite bins_notin; [auto|set_solver].
  - intros ρ δ IH G H η1 ξ1 η2 ξ2 a1 a2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE Ha. simpl in *.
    apply RappL, RappR. apply IH; auto; [intros; apply Hη; set_solver|].
    constructor; [apply Hη; set_solver|done].
  - intros b k ρ IH G H η1 ξ1 η2 ξ2 a1 a2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE Ha. simpl in *.
    destruct (decide (BNamed x = b)) as [<-|Hne].
    + apply type_refl; [done| |done]. eapply EnvR_sub; [|exact HE]. simpl. set_solver.
    + apply Rforall. intros c. apply IH; [set_solver|set_solver|done|done| | | |done].
      * intros z Hz. rewrite binsx_notin; [auto|set_solver].
      * rewrite binsx_notin; [done|]. destruct b; simpl; [set_solver|].
        intros ?%elem_of_singleton. subst. done.
      * apply EnvR_ext. eapply EnvR_sub; [|exact HE]. set_solver.
  - intros y σ δ IH G H η1 ξ1 η2 ξ2 a1 a2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE Ha. simpl in *.
    destruct (decide (BNamed x = BNamed y)) as [Heq|Hne].
    + injection Heq as <-.
      apply type_refl; [done| |done]. eapply EnvR_sub; [|exact HE]. simpl. set_solver.
    + apply Rrec; [apply Hη; set_solver|]. apply IH; [set_solver|set_solver| |done| | | ].
      * intros; apply Hη; set_solver.
      * intros z Hz. rewrite binsx_notin; [auto|set_solver].
      * rewrite binsx_notin; [done|]. simpl. intros ?%elem_of_singleton. subst. done.
      * apply (EnvR_ext G H ξ1 ξ2 _ (BNamed y)). eapply EnvR_sub; [|exact HE]. set_solver.
  - intros ρ IH G H η1 ξ1 η2 ξ2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE. simpl in *. apply RAarr.
    apply IH; auto.
  - intros ρ1 ρ2 IH1 IH2 G H η1 ξ1 η2 ξ2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE. simpl in *. apply RAprod.
    + apply IH1; auto; [set_solver|set_solver|intros; apply Hη; set_solver
                       |eapply EnvR_sub; [|done]; set_solver].
    + apply IH2; auto; [set_solver|set_solver|intros; apply Hη; set_solver
                       |eapply EnvR_sub; [|done]; set_solver].
  - intros ρ1 ρ2 IH1 IH2 G H η1 ξ1 η2 ξ2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE. simpl in *. apply RAsum.
    + apply IH1; auto; [set_solver|set_solver|intros; apply Hη; set_solver
                       |eapply EnvR_sub; [|done]; set_solver].
    + apply IH2; auto; [set_solver|set_solver|intros; apply Hη; set_solver
                       |eapply EnvR_sub; [|done]; set_solver].
  - intros δs Δ δf ρs ρ HF IH G H η1 ξ1 η2 ξ2 Hd1 Hd2 Hη Hη0 Hξ0 Hx HE. simpl in *.
    assert (Hη0' : forall ts y, y ∈ fv_typ ρ' -> eqv G (ext δs ts η1 y) (η0 y)).
    { intros ts y Hy. rewrite ext_notin; [auto|set_solver]. }
    apply RAarrow; [done|by rewrite length_fmap| | |].
    + intros ts Hts. split.
      * intros G' HG'. eapply validates_fv; [|done]. intros y Hy.
        eapply (ext_eqv _ _ _ _ _ (fv_constraints Δ)); [done| |done].
        intros; apply Hη; set_solver.
      * eapply (ext_eqv _ _ _ _ _ {[δf]}); [done| |set_solver].
        intros; apply Hη; set_solver.
    + intros ts Hts i ρa ρb Ha Hb. rewrite list_lookup_fmap Hb in Ha. simpl in Ha.
      simplify_eq.
      eapply (Forall_lookup_1 _ _ _ _ HF Hb); [| | | |done|done| |constructor].
      * intros z Hz1 Hz2. pose proof (union_list_fmap_lookup bv_typ ρs i ρb z Hb Hz2). set_solver.
      * intros z Hz1 Hz2. pose proof (union_list_fmap_lookup bvv_typ ρs i ρb z Hb Hz2). set_solver.
      * intros y Hy. eapply (ext_eqv _ _ _ _ _ (fv_typ ρb)); [done| |done].
        intros z Hz Hz'. apply Hη.
        pose proof (union_list_fmap_lookup fv_typ ρs i ρb z Hb Hz). set_solver.
      * auto.
      * eapply EnvR_sub; [|done]. intros z Hz.
        pose proof (union_list_fmap_lookup fvv_typ ρs i ρb z Hb). set_solver.
    + intros ts Hts. apply IH; [set_solver|set_solver| |auto|done|done| |constructor].
      * intros y Hy. eapply (ext_eqv _ _ _ _ _ (fv_typ ρ)); [done| |done].
        intros; apply Hη; set_solver.
      * eapply EnvR_sub; [|done]. set_solver.
Qed.
End vsubst.

Lemma SE_vsubst x ρ' ρ η ξ :
  fv_typ ρ' ## bv_typ ρ -> fvv_typ ρ' ## bvv_typ ρ ->
  SEG ∅ (vsubst_typ x ρ' ρ) η ξ ρ η (binsx (BNamed x) (SC ρ' η ξ) ξ).
Proof.
  intros Hd1 Hd2. apply R_SE. intros G' a1 a2 _ Ha.
  apply (vsubst_R_mut x ρ' η ξ); try done; [intros; apply eqv_refl|intros; apply eqv_refl| |].
  - simpl. by rewrite bool_decide_eq_true_2.
  - apply EnvR_eq. intros z Hz. simpl. rewrite bool_decide_eq_false_2; [done|set_solver].
Qed.

Lemma SE_vsubst_typat x ρ' σ δ η ξ :
  fv_typ ρ' ## bv_typat σ -> fvv_typ ρ' ## bvv_typat σ ->
  SEG ∅ (TTypat (vsubst_typat x ρ' σ) δ) η ξ (TTypat σ δ) η (binsx (BNamed x) (SC ρ' η ξ) ξ).
Proof.
  intros Hd1 Hd2. apply R_SE. intros G' a1 a2 _ Ha.
  apply Rtypat; [apply eqv_refl|].
  apply (vsubst_R_mut x ρ' η ξ); try done; [intros; apply eqv_refl|intros; apply eqv_refl| |].
  - simpl. by rewrite bool_decide_eq_true_2.
  - apply EnvR_eq. intros z Hz. simpl. rewrite bool_decide_eq_false_2; [done|set_solver].
Qed.
(* ---------------- level-indexed semantic equivalence ---------------- *)

Lemma VI_var_inv P b x η ξ a W v :
  VI P b (TVar x) η ξ a W v -> exists c, ξ x = Some c /\ VI P b (cty c) (ceta c) (cxi c) a W v.
Proof. inversion 1; subst; eauto. Qed.
Lemma VI_lam_inv P b x ρ η ξ a W v :
  VI P b (TLam x ρ) η ξ a W v -> exists t a', a = t :: a' /\ VI P b ρ (bins x t η) ξ a' W v.
Proof. inversion 1; subst; eauto. Qed.
Lemma VI_app_inv P b ρ δ η ξ a W v :
  VI P b (TApp ρ δ) η ξ a W v -> VI P b ρ η ξ (η δ :: a) W v.
Proof. inversion 1; subst; done. Qed.
Lemma VI_forall_inv P b x k ρ η ξ a W v :
  VI P b (TForall x k ρ) η ξ a W v -> forall c, VI P b ρ η (binsx x c ξ) a W v.
Proof. inversion 1; subst; done. Qed.
Lemma VI_rec_inv P b x σ δ η ξ a W v :
  VI P b (TRec x σ δ) η ξ a W v -> exists v', v = VFold v' /\
    VI P b (TTypat σ δ) η (binsx (BNamed x) (SC (TRec x σ δ) η ξ) ξ) a W v'.
Proof. inversion 1; subst; eauto. Qed.
Lemma VI_typat_inv P b σ δ η ξ a W v :
  VI P b (TTypat σ δ) η ξ a W v -> exists l tl i, v = VLoc l /\ wM W !! l = Some (tl, i) /\
    reach (wG W) tl (η δ) /\ reach (wG W) (η δ) b /\ LV P b (TTypat σ δ) η ξ a W (VLoc l) /\
    guarded P σ η ξ W l tl i (η δ).
Proof. inversion 1; subst; eauto 10. Qed.
Lemma VI_base_inv P b τ η ξ a W v η' ξ' a' :
  VI P b (TBase τ) η ξ a W v -> VI P b (TBase τ) η' ξ' a' W v.
Proof. inversion 1; subst; constructor. Qed.

Lemma Vn_app_iff n b ρ δ η ξ a W v :
  Vn n b (TApp ρ δ) η ξ a W v <-> Vn n b ρ η ξ (η δ :: a) W v.
Proof. split; [apply VI_app_inv|apply VIapp]. Qed.
Lemma Vn_lam_iff n b x ρ η ξ t a W v :
  Vn n b (TLam x ρ) η ξ (t :: a) W v <-> Vn n b ρ (bins x t η) ξ a W v.
Proof.
  split; [|apply VIlam]. intros (t'&a'&?&?)%VI_lam_inv. by simplify_eq.
Qed.
Lemma Vn_lam_nil n b x ρ η ξ W v : ~ Vn n b (TLam x ρ) η ξ [] W v.
Proof. intros (t'&a'&?&?)%VI_lam_inv. done. Qed.
Lemma Vn_forall_iff n b x k ρ η ξ a W v :
  Vn n b (TForall x k ρ) η ξ a W v <-> forall c, Vn n b ρ η (binsx x c ξ) a W v.
Proof. split; [apply VI_forall_inv|apply VIforall]. Qed.
Lemma Vn_rec_iff n b x σ δ η ξ a W v :
  Vn n b (TRec x σ δ) η ξ a W v <-> exists v', v = VFold v' /\
    Vn n b (TTypat σ δ) η (binsx (BNamed x) (SC (TRec x σ δ) η ξ) ξ) a W v'.
Proof. split; [apply VI_rec_inv|]. intros (v'&->&?). by apply VIrec. Qed.

Definition CE n G d1 d2 := forall m, m < n -> forall W hb b1 b2 v, G ⊆ wG W ->
  Forall2 (eqv (wG W)) b1 b2 ->
  (Vn m hb (cty d1) (ceta d1) (cxi d1) b1 W v <-> Vn m hb (cty d2) (ceta d2) (cxi d2) b2 W v).
Definition ES n G (ξ1 ξ2 : senv) := forall z, (ξ1 z = None /\ ξ2 z = None) \/
  exists d1 d2, ξ1 z = Some d1 /\ ξ2 z = Some d2 /\ CE n G d1 d2.
Notation TE n ρ1 ρ2 := (forall G η1 ξ1 η2 ξ2 W hb a1 a2 v,
  (forall y, eqv G (η1 y) (η2 y)) -> ES (S n) G ξ1 ξ2 -> G ⊆ wG W ->
  Forall2 (eqv (wG W)) a1 a2 ->
  (Vn n hb ρ1 η1 ξ1 a1 W v <-> Vn n hb ρ2 η2 ξ2 a2 W v)).
Notation TEimp n ρ1 ρ2 := (forall G η1 ξ1 η2 ξ2 W hb a1 a2 v,
  (forall y, eqv G (η1 y) (η2 y)) -> ES (S n) G ξ1 ξ2 -> G ⊆ wG W ->
  Forall2 (eqv (wG W)) a1 a2 ->
  Vn n hb ρ1 η1 ξ1 a1 W v -> Vn n hb ρ2 η2 ξ2 a2 W v).
Notation TAE n σ1 σ2 := (forall G η1 ξ1 η2 ξ2 δ W hb a1 a2 v,
  (forall y, eqv G (η1 y) (η2 y)) -> ES n G ξ1 ξ2 -> G ⊆ wG W ->
  (Vn n hb (TTypat σ1 δ) η1 ξ1 a1 W v <-> Vn n hb (TTypat σ2 δ) η2 ξ2 a2 W v)).
Definition TLE ρs1 ρs2 := length ρs1 = length ρs2 /\
  forall i ρa ρb, ρs1 !! i = Some ρa -> ρs2 !! i = Some ρb -> forall n, TE n ρa ρb.

Lemma SEG_clo_refl G d : SEG G (cty d) (ceta d) (cxi d) (cty d) (ceta d) (cxi d).
Proof. apply R_SE. intros. by apply clo_refl. Qed.

Lemma CE_refl n G d : CE n G d d.
Proof. intros m _ W hb b1 b2 v HG Hb. by apply (SEG_clo_refl G d m W hb b1 b2 v HG Hb). Qed.
Lemma CE_sym n G d1 d2 : CE n G d1 d2 -> CE n G d2 d1.
Proof. intros HC m Hm W hb b1 b2 v HG Hb. symmetry. apply HC; [done|done|by apply Forall2_eqv_sym]. Qed.
Lemma CE_le m n G d1 d2 : m <= n -> CE n G d1 d2 -> CE m G d1 d2.
Proof. intros Hmn HC k Hk. apply HC. lia. Qed.
Lemma CE_mono n G G' d1 d2 : G ⊆ G' -> CE n G d1 d2 -> CE n G' d1 d2.
Proof. intros HG HC k Hk W hb b1 b2 v HW. apply HC; [done|set_solver]. Qed.

Lemma ES_refl n G ξ : ES n G ξ ξ.
Proof.
  intros z. destruct (ξ z) as [d|]; [right; exists d, d; split_and!; [done|done|apply CE_refl]|by left].
Qed.
Lemma ES_sym n G ξ1 ξ2 : ES n G ξ1 ξ2 -> ES n G ξ2 ξ1.
Proof.
  intros HE z. destruct (HE z) as [[??]|(d1&d2&?&?&?)]; [by left|right].
  exists d2, d1. split_and!; [done|done|by apply CE_sym].
Qed.
Lemma ES_le m n G ξ1 ξ2 : m <= n -> ES n G ξ1 ξ2 -> ES m G ξ1 ξ2.
Proof.
  intros Hmn HE z. destruct (HE z) as [[??]|(d1&d2&?&?&?)]; [by left|right].
  exists d1, d2. split_and!; [done|done|by eapply CE_le].
Qed.
Lemma ES_mono n G G' ξ1 ξ2 : G ⊆ G' -> ES n G ξ1 ξ2 -> ES n G' ξ1 ξ2.
Proof.
  intros HG HE z. destruct (HE z) as [[??]|(d1&d2&?&?&?)]; [by left|right].
  exists d1, d2. split_and!; [done|done|by eapply CE_mono].
Qed.
Lemma ES_binsx n G ξ1 ξ2 b c1 c2 :
  ES n G ξ1 ξ2 -> CE n G c1 c2 -> ES n G (binsx b c1 ξ1) (binsx b c2 ξ2).
Proof.
  intros HE HC z. destruct b as [|x]; simpl; [apply HE|].
  case_bool_decide; [|apply HE]. right. exists c1, c2. done.
Qed.

Lemma eqv_all_sym G (η1 η2 : tenv) :
  (forall y, eqv G (η1 y) (η2 y)) -> forall y, eqv G (η2 y) (η1 y).
Proof. intros H y. by apply eqv_sym. Qed.
Lemma eqv_all_mono G G' (η1 η2 : tenv) :
  G ⊆ G' -> (forall y, eqv G (η1 y) (η2 y)) -> forall y, eqv G' (η1 y) (η2 y).
Proof. intros HG H y. eapply eqv_mono; eauto. Qed.
Lemma eqv_bins G b t1 t2 (η1 η2 : tenv) :
  eqv G t1 t2 -> (forall y, eqv G (η1 y) (η2 y)) -> forall y, eqv G (bins b t1 η1 y) (bins b t2 η2 y).
Proof. intros Ht Hη y. destruct b; simpl; [done|]. by case_bool_decide. Qed.

Lemma TE_of_imps n ρ1 ρ2 : TEimp n ρ1 ρ2 -> TEimp n ρ2 ρ1 -> TE n ρ1 ρ2.
Proof.
  intros H12 H21 G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha. split; [intros Hv; by eapply H12|].
  intros Hv. eapply (H21 G); [by apply eqv_all_sym|by apply ES_sym|done|by apply Forall2_eqv_sym|exact Hv].
Qed.
Lemma TE_sym n ρ1 ρ2 : TE n ρ1 ρ2 -> TE n ρ2 ρ1.
Proof.
  intros HT G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha. symmetry.
  eapply HT; [by apply eqv_all_sym|by apply ES_sym|done|by apply Forall2_eqv_sym].
Qed.
Lemma TE_trans n ρ1 ρ2 ρ3 : TE n ρ1 ρ2 -> TE n ρ2 ρ3 -> TE n ρ1 ρ3.
Proof.
  intros H12 H23 G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha. etrans; [by eapply H12|].
  apply (H23 G); [intros; apply eqv_refl|apply ES_refl|done|apply Forall2_eqv_refl].
Qed.
Lemma TAE_sym n σ1 σ2 : TAE n σ1 σ2 -> TAE n σ2 σ1.
Proof.
  intros HT G η1 ξ1 η2 ξ2 δ W hb a1 a2 v Hη HE HG. symmetry.
  eapply HT; [by apply eqv_all_sym|by apply ES_sym|done].
Qed.
Lemma TAE_trans n σ1 σ2 σ3 : TAE n σ1 σ2 -> TAE n σ2 σ3 -> TAE n σ1 σ3.
Proof.
  intros H12 H23 G η1 ξ1 η2 ξ2 δ W hb a1 a2 v Hη HE HG. etrans; [by apply (H12 G _ _ η2 ξ2 _ _ _ _ a2)|].
  apply (H23 G); [intros; apply eqv_refl|apply ES_refl|done].
Qed.

Lemma VEQ_of_TE n G ρ1 η1 ξ1 ρ2 η2 ξ2 :
  (forall m, TE m ρ1 ρ2) -> (forall y, eqv G (η1 y) (η2 y)) -> ES n G ξ1 ξ2 ->
  VEQ n G ρ1 η1 ξ1 ρ2 η2 ξ2.
Proof.
  intros HT Hη HE m Hm W hb v HG. eapply HT; [done|eapply ES_le; [|done]; lia|done|constructor].
Qed.

(* congruences *)
Lemma TE_var n x : TE n (TVar x) (TVar x).
Proof.
  apply TE_of_imps; intros G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha (c&Hc&Hv)%VI_var_inv.
  all: destruct (HE x) as [[E1 E2]|(d1&d2&E1&E2&HC)]; [congruence|].
  all: assert (d1 = c) as -> by congruence.
  all: eapply VIvar; [exact E2|].
  all: apply (proj1 (HC n ltac:(lia) W hb a1 a2 v HG Ha)); exact Hv.
Qed.

Lemma TE_base n b : TE n (TBase b) (TBase b).
Proof. apply TE_of_imps; intros ??????????????; apply VI_base_inv. Qed.

Lemma TE_typat n σ1 σ2 δ : TAE n σ1 σ2 -> TE n (TTypat σ1 δ) (TTypat σ2 δ).
Proof.
  intros HT G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha. eapply HT; [done|eapply ES_le; [|done]; lia|done].
Qed.

Lemma TEimp_lam n x ρ1 ρ2 : TE n ρ1 ρ2 -> TEimp n (TLam x ρ1) (TLam x ρ2).
Proof.
  intros HT G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha (t1&a1'&->&Hv)%VI_lam_inv.
  inversion Ha as [|? t2 ? a2' Ht Ha']; subst. apply VIlam.
  eapply (HT (wG W)); [|by eapply ES_mono|done|done|exact Hv].
  apply eqv_bins; [done|by eapply eqv_all_mono].
Qed.
Lemma TE_lam n x ρ1 ρ2 : TE n ρ1 ρ2 -> TE n (TLam x ρ1) (TLam x ρ2).
Proof.
  intros HT. apply TE_of_imps; [exact (TEimp_lam _ _ _ _ HT)|exact (TEimp_lam _ _ _ _ (TE_sym _ _ _ HT))].
Qed.

Lemma TEimp_app n ρ1 ρ2 δ : TE n ρ1 ρ2 -> TEimp n (TApp ρ1 δ) (TApp ρ2 δ).
Proof.
  intros HT G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha Hv%VI_app_inv. apply VIapp.
  eapply HT; [done|done|done| |exact Hv]. constructor; [|done]. eapply eqv_mono; eauto.
Qed.
Lemma TE_app n ρ1 ρ2 δ : TE n ρ1 ρ2 -> TE n (TApp ρ1 δ) (TApp ρ2 δ).
Proof.
  intros HT. apply TE_of_imps; [exact (TEimp_app _ _ _ _ HT)|exact (TEimp_app _ _ _ _ (TE_sym _ _ _ HT))].
Qed.

Lemma TEimp_forall n x k1 k2 ρ1 ρ2 : TE n ρ1 ρ2 -> TEimp n (TForall x k1 ρ1) (TForall x k2 ρ2).
Proof.
  intros HT G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha Hv. apply VIforall. intros c.
  eapply HT; [done| |done|done|by eapply VI_forall_inv].
  apply ES_binsx; [done|apply CE_refl].
Qed.
Lemma TE_forall n x k1 k2 ρ1 ρ2 : TE n ρ1 ρ2 -> TE n (TForall x k1 ρ1) (TForall x k2 ρ2).
Proof.
  intros HT. apply TE_of_imps;
    [exact (TEimp_forall _ _ _ _ _ _ HT)|exact (TEimp_forall _ _ _ _ _ _ (TE_sym _ _ _ HT))].
Qed.

Lemma TEimp_rec n x σ1 σ2 δ :
  (forall m, m < n -> TE m (TRec x σ1 δ) (TRec x σ2 δ)) -> TAE n σ1 σ2 ->
  TEimp n (TRec x σ1 δ) (TRec x σ2 δ).
Proof.
  intros IH HT G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha (v'&->&Hv)%VI_rec_inv. apply VIrec.
  eapply HT; [done| |done|exact Hv]. apply ES_binsx; [eapply ES_le; [|done]; lia|].
  intros m Hm W' hb' b1 b2 v'' HG' Hb. eapply IH; [done|done|eapply ES_le; [|done]; lia|done|done].
Qed.
Lemma TE_rec x σ1 σ2 δ : (forall n, TAE n σ1 σ2) -> forall n, TE n (TRec x σ1 δ) (TRec x σ2 δ).
Proof.
  intros HT n. induction n as [n IH] using lt_wf_ind. apply TE_of_imps.
  - exact (TEimp_rec n x σ1 σ2 δ IH (HT n)).
  - exact (TEimp_rec n x σ2 σ1 δ (fun m Hm => TE_sym _ _ _ (IH m Hm)) (TAE_sym _ _ _ (HT n))).
Qed.

Lemma TAE_gen σ1 σ2 :
  (forall n G η1 ξ1 η2 ξ2, (forall y, eqv G (η1 y) (η2 y)) -> ES n G ξ1 ξ2 ->
     GEQ n G σ1 η1 ξ1 σ2 η2 ξ2) ->
  forall n, TAE n σ1 σ2.
  intros HGQ n. induction n as [|n IH].
  - intros G η1 ξ1 η2 ξ2 δ W hb a1 a2 v Hη HE HG.
    split; intros (l&tl&i&->&HM&Hr&Hb&HL&Hg)%VI_typat_inv; (eapply VItypat; [done| | |done|]).
    + eapply reach_trans; [done|]. eapply reach_mono; [done|]. apply (proj1 (Hη δ)).
    + eapply reach_trans; [|done]. eapply reach_mono; [done|]. apply (proj2 (Hη δ)).
    + eapply guarded_GEQ; [by apply HGQ|done|eapply eqv_mono; [done|apply Hη]|done].
    + eapply reach_trans; [done|]. eapply reach_mono; [done|]. apply (proj2 (Hη δ)).
    + eapply reach_trans; [|done]. eapply reach_mono; [done|]. apply (proj1 (Hη δ)).
    + eapply guarded_GEQ; [apply GEQ_sym; by apply HGQ|done|eapply eqv_mono; [done|apply eqv_sym, Hη]|done].
  - intros G η1 ξ1 η2 ξ2 δ W hb a1 a2 v Hη HE HG.
    split; intros (l&tl&i&->&HM&Hr&Hb&HL&Hg)%VI_typat_inv; (eapply VItypat; [done| | | |]).
    + eapply reach_trans; [done|]. eapply reach_mono; [done|]. apply (proj1 (Hη δ)).
    + eapply reach_trans; [|done]. eapply reach_mono; [done|]. apply (proj2 (Hη δ)).
    + rewrite lvlb_S /=. eapply IH; [done|eapply ES_le; [|done]; lia|done|exact HL].
    + eapply guarded_GEQ; [by apply HGQ|done|eapply eqv_mono; [done|apply Hη]|done].
    + eapply reach_trans; [done|]. eapply reach_mono; [done|]. apply (proj2 (Hη δ)).
    + eapply reach_trans; [|done]. eapply reach_mono; [done|]. apply (proj1 (Hη δ)).
    + rewrite lvlb_S /=. eapply IH; [done|eapply ES_le; [|done]; lia|done|exact HL].
    + eapply guarded_GEQ; [apply GEQ_sym; by apply HGQ|done|eapply eqv_mono; [done|apply eqv_sym, Hη]|done].
Qed.

Lemma TAE_array ρ1 ρ2 : (forall m, TE m ρ1 ρ2) -> forall n, TAE n (TArray ρ1) (TArray ρ2).
Proof. intros HT. apply TAE_gen. intros. simpl. by apply VEQ_of_TE. Qed.
Lemma TAE_prod ρ1 ρ1' ρ2 ρ2' : (forall m, TE m ρ1 ρ2) -> (forall m, TE m ρ1' ρ2') ->
  forall n, TAE n (TProd ρ1 ρ1') (TProd ρ2 ρ2').
Proof. intros HT HT'. apply TAE_gen. intros. simpl. split; by apply VEQ_of_TE. Qed.
Lemma TAE_sum ρ1 ρ1' ρ2 ρ2' : (forall m, TE m ρ1 ρ2) -> (forall m, TE m ρ1' ρ2') ->
  forall n, TAE n (TSum ρ1 ρ1') (TSum ρ2 ρ2').
Proof. intros HT HT'. apply TAE_gen. intros. simpl. split; by apply VEQ_of_TE. Qed.
Lemma TAE_arrow δs Δ δf ρs1 ρ1 ρs2 ρ2 : TLE ρs1 ρs2 -> (forall m, TE m ρ1 ρ2) ->
  forall n, TAE n (TArrow δs Δ δf ρs1 ρ1) (TArrow δs Δ δf ρs2 ρ2).
Proof.
  intros [Hl HL] HT. apply TAE_gen. intros n G η1 ξ1 η2 ξ2 Hη HE. simpl.
  split; [done|]. split; [done|]. split; [|split].
  - intros ts _. split.
    + intros G' HG'. apply validates_all with G; [|done]. intros y. by apply ext_eqv_all.
    + by apply ext_eqv_all.
  - intros ts _ i ρa ρb Ha Hb. apply VEQ_of_TE; [by eapply HL|intros; by apply ext_eqv_all|done].
  - intros ts _. apply VEQ_of_TE; [done|intros; by apply ext_eqv_all|done].
Qed.

Lemma TLE_nil : TLE [] [].
Proof. split; [done|]. intros i ρa ρb Ha. done. Qed.
Lemma TLE_cons ρ ρ' ρs ρs' : (forall n, TE n ρ ρ') -> TLE ρs ρs' -> TLE (ρ :: ρs) (ρ' :: ρs').
Proof.
  intros HT [Hl HL]. split; [simpl; lia|]. intros [|i] ρa ρb Ha Hb; simpl in *.
  - simplify_eq. done.
  - by eapply HL.
Qed.

Lemma TE_refl_mut : (forall ρ n, TE n ρ ρ) /\ (forall σ n, TAE n σ σ).
Proof.
  apply typ_typat_nind.
  - intros x n. exact (TE_var n x).
  - intros b n. exact (TE_base n b).
  - intros σ δ IH n. exact (TE_typat n σ σ δ (IH n)).
  - intros x ρ IH n. exact (TE_lam n x ρ ρ (IH n)).
  - intros ρ δ IH n. exact (TE_app n ρ ρ δ (IH n)).
  - intros x k ρ IH n. exact (TE_forall n x k k ρ ρ (IH n)).
  - intros x σ δ IH n. exact (TE_rec x σ σ δ IH n).
  - intros ρ IH n. exact (TAE_array ρ ρ IH n).
  - intros ρ1 ρ2 IH1 IH2 n. exact (TAE_prod ρ1 ρ2 ρ1 ρ2 IH1 IH2 n).
  - intros ρ1 ρ2 IH1 IH2 n. exact (TAE_sum ρ1 ρ2 ρ1 ρ2 IH1 IH2 n).
  - intros δs Δ δf ρs ρ HF IH n.
    assert (HL : TLE ρs ρs).
    { split; [done|]. intros i ρa ρb Ha Hb. rewrite Ha in Hb. simplify_eq.
      exact (Forall_lookup_1 _ _ _ _ HF Ha). }
    exact (TAE_arrow δs Δ δf ρs ρ ρs ρ HL IH n).
Qed.
Lemma TE_refl n ρ : TE n ρ ρ.
Proof. apply TE_refl_mut. Qed.

(* special cases *)
Lemma SEG0_iff ρ1 η1 ξ1 ρ2 η2 ξ2 n W hb b v :
  SEG ∅ ρ1 η1 ξ1 ρ2 η2 ξ2 -> (Vn n hb ρ1 η1 ξ1 b W v <-> Vn n hb ρ2 η2 ξ2 b W v).
Proof. intros HS. apply (HS n W hb b b v); [set_solver|apply Forall2_eqv_refl]. Qed.

Lemma SE_envswap G ρ η ξ1 ξ2 :
  (forall z, z ∈ fvv_typ ρ -> (ξ1 z = None /\ ξ2 z = None) \/
     exists d1 d2, ξ1 z = Some d1 /\ ξ2 z = Some d2 /\
       SEG G (cty d1) (ceta d1) (cxi d1) (cty d2) (ceta d2) (cxi d2)) ->
  SEG G ρ η ξ1 ρ η ξ2.
Proof.
  intros HE. apply R_SE. intros G' a1 a2 HG Ha. apply type_refl; [intros; apply eqv_refl| |done].
  intros z Hz. destruct (HE z Hz) as [?|(d1&d2&?&?&HS)]; [by left|right].
  exists d1, d2. split; [done|]. split; [done|]. right. intros b1 b2 Hb.
  apply Rsem; [|done]. by eapply SEG_mono.
Qed.

Lemma SEG_var_clo G y η ξ c : ξ y = Some c -> SEG G (cty c) (ceta c) (cxi c) (TVar y) η ξ.
Proof.
  intros Hy n W hb b1 b2 v HG Hb. etrans; [apply (SEG_clo_refl G c n W hb b1 b2 v HG Hb)|].
  split; [intros Hv; by eapply VIvar|].
  intros (c'&Hc'&Hv)%VI_var_inv. rewrite Hy in Hc'. simplify_eq. done.
Qed.

Lemma binsx_named x c ξ z : binsx (BNamed x) c ξ z = if bool_decide (z = x) then Some c else ξ z.
Proof. reflexivity. Qed.

Lemma SE_rename_gen x y ρ η ξ c :
  y ∉ fvv_typ ρ ->
  SEG ∅ ρ η (binsx (BNamed x) c ξ) ρ η
    (binsx (BNamed x) (SC (TVar y) η (binsx (BNamed y) c ξ)) (binsx (BNamed y) c ξ)).
Proof.
  intros Hy. apply SE_envswap. intros z Hz. rewrite !binsx_named.
  destruct (decide (z = x)) as [->|Hne].
  - rewrite !bool_decide_eq_true_2 //. right.
    eexists _, _. split; [done|]. split; [done|].
    simpl. apply SEG_var_clo. simpl. by rewrite bool_decide_eq_true_2.
  - assert (z ≠ y) by set_solver.
    rewrite !bool_decide_eq_false_2 //.
    destruct (ξ z) as [d|]; [right; exists d, d; split_and!; [done|done|apply SEG_clo_refl]|by left].
Qed.

Lemma SE_rename x y ρ' η ξ c :
  y ∉ bvv_typ ρ' ∪ fvv_typ ρ' ->
  SEG ∅ ρ' η (binsx (BNamed x) c ξ) (vsubst_typ x (TVar y) ρ') η (binsx (BNamed y) c ξ).
Proof.
  intros Hy. eapply SEG_trans; [|apply SEG_sym, SE_vsubst; simpl; set_solver].
  apply SE_rename_gen. set_solver.
Qed.

Lemma SE_rename_typat x y σ' δ η ξ c :
  y ∉ bvv_typat σ' ∪ fvv_typat σ' ->
  SEG ∅ (TTypat σ' δ) η (binsx (BNamed x) c ξ)
        (TTypat (vsubst_typat x (TVar y) σ') δ) η (binsx (BNamed y) c ξ).
Proof.
  intros Hy. eapply SEG_trans; [|apply SEG_sym, SE_vsubst_typat; simpl; set_solver].
  apply SE_rename_gen. simpl. set_solver.
Qed.

Lemma TE_beta_redex ρ ρ' δ δ' :
  δ ∉ bv_typ ρ' -> (forall n, TE n ρ (TLam (BNamed δ') ρ')) ->
  forall n, TE n (TApp ρ δ) (tsubst_typ {[δ' := δ]} ρ').
Proof.
  intros Hδ IH n G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha.
  assert (Henv : forall y, bins (BNamed δ') (η2 δ) η2 y = η2 (find_opt {[δ' := δ]} y)).
  { intros y. simpl. unfold find_opt. destruct (decide (y = δ')) as [->|Hne].
    - rewrite bool_decide_eq_true_2 // lookup_singleton_eq //.
    - rewrite bool_decide_eq_false_2 //.
      assert ({[δ' := δ]} !! y = None) as -> by (apply lookup_singleton_ne; congruence). done. }
  etrans; [apply Vn_app_iff|].
  etrans; [apply (IH n G η1 ξ1 η2 ξ2 W hb (η1 δ :: a1) (η2 δ :: a2) v);
           [done|done|done|constructor; [eapply eqv_mono; [exact HG|apply Hη]|done]]|].
  etrans; [apply Vn_lam_iff|].
  etrans; [apply SEG0_iff, (SE_fv ∅ ρ' _ ξ2 (fun y => η2 (find_opt {[δ' := δ]} y)) ξ2);
           [intros y _; rewrite Henv; apply eqv_refl|done]|].
  symmetry. apply SEG0_iff, SE_tsubst.
  intros k y Hk. apply lookup_singleton_Some in Hk as [_ <-]. done.
Qed.

Lemma TE_alpha_forall x y k ρ ρ' :
  (forall n, TE n ρ ρ') -> y ∉ bvv_typ ρ' ∪ fvv_typ ρ' ->
  forall n, TE n (TForall (BNamed x) k ρ) (TForall (BNamed y) k (vsubst_typ x (TVar y) ρ')).
Proof.
  intros IH Hy n G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha.
  etrans; [apply Vn_forall_iff|]. etrans; [|symmetry; apply Vn_forall_iff].
  split; intros Hv c.
  all: assert (HEc : ES (S n) G (binsx (BNamed x) c ξ1) (binsx (BNamed x) c ξ2))
         by (apply ES_binsx; [done|apply CE_refl]).
  all: pose proof (SEG0_iff _ _ _ _ _ _ n W hb a2 v (SE_rename x y ρ' η2 ξ2 c Hy)) as HR.
  - apply HR. apply (proj1 (IH n G η1 _ η2 _ W hb a1 a2 v Hη HEc HG Ha)). apply Hv.
  - apply (proj2 (IH n G η1 _ η2 _ W hb a1 a2 v Hη HEc HG Ha)). apply HR. apply Hv.
Qed.

Lemma TE_alpha_rec x y σ σ' δ :
  (forall n, TAE n σ σ') -> y ∉ bvv_typat σ' ∪ fvv_typat σ' ->
  forall n, TE n (TRec x σ δ) (TRec y (vsubst_typat x (TVar y) σ') δ).
Proof.
  intros HT Hy n. induction n as [n IH] using lt_wf_ind.
  intros G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha.
  assert (HC : CE n G (SC (TRec x σ δ) η1 ξ1) (SC (TRec y (vsubst_typat x (TVar y) σ') δ) η2 ξ2)).
  { intros m Hm W' hb' b1 b2 v' HG' Hb. simpl.
    apply (IH m Hm G η1 ξ1 η2 ξ2 W' hb' b1 b2 v' Hη (ES_le (S m) (S n) G ξ1 ξ2 ltac:(lia) HE) HG' Hb). }
  assert (HE' : ES n G (binsx (BNamed x) (SC (TRec x σ δ) η1 ξ1) ξ1)
                       (binsx (BNamed x) (SC (TRec y (vsubst_typat x (TVar y) σ') δ) η2 ξ2) ξ2)).
  { apply ES_binsx; [eapply ES_le; [|done]; lia|done]. }
  etrans; [apply Vn_rec_iff|]. etrans; [|symmetry; apply Vn_rec_iff].
  split; intros (v'&->&Hv); exists v'; (split; [done|]).
  all: pose proof (SEG0_iff _ _ _ _ _ _ n W hb a2 v'
         (SE_rename_typat x y σ' δ η2 ξ2 (SC (TRec y (vsubst_typat x (TVar y) σ') δ) η2 ξ2) Hy)) as HR.
  - apply HR. apply (proj1 (HT n G η1 _ η2 _ δ W hb a1 a2 v' Hη HE' HG)). exact Hv.
  - apply (proj2 (HT n G η1 _ η2 _ δ W hb a1 a2 v' Hη HE' HG)). apply HR. exact Hv.
Qed.

Lemma TE_alphat_lam x y ρ ρ' :
  (forall n, TE n ρ ρ') -> y ∉ bv_typ ρ' ∪ fv_typ ρ' ->
  forall n, TE n (TLam (BNamed x) ρ) (TLam (BNamed y) (tsubst_typ {[x := y]} ρ')).
Proof.
  intros IH Hy n G η1 ξ1 η2 ξ2 W hb a1 a2 v Hη HE HG Ha.
  destruct Ha as [|t1 t2 a1 a2 Ht Ha].
  { split; intros Hv; by apply Vn_lam_nil in Hv. }
  etrans; [apply Vn_lam_iff|]. etrans; [|symmetry; apply Vn_lam_iff].
  etrans; [apply (IH n (wG W) _ ξ1 (bins (BNamed x) t2 η2) ξ2 W hb a1 a2 v);
           [apply eqv_bins; [done|by eapply eqv_all_mono]|by eapply ES_mono|done|done]|].
  assert (Henv : forall z, z ∈ fv_typ ρ' ->
            bins (BNamed x) t2 η2 z = bins (BNamed y) t2 η2 (find_opt {[x := y]} z)).
  { intros z Hz. simpl. unfold find_opt. destruct (decide (z = x)) as [->|Hne].
    - rewrite lookup_singleton_eq /=. rewrite !bool_decide_eq_true_2 //.
    - assert ({[x := y]} !! z = None) as -> by (apply lookup_singleton_ne; congruence). simpl.
      assert (z ≠ y) by set_solver.
      rewrite !bool_decide_eq_false_2 //. }
  etrans; [apply SEG0_iff,
             (SE_fv ∅ ρ' _ ξ2 (fun z => bins (BNamed y) t2 η2 (find_opt {[x := y]} z)) ξ2);
           [intros z Hz; rewrite Henv //; apply eqv_refl|done]|].
  symmetry. apply SEG0_iff, SE_tsubst.
  intros k z Hk. apply lookup_singleton_Some in Hk as [_ <-]. set_solver.
Qed.

Lemma ext1 (x : string) (t : timestamp) (η : tenv) (z : string) : ext [BNamed x] [t] η z = if bool_decide (z = x) then t else η z.
Proof.
  unfold ext. simpl. destruct (decide (z = x)) as [->|Hne].
  - rewrite !bool_decide_eq_true_2 //.
  - rewrite !bool_decide_eq_false_2 //. congruence.
Qed.

Lemma find_opt1 (x y z : string) : find_opt {[x := y]} z = if bool_decide (z = x) then y else z.
Proof.
  unfold find_opt. destruct (decide (z = x)) as [->|Hne].
  - rewrite lookup_singleton_eq bool_decide_eq_true_2 //.
  - assert ({[x := y]} !! z = None) as -> by (apply lookup_singleton_ne; congruence).
    rewrite bool_decide_eq_false_2 //.
Qed.

Lemma ren_env G (x y : string) (t : timestamp) (η1 η2 : tenv) (z : string) :
  (forall z, eqv G (η1 z) (η2 z)) -> (z ≠ x -> z ≠ y) ->
  eqv G (ext [BNamed x] [t] η1 z) (ext [BNamed y] [t] η2 (find_opt {[x := y]} z)).
Proof.
  intros Hη Hz. rewrite ext1 find_opt1. destruct (decide (z = x)) as [->|Hne].
  - rewrite !bool_decide_eq_true_2 // ext1 bool_decide_eq_true_2 //. apply eqv_refl.
  - rewrite !bool_decide_eq_false_2 // ext1 bool_decide_eq_false_2 //. auto.
Qed.

Lemma VEQ_ren n G x y t ρb η1 ξ1 η2 ξ2 :
  y ∉ bv_typ ρb -> (forall z, z ∈ fv_typ ρb -> z ≠ x -> z ≠ y) ->
  (forall z, eqv G (η1 z) (η2 z)) -> ES n G ξ1 ξ2 ->
  VEQ n G ρb (ext [BNamed x] [t] η1) ξ1 (tsubst_typ {[x := y]} ρb) (ext [BNamed y] [t] η2) ξ2.
Proof.
  intros Hb Hfv Hη HE m Hm W hb v HG.
  etrans; [apply (TE_refl m ρb G _ ξ1 (ext [BNamed x] [t] η2) ξ2 W hb [] [] v);
           [intros; by apply ext_eqv_all|eapply ES_le; [|done]; lia|done|constructor]|].
  etrans; [apply SEG0_iff,
             (SE_fv ∅ ρb _ ξ2 (fun z => ext [BNamed y] [t] η2 (find_opt {[x := y]} z)) ξ2);
           [intros z Hz; apply ren_env; [intros; apply eqv_refl|auto]|done]|].
  symmetry. apply SEG0_iff, SE_tsubst.
  intros k z Hk. apply lookup_singleton_Some in Hk as [_ <-]. done.
Qed.

Lemma binders_set_single (x : string) : binders_set [BNamed x] = {[x]} ∪ ∅.
Proof. reflexivity. Qed.

Lemma GEQ_ren n G x y Δ δ ρs ρ η1 ξ1 η2 ξ2 :
  y ∉ fv_typat (TArrow [BNamed x] Δ δ ρs ρ) -> y ∉ ⋃ (bv_typ <$> ρs) ∪ bv_typ ρ ->
  (forall z, eqv G (η1 z) (η2 z)) -> ES n G ξ1 ξ2 ->
  GEQ n G (TArrow [BNamed x] Δ δ ρs ρ) η1 ξ1
    (TArrow [BNamed y] (tsubst_constraints {[x := y]} Δ) (find_opt {[x := y]} δ)
       (tsubst_typ {[x := y]} <$> ρs) (tsubst_typ {[x := y]} ρ)) η2 ξ2.
Proof.
  intros Hy1 Hy2 Hη HE. simpl in Hy1. rewrite binders_set_single in Hy1.
  assert (Hfv : forall z, z ∈ {[δ]} ∪ fv_constraints Δ ∪ fv_typ ρ ∪ ⋃ (fv_typ <$> ρs) ->
            z ≠ x -> z ≠ y).
  { intros z Hz Hzx ->. apply Hy1. set_solver. }
  simpl. split; [done|]. split; [by rewrite length_fmap|]. split; [|split].
  - intros ts Hts. destruct ts as [|t [|]]; simpl in Hts; try lia. split.
    + intros G' HG'. rewrite validates_tsubst'. apply validates_fv with G; [|done].
      intros z Hz. apply ren_env; [done|]. apply Hfv. set_solver.
    + apply ren_env; [done|]. apply Hfv. set_solver.
  - intros ts Hts i ρa ρb Ha Hb. destruct ts as [|t [|]]; simpl in Hts; try lia.
    rewrite list_lookup_fmap Ha in Hb. simpl in Hb. simplify_eq.
    apply VEQ_ren; [| |done|done].
    + intros Hyb. apply Hy2. apply elem_of_union_l. by eapply union_list_fmap_lookup.
    + intros z Hz. apply Hfv. pose proof (union_list_fmap_lookup fv_typ ρs i ρa z Ha Hz).
      set_solver.
  - intros ts Hts. destruct ts as [|t [|]]; simpl in Hts; try lia.
    apply VEQ_ren; [set_solver| |done|done]. intros z Hz. apply Hfv. set_solver.
Qed.

Lemma TAE_alphat_arrow x y Δ δ ρs ρs' ρ ρ' :
  TLE ρs ρs' -> (forall n, TE n ρ ρ') ->
  y ∉ fv_typat (TArrow [BNamed x] Δ δ ρs' ρ') -> y ∉ ⋃ (bv_typ <$> ρs') ∪ bv_typ ρ' ->
  forall n, TAE n (TArrow [BNamed x] Δ δ ρs ρ)
    (TArrow [BNamed y] (tsubst_constraints {[x := y]} Δ) (find_opt {[x := y]} δ)
       (tsubst_typ {[x := y]} <$> ρs') (tsubst_typ {[x := y]} ρ')).
Proof.
  intros HL HT Hy1 Hy2 n.
  exact (TAE_trans n _ _ _ (TAE_arrow _ _ _ _ _ _ _ HL HT n)
           (TAE_gen _ _ (fun n' G η1 ξ1 η2 ξ2 Hη HE =>
              GEQ_ren n' G x y Δ δ ρs' ρ' η1 ξ1 η2 ξ2 Hy1 Hy2 Hη HE) n)).
Qed.

Lemma SE_of_TE ρ ρ' η ξ : (forall n, TE n ρ ρ') -> SEG ∅ ρ η ξ ρ' η ξ.
Proof.
  intros HT n W hb b1 b2 v HG Hb.
  apply (HT n ∅ η ξ η ξ W hb b1 b2 v); [intros; apply eqv_refl|apply ES_refl|done|done].
Qed.

Scheme beta_typ_ind' := Induction for beta_typ Sort Prop
  with beta_typat_ind' := Induction for beta_typat Sort Prop
  with beta_list_ind' := Induction for beta_list Sort Prop.
Combined Scheme beta_mut_ind from beta_typ_ind', beta_typat_ind', beta_list_ind'.
Scheme alpha_typ_ind' := Induction for alpha_typ Sort Prop
  with alpha_typat_ind' := Induction for alpha_typat Sort Prop
  with alpha_list_ind' := Induction for alpha_list Sort Prop.
Combined Scheme alpha_mut_ind from alpha_typ_ind', alpha_typat_ind', alpha_list_ind'.
Scheme alphat_typ_ind' := Induction for alphat_typ Sort Prop
  with alphat_typat_ind' := Induction for alphat_typat Sort Prop
  with alphat_list_ind' := Induction for alphat_list Sort Prop.
Combined Scheme alphat_mut_ind from alphat_typ_ind', alphat_typat_ind', alphat_list_ind'.

Lemma beta_TE :
  (forall ρ ρ', beta_typ ρ ρ' -> forall n, TE n ρ ρ') /\
  (forall σ σ', beta_typat σ σ' -> forall n, TAE n σ σ') /\
  (forall l l', beta_list l l' -> TLE l l').
Proof.
  apply beta_mut_ind.
  - intros x n. exact (TE_var n x).
  - intros τ n. exact (TE_base n τ).
  - intros σ σ' δ _ IH n. exact (TE_typat n σ σ' δ (IH n)).
  - intros x ρ ρ' _ IH n. exact (TE_lam n x ρ ρ' (IH n)).
  - intros ρ ρ' x _ IH n. exact (TE_app n ρ ρ' x (IH n)).
  - intros ρ ρ' δ δ' Hδ _ IH. exact (TE_beta_redex ρ ρ' δ δ' Hδ IH).
  - intros x k ρ ρ' _ IH n. exact (TE_forall n x k k ρ ρ' (IH n)).
  - intros x σ δ σ' _ IH n. exact (TE_rec x σ σ' δ IH n).
  - intros ρ ρ' _ IH n. exact (TAE_array ρ ρ' IH n).
  - intros ρ1 ρ1' ρ2 ρ2' _ IH1 _ IH2 n. exact (TAE_prod ρ1 ρ2 ρ1' ρ2' IH1 IH2 n).
  - intros ρ1 ρ1' ρ2 ρ2' _ IH1 _ IH2 n. exact (TAE_sum ρ1 ρ2 ρ1' ρ2' IH1 IH2 n).
  - intros xs Δ ρ ρ' ρs ρs' δ _ IHl _ IH n. exact (TAE_arrow xs Δ δ ρs ρ ρs' ρ' IHl IH n).
  - intros ρ ρ' ρs ρs' _ _ _ IHl. exact (TLE_cons ρ ρ ρs ρs' (fun n => TE_refl n ρ) IHl).
  - exact TLE_nil.
Qed.

Lemma alpha_TE :
  (forall ρ ρ', alpha_typ ρ ρ' -> forall n, TE n ρ ρ') /\
  (forall σ σ', alpha_typat σ σ' -> forall n, TAE n σ σ') /\
  (forall l l', alpha_list l l' -> TLE l l').
Proof.
  apply alpha_mut_ind.
  - intros x n. exact (TE_var n x).
  - intros τ n. exact (TE_base n τ).
  - intros σ σ' δ _ IH n. exact (TE_typat n σ σ' δ (IH n)).
  - intros x ρ ρ' _ IH n. exact (TE_lam n x ρ ρ' (IH n)).
  - intros ρ ρ' x _ IH n. exact (TE_app n ρ ρ' x (IH n)).
  - intros x k ρ ρ' _ IH n. exact (TE_forall n x k k ρ ρ' (IH n)).
  - intros x y k ρ ρ' _ IH Hy n. exact (TE_alpha_forall x y k ρ ρ' IH Hy n).
  - intros x σ δ σ' _ IH n. exact (TE_rec x σ σ' δ IH n).
  - intros x y σ δ σ' _ IH Hy n. exact (TE_alpha_rec x y σ σ' δ IH Hy n).
  - intros ρ ρ' _ IH n. exact (TAE_array ρ ρ' IH n).
  - intros ρ1 ρ1' ρ2 ρ2' _ IH1 _ IH2 n. exact (TAE_prod ρ1 ρ2 ρ1' ρ2' IH1 IH2 n).
  - intros ρ1 ρ1' ρ2 ρ2' _ IH1 _ IH2 n. exact (TAE_sum ρ1 ρ2 ρ1' ρ2' IH1 IH2 n).
  - intros xs Δ ρ ρ' ρs ρs' δ _ IHl _ IH n. exact (TAE_arrow xs Δ δ ρs ρ ρs' ρ' IHl IH n).
  - intros ρ ρ' ρs ρs' _ _ _ IHl. exact (TLE_cons ρ ρ ρs ρs' (fun n => TE_refl n ρ) IHl).
  - exact TLE_nil.
Qed.

Lemma alphat_TE :
  (forall ρ ρ', alphat_typ ρ ρ' -> forall n, TE n ρ ρ') /\
  (forall σ σ', alphat_typat σ σ' -> forall n, TAE n σ σ') /\
  (forall l l', alphat_list l l' -> TLE l l').
Proof.
  apply alphat_mut_ind.
  - intros x n. exact (TE_var n x).
  - intros τ n. exact (TE_base n τ).
  - intros σ σ' δ _ IH n. exact (TE_typat n σ σ' δ (IH n)).
  - intros x ρ ρ' _ IH n. exact (TE_lam n x ρ ρ' (IH n)).
  - intros x y ρ ρ' _ IH Hy n. exact (TE_alphat_lam x y ρ ρ' IH Hy n).
  - intros ρ ρ' x _ IH n. exact (TE_app n ρ ρ' x (IH n)).
  - intros x k ρ ρ' _ IH n. exact (TE_forall n x k k ρ ρ' (IH n)).
  - intros x σ δ σ' _ IH n. exact (TE_rec x σ σ' δ IH n).
  - intros ρ ρ' _ IH n. exact (TAE_array ρ ρ' IH n).
  - intros ρ1 ρ1' ρ2 ρ2' _ IH1 _ IH2 n. exact (TAE_prod ρ1 ρ2 ρ1' ρ2' IH1 IH2 n).
  - intros ρ1 ρ1' ρ2 ρ2' _ IH1 _ IH2 n. exact (TAE_sum ρ1 ρ2 ρ1' ρ2' IH1 IH2 n).
  - intros xs Δ ρ ρ' ρs ρs' δ _ IHl _ IH n. exact (TAE_arrow xs Δ δ ρs ρ ρs' ρ' IHl IH n).
  - intros x y Δ ρ ρ' ρs ρs' δ m _ IHl _ IH Hy1 Hy2 -> n.
    exact (TAE_alphat_arrow x y Δ δ ρs ρs' ρ ρ' IHl IH Hy1 Hy2 n).
  - intros ρ ρ' ρs ρs' _ _ _ IHl. exact (TLE_cons ρ ρ ρs ρs' (fun n => TE_refl n ρ) IHl).
  - exact TLE_nil.
Qed.

Lemma SE_beta ρ ρ' η ξ : beta_typ ρ ρ' -> SEG ∅ ρ η ξ ρ' η ξ.
Proof. intros Hb. apply SE_of_TE. intros n. exact (proj1 beta_TE ρ ρ' Hb n). Qed.
Lemma SE_alpha ρ ρ' η ξ : alpha_typ ρ ρ' -> SEG ∅ ρ η ξ ρ' η ξ.
Proof. intros Hb. apply SE_of_TE. intros n. exact (proj1 alpha_TE ρ ρ' Hb n). Qed.
Lemma SE_alphat ρ ρ' η ξ : alphat_typ ρ ρ' -> SEG ∅ ρ η ξ ρ' η ξ.
Proof. intros Hb. apply SE_of_TE. intros n. exact (proj1 alphat_TE ρ ρ' Hb n). Qed.
(* ===== D ===== *)

(* ------------------------------------------------------------------ *)
(* Validation helpers *)

Lemma reach_of_reachable G η Δ a b :
  validates G η Δ -> graph.reachable Δ a b -> reach G (η a) (η b).
Proof.
  intros Hv Hr. induction Hr as [|x y z Hxy _ IH].
  - apply reach_refl.
  - eapply reach_trans; [|exact IH]. by apply Hv.
Qed.

Lemma validates_union G η Δ1 Δ2 :
  validates G η Δ1 -> validates G η Δ2 -> validates G η (Δ1 ∪ Δ2).
Proof. intros H1 H2 a b [?|?]%elem_of_union; [by apply H1|by apply H2]. Qed.

Lemma validates_all_reachable G η Δ Δ1 :
  validates G η Δ -> all_reachable Δ Δ1 -> validates G η Δ1.
Proof.
  intros Hv Ha a b Hab. specialize (Ha _ Hab). simpl in Ha.
  by eapply reach_of_reachable.
Qed.

Lemma fv_constraints_elem Δ a b :
  (a,b) ∈ Δ -> a ∈ fv_constraints Δ /\ b ∈ fv_constraints Δ.
Proof.
  unfold fv_constraints. revert a b.
  apply (set_fold_ind_L (fun r X => forall a b, (a,b) ∈ X -> a ∈ r /\ b ∈ r)).
  - intros a b Hab. set_solver.
  - intros [x y] X r _ IH a b [Hab|Hab]%elem_of_union.
    + apply elem_of_singleton in Hab. inversion Hab; subst. set_solver.
    + destruct (IH a b Hab). set_solver.
Qed.

Lemma blookup_notin_set {A} (δs : list binder) (ts : list A) y :
  y ∉ binders_set δs -> blookup δs ts y = None.
Proof.
  revert ts. induction δs as [|d δs IH]; intros ts Hy; [done|].
  destruct ts as [|t ts]; [done|]. simpl.
  unfold binders_set in Hy. rewrite fmap_cons union_list_cons in Hy.
  assert (blookup δs ts y = None) as ->.
  { apply IH. unfold binders_set. set_solver. }
  rewrite bool_decide_false; [done|].
  intros ->. simpl in Hy. set_solver.
Qed.

Lemma validates_ext G η Δ δs ts :
  binders_set δs ## fv_constraints Δ -> validates G η Δ -> validates G (ext δs ts η) Δ.
Proof.
  intros Hd Hv a b Hab. destruct (fv_constraints_elem _ _ _ Hab) as [Ha Hb].
  unfold ext. rewrite (blookup_notin_set _ _ a); [|set_solver].
  rewrite (blookup_notin_set _ _ b); [|set_solver]. by apply Hv.
Qed.

(* ------------------------------------------------------------------ *)
(* Free variable irrelevance *)

Lemma Forall2_eqv_refl_D G (b : list timestamp) : Forall2 (eqv G) b b.
Proof. induction b; constructor; [apply eqv_refl|done]. Qed.

Lemma Vn_fv n ρ η ξ1 ξ2 hb a W v :
  (forall z, z ∈ fvv_typ ρ -> ξ1 z = ξ2 z) ->
  Vn n hb ρ η ξ1 a W v -> Vn n hb ρ η ξ2 a W v.
Proof.
  intros Hz. eapply (SE_fv ∅ ρ η ξ1 η ξ2).
  - intros; apply eqv_refl.
  - done.
  - apply empty_subseteq.
  - apply Forall2_eqv_refl_D.
Qed.

Lemma guarded_Ptop Δ δ σ σ' η η' ξ1 ξ2 W l tl i hb hb' :
  subtime_typat Δ δ σ σ' -> guarded Ptop σ η ξ1 W l tl i hb -> guarded Ptop σ' η' ξ2 W l tl i hb'.
Proof.
  intros Hs. destruct Hs; simpl.
  - destruct σ; simpl.
    + intros (c&->&_). exists c. done.
    + intros (v1&v2&->&_). eauto.
    + intros (v&[[-> _]|[-> _]]); eauto.
    + intros (f&xs&body&->&?&_). exists f, xs, body. split; [done|]. split; [done|]. intros; exact I.
  - intros (v1&v2&->&_). eauto.
  - intros (v&[[-> _]|[-> _]]); eauto.
  - intros (f&xs&body&->&Hl&_). exists f, xs, body. split; [done|]. split; [|intros; exact I].
    rewrite Hl. clear -H1. induction H1; simpl; congruence.
Qed.

(* immutable contents can be moved to a later holder *)
Lemma guarded_mono_b P σ η ξ W l tl i hb hb' :
  mono_lvl P -> reach (wG W) hb hb' ->
  guarded P σ η ξ W l tl i hb -> guarded P σ η ξ W l tl i hb'.
Proof.
  intros [HV _] Hr. destruct σ; simpl.
  - intros H; exact H.
  - intros (v1&v2&->&?&?). exists v1, v2. split; [done|].
    split; eapply HV; eauto using wle_refl.
  - intros (v&[[-> ?]|[-> ?]]); exists v; [left|right]; split; try done; eapply HV; eauto using wle_refl.
  - intros H; exact H.
Qed.

Lemma Forall2_impl_in {A B} (P Q : A -> B -> Prop) l k :
  (forall x y, x ∈ l -> P x y -> Q x y) -> Forall2 P l k -> Forall2 Q l k.
Proof.
  intros HPQ H. induction H; constructor.
  - apply HPQ; [apply list_elem_of_here|done].
  - apply IHForall2. intros. apply HPQ; [by apply list_elem_of_further|done].
Qed.

Lemma fvv_list_sub ρa ρs : ρa ∈ ρs -> fvv_typ ρa ⊆ ⋃ (fvv_typ <$> ρs).
Proof.
  intros Hin z Hz. apply elem_of_union_list. exists (fvv_typ ρa). split; [|done].
  by apply list_elem_of_fmap_2.
Qed.


Lemma guarded_fv n σ η ξ1 ξ2 W l tl i hb :
  (forall z, z ∈ fvv_typat σ -> ξ1 z = ξ2 z) ->
  guarded (lvlb n) σ η ξ1 W l tl i hb -> guarded (lvlb n) σ η ξ2 W l tl i hb.
Proof.
  intros Hz. destruct n as [|m].
  { simpl. apply (guarded_Ptop ∅ "" σ σ). apply SARefl. }
  rewrite lvlb_S. destruct σ as [ρ|ρ1 ρ2|ρ1 ρ2|δs Δf δf ρs ρ]; simpl in *.
  - intros (c&->&Hc). exists c. split; [done|]. intros W' b HW v. split; intros Hv.
    + apply Hc in Hv; [|done]. eapply Vn_fv; [|exact Hv]. intros; by apply Hz.
    + apply Hc; [done|]. eapply Vn_fv; [|exact Hv]. intros; symmetry; by apply Hz.
  - intros (v1&v2&->&H1&H2). exists v1, v2. split; [done|].
    split; (eapply Vn_fv; [|eauto]); intros; apply Hz; set_solver.
  - intros (v&[[-> H]|[-> H]]); exists v; [left|right]; (split; [done|]);
      (eapply Vn_fv; [|eauto]); intros; apply Hz; set_solver.
  - intros (f&xs&body&->&Hl&Hc). exists f, xs, body. do 2 (split; [done|]).
    intros W' ts t HW Hts Hr Hf He Hv vs Hvs.
    eapply En_post; [|eapply Hc; eauto].
    + intros k W'' v _ _. apply Vn_fv. intros; apply Hz; set_solver.
    + eapply Forall2_impl_in; [|exact Hvs]. intros ρa v Hin. apply Vn_fv.
      intros z Hz'. symmetry. apply Hz. pose proof (fvv_list_sub _ _ Hin). set_solver.
Qed.

Lemma subtime_forall2_length Δ δ ρs ρs' : subtime_forall2 Δ δ ρs ρs' -> length ρs = length ρs'.
Proof. induction 1; simpl; congruence. Qed.

Lemma subtime_forall2_Forall2 {B} Δ δ ρs ρs' (P : typ -> B -> Prop) vs :
  subtime_forall2 Δ δ ρs ρs' ->
  (forall ρa ρb v, subtime_typ Δ δ ρa ρb -> P ρa v -> P ρb v) ->
  Forall2 P ρs vs -> Forall2 P ρs' vs.
Proof.
  intros Hs HP. revert vs. induction Hs; intros vs Hvs; inversion Hvs; subst; constructor; eauto.
Qed.


(* ------------------------------------------------------------------ *)
(* The plain statement, and its typat version *)

Definition Aprop n := forall Δ δ0 ρ ρ', subtime_typ Δ δ0 ρ ρ' ->
  forall W η ξ a hb v, validates (wG W) η Δ -> reach (wG W) (η δ0) hb ->
    Vn n hb ρ η ξ a W v -> Vn n hb ρ' η ξ a W v.

Lemma Aat_lem n : (forall k, k < n -> Aprop k) ->
  forall Δ δ0 σ σ', subtime_typat Δ δ0 σ σ' ->
  forall W η ξ l tl i hb, validates (wG W) η Δ -> reach (wG W) (η δ0) hb ->
    guarded (lvlb n) σ η ξ W l tl i hb -> guarded (lvlb n) σ' η ξ W l tl i hb.
Proof.
  intros HA Δ δ0 σ σ' Hs W η ξ l tl i hb Hv Hhb. destruct n as [|m].
  { simpl. by eapply guarded_Ptop. }
  rewrite lvlb_S.
  destruct Hs as [δ σ|δ' ρ1 ρ2 ρ1' ρ2' H1 H2|δ' ρ1 ρ2 ρ1' ρ2' H1 H2
                 |δ' δs Δ1 Δ2 δ ρs ρs' ρ ρ' Hd Har Hf Hr]; simpl.
  - done.
  - intros (v1&v2&->&Hv1&Hv2). exists v1, v2. split; [done|].
    split; eapply (HA m); eauto.
  - intros (v&[[-> Hv1]|[-> Hv1]]); exists v; [left|right]; (split; [done|]);
      eapply (HA m); eauto.
  - intros (f&xs&body&->&Hl&Hc). exists f, xs, body. split; [done|]. split.
    { rewrite Hl. symmetry. by eapply subtime_forall2_length. }
    intros W' ts t HW Hts Hr' Hft He Hv2 vs Hvs.
    assert (validates (wG W') (ext δs ts η) (Δ ∪ Δ2)) as Hval.
    { apply validates_union; [|done]. apply validates_ext; [done|].
      eapply validates_mono; [apply HW|done]. }
    eapply En_post; [|eapply Hc; eauto].
    + intros k W'' v Hk HW' Hk'. eapply (HA k); [lia|exact Hr| | |exact Hk'].
      * eapply validates_mono; [apply HW'|done].
      * eapply reach_mono; [apply HW'|]. apply He.
    + by eapply validates_all_reachable.
    + eapply subtime_forall2_Forall2; [exact Hf| |exact Hvs].
      intros ρa ρb v Hab Hva. eapply (HA m); [lia|exact Hab|exact Hval|apply He|exact Hva].
Qed.

(* ------------------------------------------------------------------ *)
(* Monotonicity in a validly-occurring variable *)

Definition Hc_le (c1 c2 : sclo) W m tb := forall k, k <= m -> forall hb a v, reach (wG W) tb hb ->
  Vn k hb (cty c1) (ceta c1) (cxi c1) a W v -> Vn k hb (cty c2) (ceta c2) (cxi c2) a W v.

Lemma Hc_le_down c1 c2 W m k tb : k <= m -> Hc_le c1 c2 W m tb -> Hc_le c1 c2 W k tb.
Proof. intros ? H k' ?. apply H. lia. Qed.

Lemma binsx_some_other y c ξ x c1 :
  ξ x = Some c1 -> y ≠ BNamed x -> binsx y c ξ x = Some c1.
Proof. destruct y as [|y]; simpl; [done|]. intros ? Hy. rewrite bool_decide_false; [done|congruence]. Qed.

Lemma binsx_agree y c ξ1 ξ2 x :
  (forall z, z ≠ x -> ξ1 z = ξ2 z) -> forall z, z ≠ x -> binsx y c ξ1 z = binsx y c ξ2 z.
Proof. destruct y as [|y]; simpl; [done|]. intros Hag z Hz. case_bool_decide; [done|]. by apply Hag. Qed.

Lemma binsx_agree_same x c ξ1 ξ2 :
  (forall z, z ≠ x -> ξ1 z = ξ2 z) -> forall z, binsx (BNamed x) c ξ1 z = binsx (BNamed x) c ξ2 z.
Proof. simpl. intros Hag z. case_bool_decide; [done|]. by apply Hag. Qed.


Lemma VI_var_inv_D P hb y η ξ a W v :
  VI P hb (TVar y) η ξ a W v -> exists c, ξ y = Some c /\ VI P hb (cty c) (ceta c) (cxi c) a W v.
Proof. inversion 1; subst; eauto. Qed.

Lemma VI_typat_inv_D P hb σ δ η ξ a W v :
  VI P hb (TTypat σ δ) η ξ a W v -> exists l tl i, v = VLoc l /\ wM W !! l = Some (tl, i) /\
    reach (wG W) tl (η δ) /\ reach (wG W) (η δ) hb /\
    LV P hb (TTypat σ δ) η ξ a W (VLoc l) /\ guarded P σ η ξ W l tl i (η δ).
Proof. inversion 1; subst; eauto 10. Qed.

Lemma VI_forall_inv_D P hb y k ρ η ξ a W v :
  VI P hb (TForall y k ρ) η ξ a W v -> forall c, VI P hb ρ η (binsx y c ξ) a W v.
Proof. inversion 1; subst; eauto. Qed.

Lemma VI_rec_inv_D P hb x σ δ η ξ a W v :
  VI P hb (TRec x σ δ) η ξ a W v -> exists v', v = VFold v' /\
    VI P hb (TTypat σ δ) η (binsx (BNamed x) (SC (TRec x σ δ) η ξ) ξ) a W v'.
Proof. inversion 1; subst; eauto. Qed.

Lemma M_lem m : forall Δ x δ ρ δ', valid_variable_typ Δ x δ ρ δ' ->
  forall η ξ1 ξ2 c1 c2 hb a W v, ξ1 x = Some c1 -> ξ2 x = Some c2 ->
  (forall z, z ≠ x -> ξ1 z = ξ2 z) -> Hc_le c1 c2 W m (η δ) ->
  validates (wG W) η Δ -> reach (wG W) (η δ') hb ->
  Vn m hb ρ η ξ1 a W v -> Vn m hb ρ η ξ2 a W v.
Proof.
  induction m as [m IHm] using lt_wf_ind.
  intros Δ x δ ρ δ' Hvv. induction Hvv as [Δ x δ y δ' Hxy|Δ x δ τ δ'|Δ x δ σ δ' δ0 Hσ
     |Δ x y k δ ρ δ' _ IH|Δ x y σ δ1 δ δ' Hx];
    intros η ξ1 ξ2 c1 c2 hb a W v Hx1 Hx2 Hag Hc Hv Hhb H; unfold Vn in *.
  - destruct (VI_var_inv_D _ _ _ _ _ _ _ _ H) as (c&Hy&Hc').
    destruct (decide (y = x)) as [->|Hne].
    + rewrite Hx1 in Hy. inversion Hy; subst. eapply VIvar; [exact Hx2|].
      apply (Hc m); [done| |exact Hc']. eapply reach_trans; [|exact Hhb].
      eapply reach_of_reachable; [exact Hv|]. by apply Hxy.
    + eapply VIvar; [|exact Hc']. rewrite -Hag; done.
  - eapply Vn_fv; [|exact H]. simpl. set_solver.
  - destruct (VI_typat_inv_D _ _ _ _ _ _ _ _ _ H) as (l&tl&i&->&Hl&Hr&Hroot&HLV&Hg).
    eapply VItypat; [exact Hl|exact Hr|exact Hroot| |].
    + destruct m as [|m]; [done|]. rewrite lvlb_S in HLV |- *. simpl in *.
      eapply (IHm m); [lia|exact (WTYpat _ _ _ _ _ δ0 Hσ)|exact Hx1|exact Hx2|exact Hag|
                       eapply Hc_le_down; [|exact Hc]; lia|exact Hv|exact Hhb|exact HLV].
    + destruct m as [|m]; [simpl in *; eapply (guarded_Ptop ∅ "" σ σ); [apply SARefl|exact Hg]|].
      inversion Hσ as [?????? H1 H2|?????? H1 H2|????? Hn|???????? Hn]; subst.
      * rewrite lvlb_S in Hg |- *. simpl in *. destruct Hg as (v1&v2&->&Hv1&Hv2).
        exists v1, v2. split; [done|]. split.
        -- eapply (IHm m ltac:(lia) _ _ _ _ _ H1 _ _ _ c1 c2); [exact Hx1|exact Hx2|exact Hag|
             eapply Hc_le_down; [|exact Hc]; lia|exact Hv|apply reach_refl|exact Hv1].
        -- eapply (IHm m ltac:(lia) _ _ _ _ _ H2 _ _ _ c1 c2); [exact Hx1|exact Hx2|exact Hag|
             eapply Hc_le_down; [|exact Hc]; lia|exact Hv|apply reach_refl|exact Hv2].
      * rewrite lvlb_S in Hg |- *. simpl in *. destruct Hg as (v'&[[-> Hv1]|[-> Hv1]]);
        exists v'; [left|right]; (split; [done|]).
        -- eapply (IHm m ltac:(lia) _ _ _ _ _ H1 _ _ _ c1 c2); [exact Hx1|exact Hx2|exact Hag|
             eapply Hc_le_down; [|exact Hc]; lia|exact Hv|apply reach_refl|exact Hv1].
        -- eapply (IHm m ltac:(lia) _ _ _ _ _ H2 _ _ _ c1 c2); [exact Hx1|exact Hx2|exact Hag|
             eapply Hc_le_down; [|exact Hc]; lia|exact Hv|apply reach_refl|exact Hv1].
      * eapply guarded_fv; [|exact Hg]. intros z Hz. apply Hag. intros ->. done.
      * eapply guarded_fv; [|exact Hg]. intros z Hz. apply Hag. intros ->. done.
  - pose proof (VI_forall_inv_D _ _ _ _ _ _ _ _ _ _ H) as Hall.
    apply VIforall. intros c. destruct (decide (y = BNamed x)) as [->|Hne].
    + eapply Vn_fv; [|apply (Hall c)]. intros z _. by apply binsx_agree_same.
    + eapply (IH Hne η (binsx y c ξ1) (binsx y c ξ2) c1 c2); [by apply binsx_some_other|by apply binsx_some_other|
                  by apply binsx_agree|exact Hc|exact Hv|exact Hhb|apply (Hall c)].
  - eapply Vn_fv; [|exact H]. intros z Hz. apply Hag. intros ->. apply Hx. simpl in Hz. done.
Qed.

(* ------------------------------------------------------------------ *)
(* The generalized statement with a validly-occurring variable *)

Definition Bprop m := forall Δ δ0 ρ ρ', subtime_typ Δ δ0 ρ ρ' ->
  forall x δx δy, valid_variable_typ Δ x δx ρ' δy ->
  forall η ξ1 ξ2 c1 c2 hb a W v, ξ1 x = Some c1 -> ξ2 x = Some c2 ->
  (forall z, z ≠ x -> ξ1 z = ξ2 z) -> Hc_le c1 c2 W m (η δx) ->
  validates (wG W) η Δ -> reach (wG W) (η δ0) hb -> reach (wG W) (η δy) hb ->
  Vn m hb ρ η ξ1 a W v -> Vn m hb ρ' η ξ2 a W v.

Lemma Bat_lem n : (forall k, k < n -> Aprop k) -> (forall k, k < n -> Bprop k) ->
  forall Δ δ0 σ σ', subtime_typat Δ δ0 σ σ' ->
  forall x δx δy, valid_variable_typat Δ x δx σ' δy ->
  forall η ξ1 ξ2 c1 c2 W l tl i hb, ξ1 x = Some c1 -> ξ2 x = Some c2 ->
  (forall z, z ≠ x -> ξ1 z = ξ2 z) -> (forall m, n = S m -> Hc_le c1 c2 W m (η δx)) ->
  validates (wG W) η Δ -> reach (wG W) (η δ0) hb -> reach (wG W) (η δy) hb ->
  guarded (lvlb n) σ η ξ1 W l tl i hb -> guarded (lvlb n) σ' η ξ2 W l tl i hb.
Proof.
  intros HA HB Δ δ0 σ σ' Hs x δx δy Hvv η ξ1 ξ2 c1 c2 W l tl i hb Hx1 Hx2 Hag Hc Hv Hhb Hhby Hg.
  destruct n as [|m].
  { simpl in *. by eapply guarded_Ptop. }
  specialize (Hc m eq_refl).
  destruct Hs as [δ σ|δ' ρ1 ρ2 ρ1' ρ2' H1 H2|δ' ρ1 ρ2 ρ1' ρ2' H1 H2
                 |δ' δs Δ1 Δ2 δ ρs ρs' ρ ρ' Hd Har Hf Hr].
  - inversion Hvv as [?????? V1 V2|?????? V1 V2|????? Hn|???????? Hn]; subst.
    + rewrite lvlb_S in Hg |- *. simpl in *. destruct Hg as (v1&v2&->&Hv1&Hv2).
      exists v1, v2. split; [done|]. split.
      * eapply (M_lem m _ _ _ _ _ V1 _ _ _ c1 c2);
          [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhby|exact Hv1].
      * eapply (M_lem m _ _ _ _ _ V2 _ _ _ c1 c2);
          [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhby|exact Hv2].
    + rewrite lvlb_S in Hg |- *. simpl in *. destruct Hg as (v'&[[-> Hv1]|[-> Hv1]]);
        exists v'; [left|right]; (split; [done|]).
      * eapply (M_lem m _ _ _ _ _ V1 _ _ _ c1 c2);
          [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhby|exact Hv1].
      * eapply (M_lem m _ _ _ _ _ V2 _ _ _ c1 c2);
          [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhby|exact Hv1].
    + eapply guarded_fv; [|exact Hg]. intros z Hz. apply Hag. intros ->. done.
    + eapply guarded_fv; [|exact Hg]. intros z Hz. apply Hag. intros ->. done.
  - inversion Hvv as [?????? V1 V2| | |]; subst.
    rewrite lvlb_S in Hg |- *. simpl in *. destruct Hg as (v1&v2&->&Hv1&Hv2).
    exists v1, v2. split; [done|]. split.
    + eapply (HB m ltac:(lia) _ _ _ _ H1 _ _ _ V1 _ _ _ c1 c2);
        [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhb|exact Hhby|exact Hv1].
    + eapply (HB m ltac:(lia) _ _ _ _ H2 _ _ _ V2 _ _ _ c1 c2);
        [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhb|exact Hhby|exact Hv2].
  - inversion Hvv as [|?????? V1 V2| |]; subst.
    rewrite lvlb_S in Hg |- *. simpl in *. destruct Hg as (v'&[[-> Hv1]|[-> Hv1]]);
      exists v'; [left|right]; (split; [done|]).
    + eapply (HB m ltac:(lia) _ _ _ _ H1 _ _ _ V1 _ _ _ c1 c2);
        [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhb|exact Hhby|exact Hv1].
    + eapply (HB m ltac:(lia) _ _ _ _ H2 _ _ _ V2 _ _ _ c1 c2);
        [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhb|exact Hhby|exact Hv1].
  - inversion Hvv as [| | |???????? Hn]; subst.
    eapply guarded_fv; [|eapply (Aat_lem (S m) HA _ δ'); [|exact Hv|exact Hhb|exact Hg]].
    + intros z Hz. apply Hag. intros ->. done.
    + by eapply SAFun.
Qed.

Lemma A_step n : (forall k, k < n -> Aprop k) -> (forall k, k < n -> Bprop k) -> Aprop n.
Proof.
  intros HA HB Δ δ0 ρ ρ' Hs.
  induction Hs as [Δ δ ρ|Δ δ0 σ σ' δ δ' Hr Hne Hσ|Δ δ0 y k ρ ρ' Hs IH
                  |Δ δ0 x σ δ σ' δ' Hr Hvv Hne Hσ];
    intros W η ξ a hb v Hv Hhb Hvi.
  - done.
  - destruct (VI_typat_inv_D _ _ _ _ _ _ _ _ _ Hvi) as (l&tl&i&->&Hl&Hr'&Hroot&HLV&Hg).
    assert (Hdd : reach (wG W) (η δ) (η δ')) by (by eapply reach_of_reachable).
    eapply VItypat; [exact Hl| | | |].
    + eapply reach_trans; [exact Hr'|exact Hdd].
    + destruct (decide (δ = δ')) as [<-|Hneq]; [exact Hroot|].
      eapply reach_trans; [|exact Hhb]. eapply reach_of_reachable; [exact Hv|]. by apply Hne.
    + destruct n as [|m]; [done|]. rewrite lvlb_S in HLV |- *. simpl in *.
      eapply (HA m ltac:(lia)); [|exact Hv|exact Hhb|exact HLV]. by apply STypat.
    + eapply (Aat_lem n HA); [exact Hσ|exact Hv|apply reach_refl|].
      eapply guarded_mono_b; [apply mono_lvlb|exact Hdd|exact Hg].
  - pose proof (VI_forall_inv_D _ _ _ _ _ _ _ _ _ _ Hvi) as Hall.
    apply VIforall. intros c. eapply IH; [exact Hv|exact Hhb|apply Hall].
  - destruct (VI_rec_inv_D _ _ _ _ _ _ _ _ _ _ Hvi) as (v'&->&H').
    destruct (VI_typat_inv_D _ _ _ _ _ _ _ _ _ H') as (l&tl&i&->&Hl&Hr'&Hroot&HLV&Hg).
    assert (Hsr : subtime_typ Δ δ0 (TRec x σ δ) (TRec x σ' δ')) by (by apply SRec).
    assert (Hsr' : subtime_typ Δ δ' (TRec x σ δ) (TRec x σ' δ')).
    { apply SRec; [done|done| |done]. intros _. apply rtc_refl. }
    assert (Hdd : reach (wG W) (η δ) (η δ')) by (by eapply reach_of_reachable).
    apply VIrec. eapply VItypat; [exact Hl| | | |].
    + eapply reach_trans; [exact Hr'|exact Hdd].
    + destruct (decide (δ = δ')) as [<-|Hneq]; [exact Hroot|].
      eapply reach_trans; [|exact Hhb]. eapply reach_of_reachable; [exact Hv|]. by apply Hne.
    + destruct n as [|m]; [done|]. rewrite lvlb_S in HLV |- *. simpl in *.
      assert (Vn m hb (TRec x σ δ) η ξ a W (VFold (VLoc l))) as Hf by by apply VIrec.
      eapply (HA m ltac:(lia)) in Hf; [|exact Hsr|exact Hv|exact Hhb].
      destruct (VI_rec_inv_D _ _ _ _ _ _ _ _ _ _ Hf) as (v''&Heq&Hf'). inversion Heq; subst.
      exact Hf'.
    + eapply (Bat_lem n HA HB _ _ _ _ Hσ x δ' δ' Hvv η (binsx (BNamed x) (SC (TRec x σ δ) η ξ) ξ) (binsx (BNamed x) (SC (TRec x σ' δ') η ξ) ξ)
               (SC (TRec x σ δ) η ξ) (SC (TRec x σ' δ') η ξ)); [| |
                 |intros m Hm k Hk hb' a' v'' Hrb Hk'; simpl in *;
                  eapply (HA k); [lia|exact Hsr'|exact Hv|exact Hrb|exact Hk']
                 |exact Hv|apply reach_refl|apply reach_refl|].
      * simpl. by rewrite bool_decide_true.
      * simpl. by rewrite bool_decide_true.
      * intros z Hz. simpl. by rewrite bool_decide_false.
      * eapply guarded_mono_b; [apply mono_lvlb|exact Hdd|exact Hg].
Qed.

Lemma B_step m : (forall k, k < m -> Aprop k) -> Aprop m -> (forall k, k < m -> Bprop k) -> Bprop m.
Proof.
  intros HA HAm HB Δ δ0 ρ ρ' Hs.
  induction Hs as [Δ δ ρ|Δ δ0 σ σ' δ δ' Hr Hne Hσ|Δ δ0 y k ρ ρ' Hs IH
                  |Δ δ0 y σ δ σ' δ' Hr Hvy Hne Hσ];
    intros x δx δy Hvv η ξ1 ξ2 c1 c2 hb a W v Hx1 Hx2 Hag Hc Hv Hhb Hhby H.
  - eapply (M_lem m _ _ _ _ _ Hvv _ _ _ c1 c2);
      [exact Hx1|exact Hx2|exact Hag|exact Hc|exact Hv|exact Hhby|exact H].
  - inversion Hvv as [| |?????? Hσ'| |]; subst.
    destruct (VI_typat_inv_D _ _ _ _ _ _ _ _ _ H) as (l&tl&i&->&Hl&Hr'&Hroot&HLV&Hg).
    assert (Hdd : reach (wG W) (η δ) (η δ')) by (by eapply reach_of_reachable).
    eapply VItypat; [exact Hl| | | |].
    + eapply reach_trans; [exact Hr'|exact Hdd].
    + destruct (decide (δ = δ')) as [<-|Hneq]; [exact Hroot|].
      eapply reach_trans; [|exact Hhb]. eapply reach_of_reachable; [exact Hv|]. by apply Hne.
    + destruct m as [|m]; [done|]. rewrite lvlb_S in HLV |- *. simpl in *.
      eapply (HB m ltac:(lia) _ _ _ _ (STypat _ _ _ _ _ _ Hr Hne Hσ) _ _ _ Hvv _ _ _ c1 c2);
        [exact Hx1|exact Hx2|exact Hag| |exact Hv|exact Hhb|exact Hhby|exact HLV].
      eapply Hc_le_down; [|exact Hc]; lia.
    + eapply (Bat_lem m HA HB _ _ _ _ Hσ _ _ _ Hσ' _ _ _ c1 c2);
        [exact Hx1|exact Hx2|exact Hag| |exact Hv|apply reach_refl|apply reach_refl|].
      * intros m' -> . eapply Hc_le_down; [|exact Hc]; lia.
      * eapply guarded_mono_b; [apply mono_lvlb|exact Hdd|exact Hg].
  - inversion Hvv as [| | |??????? Hy|]; subst.
    pose proof (VI_forall_inv_D _ _ _ _ _ _ _ _ _ _ H) as Hall.
    apply VIforall. intros c. destruct (decide (y = BNamed x)) as [->|Hne].
    + eapply Vn_fv; [|eapply HAm; [exact Hs|exact Hv|exact Hhb|exact (Hall c)]].
      intros z _. by apply binsx_agree_same.
    + eapply (IH _ _ _ (Hy Hne) η (binsx y c ξ1) (binsx y c ξ2) c1 c2);
        [by apply binsx_some_other|by apply binsx_some_other|by apply binsx_agree|exact Hc|exact Hv|
         exact Hhb|exact Hhby|exact (Hall c)].
  - inversion Hvv as [| | | |??????? Hx]; subst.
    eapply Vn_fv; [|eapply HAm; [by apply SRec|exact Hv|exact Hhb|exact H]].
    intros z Hz. apply Hag. intros ->. apply Hx. simpl in Hz. done.
Qed.

Lemma AB n : Aprop n /\ Bprop n.
Proof.
  induction n as [n IH] using lt_wf_ind.
  assert (Aprop n) as HAn.
  { apply A_step; intros k Hk; by apply IH. }
  split; [done|]. apply B_step; [intros k Hk; by apply IH|done|intros k Hk; by apply IH].
Qed.

Lemma subtime_sound Δ δ0 ρ ρ' :
  subtime_typ Δ δ0 ρ ρ' ->
  forall n W η ξ a hb v, validates (wG W) η Δ -> reach (wG W) (η δ0) hb ->
    Vn n hb ρ η ξ a W v -> Vn n hb ρ' η ξ a W v.
Proof. intros Hs n. exact (proj1 (AB n) _ _ _ _ Hs). Qed.
(* ===== E ===== *)

(* ------------------------------------------------------------------ *)
(* Inv and locations *)

Lemma Inv_alpha V W σ α G l tl i :
  Inv V W σ α G -> wM W !! l = Some (tl, i) -> α !! l = Some tl.
Proof. intros [_ H] Hl. specialize (H l). rewrite Hl in H. by destruct H. Qed.

Lemma Inv_all_abef V W W' σ α G t L :
  wle W W' -> Inv V W' σ α G -> locs_le W t L -> all_abef G α t L.
Proof.
  intros HW HI HL l Hl. destruct (locs_le_mono _ _ _ _ HW HL l Hl) as (tl&i&Hl'&Hr).
  unfold abef. rewrite (Inv_alpha _ _ _ _ _ _ _ _ HI Hl'). destruct HI as [<- _]. done.
Qed.

Lemma all_abef_locs_le V W σ α G t L :
  Inv V W σ α G -> all_abef G α t L -> locs_le W t L.
Proof.
  intros [HG HI] HL l Hl. specialize (HL l Hl). unfold abef in HL. specialize (HI l).
  destruct (wM W !! l) as [[tl i]|] eqn:E.
  - destruct HI as [Ha _]. rewrite Ha in HL. exists tl, i. subst. done.
  - destruct HI as [_ Ha]. rewrite Ha in HL. done.
Qed.

Lemma dis_leaf (G : graph) (α : amap) (t : timestamp) e : disentangled G α (Leaf t) e <-> all_abef G α t (locs e).
Proof. split. - inversion 1; done. - intros. by constructor. Qed.

Lemma rooted_leaf (G : graph) t : rooted G t (Leaf t).
Proof. split; [done|]. intros t' Ht'. simpl in Ht'. apply elem_of_singleton in Ht' as ->. apply reach_refl. Qed.

(* ------------------------------------------------------------------ *)
(* Unfolding E *)

Lemma En_intro_nonval n ρ η ξ W t T e :
  is_val e = false ->
  LE (lvlb n) ρ η ξ W t T e ->
  (forall W' σ α G, wle W W' -> Inv (Vn n) W' σ α G ->
     rooted G t T /\ disentangled G α T e /\ reducible true σ α G T e /\
     forall σ' α' G' T' e', step σ α G T e σ' α' G' T' e' ->
       exists W'', wle W' W'' /\ Inv (LV (lvlb n)) W'' σ' α' G' /\ LE (lvlb n) ρ η ξ W'' t T' e') ->
  En n ρ η ξ W t T e.
Proof.
  intros Hv H1 H2. split; [done|]. intros W' σ α G HW HI.
  destruct (H2 W' σ α G HW HI) as (?&?&?&?). do 2 (split; [done|]).
  destruct e; simpl in Hv; try discriminate; split; done.
Qed.

Lemma En_elim_nonval n ρ η ξ W t T e :
  is_val e = false -> En n ρ η ξ W t T e ->
  forall W' σ α G, wle W W' -> Inv (Vn n) W' σ α G ->
     rooted G t T /\ disentangled G α T e /\ reducible true σ α G T e /\
     forall σ' α' G' T' e', step σ α G T e σ' α' G' T' e' ->
       exists W'', wle W' W'' /\ Inv (LV (lvlb n)) W'' σ' α' G' /\ LE (lvlb n) ρ η ξ W'' t T' e'.
Proof.
  intros Hv [_ H2] W' σ α G HW HI. destruct (H2 W' σ α G HW HI) as (?&?&H3).
  do 2 (split; [done|]). destruct e; simpl in Hv; try discriminate; exact H3.
Qed.

Lemma En_elim_val n ρ η ξ W t T v :
  En n ρ η ξ W t T (Val v) ->
  forall W' σ α G, wle W W' -> Inv (Vn n) W' σ α G ->
     T = Leaf t /\ all_abef G α t (locs v) /\ Vn n t ρ η ξ [] W' v.
Proof.
  intros [_ H2] W' σ α G HW HI. destruct (H2 W' σ α G HW HI) as (_&Hd&->&HV).
  apply dis_leaf in Hd. done.
Qed.

Lemma LE_lvlb_S n : LE (lvlb (S n)) = En n.
Proof. done. Qed.
Lemma LV_lvlb_S n : LV (lvlb (S n)) = Vn n.
Proof. done. Qed.

(* ------------------------------------------------------------------ *)
(* Values *)

Lemma En_val n ρ η ξ W t v :
  Vn n t ρ η ξ [] W v -> locs_le W t (locs v) -> En n ρ η ξ W t (Leaf t) (Val v).
Proof.
  revert W. induction n; intros W HV HL; split.
  - done.
  - intros W' σ α G HW HI. split; [apply rooted_leaf|]. split.
    + apply dis_leaf. eapply Inv_all_abef; eauto.
    + split; [done|]. eapply Vn_mono; eauto.
  - simpl. apply IHn; [by apply Vn_down|done].
  - intros W' σ α G HW HI. split; [apply rooted_leaf|]. split.
    + apply dis_leaf. eapply Inv_all_abef; eauto.
    + split; [done|]. eapply Vn_mono; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Bind *)

Lemma En_bind n K ρ1 η1 ξ1 ρ η ξ W t T e :
  locs_le W t (locs K) ->
  En n ρ1 η1 ξ1 W t T e ->
  (forall m W' v, m <= n -> wle W W' -> Vn m t ρ1 η1 ξ1 [] W' v -> locs_le W' t (locs v) ->
     En m ρ η ξ W' t (Leaf t) (fill_item K (Val v))) ->
  En n ρ η ξ W t T (fill_item K e).
Proof.
  revert W T e. induction n; intros W T e HK HE Hk.
  - destruct (is_val e) eqn:Hv.
    + destruct e; try discriminate.
      apply En_intro_nonval; [apply fill_item_not_val|done|].
      intros W' σ α G HW HI.
      destruct (En_elim_val _ _ _ _ _ _ _ _ HE W' σ α G HW HI) as (->&Hab&HV).
      assert (Hc := Hk 0 W' v (le_n _) HW HV ltac:(eapply all_abef_locs_le; eauto)).
      eapply En_elim_nonval; eauto using fill_item_not_val, wle_refl.
    + apply En_intro_nonval; [apply fill_item_not_val|done|].
      intros W' σ α G HW HI.
      destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv HE W' σ α G HW HI) as (Hr&Hd&Hred&Hst).
      split; [done|]. split.
      * destruct T as [t0|t0 T1 T2].
        -- destruct Hr as [Hrt0 Hrf0]; simpl in Hrt0; subst t0. apply dis_leaf. apply dis_leaf in Hd. intros l Hl.
           apply locs_fill_item in Hl as [Hl|Hl]; [|by apply Hd].
           by apply (Inv_all_abef _ _ _ _ _ _ _ _ HW HI HK).
        -- apply DEBind; [done|]. intros t' Ht'. destruct Hr as [Hrt Hrf].
           simpl in Hrt. subst t0.
           apply (Inv_all_abef _ W' W' _ _ _ _ _ (wle_refl _) HI).
           eapply locs_le_reach; [|by eapply locs_le_mono]. destruct HI as [-> _]. by apply Hrf.
      * split; [by apply RedCtx|]. intros σ' α' G' T' e' Hs.
        destruct (step_fill_inv _ _ _ _ _ _ _ _ _ _ _ Hs Hv) as (e''&Hs'&->).
        destruct (Hst _ _ _ _ _ Hs') as (W''&HW''&HI''&HE''). by exists W''.
  - destruct (is_val e) eqn:Hv.
    + destruct e; try discriminate.
      apply En_intro_nonval; [apply fill_item_not_val| |].
      { simpl. apply IHn; [done|by apply En_down|]. intros. apply Hk; eauto. }
      intros W' σ α G HW HI.
      destruct (En_elim_val _ _ _ _ _ _ _ _ HE W' σ α G HW HI) as (->&Hab&HV).
      assert (Hc := Hk (S n) W' v (le_n _) HW HV ltac:(eapply all_abef_locs_le; eauto)).
      eapply En_elim_nonval; eauto using fill_item_not_val, wle_refl.
    + apply En_intro_nonval; [apply fill_item_not_val| |].
      { simpl. apply IHn; [done|by apply En_down|]. intros. apply Hk; eauto. }
      intros W' σ α G HW HI.
      destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv HE W' σ α G HW HI) as (Hr&Hd&Hred&Hst).
      split; [done|]. split.
      * destruct T as [t0|t0 T1 T2].
        -- destruct Hr as [Hrt0 Hrf0]; simpl in Hrt0; subst t0. apply dis_leaf. apply dis_leaf in Hd. intros l Hl.
           apply locs_fill_item in Hl as [Hl|Hl]; [|by apply Hd].
           by apply (Inv_all_abef _ _ _ _ _ _ _ _ HW HI HK).
        -- apply DEBind; [done|]. intros t' Ht'. destruct Hr as [Hrt Hrf].
           simpl in Hrt. subst t0.
           apply (Inv_all_abef _ W' W' _ _ _ _ _ (wle_refl _) HI).
           eapply locs_le_reach; [|by eapply locs_le_mono]. destruct HI as [-> _]. by apply Hrf.
      * split; [by apply RedCtx|]. intros σ' α' G' T' e' Hs.
        destruct (step_fill_inv _ _ _ _ _ _ _ _ _ _ _ Hs Hv) as (e''&Hs'&->).
        destruct (Hst _ _ _ _ _ Hs') as (W''&HW''&HI''&HE'').
        exists W''. split; [done|]. split; [done|]. simpl in *.
        apply IHn; [|done|].
        { eapply locs_le_mono; [|eauto]. eapply wle_trans; eauto. }
        intros. apply Hk; [lia|eapply wle_trans; [eapply wle_trans|]; eauto|done|done].
Qed.
(* ===== E2 ===== *)

Definition head_redex (e : expr) := forall K e0, e = fill_item K e0 -> is_val e0 = true.

(* A thread at a leaf whose expression is a redex. *)
Lemma En_step n ρ η ξ W t e :
  is_val e = false -> head_redex e -> locs_le W t (locs e) ->
  (forall m W' σ α G, m <= n -> wle W W' -> Inv (Vn m) W' σ α G ->
     reducible true σ α G (Leaf t) e /\
     forall σ' α' G' T' e', sched_step σ α G (Leaf t) e σ' α' G' T' e' ->
       exists W'', wle W' W'' /\ Inv (LV (lvlb m)) W'' σ' α' G' /\ LE (lvlb m) ρ η ξ W'' t T' e') ->
  En n ρ η ξ W t (Leaf t) e.
Proof.
  intros Hv Hr HL. induction n; intros H; apply En_intro_nonval; try done.
  2:{ simpl. apply IHn. intros. apply H; eauto. }
  all: intros W' σ α G HW HI; split; [apply rooted_leaf|]; split;
    [apply dis_leaf; eapply Inv_all_abef; eauto|].
  all: destruct (H _ W' σ α G (le_n _) HW HI) as [Hred Hst]; split; [done|].
  all: intros σ' α' G' T' e' Hs; apply step_leaf_inv in Hs as [(K&e0&e0'&->&Hv0&_)|Hs];
    [by rewrite (Hr K e0) in Hv0|by apply Hst].
Qed.

(* ------------------------------------------------------------------ *)
(* Invariant updates *)

Lemma info_ok_mono k W W' tl s i : wle W W' -> info_ok (Vn k) W tl s i -> info_ok (Vn k) W' tl s i.
Proof.
  intros HW. destruct i; simpl; try done. intros (bs&->&?&Hbs). exists bs. split; [done|]. split; [done|].
  eapply Forall_impl; eauto. intros. by eapply Vn_mono.
Qed.

Lemma Inv_alloc k W σ α G G' l tl i s :
  Inv (Vn k) W σ α G -> σ !! l = None -> G ⊆ G' ->
  info_ok (Vn k) (mkW (<[l:=(tl,i)]> (wM W)) G') tl (Some s) i ->
  wle W (mkW (<[l:=(tl,i)]> (wM W)) G') /\
  Inv (Vn k) (mkW (<[l:=(tl,i)]> (wM W)) G') (<[l:=s]> σ) (<[l:=tl]> α) G'.
Proof.
  intros [HG HI] Hl HGG Hok.
  assert (HWl : wM W !! l = None).
  { specialize (HI l). destruct (wM W !! l) as [[tl0 i0]|]; [|done]. destruct HI as [_ Hok'].
    rewrite Hl in Hok'. destruct i0; simpl in Hok'; try discriminate. by destruct Hok' as (?&?&?). }
  assert (Hle : wle W (mkW (<[l:=(tl,i)]> (wM W)) G')).
  { split; simpl; [by apply insert_subseteq|by subst]. }
  split; [done|]. split; [done|]. intros l'. simpl.
  destruct (decide (l' = l)) as [->|Hne].
  - rewrite !lookup_insert_eq. split; [done|]. done.
  - rewrite !lookup_insert_ne //. specialize (HI l'). destruct (wM W !! l') as [[tl' i']|]; [|done].
    destruct HI as [? Hok']. split; [done|]. by eapply info_ok_mono.
Qed.

Lemma Inv_graph k W σ α G G' :
  Inv (Vn k) W σ α G -> G ⊆ G' ->
  wle W (mkW (wM W) G') /\ Inv (Vn k) (mkW (wM W) G') σ α G'.
Proof.
  intros [HG HI] HGG. assert (Hle : wle W (mkW (wM W) G')) by (split; simpl; [done|by subst]).
  split; [done|]. split; [done|]. intros l. simpl. specialize (HI l).
  destruct (wM W !! l) as [[]|]; [|done]. destruct HI. split; [done|]. by eapply info_ok_mono.
Qed.

(* writing into an array: the value is lowered to the array's timestamp using any
   current element as a witness *)
Lemma Inv_store k W σ α G l tl c bs j v b :
  Inv (Vn k) W σ α G -> wM W !! l = Some (tl, IArr c) -> σ !! l = Some (SBlock bs) ->
  Vn k b (cty c) (ceta c) (cxi c) [] W v ->
  Inv (Vn k) W (<[l:=SBlock (<[j:=v]> bs)]> σ) α G.
Proof.
  intros [HG HI] Hl Hs Hv. split; [done|]. intros l'. pose proof (HI l) as HIl. specialize (HI l').
  rewrite Hl in HIl. destruct HIl as [_ (bs'&Hbs'&Hne&Hall)]. rewrite Hs in Hbs'. injection Hbs' as <-.
  destruct bs as [|v0 bs0]; [done|]. apply Forall_cons in Hall as [Hv0 _].
  destruct (decide (l' = l)) as [->|Hne'].
  - rewrite Hl in HI. rewrite Hl lookup_insert_eq. destruct HI as [? (bs'&Hbs'&_&Hall)].
    split; [done|]. exists (<[j:=v]> (v0::bs0)). split; [done|]. split.
    { intros Heq. apply (f_equal length) in Heq. rewrite length_insert in Heq. done. }
    rewrite Hs in Hbs'. injection Hbs' as <-. apply Forall_insert; [done|].
    eapply Vn_witness; eauto.
  - rewrite lookup_insert_ne //.
Qed.

Lemma Inv_lookup V W σ α G l tl i :
  Inv V W σ α G -> wM W !! l = Some (tl, i) -> info_ok V W tl (σ !! l) i.
Proof. intros [_ HI] Hl. specialize (HI l). rewrite Hl in HI. by destruct HI. Qed.

(* ------------------------------------------------------------------ *)
(* Closure calls *)

Lemma head_redex_call (l : loc) vs : head_redex (Call (Val (VLoc l)) (Val <$> vs)).
Proof.
  intros K e0 HK. destruct K; simpl in HK; try discriminate; injection HK as <- ?.
  - assert (e0 ∈ (Val <$> vs)) as Hin.
    { rewrite H. apply elem_of_app. right. by left. }
    apply list_elem_of_fmap in Hin as (?&->&_). done.
  - done.
Qed.

Lemma locs_call l' (l : loc) vs :
  l' ∈ locs (Call (Val (VLoc l)) (Val <$> vs)) -> l' = l \/ exists v, v ∈ vs /\ l' ∈ locs v.
Proof.
  simpl. rewrite elem_of_union. intros [H|H].
  - left. simpl in H. by apply elem_of_singleton in H.
  - right. apply elem_of_union_list in H as (X&HX&Hl).
    apply list_elem_of_fmap in HX as (e&->&He). apply list_elem_of_fmap in He as (v&->&Hv).
    exists v. done.
Qed.

Lemma LE_lvlb_le m n ρ η ξ W t T e :
  m <= n -> (forall m', m' < n -> En m' ρ η ξ W t T e) -> LE (lvlb m) ρ η ξ W t T e.
Proof. destruct m; [done|]. simpl. intros. apply H0. lia. Qed.

Lemma Val_fmap_inj (vs vs' : list val) : Val <$> vs = Val <$> vs' -> vs = vs'.
Proof.
  revert vs'. induction vs as [|v vs IH]; intros [|v' vs'] H; simpl in H; try discriminate; [done|].
  injection H as -> H. f_equal. by apply IH.
Qed.

Lemma head_step_call_loc_inv (G : graph) t σ α (l : loc) vs σ' α' e' :
  head_step G t σ α (Call (Val (VLoc l)) (Val <$> vs)) σ' α' e' ->
  exists self args body, σ !! l = Some (SClo self args body) /\ σ' = σ /\ α' = α /\
    e' = substs' (zip (self::args) (VLoc l::vs)) body.
Proof.
  intros H. inversion H; subst; repeat match goal with b : bool |- _ => destruct b end; simplify_eq.
  repeat match goal with H : Val <$> _ = Val <$> _ |- _ => apply Val_fmap_inj in H; subst end.
  eauto 10.
Qed.

Lemma sched_step_leaf_inv σ α (G : graph) t e σ' α' G' T' e' :
  sched_step σ α G (Leaf t) e σ' α' G' T' e' ->
  (head_step G t σ α e σ' α' e' /\ G' = G /\ T' = Leaf t) \/
  (exists t1 t2 (v1 v2 : val), e = Par v1 v2 /\ t1 ∉ vertices G /\ t2 ∉ vertices G /\ t1 ≠ t2 /\
     G' = graph_fork G t t1 t2 /\ σ' = σ /\ α' = α /\ T' = Node t (Leaf t1) (Leaf t2) /\
     e' = RunPar (Call v1 [Val VUnit]) (Call v2 [Val VUnit])).
Proof. intros H. inversion H; subst; [left|right]; eauto 20. Qed.

Lemma En_call n W t l vs ρ η ξ tl f xs body :
  wM W !! l = Some (tl, IClo f xs body) -> length xs = length vs ->
  locs_le W t (locs (Call (Val (VLoc l)) (Val <$> vs))) ->
  (forall m W', m < n -> wle W W' ->
     En m ρ η ξ W' t (Leaf t) (substs' (zip (f::xs) (VLoc l::vs)) body)) ->
  En n ρ η ξ W t (Leaf t) (Call (Val (VLoc l)) (Val <$> vs)).
Proof.
  intros Hl Hlen HL Hk. apply En_step; [done|apply head_redex_call|done|].
  intros m W' σ α G Hm HW HI.
  assert (Hσ : σ !! l = Some (SClo f xs body)).
  { assert (Hl' : wM W' !! l = Some (tl, IClo f xs body)) by (destruct HW; eapply lookup_weaken; eauto).
    exact (Inv_lookup _ _ _ _ _ _ _ _ HI Hl'). }
  split.
  - eapply RedSched. apply SchedHead. eapply HeadCallClo; eauto. by rewrite length_fmap.
  - intros σ' α' G' T' e' Hs. apply sched_step_leaf_inv in Hs as [(Hh&->&->)|(?&?&?&?&?&_)]; [|done].
    apply head_step_call_loc_inv in Hh as (?&?&?&Hσ'&->&->&->).
    rewrite Hσ in Hσ'. injection Hσ' as <- <- <-.
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_lvlb_le; [done|]. intros. apply Hk; [lia|done].
Qed.
(* ===== E3 ===== *)

Lemma En_elim_gen n ρ η ξ W t T e W' σ α G :
  En n ρ η ξ W t T e -> wle W W' -> Inv (Vn n) W' σ α G ->
  rooted G t T /\ disentangled G α T e /\ (is_val e = false -> reducible true σ α G T e).
Proof.
  intros HE HW HI. destruct (is_val e) eqn:Hv.
  - destruct e; try discriminate. destruct (En_elim_val _ _ _ _ _ _ _ _ HE _ _ _ _ HW HI) as (->&?&?).
    split; [apply rooted_leaf|]. split; [by apply dis_leaf|done].
  - destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv HE _ _ _ _ HW HI) as (?&?&?&?). done.
Qed.

Lemma En_runpar n W t t1 t2 T1 T2 e1 e2 ρ1 η1 ξ1 ρ2 η2 ξ2 ρ η ξ :
  reach (wG W) t t1 -> reach (wG W) t t2 ->
  En n ρ1 η1 ξ1 W t1 T1 e1 -> En n ρ2 η2 ξ2 W t2 T2 e2 ->
  (forall m W' v1 v2 l, m <= n -> wle W W' -> Vn m t1 ρ1 η1 ξ1 [] W' v1 -> Vn m t2 ρ2 η2 ξ2 [] W' v2 ->
     eqv (wG W') t t1 -> eqv (wG W') t t2 -> wM W' !! l = Some (t, IProd v1 v2) ->
     Vn m t ρ η ξ [] W' (VLoc l)) ->
  En n ρ η ξ W t (Node t T1 T2) (RunPar e1 e2).
Proof.
  revert W T1 T2 e1 e2. induction n; intros W T1 T2 e1 e2 Ht1 Ht2 HE1 HE2 Hk;
    (apply En_intro_nonval; [done| |]).
  1: done.
  2: (simpl; apply IHn; [done|done|by apply En_down|by apply En_down|]; intros; eapply Hk; eauto).
  all: intros W' σ α G HW HI.
  all: destruct (En_elim_gen _ _ _ _ _ _ _ _ _ _ _ _ HE1 HW HI) as ((Hr1&Hf1)&Hd1&Hred1).
  all: destruct (En_elim_gen _ _ _ _ _ _ _ _ _ _ _ _ HE2 HW HI) as ((Hr2&Hf2)&Hd2&Hred2).
  all: assert (HGW : wG W ⊆ G) by (destruct HW, HI; subst; done).
  all: split; [split; [done|]; intros t' Ht'; simpl in Ht'; apply elem_of_union in Ht' as [Ht'|Ht'];
         [eapply (reach_trans _ _ t1); [eapply reach_mono; [exact HGW|exact Ht1]|by apply Hf1]
         |eapply (reach_trans _ _ t2); [eapply reach_mono; [exact HGW|exact Ht2]|by apply Hf2]]|].
  all: split; [by apply DEPar|].
  all: split.
  1,3: (destruct (is_val e1) eqn:Hv1; destruct (is_val e2) eqn:Hv2;
     [ destruct e1; try discriminate; destruct e2; try discriminate;
       destruct (En_elim_val _ _ _ _ _ _ _ _ HE1 _ _ _ _ HW HI) as (->&_&_);
       destruct (En_elim_val _ _ _ _ _ _ _ _ HE2 _ _ _ _ HW HI) as (->&_&_);
       destruct (fresh_loc σ α) as (l&Hl1&Hl2);
       eapply RedSched; eapply SchedJoin; eauto
     | apply RedPar; [right; rewrite Hv2; by intros ?|rewrite Hv1; by intros []|intros _; by apply Hred2]
     | apply RedPar; [left; rewrite Hv1; by intros ?|intros _; by apply Hred1|rewrite Hv2; by intros []]
     | apply RedPar; [left; rewrite Hv1; by intros ?|intros _; by apply Hred1|intros _; by apply Hred2]]).
  all: intros σ' α' G' T' e' Hs.
  all: apply step_runpar_inv in Hs as [(t0&T1'&T2'&T1''&e1'&HT&Hs&->&->)|[(t0&T1'&T2'&T2''&e2'&HT&Hs&->&->)|
         (t1'&t2'&t3&v1&v2&l&HT&->&->&Hl1&Hl2&->&->&->&->&->)]];
       injection HT as HTa HTb HTc; [subst t0 T1' T2'|subst t0 T1' T2'|subst T1 T2 t3].
  (* level 0 *)
  - destruct (is_val e1) eqn:Hv1; [destruct e1; try discriminate; by apply step_val in Hs|].
    destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv1 HE1 _ _ _ _ HW HI) as (_&_&_&Hst).
    destruct (Hst _ _ _ _ _ Hs) as (W''&?&?&_). by exists W''.
  - destruct (is_val e2) eqn:Hv2; [destruct e2; try discriminate; by apply step_val in Hs|].
    destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv2 HE2 _ _ _ _ HW HI) as (_&_&_&Hst).
    destruct (Hst _ _ _ _ _ Hs) as (W''&?&?&_). by exists W''.
  - assert (Hσl : σ !! l = None) by (by apply not_elem_of_dom).
    destruct (Inv_alloc 0 W' σ α G (graph_join G t1' t2' t) l t (IProd v1 v2) (SProd v1 v2) HI Hσl
                (graph_join_sub _ _ _ _) eq_refl) as [HW' HI'].
    eexists. split; [done|]. split; [by apply Inv_lvlb|done].
  (* level S n *)
  - destruct (is_val e1) eqn:Hv1; [destruct e1; try discriminate; by apply step_val in Hs|].
    destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv1 HE1 _ _ _ _ HW HI) as (_&_&_&Hst).
    destruct (Hst _ _ _ _ _ Hs) as (W''&HW''&HI''&HE''). exists W''. split; [done|]. split; [done|].
    assert (wle W W'') by (eapply wle_trans; eauto).
    simpl. apply IHn; [eapply reach_mono; [apply H|done]|eapply reach_mono; [apply H|done]|done| |].
    + apply En_down. eapply En_mono; eauto.
    + intros. eapply Hk; eauto. eapply wle_trans; eauto.
  - destruct (is_val e2) eqn:Hv2; [destruct e2; try discriminate; by apply step_val in Hs|].
    destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv2 HE2 _ _ _ _ HW HI) as (_&_&_&Hst).
    destruct (Hst _ _ _ _ _ Hs) as (W''&HW''&HI''&HE''). exists W''. split; [done|]. split; [done|].
    assert (wle W W'') by (eapply wle_trans; eauto).
    simpl. apply IHn; [eapply reach_mono; [apply H|done]|eapply reach_mono; [apply H|done]| |done|].
    + apply En_down. eapply En_mono; eauto.
    + intros. eapply Hk; eauto. eapply wle_trans; eauto.
  - destruct (En_elim_val _ _ _ _ _ _ _ _ HE1 _ _ _ _ HW HI) as (Ht1'&_&HV1).
    destruct (En_elim_val _ _ _ _ _ _ _ _ HE2 _ _ _ _ HW HI) as (Ht2'&_&HV2).
    injection Ht1' as ->. injection Ht2' as ->.
    assert (Hσl : σ !! l = None) by (by apply not_elem_of_dom).
    destruct (Inv_alloc (S n) W' σ α G (graph_join G t1 t2 t) l t (IProd v1 v2) (SProd v1 v2) HI Hσl
                (graph_join_sub _ _ _ _) eq_refl) as [HW' HI'].
    eexists. split; [done|]. split; [by apply Inv_lvlb|].
    simpl. apply En_val.
    + eapply Hk; [lia|eapply wle_trans; eauto| | | | |].
      * apply Vn_down. eapply Vn_mono; eauto.
      * apply Vn_down. eapply Vn_mono; eauto.
      * split; [eapply reach_mono; [|apply Ht1]; destruct HW'; simpl in *; set_solver|].
        apply reach_edge. apply graph_join_edge1.
      * split; [eapply reach_mono; [|apply Ht2]; destruct HW'; simpl in *; set_solver|].
        apply reach_edge. apply graph_join_edge2.
      * simpl. apply lookup_insert_eq.
    + intros l' Hl'. simpl in Hl'. unfold locs, location_val in Hl'. simpl in Hl'. apply elem_of_singleton in Hl' as ->.
      exists t, (IProd v1 v2). split; [apply lookup_insert_eq|apply reach_refl].
Qed.
(* ===== E4 ===== *)

(* ------------------------------------------------------------------ *)
(* Location bound *)

(* ------------------------------------------------------------------ *)
(* Purity *)

Lemma very_pure_subst x v e : very_pure e = true -> very_pure (subst x v e) = true.
Proof.
  induction e using expr_nind; simpl; intros Hvp; try done;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    repeat case_decide; simpl; repeat (apply andb_true_intro; split); eauto.
Qed.

Lemma very_pure_ssubst γ e : very_pure e = true -> very_pure (ssubst γ e) = true.
Proof.
  revert γ. induction e using expr_nind; simpl; intros γ Hvp; try done;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    try (destruct (γ !! x)); simpl; repeat (apply andb_true_intro; split); eauto.
Qed.

Lemma very_pure_fill K e :
  very_pure (fill_item K e) = true ->
  very_pure e = true /\ forall e', very_pure e' = true -> very_pure (fill_item K e') = true.
Proof.
  destruct K; simpl; intros Hvp; try done;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    split; try done; intros e' He'; repeat (apply andb_true_intro; split); done.
Qed.

Definition not_block (s : storable) := match s with SBlock _ => False | _ => True end.

Definition pure_heap (σ σ' : store) :=
  forall l, σ' !! l ≠ σ !! l -> σ !! l = None /\ exists s, σ' !! l = Some s /\ not_block s.

Lemma pure_head_step (G : graph) t σ α e σ' α' e' :
  very_pure e = true -> head_step G t σ α e σ' α' e' ->
  very_pure e' = true /\ pure_heap σ σ'.
Proof.
  intros Hvp Hs. inversion Hs; subst; simpl in Hvp;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    try discriminate.
  all: try (split; [done|intros l Hl; done]).
  all: try (destruct b; simpl in *; try discriminate).
  all: try (split; [try done|]).
  all: try (destruct x; simpl; [done|]; by apply very_pure_subst).
  all: try (intros l' Hl'; destruct (decide (l' = l)) as [->|Hne];
            [split; [by apply not_elem_of_dom|eexists; split; [apply lookup_insert_eq|done]]
            |by rewrite lookup_insert_ne in Hl']).
  all: intros l Hl; done.
Qed.

Lemma pure_step σ α (G : graph) t e σ' α' G' T' e' :
  very_pure e = true -> step σ α G (Leaf t) e σ' α' G' T' e' ->
  T' = Leaf t /\ G' = G /\ very_pure e' = true /\ pure_heap σ σ'.
Proof.
  intros Hvp Hs. remember (Leaf t) as T eqn:HT. revert Hvp HT.
  induction Hs; intros Hvp HT; subst; try discriminate.
  - apply sched_step_leaf_inv in H as [(Hh&->&->)|(?&?&?&?&->&_)]; [|done].
    destruct (pure_head_step _ _ _ _ _ _ _ _ Hvp Hh). done.
  - apply very_pure_fill in Hvp as [Hvp Hk]. destruct (IHHs Hvp eq_refl) as (->&->&?&?).
    split; [done|]. split; [done|]. split; [by apply Hk|done].
Qed.

Lemma world_unique V V1 V2 W W1 W2 σ α G σ' α' G' :
  Inv V W σ α G -> wle W W1 -> wle W W2 -> Inv V1 W1 σ' α' G' -> Inv V2 W2 σ' α' G' ->
  pure_heap σ σ' -> W1 = W2.
Proof.
  intros [_ HI] [HM1 _] [HM2 _] [HG1 HI1] [HG2 HI2] Hp.
  destruct W1 as [M1 G1], W2 as [M2 G2]; simpl in *; subst. f_equal.
  apply map_eq. intros l. specialize (HI l). specialize (HI1 l). specialize (HI2 l).
  destruct (wM W !! l) as [[tl i]|] eqn:E.
  - rewrite (lookup_weaken _ _ _ _ E HM1) (lookup_weaken _ _ _ _ E HM2) //.
  - destruct HI as [Hσ _].
    destruct (M1 !! l) as [[t1 i1]|], (M2 !! l) as [[t2 i2]|]; try done.
    + destruct HI1 as [Ha1 Ho1], HI2 as [Ha2 Ho2]. rewrite Ha1 in Ha2. injection Ha2 as ->.
      destruct (σ' !! l) as [s|] eqn:Es.
      * assert (Hne : σ' !! l ≠ σ !! l) by (rewrite Es Hσ; done).
        destruct (Hp l Hne) as [_ (s'&Hs&Hnb)]. rewrite Es in Hs. injection Hs as <-. rewrite ?Es in Ho1 Ho2.
        destruct i1, i2; simpl in *; try (destruct Ho1 as (?&?&?)); try (destruct Ho2 as (?&?&?));
          simplify_eq; done.
      * destruct i1; simpl in Ho1; try discriminate. by destruct Ho1 as (?&?&?).
    + destruct HI1 as [_ Ho1], HI2 as [Hσ' _]. rewrite Hσ' in Ho1.
      destruct i1; simpl in Ho1; try discriminate. by destruct Ho1 as (?&?&?).
    + destruct HI2 as [_ Ho2], HI1 as [Hσ' _]. rewrite Hσ' in Ho2.
      destruct i2; simpl in Ho2; try discriminate. by destruct Ho2 as (?&?&?).
Qed.

Lemma En_forall_pure n x k ρ η ξ W t e :
  very_pure e = true ->
  (forall c, En n ρ η (binsx x c ξ) W t (Leaf t) e) ->
  En n (TForall x k ρ) η ξ W t (Leaf t) e.
Proof.
  revert W e. induction n; intros W e Hvp HE.
  1: assert (HLE : LE (lvlb 0) (TForall x k ρ) η ξ W t (Leaf t) e) by done.
  2: assert (HLE : LE (lvlb (S n)) (TForall x k ρ) η ξ W t (Leaf t) e) by
       (simpl; apply IHn; [done|intros c; apply En_down, HE]).
  all: set (c0 := SC (TBase TBUnit) η ξ).
  all: destruct (is_val e) eqn:Hv.
  1,3: destruct e; try discriminate.
  1,2: split; [exact HLE|];
    intros W' σ α G HW HI;
    destruct (En_elim_val _ _ _ _ _ _ _ _ (HE c0) W' σ α G HW HI) as (_&Hab&_);
    split; [apply rooted_leaf|]; split; [by apply dis_leaf|]; split; [done|];
    constructor; intros c; by destruct (En_elim_val _ _ _ _ _ _ _ _ (HE c) W' σ α G HW HI) as (_&_&?).
  all: apply En_intro_nonval; [done|exact HLE|].
  all: intros W' σ α G HW HI.
  all: destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv (HE c0) W' σ α G HW HI) as (?&?&?&Hst0).
  all: do 3 (split; [done|]).
  all: intros σ' α' G' T' e' Hs.
  all: destruct (pure_step _ _ _ _ _ _ _ _ _ _ Hvp Hs) as (->&->&Hvp'&Hp).
  all: destruct (Hst0 _ _ _ _ _ Hs) as (W''&HW''&HI''&_).
  all: exists W''; split; [done|]; split; [done|].
  1: done.
  simpl. apply IHn; [done|]. intros c.
  destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv (HE c) W' σ α G HW HI) as (_&_&_&Hstc).
  destruct (Hstc _ _ _ _ _ Hs) as (Wc&HWc&HIc&HEc).
  rewrite (world_unique _ _ _ _ _ _ _ _ _ _ _ _ HI HW'' HWc HI'' HIc Hp). done.
Qed.
(* ===== F0 ===== *)
Notation ST := sem_typed.

Definition ctxok (δ : stimestamp) (Δ : constraints) (Γ : env) n W t η ξ γ :=
  eqv (wG W) (η δ) t /\ (forall y, reach (wG W) (η y) t) /\
  validates (wG W) η Δ /\ env_ok n W t η ξ Γ γ.

Lemma sem_typed_intro δ Δ Ω Γ e ρ :
  (forall n W t η ξ γ, ctxok δ Δ Γ n W t η ξ γ -> En n ρ η ξ W t (Leaf t) (ssubst γ e)) ->
  sem_typed δ Δ Ω Γ e ρ.
Proof. intros H n W t η ξ γ H1 H2 H3 H4. apply H. exact (conj H1 (conj H2 (conj H3 H4))). Qed.

Lemma sem_typed_elim δ Δ Ω Γ e ρ n W t η ξ γ :
  sem_typed δ Δ Ω Γ e ρ -> ctxok δ Δ Γ n W t η ξ γ -> En n ρ η ξ W t (Leaf t) (ssubst γ e).
Proof. intros H (?&?&?&?). by apply H. Qed.

Lemma ctxok_mono δ Δ Γ n W t η ξ γ m W' :
  ctxok δ Δ Γ n W t η ξ γ -> m <= n -> wle W W' -> ctxok δ Δ Γ m W' t η ξ γ.
Proof.
  intros (H1&H2&H3&H5&H6) Hm HW. pose proof (proj2 HW) as HG.
  split; [by eapply eqv_mono|]. split; [intros; by eapply reach_mono|].
  split; [by eapply validates_mono|].
  split.
  - intros x ρ Hx. destruct (H5 x ρ Hx) as (v&?&?). exists v. split; [done|].
    eapply Vn_mono; [done|]. by eapply Vn_le.
  - intros x v Hx. eapply locs_le_mono; eauto.
Qed.

Lemma ctxok_locs δ Δ Γ n W t η ξ γ e :
  ctxok δ Δ Γ n W t η ξ γ -> locs e = ∅ -> locs_le W t (locs (ssubst γ e)).
Proof.
  intros (_&_&_&_&Hγ) He l Hl. apply locs_ssubst in Hl as [Hl|(x&v&Hx&Hl)].
  - rewrite He in Hl. set_solver.
  - by apply (Hγ x v).
Qed.

Lemma ctxok_V δ Δ Γ n W t η ξ γ ρ a v :
  ctxok δ Δ Γ n W t η ξ γ -> Vn n t ρ η ξ a W v -> locs_le W t (locs v).
Proof. intros _ HV. eapply Vn_locs; eauto. Qed.

Lemma locs_le_fill W t K (e : expr) : locs_le W t (locs (fill_item K e)) -> locs_le W t (locs K).
Proof. intros H l Hl. apply H. apply locs_fill_item. by left. Qed.

Lemma locs_le_fill_inner W t K (e : expr) : locs_le W t (locs (fill_item K e)) -> locs_le W t (locs e).
Proof. intros H l Hl. apply H. apply locs_fill_item. by right. Qed.

Lemma locs_le_fill_val W t K (v : val) :
  locs_le W t (locs K) -> locs_le W t (locs v) -> locs_le W t (locs (fill_item K (Val v))).
Proof. intros H1 H2 l Hl. apply locs_fill_item in Hl as [Hl|Hl]; [by apply H1|by apply H2]. Qed.

(* Binding a subexpression evaluated in the same context *)
Lemma En_bind_ctx δ Δ Γ n W t η ξ γ K e1 ρ1 ρ e :
  ctxok δ Δ Γ n W t η ξ γ ->
  locs_le W t (locs K) ->
  En n ρ1 η ξ W t (Leaf t) e1 ->
  (forall m W' v, m <= n -> wle W W' -> ctxok δ Δ Γ m W' t η ξ γ ->
     Vn m t ρ1 η ξ [] W' v -> locs_le W' t (locs v) -> locs_le W' t (locs K) ->
     En m ρ η ξ W' t (Leaf t) (fill_item K (Val v))) ->
  e = fill_item K e1 ->
  En n ρ η ξ W t (Leaf t) e.
Proof.
  intros Hc HK HE Hk ->. eapply En_bind; [done|done|].
  intros m W' v Hm HW HV HL. apply Hk; eauto using ctxok_mono, locs_le_mono.
Qed.

(* A deterministic head redex that does not touch the heap *)
Lemma En_pure n ρ η ξ W t e e' :
  is_val e = false -> head_redex e -> locs_le W t (locs e) ->
  (forall v1 v2, e ≠ Par v1 v2) ->
  (forall (G : graph) σ α, head_step G t σ α e σ α e') ->
  (forall (G : graph) σ α σ' α' e'', head_step G t σ α e σ' α' e'' -> σ' = σ /\ α' = α /\ e'' = e') ->
  (forall m W', m < n -> wle W W' -> En m ρ η ξ W' t (Leaf t) e') ->
  En n ρ η ξ W t (Leaf t) e.
Proof.
  intros Hv Hr HL Hp Hs Hdet Hk. apply En_step; [done|done|done|].
  intros m W' σ α G Hm HW HI. split.
  - eapply RedSched. apply SchedHead. apply Hs.
  - intros σ' α' G' T' e'' Hst. apply sched_step_leaf_inv in Hst as [(Hh&->&->)|(?&?&?&?&He&_)];
      [|by destruct (Hp _ _ He)].
    destruct (Hdet _ _ _ _ _ _ Hh) as (->&->&->).
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_lvlb_le; [done|]. intros. apply Hk; [lia|done].
Qed.
(* ===== F1 ===== *)


(* helpers *)
Lemma Vn_bool_inv n hb η ξ a W v : Vn n hb (TBase TBBool) η ξ a W v -> exists b : bool, v = VBool b.
Proof. inversion 1; eauto. Qed.
Lemma Vn_int_inv n hb η ξ a W v : Vn n hb (TBase TBInt) η ξ a W v -> exists i : Z, v = VInt i.
Proof. inversion 1; eauto. Qed.
Lemma Vn_forall_inv n hb x k ρ η ξ a W v :
  Vn n hb (TForall x k ρ) η ξ a W v -> forall c, Vn n hb ρ η (binsx x c ξ) a W v.
Proof. inversion 1; subst; eauto. Qed.

Lemma ctxok_locs_del δ Δ Γ n W t η ξ γ e x :
  ctxok δ Δ Γ n W t η ξ γ -> locs e = ∅ -> locs_le W t (locs (ssubst (bdelete x γ) e)).
Proof.
  intros (_&_&_&_&Hγ) He l Hl. apply locs_ssubst in Hl as [Hl|(y&v&Hy&Hl)].
  - rewrite He in Hl. set_solver.
  - rewrite lookup_bdelete in Hy. case_bool_decide; [done|]. by apply (Hγ y v).
Qed.

Lemma Vn_base_locs n hb b η ξ a W v t : Vn n hb (TBase b) η ξ a W v -> locs_le W t (locs v).
Proof. inversion 1; intros l Hl; simpl in Hl; set_solver. Qed.

Lemma fold_union_lookup (f : typ -> gset string) (Γ : gmap string typ) x ρ0 :
  Γ !! x = Some ρ0 -> f ρ0 ⊆ map_fold (fun _ y acc => f y ∪ acc) ∅ Γ.
Proof.
  revert x ρ0. apply (map_fold_weak_ind (fun r m => forall x ρ0, m !! x = Some ρ0 -> f ρ0 ⊆ r)).
  - intros x ρ0 H. by rewrite lookup_empty in H.
  - intros i y m r Hi IH x ρ0 H. destruct (decide (x = i)) as [->|Hne].
    + rewrite lookup_insert_eq in H. simplify_eq. set_solver.
    + rewrite lookup_insert_ne in H; try congruence. specialize (IH _ _ H). set_solver.
Qed.

Lemma F1_elem_of_fv_constraints a b Δ :
  (a, b) ∈ Δ -> a ∈ fv_constraints Δ /\ b ∈ fv_constraints Δ.
Proof.
  unfold fv_constraints. revert a b.
  apply (set_fold_ind_L (fun (r : gset string) (X : constraints) =>
    forall a b, (a, b) ∈ X -> a ∈ r /\ b ∈ r)).
  - intros a b. set_solver.
  - intros [p q] X r _ IH a b Hab. apply elem_of_union in Hab as [Hab|Hab].
    + apply elem_of_singleton in Hab. simplify_eq. set_solver.
    + destruct (IH a b Hab). set_solver.
Qed.

Lemma F1_validates_fv G G' f1 f2 Δ :
  (forall y, y ∈ fv_constraints Δ -> eqv G (f1 y) (f2 y)) -> G ⊆ G' ->
  validates G' f1 Δ <-> validates G' f2 Δ.
Proof.
  intros Hf HG. split; intros Hv a b Hab; destruct (F1_elem_of_fv_constraints a b Δ Hab) as [Ha Hb];
    specialize (Hv a b Hab); destruct (Hf a Ha) as [Ha1 Ha2]; destruct (Hf b Hb) as [Hb1 Hb2];
    eapply reach_trans; (eapply reach_trans; [|exact Hv]) || idtac; eapply reach_mono; eauto.
Qed.

Ltac kill_proj := match goal with b : bool |- _ => destruct b; discriminate end.
Ltac solve_head_redex := let K := fresh "K" in let e0 := fresh "e0" in let H := fresh "H" in
  intros K e0 H; destruct K; simpl in H; simplify_eq; done.

Lemma compat_var δ Δ Ω Γ (x:string) ρ : Γ !! x = Some ρ -> ST δ Δ Ω Γ x ρ.
Proof.
  intros Hx. apply sem_typed_intro. intros n W t η ξ γ Hc.
  destruct Hc as (_&_&_&Hg1&Hg2). destruct (Hg1 x ρ Hx) as (v&Hv&HV).
  simpl. rewrite Hv. apply En_val; [done|]. by eapply Hg2.
Qed.

Lemma compat_unit δ Δ Ω Γ : ST δ Δ Ω Γ VUnit TBUnit.
Proof.
  apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  apply En_val; [constructor|]. intros l Hl; simpl in Hl; set_solver.
Qed.

Lemma compat_int δ Δ Ω Γ i : ST δ Δ Ω Γ (VInt i) TBInt.
Proof.
  apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  apply En_val; [constructor|]. intros l Hl; simpl in Hl; set_solver.
Qed.

Lemma compat_bool δ Δ Ω Γ b : ST δ Δ Ω Γ (VBool b) TBBool.
Proof.
  apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  apply En_val; [constructor|]. intros l Hl; simpl in Hl; set_solver.
Qed.

Lemma compat_weakcons δ Δ Δ' Ω Γ e ρ : ST δ Δ Ω Γ e ρ -> Δ ⊆ Δ' -> ST δ Δ' Ω Γ e ρ.
Proof.
  intros H HΔ. apply sem_typed_intro. intros n W t η ξ γ (H1&H2&H3&H4).
  eapply sem_typed_elim; [done|]. split; [done|]. split; [done|].
  split; [|done]. intros a b Hab. apply H3. set_solver.
Qed.

Lemma compat_weakenv δ Δ Ω Γ Γ' e ρ : ST δ Δ Ω Γ e ρ -> Γ ⊆ Γ' -> ST δ Δ Ω Γ' e ρ.
Proof.
  intros H HΓ. apply sem_typed_intro. intros n W t η ξ γ (H1&H2&H3&H5&H6).
  eapply sem_typed_elim; [done|]. do 3 (split; [done|]). split; [|done].
  intros x ρ' Hx. apply H5. by eapply lookup_weaken.
Qed.

Lemma compat_getinfo δ Δ Ω Γ x ρ' e ρ δ' :
  Γ !! x = Some ρ' -> simple_root ρ' = Some δ' -> ST δ (Δ ∪ {[(δ',δ)]}) Ω Γ e ρ -> ST δ Δ Ω Γ e ρ.
Proof.
  intros _ _ H. apply sem_typed_intro. intros n W t η ξ γ (H1&H2&H3&H4).
  eapply sem_typed_elim; [done|]. split; [done|]. split; [done|]. split; [|done].
  intros a b Hab. apply elem_of_union in Hab as [Hab|Hab]; [by apply H3|].
  apply elem_of_singleton in Hab. simplify_eq.
  eapply reach_trans; [apply H2|]. apply H1.
Qed.

Lemma compat_subtime δ Δ Ω Γ e ρ ρ' : ST δ Δ Ω Γ e ρ -> subtime_typ Δ δ ρ ρ' -> ST δ Δ Ω Γ e ρ'.
Proof.
  intros H Hs. apply sem_typed_intro. intros n W t η ξ γ Hc.
  eapply En_post; [|by eapply sem_typed_elim]. intros m W' v Hm HW HV.
  destruct Hc as (H1&_&H3&_).
  eapply subtime_sound; [done| | |done].
  - eapply validates_mono; [apply HW|done].
  - eapply reach_mono; [apply HW|apply H1].
Qed.

Lemma compat_beta δ Δ Ω Γ e ρ ρ' :
  (beta_typ ρ ρ' \/ beta_typ ρ' ρ) -> ST δ Δ Ω Γ e ρ' -> ST δ Δ Ω Γ e ρ.
Proof.
  intros Hb H. apply sem_typed_intro. intros n W t η ξ γ Hc.
  eapply En_post; [|by eapply sem_typed_elim]. intros m W' v Hm HW HV.
  destruct Hb as [Hb|Hb].
  - eapply (SE_beta _ _ η ξ Hb m W' t [] [] v); [apply empty_subseteq|constructor|done].
  - eapply (SE_beta _ _ η ξ Hb m W' t [] [] v); [apply empty_subseteq|constructor|done].
Qed.

Lemma compat_alpha δ Δ Ω Γ e ρ ρ' : alpha_typ ρ ρ' -> ST δ Δ Ω Γ e ρ' -> ST δ Δ Ω Γ e ρ.
Proof.
  intros Hb H. apply sem_typed_intro. intros n W t η ξ γ Hc.
  eapply En_post; [|by eapply sem_typed_elim]. intros m W' v Hm HW HV.
  eapply (SE_alpha _ _ η ξ Hb m W' t [] [] v); [apply empty_subseteq|constructor|done].
Qed.

Lemma compat_alphat δ Δ Ω Γ e ρ ρ' : alphat_typ ρ ρ' -> ST δ Δ Ω Γ e ρ' -> ST δ Δ Ω Γ e ρ.
Proof.
  intros Hb H. apply sem_typed_intro. intros n W t η ξ γ Hc.
  eapply En_post; [|by eapply sem_typed_elim]. intros m W' v Hm HW HV.
  eapply (SE_alphat _ _ η ξ Hb m W' t [] [] v); [apply empty_subseteq|constructor|done].
Qed.

Lemma compat_alphajudg δ' δ Δ Ω Γ e ρ :
  δ' ∉ {[δ]} ∪ fv_constraints Δ ∪ fv_env Γ ∪ fv_typ ρ ->
  δ' ∉ bv_env Γ ∪ bv_typ ρ -> δ ∉ bv_env Γ ∪ bv_typ ρ ->
  ST δ' (tsubst_constraints {[δ := δ']} Δ) Ω (tsubst_typ {[δ := δ']} <$> Γ) e (tsubst_typ {[δ := δ']} ρ) ->
  ST δ Δ Ω Γ e ρ.
Proof.
  intros Hd1 Hd2 _ H. apply sem_typed_intro. intros n W t η ξ γ (H1&H2&H3&H5&H6).
  set (m := {[δ := δ']} : gmap string string).
  set (η' := fun y => if bool_decide (y = δ') then η δ else η y).
  assert (Hkey : forall y, y ≠ δ' -> η' (find_opt m y) = η y).
  { intros y Hy. rewrite /find_opt /m. destruct (decide (y = δ)) as [->|Hne].
    - rewrite lookup_singleton_eq /=. rewrite /η' bool_decide_true //.
    - rewrite lookup_singleton_ne //=. rewrite /η' bool_decide_false //. }
  assert (Htr : forall ρ0, δ' ∉ bv_typ ρ0 -> δ' ∉ fv_typ ρ0 -> forall k hb W' v,
             Vn k hb (tsubst_typ m ρ0) η' ξ [] W' v <-> Vn k hb ρ0 η ξ [] W' v).
  { intros ρ0 Hb Hf k hb W' v.
    assert (HS : SEG ∅ (tsubst_typ m ρ0) η' ξ ρ0 (fun y => η' (find_opt m y)) ξ).
    { apply SE_tsubst. intros k0 y Hk. rewrite /m in Hk. apply lookup_singleton_Some in Hk.
      destruct Hk as [_ <-]. done. }
    assert (HS2 : SEG ∅ ρ0 (fun y => η' (find_opt m y)) ξ ρ0 η ξ).
    { apply SE_fv; [|done]. intros y Hy. assert (y ≠ δ') by (intros ->; done).
      rewrite Hkey //. apply eqv_refl. }
    apply (SEG_trans _ _ _ _ _ _ _ _ _ _ HS HS2 k W' hb [] [] v); [apply empty_subseteq|constructor]. }
  eapply En_post; [|eapply (sem_typed_elim _ _ _ _ _ _ _ _ _ η' ξ γ H)].
  { intros k W' v _ _ HV. apply Htr in HV; [done|set_solver|set_solver]. }
  split; [rewrite /η' bool_decide_true //|].
  split; [intros y; rewrite /η'; case_bool_decide; apply H2|].
  split.
  { apply validates_tsubst.
    apply (F1_validates_fv (wG W) (wG W) (fun y => η' (find_opt m y)) η Δ); [|done|done].
    intros y Hy. assert (y ≠ δ') by (intros ->; set_solver). rewrite Hkey //. apply eqv_refl. }
  split; [|done].
  intros x ρx Hx. rewrite lookup_fmap in Hx. destruct (Γ !! x) as [ρ0|] eqn:E; simplify_eq/=.
  destruct (H5 x ρ0 E) as (v&Hv&HV). exists v. split; [done|].
  assert (bv_typ ρ0 ⊆ bv_env Γ) by exact (fold_union_lookup bv_typ Γ x ρ0 E).
  assert (fv_typ ρ0 ⊆ fv_env Γ) by exact (fold_union_lookup fv_typ Γ x ρ0 E).
  apply Htr; [set_solver|set_solver|done].
Qed.

Lemma compat_tapp δ Δ Ω Γ e ρ ρ' x k :
  fv_typ ρ' ## bv_typ ρ -> fvv_typ ρ' ## bvv_typ ρ ->
  ST δ Δ Ω Γ e (TForall (BNamed x) k ρ) -> ST δ Δ Ω Γ e (vsubst_typ x ρ' ρ).
Proof.
  intros H1 H2 H. apply sem_typed_intro. intros n W t η ξ γ Hc.
  eapply En_post; [|by eapply sem_typed_elim]. intros m W' v Hm HW HV.
  eapply Vn_forall_inv with (c := SC ρ' η ξ) in HV.
  eapply (SE_vsubst x ρ' ρ η ξ H1 H2 m W' t [] [] v); [apply empty_subseteq|constructor|done].
Qed.

Lemma compat_tabs δ Δ Ω Γ e ρ x k :
  very_pure e -> binder_set x ## fvv_env Γ ->
  ST δ Δ (binsert x k Ω) Γ e ρ -> ST δ Δ Ω Γ e (TForall x k ρ).
Proof.
  intros Hvp Hx H. apply sem_typed_intro. intros n W t η ξ γ (H1&H2&H3&H5&H6).
  apply En_forall_pure; [apply very_pure_ssubst; by apply Is_true_true|]. intros c.
  eapply sem_typed_elim; [done|]. do 3 (split; [done|]). split; [|done].
  intros y ρy Hy. destruct (H5 y ρy Hy) as (v&Hv&HV). exists v. split; [done|].
  assert (Hf : fvv_typ ρy ⊆ fvv_env Γ) by exact (fold_union_lookup fvv_typ Γ y ρy Hy).
  assert (HS : SEG ∅ ρy η ξ ρy η (binsx x c ξ)).
  { apply SE_fv; [intros; apply eqv_refl|]. intros z Hz.
    destruct x as [|x]; [done|]. simpl. rewrite bool_decide_false //.
    intros ->. simpl in Hx. set_solver. }
  apply (HS n W t [] [] v); [apply empty_subseteq|constructor|done].
Qed.

Lemma compat_callprim δ Δ Ω Γ ρ1 ρ2 ρ p e1 e2 :
  locs e1 = ∅ -> locs e2 = ∅ ->
  prim_typed p ρ1 ρ2 ρ -> ST δ Δ Ω Γ e1 ρ1 -> ST δ Δ Ω Γ e2 ρ2 -> ST δ Δ Ω Γ (CallPrim p e1 e2) ρ.
Proof.
  intros He1 He2 Hp H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply En_bind_ctx with (K := CtxCallPrim1 p (ssubst γ e2)) (e1 := ssubst γ e1);
    [done|apply (ctxok_locs _ _ _ _ _ _ _ _ _ e2 Hc He2)|by eapply sem_typed_elim| |done].
  intros m W' v1 Hm HW Hc' HV1 HL1 _. simpl.
  eapply En_bind_ctx with (K := CtxCallPrim2 p v1) (e1 := ssubst γ e2);
    [done|exact HL1|by eapply sem_typed_elim| |done].
  intros m' W'' v2 Hm' HW' Hc'' HV2 HL2 HK2. simpl.
  assert (HV1' : Vn m' t ρ1 η ξ [] W'' v1) by (eapply Vn_le; [done|by eapply Vn_mono]).
  assert (Hv : exists v, eval_call_prim p v1 v2 = Some v /\ Vn m' t ρ η ξ [] W'' v /\ locs v = ∅).
  { destruct p; simpl in Hp.
    - destruct Hp as [-> ->]. eexists. split; [done|]. split; [constructor|done].
    - destruct Hp as (->&->&->).
      destruct (Vn_bool_inv _ _ _ _ _ _ _ HV1') as [b1 ->]. destruct (Vn_bool_inv _ _ _ _ _ _ _ HV2) as [b2 ->].
      eexists. split; [done|]. split; [constructor|done].
    - destruct Hp as (->&->&->).
      destruct (Vn_int_inv _ _ _ _ _ _ _ HV1') as [b1 ->]. destruct (Vn_int_inv _ _ _ _ _ _ _ HV2) as [b2 ->].
      eexists. split; [done|]. split; [constructor|done].
    - destruct Hp as (->&->&->).
      destruct (Vn_int_inv _ _ _ _ _ _ _ HV1') as [b1 ->]. destruct (Vn_int_inv _ _ _ _ _ _ _ HV2) as [b2 ->].
      eexists. split; [done|]. split; [constructor|done]. }
  destruct Hv as (v&Hev&HV&HLv).
  apply En_pure with (e' := Val v).
  - done.
  - solve_head_redex.
  - apply (locs_le_fill_val _ _ (CtxCallPrim2 p v1)); done.
  - done.
  - intros. by constructor.
  - intros G σ α σ' α' e'' Hs. inversion Hs; subst; try kill_proj. match goal with H : eval_call_prim _ _ _ = Some _ |- _ => rewrite Hev in H end. by simplify_eq.
  - intros m0 W0 Hm0 HW0. apply En_val; [by eapply Vn_le; [|by eapply Vn_mono]; lia|].
    rewrite HLv. intros l Hl; set_solver.
Qed.

Lemma compat_let δ Δ Ω Γ x e1 e2 ρ ρ' :
  locs e1 = ∅ -> locs e2 = ∅ ->
  ST δ Δ Ω Γ e1 ρ' -> ST δ Δ Ω (binsert x ρ' Γ) e2 ρ -> ST δ Δ Ω Γ (Let x e1 e2) ρ.
Proof.
  intros He1 He2 H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply En_bind_ctx with (K := CtxLet x (ssubst (bdelete x γ) e2)) (e1 := ssubst γ e1);
    [done|apply (ctxok_locs_del _ _ _ _ _ _ _ _ _ e2 x Hc He2)|by eapply sem_typed_elim| |done].
  intros m W' v1 Hm HW Hc' HV1 HL1 HK. simpl.
  apply En_pure with (e' := ssubst (binsert x v1 γ) e2).
  - done.
  - solve_head_redex.
  - apply (locs_le_fill_val _ _ (CtxLet x (ssubst (bdelete x γ) e2))); done.
  - done.
  - intros. rewrite -subst'_ssubst_bdelete. by constructor.
  - intros G σ α σ' α' e'' Hs. inversion Hs; subst; try kill_proj. by rewrite subst'_ssubst_bdelete.
  - intros m0 W0 Hm0 HW0. eapply sem_typed_elim; [done|].
    destruct (ctxok_mono _ _ _ _ _ _ _ _ _ m0 W0 Hc' ltac:(lia) HW0) as (C1&C2&C3&C5&C6).
    do 3 (split; [done|]). split.
    + intros y ρy Hy. rewrite lookup_binsert in Hy. rewrite lookup_binsert.
      case_bool_decide; [simplify_eq|by apply C5].
      eexists. split; [done|]. eapply Vn_le; [|by eapply Vn_mono]; lia.
    + intros y vy Hy. rewrite lookup_binsert in Hy. case_bool_decide; [simplify_eq|by eapply C6].
      eapply locs_le_mono; [done|]. done.
Qed.

Lemma compat_if δ Δ Ω Γ e1 e2 e3 ρ :
  locs e1 = ∅ -> locs e2 = ∅ -> locs e3 = ∅ ->
  ST δ Δ Ω Γ e1 (TBase TBBool) -> ST δ Δ Ω Γ e2 ρ -> ST δ Δ Ω Γ e3 ρ -> ST δ Δ Ω Γ (If e1 e2 e3) ρ.
Proof.
  intros He1 He2 He3 H1 H2 H3. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply En_bind_ctx with (K := CtxIf (ssubst γ e2) (ssubst γ e3)) (e1 := ssubst γ e1);
    [done| |by eapply sem_typed_elim| |done].
  { intros l Hl. change (l ∈ locs (ssubst γ e2) ∪ locs (ssubst γ e3)) in Hl. apply elem_of_union in Hl as [Hl|Hl];
      [by apply (ctxok_locs _ _ _ _ _ _ _ _ _ e2 Hc He2)|by apply (ctxok_locs _ _ _ _ _ _ _ _ _ e3 Hc He3)]. }
  intros m W' v1 Hm HW Hc' HV1 HL1 HK. simpl.
  destruct (Vn_bool_inv _ _ _ _ _ _ _ HV1) as [b ->].
  apply En_pure with (e' := if b then ssubst γ e2 else ssubst γ e3).
  - done.
  - solve_head_redex.
  - apply (locs_le_fill_val _ _ (CtxIf (ssubst γ e2) (ssubst γ e3))); done.
  - done.
  - intros. by constructor.
  - intros G σ α σ' α' e'' Hs. inversion Hs; subst; try kill_proj. done.
  - intros m0 W0 Hm0 HW0. assert (Hc0 := ctxok_mono _ _ _ _ _ _ _ _ _ m0 W0 Hc' ltac:(lia) HW0).
    destruct b; by eapply sem_typed_elim.
Qed.
(* ===== F2 ===== *)



(* ------------------------------------------------------------------ *)
(* Helpers *)

Ltac inv_hs H := inversion H; subst;
  repeat match goal with b : bool |- _ => destruct b end; simplify_eq/=.

Ltac nolocs := unfold locs, location_expr in *; simpl in *; set_solver.


Ltac solve_head_redex_F2 := let K := fresh "K" in let e0 := fresh "e0" in let HK := fresh "HK" in
  intros K e0 HK; destruct K; simpl in HK; simplify_eq; done.

Lemma head_alloc_inv (G : graph) t σ α (i : Z) (v : val) σ' α' e' :
  head_step G t σ α (Alloc i v) σ' α' e' ->
  exists l, (0 < i)%Z /\ l ∉ dom σ /\ l ∉ dom α /\
    σ' = <[l:=SBlock (replicate (Z.to_nat i) v)]> σ /\ α' = <[l:=t]> α /\ e' = Val (VLoc l).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_load_inv (G : graph) t σ α (l : loc) (i : Z) σ' α' e' :
  head_step G t σ α (Load l i) σ' α' e' ->
  exists bs v, σ !! l = Some (SBlock bs) /\ bs !! Z.to_nat i = Some v /\
    σ' = σ /\ α' = α /\ e' = Val v.
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_store_inv (G : graph) t σ α (l : loc) (i : Z) (v : val) σ' α' e' :
  head_step G t σ α (Store l i v) σ' α' e' ->
  exists bs, σ !! l = Some (SBlock bs) /\
    σ' = <[l:=SBlock (<[Z.to_nat i:=v]> bs)]> σ /\ α' = α /\ e' = Val VUnit.
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_length_inv (G : graph) t σ α (l : loc) σ' α' e' :
  head_step G t σ α (Length l) σ' α' e' ->
  exists bs, σ !! l = Some (SBlock bs) /\ σ' = σ /\ α' = α /\ e' = Val (VInt (Z.of_nat (length bs))).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_cas_inv (G : graph) t σ α (l : loc) (i : Z) (v v' : val) σ' α' e' :
  head_step G t σ α (CAS l i v v') σ' α' e' ->
  exists bs v0, σ !! l = Some (SBlock bs) /\ bs !! Z.to_nat i = Some v0 /\
    σ' = (if bool_decide (v = v0) then <[l:=SBlock (<[Z.to_nat i:=v']> bs)]> σ else σ) /\
    α' = α /\ e' = Val (VBool (bool_decide (v = v0))).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_prod_inv (G : graph) t σ α (v1 v2 : val) σ' α' e' :
  head_step G t σ α (Prod v1 v2) σ' α' e' ->
  exists l, l ∉ dom σ /\ l ∉ dom α /\ σ' = <[l:=SProd v1 v2]> σ /\ α' = <[l:=t]> α /\ e' = Val (VLoc l).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_fst_inv (G : graph) t σ α (l : loc) σ' α' e' :
  head_step G t σ α (Fst l) σ' α' e' ->
  exists v1 v2, σ !! l = Some (SProd v1 v2) /\ σ' = σ /\ α' = α /\ e' = Val v1.
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_snd_inv (G : graph) t σ α (l : loc) σ' α' e' :
  head_step G t σ α (Snd l) σ' α' e' ->
  exists v1 v2, σ !! l = Some (SProd v1 v2) /\ σ' = σ /\ α' = α /\ e' = Val v2.
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_inl_inv (G : graph) t σ α (v : val) σ' α' e' :
  head_step G t σ α (InL v) σ' α' e' ->
  exists l, l ∉ dom σ /\ l ∉ dom α /\ σ' = <[l:=SInL v]> σ /\ α' = <[l:=t]> α /\ e' = Val (VLoc l).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_inr_inv (G : graph) t σ α (v : val) σ' α' e' :
  head_step G t σ α (InR v) σ' α' e' ->
  exists l, l ∉ dom σ /\ l ∉ dom α /\ σ' = <[l:=SInR v]> σ /\ α' = <[l:=t]> α /\ e' = Val (VLoc l).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_case_inv (G : graph) t σ α (l : loc) x1 e1 x2 e2 σ' α' e' :
  head_step G t σ α (Case l x1 e1 x2 e2) σ' α' e' ->
  σ' = σ /\ α' = α /\
  ((exists v, σ !! l = Some (SInL v) /\ e' = subst' x1 v e1) \/
   (exists v, σ !! l = Some (SInR v) /\ e' = subst' x2 v e2)).
Proof. intros H. inv_hs H; eauto 10. Qed.

Lemma head_fold_inv (G : graph) t σ α (v : val) σ' α' e' :
  head_step G t σ α (Fold v) σ' α' e' -> σ' = σ /\ α' = α /\ e' = Val (VFold v).
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma head_unfold_inv (G : graph) t σ α (v : val) σ' α' e' :
  head_step G t σ α (Unfold (VFold v)) σ' α' e' -> σ' = σ /\ α' = α /\ e' = Val v.
Proof. intros H. inv_hs H. eauto 10. Qed.

Lemma VI_typat_inv_F2 P b σ δ η ξ a W v :
  VI P b (TTypat σ δ) η ξ a W v -> exists l tl i, v = VLoc l /\ wM W !! l = Some (tl, i) /\
    reach (wG W) tl (η δ) /\ reach (wG W) (η δ) b /\ guarded P σ η ξ W l tl i (η δ).
Proof. inversion 1; subst; eauto 10. Qed.

Lemma VI_rec_inv_F2 P b x σ δ η ξ a W v :
  VI P b (TRec x σ δ) η ξ a W v -> exists v', v = VFold v' /\
    VI P b (TTypat σ δ) η (binsx (BNamed x) (SC (TRec x σ δ) η ξ) ξ) a W v'.
Proof. inversion 1; subst; eauto. Qed.

Lemma Vn_LV n b ρ η ξ a W v : Vn n b ρ η ξ a W v -> LV (lvlb n) b ρ η ξ a W v.
Proof. destruct n; simpl; [done|apply Vn_down]. Qed.

Lemma LV_mono_b_F2 n b b' ρ η ξ a W W' v :
  wle W W' -> reach (wG W') b b' -> LV (lvlb n) b ρ η ξ a W v -> LV (lvlb n) b' ρ η ξ a W' v.
Proof. intros. eapply (proj1 (mono_lvlb n)); eauto. Qed.

Lemma Vn_lift m n b ρ η ξ a W W' v : m <= n -> wle W W' -> Vn n b ρ η ξ a W v -> Vn m b ρ η ξ a W' v.
Proof. intros Hm HW Hv. eapply Vn_mono; [done|]. by eapply Vn_le. Qed.

Lemma Vn_lift_b m n b b' ρ η ξ a W W' v :
  m <= n -> wle W W' -> reach (wG W') b b' -> Vn n b ρ η ξ a W v -> Vn m b' ρ η ξ a W' v.
Proof. intros Hm HW Hb Hv. eapply Vn_mono_b; [done|done|]. by eapply Vn_le. Qed.

Lemma LE_val δ Δ Γ m W t η ξ γ ρ v :
  ctxok δ Δ Γ m W t η ξ γ -> LV (lvlb m) t ρ η ξ [] W v -> LE (lvlb m) ρ η ξ W t (Leaf t) (Val v).
Proof.
  destruct m as [|k]; simpl; [done|]. intros _ Hv. apply En_val; [done|]. by eapply Vn_locs.
Qed.

Lemma Vn_typat_intro k b σ δ η ξ a W l tl i :
  wM W !! l = Some (tl, i) -> reach (wG W) tl (η δ) -> reach (wG W) (η δ) b ->
  (forall k', k' <= k -> guarded (lvlb k') σ η ξ W l tl i (η δ)) ->
  Vn k b (TTypat σ δ) η ξ a W (VLoc l).
Proof.
  intros Hl Hr Hb Hg. induction k as [|k IH].
  - eapply VItypat; [exact Hl|exact Hr|exact Hb|done|]. apply Hg. lia.
  - eapply VItypat; [exact Hl|exact Hr|exact Hb| |apply Hg; lia]. simpl. apply IH. intros. apply Hg. lia.
Qed.

(* storing into an array: the post-step invariant at level [m] *)
Lemma Inv_store_lvl m W σ α G l tl c bs j v t :
  Inv (Vn m) W σ α G -> wM W !! l = Some (tl, IArr c) -> σ !! l = Some (SBlock bs) ->
  LV (lvlb m) t (cty c) (ceta c) (cxi c) [] W v ->
  Inv (LV (lvlb m)) W (<[l:=SBlock (<[j:=v]> bs)]> σ) α G.
Proof.
  destruct m as [|k]; intros HI Hl Hs Hv.
  - apply Inv_lvlb in HI. destruct HI as [HG HI]. split; [done|]. intros l'. specialize (HI l').
    destruct (decide (l' = l)) as [->|Hne].
    + rewrite Hl in HI. rewrite Hl lookup_insert_eq. destruct HI as [? (bs'&Hbs'&Hne&Hall)].
      split; [done|]. rewrite Hs in Hbs'. injection Hbs' as <-. exists (<[j:=v]> bs).
      split; [done|]. split.
      * intros Heq. apply (f_equal length) in Heq. rewrite length_insert in Heq.
        apply Hne. by destruct bs.
      * by apply Forall_insert.
    + rewrite lookup_insert_ne //.
  - simpl in *. eapply Inv_store; [by apply Inv_down|exact Hl|exact Hs|exact Hv].
Qed.

Lemma ctxok_locs_fill δ Δ Γ n W t η ξ γ e K e0 :
  ctxok δ Δ Γ n W t η ξ γ -> locs e = ∅ -> ssubst γ e = fill_item K e0 -> locs_le W t (locs K).
Proof. intros Hc He Heq. apply (locs_le_fill _ _ _ e0). rewrite -Heq. by eapply ctxok_locs. Qed.

Ltac first_locs e := eapply (ctxok_locs_fill _ _ _ _ _ _ _ _ _ e); [done|nolocs|reflexivity].

Lemma ctxok_binsert δ Δ Γ n W t η ξ γ x ρ v :
  ctxok δ Δ Γ n W t η ξ γ -> Vn n t ρ η ξ [] W v -> locs_le W t (locs v) ->
  ctxok δ Δ (binsert x ρ Γ) n W t η ξ (binsert x v γ).
Proof.
  intros (H1&H2&H3&H4&H5) Hv Hl. do 3 (split; [done|]). split.
  - intros y ρ' Hy. rewrite lookup_binsert in Hy. rewrite lookup_binsert.
    case_bool_decide; simplify_eq; eauto.
  - intros y v' Hy. rewrite lookup_binsert in Hy. case_bool_decide; simplify_eq; eauto.
Qed.

Lemma Inv_fresh_wle V W σ α G l tl i :
  Inv V W σ α G -> l ∉ dom α -> wle W (mkW (<[l:=(tl,i)]> (wM W)) (wG W)).
Proof.
  intros [_ HI] Hla. assert (HWl : wM W !! l = None).
  { specialize (HI l). destruct (wM W !! l) as [[]|]; [|done]. destruct HI as [Ha _].
    apply not_elem_of_dom in Hla. congruence. }
  split; simpl; [by apply insert_subseteq|done].
Qed.

(* A head redex at a leaf, with the context invariant available. *)
Lemma En_head δ Δ Γ n W t η ξ γ ρ e :
  ctxok δ Δ Γ n W t η ξ γ -> is_val e = false -> head_redex e -> locs_le W t (locs e) ->
  (forall v1 v2, e ≠ Par v1 v2) ->
  (forall m W' σ α, m <= n -> wle W W' -> ctxok δ Δ Γ m W' t η ξ γ -> Inv (Vn m) W' σ α (wG W') ->
     reducible true σ α (wG W') (Leaf t) e /\
     forall σ' α' e', head_step (wG W') t σ α e σ' α' e' ->
       exists W'', wle W' W'' /\ Inv (LV (lvlb m)) W'' σ' α' (wG W') /\
         LE (lvlb m) ρ η ξ W'' t (Leaf t) e') ->
  En n ρ η ξ W t (Leaf t) e.
Proof.
  intros Hc Hv Hr HL Hp H. apply En_step; [done|done|done|].
  intros m W' σ α G Hm HW HI. assert (G = wG W') as -> by (destruct HI as [HG _]; done).
  destruct (H m W' σ α Hm HW (ctxok_mono _ _ _ _ _ _ _ _ _ _ _ Hc Hm HW) HI) as [Hred Hst].
  split; [done|]. intros σ' α' G' T' e' Hs.
  apply sched_step_leaf_inv in Hs as [(Hh&->&->)|(?&?&?&?&He&_)]; [|by destruct (Hp _ _ He)].
  by apply Hst.
Qed.

Lemma compat_alloc δ Δ Ω Γ e1 e2 ρ :
  locs e1 = ∅ -> locs e2 = ∅ ->
  ST δ Δ Ω Γ e1 TBInt -> ST δ Δ Ω Γ e2 ρ -> ST δ Δ Ω Γ (Alloc e1 e2) (TTypat (TArray ρ) δ).
Proof.
  intros He1 He2 H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxAlloc1 (ssubst γ e2)) (ssubst γ e1) TBInt);
    [done|first_locs (Alloc e1 e2)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxAlloc2 v1) (ssubst γ e2) ρ);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e2)). exact (locs_le_fill_val _ _ _ _ HK1 Hl1). }
  intros m2 W2 v2 Hm2 HW2 Hc2 Hv2 Hl2 HK2. simpl.
  inversion Hv1; subst.
  eapply En_head; [exact Hc2|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK2 Hl2)|intros ?? [=]|].
  intros m3 W3 σ α Hm3 HW3 Hc3 HI. split.
  - destruct (fresh_loc σ α) as (l&Hl&Hla). destruct (decide (0 < i)%Z).
    + eapply RedSched, SchedHead, HeadAlloc; [done|exact Hl|exact Hla|reflexivity|reflexivity].
    + apply RedOOB. by apply OOBAlloc.
  - intros σ' α' e' Hh. apply head_alloc_inv in Hh as (l&Hi&Hl&Hla&->&->&->).
    destruct (Inv_alloc m3 W3 σ α (wG W3) (wG W3) l t (IArr (SC ρ η ξ))
                (SBlock (replicate (Z.to_nat i) v2)) HI) as [HW'' HI''].
    { by apply not_elem_of_dom. }
    { done. }
    { eexists. split; [done|]. split.
      { destruct (Z.to_nat i) eqn:Ei; [lia|done]. }
      apply Forall_replicate. simpl.
      eapply Vn_lift; [exact Hm3| |exact Hv2]. eapply wle_trans; [exact HW3|]. by eapply Inv_fresh_wle. }
    eexists. split; [exact HW''|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [eapply ctxok_mono; [exact Hc3|done|exact HW'']|]. apply Vn_LV.
    destruct Hc3 as [[Hr1 Hr2] _].
    eapply Vn_typat_intro; [simpl; apply lookup_insert_eq|simpl; done|simpl; done|].
    intros k' Hk'. simpl. exists (SC ρ η ξ). split; [done|]. done.
Qed.

Lemma compat_get δ Δ Ω Γ e1 e2 ρ δ' :
  locs e1 = ∅ -> locs e2 = ∅ ->
  ST δ Δ Ω Γ e1 (TTypat (TArray ρ) δ') -> ST δ Δ Ω Γ e2 TBInt -> ST δ Δ Ω Γ (Load e1 e2) ρ.
Proof.
  intros He1 He2 H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxLoad1 (ssubst γ e2)) (ssubst γ e1) (TTypat (TArray ρ) δ'));
    [done|first_locs (Load e1 e2)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxLoad2 v1) (ssubst γ e2) TBInt);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e2)). exact (locs_le_fill_val _ _ _ _ HK1 Hl1). }
  intros m2 W2 v2 Hm2 HW2 Hc2 Hv2 Hl2 HK2. simpl.
  inversion Hv2; subst.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc2|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK2 Hl2)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ ltac:(lia) (wle_trans _ _ _ HW2 HW') Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (c&->&Heq).
  destruct (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as (bs&Hbs&_&Hall).
  split.
  - destruct (decide (0 ≤ i < Z.of_nat (length bs))%Z).
    + destruct (lookup_lt_is_Some_2 bs (Z.to_nat i)) as [v Hv]; [lia|].
      eapply RedSched, SchedHead, HeadLoad; [exact Hbs|done|exact Hv].
    + apply RedOOB. eapply OOBLoad; [exact Hbs|done].
  - intros σ' α' e' Hh. apply head_load_inv in Hh as (bs'&v&Hbs'&Hv&->&->&->).
    rewrite Hbs in Hbs'. injection Hbs' as <-.
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [exact Hc'|]. apply (proj1 (Heq W' t (wle_refl _) v)). apply Vn_LV.
    eapply Vn_mono_b; [apply wle_refl|eapply reach_trans; [exact Hr1|exact Hr2]|].
    eapply Forall_lookup_1; [exact Hall|exact Hv].
Qed.

Lemma compat_set δ Δ Ω Γ e1 e2 e3 ρ δ' :
  locs e1 = ∅ -> locs e2 = ∅ -> locs e3 = ∅ ->
  ST δ Δ Ω Γ e1 (TTypat (TArray ρ) δ') -> ST δ Δ Ω Γ e2 TBInt -> ST δ Δ Ω Γ e3 ρ ->
  ST δ Δ Ω Γ (Store e1 e2 e3) TBUnit.
Proof.
  intros He1 He2 He3 H1 H2 H3. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxStore1 (ssubst γ e2) (ssubst γ e3)) (ssubst γ e1)
            (TTypat (TArray ρ) δ'));
    [done|first_locs (Store e1 e2 e3)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxStore2 v1 (ssubst γ e3)) (ssubst γ e2) TBInt);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e2)). exact (locs_le_fill_val _ _ _ _ HK1 Hl1). }
  intros m2 W2 v2 Hm2 HW2 Hc2 Hv2 Hl2 HK2.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxStore3 v1 v2) (ssubst γ e3) ρ);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e3)). exact (locs_le_fill_val _ _ _ _ HK2 Hl2). }
  intros m3 W3 v3 Hm3 HW3 Hc3 Hv3 Hl3 HK3. simpl.
  inversion Hv2; subst.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc3|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK3 Hl3)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ ltac:(lia)
                (wle_trans _ _ _ HW2 (wle_trans _ _ _ HW3 HW')) Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (c&->&Heq).
  destruct (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as (bs&Hbs&_&Hall).
  split.
  - destruct (decide (0 ≤ i < Z.of_nat (length bs))%Z).
    + eapply RedSched, SchedHead, HeadStore; [exact Hbs|done|reflexivity].
    + apply RedOOB. eapply OOBStore; [exact Hbs|done].
  - intros σ' α' e' Hh. apply head_store_inv in Hh as (bs'&Hbs'&->&->&->).
    rewrite Hbs in Hbs'. injection Hbs' as <-.
    exists W'. split; [apply wle_refl|]. split.
    + eapply Inv_store_lvl; [exact HI|exact Hl|exact Hbs|].
      apply (proj2 (Heq W' t (wle_refl _) v3)). apply Vn_LV.
      eapply Vn_lift; [exact Hm|exact HW'|exact Hv3].
    + eapply LE_val; [exact Hc'|]. apply Vn_LV. apply VIunit.
Qed.

Lemma compat_length δ Δ Ω Γ e ρ δ' :
  locs e = ∅ ->
  ST δ Δ Ω Γ e (TTypat (TArray ρ) δ') -> ST δ Δ Ω Γ (Length e) (TBase TBInt).
Proof.
  intros He H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxLength (ssubst γ e) (TTypat (TArray ρ) δ'));
    [done|first_locs (Length e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ Hm HW' Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (c&->&Heq).
  destruct (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as (bs&Hbs&_&Hall).
  split.
  - eapply RedSched, SchedHead, HeadLength. exact Hbs.
  - intros σ' α' e' Hh. apply head_length_inv in Hh as (bs'&Hbs'&->&->&->).
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [exact Hc'|]. apply Vn_LV. apply VIint.
Qed.

Lemma compat_cas δ Δ Ω Γ e1 e2 e3 e4 ρ δ' :
  locs e1 = ∅ -> locs e2 = ∅ -> locs e3 = ∅ -> locs e4 = ∅ ->
  ST δ Δ Ω Γ e1 (TTypat (TArray ρ) δ') -> ST δ Δ Ω Γ e2 (TBase TBInt) ->
  ST δ Δ Ω Γ e3 ρ -> ST δ Δ Ω Γ e4 ρ -> ST δ Δ Ω Γ (CAS e1 e2 e3 e4) (TBase TBBool).
Proof.
  intros He1 He2 He3 He4 H1 H2 H3 H4. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxCas1 (ssubst γ e2) (ssubst γ e3) (ssubst γ e4)) (ssubst γ e1)
            (TTypat (TArray ρ) δ'));
    [done|first_locs (CAS e1 e2 e3 e4)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxCas2 v1 (ssubst γ e3) (ssubst γ e4)) (ssubst γ e2) TBInt);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e2)). exact (locs_le_fill_val _ _ _ _ HK1 Hl1). }
  intros m2 W2 v2 Hm2 HW2 Hc2 Hv2 Hl2 HK2.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxCas3 v1 v2 (ssubst γ e4)) (ssubst γ e3) ρ);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e3)). exact (locs_le_fill_val _ _ _ _ HK2 Hl2). }
  intros m3 W3 v3 Hm3 HW3 Hc3 Hv3 Hl3 HK3.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxCas4 v1 v2 v3) (ssubst γ e4) ρ);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e4)). exact (locs_le_fill_val _ _ _ _ HK3 Hl3). }
  intros m4 W4 v4 Hm4 HW4 Hc4 Hv4 Hl4 HK4. simpl.
  inversion Hv2; subst.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc4|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK4 Hl4)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ ltac:(lia)
                (wle_trans _ _ _ HW2 (wle_trans _ _ _ HW3 (wle_trans _ _ _ HW4 HW'))) Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (c&->&Heq).
  destruct (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as (bs&Hbs&_&Hall).
  split.
  - destruct (decide (0 ≤ i < Z.of_nat (length bs))%Z).
    + destruct (lookup_lt_is_Some_2 bs (Z.to_nat i)) as [v0 Hv0]; [lia|].
      eapply RedSched, SchedHead, HeadCAS; [done|exact Hbs|exact Hv0|reflexivity].
    + apply RedOOB. eapply OOBCAS; [exact Hbs|done].
  - intros σ' α' e' Hh. apply head_cas_inv in Hh as (bs'&v0&Hbs'&Hv0&->&->&->).
    rewrite Hbs in Hbs'. injection Hbs' as <-.
    exists W'. split; [apply wle_refl|]. split.
    + case_bool_decide; [|by apply Inv_lvlb].
      eapply Inv_store_lvl; [exact HI|exact Hl|exact Hbs|].
      apply (proj2 (Heq W' t (wle_refl _) v4)). apply Vn_LV.
      eapply Vn_lift; [exact Hm|exact HW'|exact Hv4].
    + eapply LE_val; [exact Hc'|]. apply Vn_LV. apply VIbool.
Qed.

Lemma compat_prod δ Δ Ω Γ e1 e2 ρ1 ρ2 :
  locs e1 = ∅ -> locs e2 = ∅ ->
  ST δ Δ Ω Γ e1 ρ1 -> ST δ Δ Ω Γ e2 ρ2 -> ST δ Δ Ω Γ (Prod e1 e2) (TTypat (TProd ρ1 ρ2) δ).
Proof.
  intros He1 He2 H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxPair1 (ssubst γ e2)) (ssubst γ e1) ρ1);
    [done|first_locs (Prod e1 e2)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxPair2 v1) (ssubst γ e2) ρ2);
    [done| |by eapply sem_typed_elim| |done].
  { apply (locs_le_fill _ _ _ (ssubst γ e2)). exact (locs_le_fill_val _ _ _ _ HK1 Hl1). }
  intros m2 W2 v2 Hm2 HW2 Hc2 Hv2 Hl2 HK2. simpl.
  eapply En_head; [exact Hc2|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK2 Hl2)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI. split.
  - destruct (fresh_loc σ α) as (l&Hl&Hla). eapply RedSched, SchedHead, HeadProd; [exact Hl|exact Hla].
  - intros σ' α' e' Hh. apply head_prod_inv in Hh as (l&Hl&Hla&->&->&->).
    pose proof (Inv_fresh_wle _ _ _ _ _ l t (IProd v1 v2) HI Hla) as HW''.
    destruct (Inv_alloc m W' σ α (wG W') (wG W') l t (IProd v1 v2) (SProd v1 v2) HI) as [_ HI''];
      [by apply not_elem_of_dom|done|done|].
    eexists. split; [exact HW''|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [eapply ctxok_mono; [exact Hc'|done|exact HW'']|]. apply Vn_LV.
    destruct Hc' as [[Hr1 Hr2] _].
    eapply Vn_typat_intro; [simpl; apply lookup_insert_eq|simpl; done|simpl; done|].
    intros k' Hk'. simpl. exists v1, v2. split; [done|]. split; apply Vn_LV.
    + eapply Vn_lift_b; [|eapply wle_trans; [|exact HW'']; eapply wle_trans; [exact HW2|exact HW']|simpl; exact Hr2|exact Hv1].
      lia.
    + eapply Vn_lift_b; [|eapply wle_trans; [exact HW'|exact HW'']|simpl; exact Hr2|exact Hv2]. lia.
Qed.

Lemma compat_fst δ δ' Δ Ω Γ e ρ1 ρ2 :
  locs e = ∅ -> ST δ Δ Ω Γ e (TTypat (TProd ρ1 ρ2) δ') -> ST δ Δ Ω Γ (Fst e) ρ1.
Proof.
  intros He H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxFst (ssubst γ e) (TTypat (TProd ρ1 ρ2) δ'));
    [done|first_locs (Fst e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ Hm HW' Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (w1&w2&->&Hw1&Hw2).
  pose proof (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as Hσ. simpl in Hσ.
  split.
  - eapply RedSched, SchedHead. eapply (HeadProj true). exact Hσ.
  - intros σ' α' e' Hh. apply head_fst_inv in Hh as (u1&u2&Hσ'&->&->&->).
    rewrite Hσ in Hσ'. simplify_eq.
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [exact Hc'|]. eapply LV_mono_b_F2; [apply wle_refl|exact Hr2|exact Hw1].
Qed.

Lemma compat_snd δ δ' Δ Ω Γ e ρ1 ρ2 :
  locs e = ∅ -> ST δ Δ Ω Γ e (TTypat (TProd ρ1 ρ2) δ') -> ST δ Δ Ω Γ (Snd e) ρ2.
Proof.
  intros He H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxSnd (ssubst γ e) (TTypat (TProd ρ1 ρ2) δ'));
    [done|first_locs (Snd e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ Hm HW' Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (w1&w2&->&Hw1&Hw2).
  pose proof (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as Hσ. simpl in Hσ.
  split.
  - eapply RedSched, SchedHead. eapply (HeadProj false). exact Hσ.
  - intros σ' α' e' Hh. apply head_snd_inv in Hh as (u1&u2&Hσ'&->&->&->).
    rewrite Hσ in Hσ'. simplify_eq.
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [exact Hc'|]. eapply LV_mono_b_F2; [apply wle_refl|exact Hr2|exact Hw2].
Qed.

Lemma compat_inl δ Δ Ω Γ e ρ1 ρ2 :
  locs e = ∅ -> ST δ Δ Ω Γ e ρ1 -> ST δ Δ Ω Γ (InL e) (TTypat (TSum ρ1 ρ2) δ).
Proof.
  intros He H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxInL (ssubst γ e) ρ1);
    [done|first_locs (InL e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI. split.
  - destruct (fresh_loc σ α) as (l&Hl&Hla). eapply RedSched, SchedHead.
    eapply (HeadIn true); [exact Hl|exact Hla].
  - intros σ' α' e' Hh. apply head_inl_inv in Hh as (l&Hl&Hla&->&->&->).
    pose proof (Inv_fresh_wle _ _ _ _ _ l t (IInL v1) HI Hla) as HW''.
    destruct (Inv_alloc m W' σ α (wG W') (wG W') l t (IInL v1) (SInL v1) HI) as [_ HI''];
      [by apply not_elem_of_dom|done|done|].
    eexists. split; [exact HW''|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [eapply ctxok_mono; [exact Hc'|done|exact HW'']|]. apply Vn_LV.
    destruct Hc' as [[Hr1 Hr2] _].
    eapply Vn_typat_intro; [simpl; apply lookup_insert_eq|simpl; done|simpl; done|].
    intros k' Hk'. simpl. exists v1. left. split; [done|]. apply Vn_LV.
    eapply Vn_lift_b; [|eapply wle_trans; [exact HW'|exact HW'']|simpl; exact Hr2|exact Hv1]. lia.
Qed.

Lemma compat_inr δ Δ Ω Γ e ρ1 ρ2 :
  locs e = ∅ -> ST δ Δ Ω Γ e ρ2 -> ST δ Δ Ω Γ (InR e) (TTypat (TSum ρ1 ρ2) δ).
Proof.
  intros He H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxInR (ssubst γ e) ρ2);
    [done|first_locs (InR e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI. split.
  - destruct (fresh_loc σ α) as (l&Hl&Hla). eapply RedSched, SchedHead.
    eapply (HeadIn false); [exact Hl|exact Hla].
  - intros σ' α' e' Hh. apply head_inr_inv in Hh as (l&Hl&Hla&->&->&->).
    pose proof (Inv_fresh_wle _ _ _ _ _ l t (IInR v1) HI Hla) as HW''.
    destruct (Inv_alloc m W' σ α (wG W') (wG W') l t (IInR v1) (SInR v1) HI) as [_ HI''];
      [by apply not_elem_of_dom|done|done|].
    eexists. split; [exact HW''|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [eapply ctxok_mono; [exact Hc'|done|exact HW'']|]. apply Vn_LV.
    destruct Hc' as [[Hr1 Hr2] _].
    eapply Vn_typat_intro; [simpl; apply lookup_insert_eq|simpl; done|simpl; done|].
    intros k' Hk'. simpl. exists v1. right. split; [done|]. apply Vn_LV.
    eapply Vn_lift_b; [|eapply wle_trans; [exact HW'|exact HW'']|simpl; exact Hr2|exact Hv1]. lia.
Qed.

Lemma compat_case δ Δ Ω Γ e e1 e2 x1 x2 ρ1 ρ2 δ' ρ :
  locs e = ∅ -> locs e1 = ∅ -> locs e2 = ∅ ->
  ST δ Δ Ω Γ e (TTypat (TSum ρ1 ρ2) δ') ->
  ST δ Δ Ω (binsert x1 ρ1 Γ) e1 ρ -> ST δ Δ Ω (binsert x2 ρ2 Γ) e2 ρ ->
  ST δ Δ Ω Γ (Case e x1 e1 x2 e2) ρ.
Proof.
  intros He He1 He2 H H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _
            (CtxCase x1 (ssubst (bdelete x1 γ) e1) x2 (ssubst (bdelete x2 γ) e2)) (ssubst γ e)
            (TTypat (TSum ρ1 ρ2) δ'));
    [done|first_locs (Case e x1 e1 x2 e2)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  pose proof Hv1 as Hv. apply VI_typat_inv_F2 in Hv as (l&_&_&->&_).
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ α Hm HW' Hc' HI.
  pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ Hm HW' Hv1) as Hv.
  apply VI_typat_inv_F2 in Hv as (l'&tl&i0&Heql&Hl&Hr1&Hr2&Hg). simplify_eq.
  destruct Hg as (w&[[-> Hw]|[-> Hw]]);
    pose proof (Inv_lookup _ _ _ _ _ _ _ _ HI Hl) as Hσ; simpl in Hσ; split.
  - eapply RedSched, SchedHead. eapply (HeadCase true _ _ _ _ w VUnit). exact Hσ.
  - intros σ' α' e' Hh. apply head_case_inv in Hh as (->&->&[(u&Hσ'&->)|(u&Hσ'&->)]);
      rewrite Hσ in Hσ'; simplify_eq.
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    rewrite subst'_ssubst_bdelete. destruct m as [|k]; [exact I|]. rewrite LE_lvlb_S.
    assert (Hck : ctxok δ Δ Γ k W' t η ξ γ) by (eapply ctxok_mono; [exact Hc'|lia|apply wle_refl]).
    pose proof (LV_mono_b_F2 (S k) (η δ') t _ _ _ _ W' W' _ (wle_refl _) Hr2 Hw) as Hw'. simpl in Hw'.
    eapply sem_typed_elim; [exact H1|]. eapply ctxok_binsert; [exact Hck|exact Hw'|].
    by eapply Vn_locs.
  - eapply RedSched, SchedHead. eapply (HeadCase false _ _ _ _ VUnit w). exact Hσ.
  - intros σ' α' e' Hh. apply head_case_inv in Hh as (->&->&[(u&Hσ'&->)|(u&Hσ'&->)]);
      rewrite Hσ in Hσ'; simplify_eq.
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    rewrite subst'_ssubst_bdelete. destruct m as [|k]; [exact I|]. rewrite LE_lvlb_S.
    assert (Hck : ctxok δ Δ Γ k W' t η ξ γ) by (eapply ctxok_mono; [exact Hc'|lia|apply wle_refl]).
    pose proof (LV_mono_b_F2 (S k) (η δ') t _ _ _ _ W' W' _ (wle_refl _) Hr2 Hw) as Hw'. simpl in Hw'.
    eapply sem_typed_elim; [exact H2|]. eapply ctxok_binsert; [exact Hck|exact Hw'|].
    by eapply Vn_locs.
Qed.

Lemma compat_fold δ Δ Ω Γ (x:string) σ δ' e :
  locs e = ∅ ->
  δ' ∉ bv_typat σ -> fv_typat σ ## bv_typat σ -> x ∉ bvv_typat σ -> fvv_typat σ ## bvv_typat σ ->
  ST δ Δ Ω Γ e (TTypat (vsubst_typat x (TRec x σ δ') σ) δ') ->
  ST δ Δ Ω Γ (Fold e) (TRec x σ δ').
Proof.
  intros He Hδ Hfb Hx Hfvb H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  pose proof (SE_vsubst_typat x (TRec x σ δ') σ δ' η ξ ltac:(simpl; set_solver)
                ltac:(simpl; set_solver)) as HSE.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxFold (ssubst γ e)
            (TTypat (vsubst_typat x (TRec x σ δ') σ) δ'));
    [done|first_locs (Fold e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ0 α Hm HW' Hc' HI. split.
  - eapply RedSched, SchedHead, HeadFold.
  - intros σ' α' e' Hh. apply head_fold_inv in Hh as (->&->&->).
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [exact Hc'|]. apply Vn_LV. apply VIrec.
    apply (HSE m W' t [] [] v1); [set_solver|constructor|].
    eapply Vn_lift; [exact Hm|exact HW'|exact Hv1].
Qed.

Lemma compat_unfold δ Δ Ω Γ (x:string) σ δ' e :
  locs e = ∅ ->
  δ' ∉ bv_typat σ -> fv_typat σ ## bv_typat σ -> x ∉ bvv_typat σ -> fvv_typat σ ## bvv_typat σ ->
  ST δ Δ Ω Γ e (TRec x σ δ') ->
  ST δ Δ Ω Γ (Unfold e) (TTypat (vsubst_typat x (TRec x σ δ') σ) δ').
Proof.
  intros He Hδ Hfb Hx Hfvb H1. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  pose proof (SE_vsubst_typat x (TRec x σ δ') σ δ' η ξ ltac:(simpl; set_solver)
                ltac:(simpl; set_solver)) as HSE.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ CtxUnfold (ssubst γ e) (TRec x σ δ'));
    [done|first_locs (Unfold e)|by eapply sem_typed_elim| |done].
  intros m1 W1 v1 Hm1 HW1 Hc1 Hv1 Hl1 HK1. simpl.
  pose proof Hv1 as Hv. apply VI_rec_inv_F2 in Hv as (u&->&_).
  eapply En_head; [exact Hc1|done|solve_head_redex_F2|exact (locs_le_fill_val _ _ _ _ HK1 Hl1)|intros ?? [=]|].
  intros m W' σ0 α Hm HW' Hc' HI. split.
  - eapply RedSched, SchedHead, HeadUnfoldFold.
  - intros σ' α' e' Hh. apply head_unfold_inv in Hh as (->&->&->).
    exists W'. split; [apply wle_refl|]. split; [by apply Inv_lvlb|].
    eapply LE_val; [exact Hc'|]. apply Vn_LV.
    pose proof (Vn_lift m m1 _ _ _ _ _ W1 W' _ Hm HW' Hv1) as Hv.
    apply VI_rec_inv_F2 in Hv as (u'&Hu&Hv). simplify_eq.
    apply (HSE m W' t [] [] _); [set_solver|constructor|exact Hv].
Qed.
(* ===== F3 ===== *)


(* ------------------------------------------------------------------ *)
(* Helpers *)

Lemma reach_of_reachable3 G η Δ a b :
  validates G η Δ -> graph.reachable Δ a b -> reach G (η a) (η b).
Proof.
  intros Hv Hr. induction Hr as [|x y z Hxy _ IH].
  - apply reach_refl.
  - eapply reach_trans; [|exact IH]. by apply Hv.
Qed.

Lemma fv_env_lookup3 (Γ : env) x ρ : Γ !! x = Some ρ -> fv_typ ρ ⊆ fv_env Γ.
Proof.
  unfold fv_env. revert x ρ.
  refine (map_fold_weak_ind (fun r (m : gmap string typ) => forall x ρ, m !! x = Some ρ -> fv_typ ρ ⊆ r) _ _ _ _ Γ).
  - intros x ρ H. by rewrite lookup_empty in H.
  - intros i y m r Hi IH x ρ Hx. destruct (decide (i = x)) as [->|Hne].
    + rewrite lookup_insert_eq in Hx. simplify_eq. set_solver.
    + rewrite lookup_insert_ne in Hx; last done. specialize (IH _ _ Hx). set_solver.
Qed.

Lemma blookup_fmap3 {A B} (f : A -> B) bs (ys : list A) x :
  blookup bs (f <$> ys) x = f <$> blookup bs ys x.
Proof.
  revert ys; induction bs as [|b bs IH]; intros [|y ys]; simpl; try done.
  rewrite IH. destruct (blookup bs ys x); simpl; [done|]. by case_bool_decide.
Qed.

Lemma blookup_elem3 {A} bs (ys : list A) x y : blookup bs ys x = Some y -> y ∈ ys.
Proof.
  revert ys; induction bs as [|b bs IH]; intros [|y' ys]; simpl; try done.
  destruct (blookup bs ys x) eqn:E.
  - intros [= ->]. apply list_elem_of_further. by eapply IH.
  - case_bool_decide; [intros [= ->]; apply list_elem_of_here|done].
Qed.

Lemma ext_bmap3 δs δsi (η : tenv) y : ext δs (η <$> δsi) η y = η (find_opt (bmap δs δsi) y).
Proof.
  unfold ext, find_opt, bmap. rewrite extend_lookup lookup_empty blookup_fmap3.
  by destruct (blookup δs δsi y).
Qed.

Lemma ext1_eq3 x t (η : tenv) : ext [BNamed x] [t] η x = t.
Proof. unfold ext. simpl. by rewrite bool_decide_true. Qed.

Lemma ext1_ne3 x t (η : tenv) y : y ≠ x -> ext [BNamed x] [t] η y = η y.
Proof. intros H. unfold ext. simpl. rewrite bool_decide_false; [done|congruence]. Qed.

Lemma binders_set_cons3 b δs : binders_set (b :: δs) = binder_set b ∪ binders_set δs.
Proof. reflexivity. Qed.

Lemma blookup_notin3 {A} δs (ts : list A) y : y ∉ binders_set δs -> blookup δs ts y = None.
Proof.
  revert ts. induction δs as [|b δs IH]; intros ts Hy; [done|].
  destruct ts as [|t ts]; [done|]. simpl. rewrite binders_set_cons3 in Hy.
  rewrite IH; [|set_solver]. case_bool_decide; [|done]. subst. simpl in Hy. set_solver.
Qed.

Lemma ext_notin3 δs ts η y : y ∉ binders_set δs -> ext δs ts η y = η y.
Proof. intros. unfold ext. by rewrite blookup_notin3. Qed.

Lemma elem_of_fv_constraints3 a b Δ :
  (a, b) ∈ Δ -> a ∈ fv_constraints Δ /\ b ∈ fv_constraints Δ.
Proof.
  unfold fv_constraints. revert a b.
  apply (set_fold_ind_L (fun (r : gset string) (X : constraints) =>
    forall a b, (a, b) ∈ X -> a ∈ r /\ b ∈ r)).
  - intros a b. set_solver.
  - intros [p q] X r _ IH a b Hab. apply elem_of_union in Hab as [Hab|Hab].
    + apply elem_of_singleton in Hab. simplify_eq. set_solver.
    + destruct (IH a b Hab). set_solver.
Qed.

Lemma validates_fv3 G f1 f2 Δ :
  (forall y, y ∈ fv_constraints Δ -> eqv G (f1 y) (f2 y)) ->
  validates G f1 Δ -> validates G f2 Δ.
Proof.
  intros Hf Hv a b Hab. destruct (elem_of_fv_constraints3 a b Δ Hab) as [Ha Hb].
  specialize (Hv a b Hab). destruct (Hf a Ha) as [_ Ha2]. destruct (Hf b Hb) as [Hb1 _].
  eapply reach_trans; [exact Ha2|]. by eapply reach_trans.
Qed.

Lemma Vn_app_iff3 n b ρ δ η ξ a W v :
  Vn n b (TApp ρ δ) η ξ a W v <-> Vn n b ρ η ξ (η δ :: a) W v.
Proof. split; [inversion 1; subst; done|apply VIapp]. Qed.

Lemma Vn_typat_inv3 n b σ δ η ξ a W v :
  Vn n b (TTypat σ δ) η ξ a W v -> exists l tl i, v = VLoc l /\ wM W !! l = Some (tl, i) /\
    reach (wG W) tl (η δ) /\ reach (wG W) (η δ) b /\ guarded (lvlb n) σ η ξ W l tl i (η δ).
Proof. inversion 1; subst. eauto 10. Qed.

Lemma head_redex_par3 (v1 v2 : val) : head_redex (Par v1 v2).
Proof. intros K e0 HK. destruct K; simpl in HK; simplify_eq; done. Qed.

Lemma head_redex_clo3 c : head_redex (Clo c).
Proof. intros K e0 HK. destruct K; simpl in HK; discriminate. Qed.

Lemma wle_lookup3 W W' l x : wle W W' -> wM W !! l = Some x -> wM W' !! l = Some x.
Proof. intros [H _] Hl. by eapply lookup_weaken. Qed.

Lemma wle_reach3 W W' a b : wle W W' -> reach (wG W) a b -> reach (wG W') a b.
Proof. intros [_ H]. by apply reach_mono. Qed.

Lemma wle_eqv3 W W' a b : wle W W' -> eqv (wG W) a b -> eqv (wG W') a b.
Proof. intros [_ H]. by apply eqv_mono. Qed.

(* ------------------------------------------------------------------ *)
(* App *)

Lemma locs_le_union3 W t (A B : gset loc) : locs_le W t A -> locs_le W t B -> locs_le W t (A ∪ B).
Proof. intros HA HB l Hl. apply elem_of_union in Hl as [Hl|Hl]; [by apply HA|by apply HB]. Qed.

Lemma locs_le_list3 {A} `{Location A} W t (xs : list A) :
  (forall x, x ∈ xs -> locs_le W t (locs x)) -> locs_le W t (locs xs).
Proof.
  intros HL l Hl. change (l ∈ ⋃ (locs <$> xs)) in Hl.
  apply elem_of_union_list in Hl as (X&HX&Hl). apply list_elem_of_fmap in HX as (x&->&Hx).
  by apply (HL x).
Qed.

Lemma locs_le_list_elem3 {A} `{Location A} W t (xs : list A) x :
  locs_le W t (locs xs) -> x ∈ xs -> locs_le W t (locs x).
Proof.
  intros HL Hx l Hl. apply HL. change (l ∈ ⋃ (locs <$> xs)).
  apply elem_of_union_list. exists (locs x). split; [|done]. apply list_elem_of_fmap. eauto.
Qed.

Lemma Forall2_mem_impl3 {A B} (P Q : A -> B -> Prop) l k :
  Forall2 P l k -> (forall x y, x ∈ l -> P x y -> Q x y) -> Forall2 Q l k.
Proof.
  induction 1 as [|x y l k Hxy _ IH]; intros HQ; constructor.
  - apply HQ; [apply list_elem_of_here|done].
  - apply IH. intros x' y' Hx'. apply HQ. by apply list_elem_of_further.
Qed.

Lemma locs_le_ssubst_list3 δ Δ Γ n W t η ξ γ es :
  ctxok δ Δ Γ n W t η ξ γ -> Forall (fun e => locs e = ∅) es -> locs_le W t (locs (ssubst γ <$> es)).
Proof.
  intros Hc Hes. apply locs_le_list3. intros x Hx. apply list_elem_of_fmap in Hx as (e&->&He).
  eapply ctxok_locs; [exact Hc|]. by eapply Forall_forall in Hes; [|exact He].
Qed.


Lemma args3 δ Δ Ω Γ γ t η ξ ρ (vf : val) es ρs :
  Forall (fun e => locs e = ∅) es ->
  Forall2 (fun e ρ => ST δ Δ Ω Γ e ρ) es ρs ->
  forall vs n W, ctxok δ Δ Γ n W t η ξ γ -> locs_le W t (locs vf) -> locs_le W t (locs vs) ->
  (forall m W' ws, m <= n -> wle W W' -> ctxok δ Δ Γ m W' t η ξ γ ->
     Forall2 (fun ρ w => Vn m t ρ η ξ [] W' w) ρs ws -> locs_le W' t (locs (vs ++ ws)) ->
     En m ρ η ξ W' t (Leaf t) (Call (Val vf) (Val <$> (vs ++ ws)))) ->
  En n ρ η ξ W t (Leaf t) (Call (Val vf) ((Val <$> vs) ++ (ssubst γ <$> es))).
Proof.
  intros Hl Hes. revert Hl. induction Hes as [|e0 ρ0 es ρs He0 Hes IH]; intros Hl vs n W Hc Hvf Hvs Hk.
  - specialize (Hk n W [] (le_n _) (wle_refl _) Hc ltac:(constructor)).
    rewrite !app_nil_r in Hk. rewrite fmap_nil app_nil_r. by apply Hk.
  - apply Forall_cons in Hl as [Hl0 Hl].
    eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxCall1 vf vs (ssubst γ <$> es)) (ssubst γ e0));
      [done| |by eapply sem_typed_elim| |done].
    { change (locs_le W t (locs vf ∪ locs vs ∪ locs (ssubst γ <$> es))).
      apply locs_le_union3; [by apply locs_le_union3|]. by eapply locs_le_ssubst_list3. }
    intros m W' v0 Hm HW' Hc' Hv0 HLv0 _. simpl.
    replace ((Val <$> vs) ++ Val v0 :: (ssubst γ <$> es))
      with ((Val <$> (vs ++ [v0])) ++ (ssubst γ <$> es)) by (by rewrite fmap_app -app_assoc).
    apply IH; [done|exact Hc'|by eapply locs_le_mono| |].
    { apply locs_le_list3. intros x Hx. apply elem_of_app in Hx as [Hx|Hx].
      - eapply locs_le_mono; [exact HW'|]. by eapply locs_le_list_elem3.
      - apply list_elem_of_singleton in Hx as ->. done. }
    intros m2 W2 ws Hm2 HW2 Hc2 Hws HLws. rewrite -app_assoc. simpl.
    rewrite -app_assoc in HLws. simpl in HLws.
    apply Hk; [lia|by eapply wle_trans|done| |done].
    constructor; [|done]. eapply Vn_mono; [exact HW2|]. by eapply Vn_le.
Qed.

Lemma compat_app δsi δ Δ Ω Γ e δs Δf δf ρsf ρf δe es :
  locs e = ∅ -> Forall (fun e => locs e = ∅) es ->
  length δs = length δsi ->
  list_to_set δsi ## bv_typ ρf ∪ ⋃ (bv_typ <$> ρsf) ->
  δ = find_opt (bmap δs δsi) δf ->
  all_reachable Δ (tsubst_constraints (bmap δs δsi) Δf) ->
  Forall2 (fun e ρ => ST δ Δ Ω Γ e ρ) es (tsubst_typ (bmap δs δsi) <$> ρsf) ->
  ST δ Δ Ω Γ e (TTypat (TArrow δs Δf δf ρsf ρf) δe) ->
  ST δ Δ Ω Γ (Call e es) (tsubst_typ (bmap δs δsi) ρf).
Proof.
  intros Hle Hles Hlen Hbv Hδ Hall Hes He. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxCall2 (ssubst γ <$> es)) (ssubst γ e));
    [done| |by eapply sem_typed_elim| |done].
  { change (locs_le W t (locs (ssubst γ <$> es))). by eapply locs_le_ssubst_list3. }
  intros m1 W1 vf Hm1 HW1 Hc1 Hvf HLvf _. simpl.
  change (ssubst γ <$> es) with ((Val <$> []) ++ (ssubst γ <$> es)).
  eapply args3; [done|exact Hes|exact Hc1|exact HLvf|apply locs_le_list3; intros ? Hx; inversion Hx|].
  intros m2 W2 ws Hm2 HW2 Hc2 Hws HLws. simpl in HLws |- *.
  assert (Hvf2 : Vn m2 t (TTypat (TArrow δs Δf δf ρsf ρf) δe) η ξ [] W2 vf).
  { eapply Vn_mono; [exact HW2|]. by eapply Vn_le. }
  apply Vn_typat_inv3 in Hvf2 as (l&tl&i&->&Hwl&Hrl&Hrb&Hg).
  destruct Hg as (f&xs&body&->&Hxs&Hcall).
  pose proof Hc2 as (Heq&Hreach&Hval&_).
  assert (Htlt : reach (wG W2) tl t) by (eapply reach_trans; [exact Hrl|exact Hrb]).
  assert (Hlws : length ws = length ρsf).
  { apply Forall2_length in Hws. by rewrite length_fmap in Hws. }
  eapply En_call; [exact Hwl|lia| |].
  { intros l' Hl'. apply locs_call in Hl' as [->|(v&Hv&Hl')].
    - exists tl, (IClo f xs body). split; [done|]. exact Htlt.
    - by eapply (locs_le_list_elem3 _ _ ws). }
  intros m' W' Hm' HW'. destruct m2 as [|k]; [lia|].
  set (ts := η <$> δsi).
  assert (Hext : forall y, ext δs ts η y = η (find_opt (bmap δs δsi) y)) by (intros; apply ext_bmap3).
  assert (Hbv' : forall ρ0, ρ0 = ρf \/ ρ0 ∈ ρsf ->
                 forall k0 y, bmap δs δsi !! k0 = Some y -> y ∉ bv_typ ρ0).
  { intros ρ0 Hρ0 k0 y Hy. unfold bmap in Hy. rewrite extend_lookup lookup_empty in Hy.
    destruct (blookup δs δsi k0) eqn:E; [|done]. injection Hy as ->. apply blookup_elem3 in E.
    intros Hy. apply (Hbv y); [by apply elem_of_list_to_set|]. destruct Hρ0 as [->|Hρ0]; [set_solver|].
    apply elem_of_union_r. apply elem_of_union_list. exists (bv_typ ρ0). split; [|done].
    apply list_elem_of_fmap. eauto. }
  assert (Hconv : forall ρ0, ρ0 = ρf \/ ρ0 ∈ ρsf -> forall j hb W0 v,
            Vn j hb (tsubst_typ (bmap δs δsi) ρ0) η ξ [] W0 v <-> Vn j hb ρ0 (ext δs ts η) ξ [] W0 v).
  { intros ρ0 Hρ0 j hb W0 v.
    pose proof (SE_tsubst _ ρ0 η ξ (Hbv' ρ0 Hρ0) j W0 hb [] [] v ltac:(set_solver) ltac:(constructor)) as H1.
    pose proof (SE_fv (wG W0) ρ0 (fun y => η (find_opt (bmap δs δsi) y)) ξ (ext δs ts η) ξ
                  ltac:(intros; rewrite Hext; apply eqv_refl) ltac:(done) j W0 hb [] [] v
                  ltac:(done) ltac:(constructor)) as H2.
    by rewrite H1 H2. }
  apply (En_post m' ρf (ext δs ts η) ξ).
  { intros j W0 v _ _ Hv. apply Hconv; [by left|done]. }
  apply (En_le _ k); [lia|]. rewrite -LE_lvlb_S. apply Hcall.
  - done.
  - by rewrite length_fmap.
  - eapply wle_reach3; [exact HW'|exact Htlt].
  - apply Forall_forall. intros x Hx. apply list_elem_of_fmap in Hx as (y&->&_).
    eapply wle_reach3; [exact HW'|apply Hreach].
  - rewrite Hext -Hδ. by eapply wle_eqv3.
  - eapply (validates_fv3 (wG W') (fun y => η (find_opt (bmap δs δsi) y))).
    + intros y _. rewrite Hext. apply eqv_refl.
    + apply validates_tsubst. intros a b Hab. eapply reach_of_reachable3.
      * eapply validates_mono; [|exact Hval]. apply HW'.
      * exact (Hall (a,b) Hab).
  - apply Forall2_fmap_l in Hws. eapply Forall2_mem_impl3; [exact Hws|].
    intros x y Hx Hy. rewrite LV_lvlb_S. simpl in Hy. apply Hconv; [by right|].
    eapply Vn_mono; [exact HW'|]. by apply Vn_down.
Qed.

(* ------------------------------------------------------------------ *)
(* Abs *)

Lemma head_step_clo_inv3 (G : graph) t σ α f xs b σ' α' e' :
  head_step G t σ α (Clo (Lam f xs b)) σ' α' e' ->
  exists l, l ∉ dom σ /\ l ∉ dom α /\ σ' = <[l:=SClo f xs b]> σ /\ α' = <[l:=t]> α /\ e' = Val (VLoc l).
Proof.
  intros Hh. inversion Hh; subst; repeat match goal with b : bool |- _ => destruct b end; simplify_eq.
  eexists. eauto 10.
Qed.

Lemma abs_V3 δ Δ Ω Γ δs Δ' δ' ρ self e bs ρs n W t η ξ γ W'' l :
  length bs = length ρs -> δ ∉ binders_set δs -> binders_set δs ## fv_constraints Δ ->
  binders_set δs ## fv_env Γ ->
  ST δ' ({[(δ,δ')]} ∪ Δ' ∪ Δ) Ω (extend (self::bs) (TTypat (TArrow δs Δ' δ' ρs ρ) δ::ρs) Γ) e ρ ->
  ctxok δ Δ Γ n W t η ξ γ -> wle W W'' ->
  wM W'' !! l = Some (t, IClo self bs (ssubst (bdeletes (self::bs) γ) e)) ->
  forall k, k <= n -> Vn k t (TTypat (TArrow δs Δ' δ' ρs ρ) δ) η ξ [] W'' (VLoc l).
Proof.
  intros Hlen Hδ HΔ HΓ He Hc HW Hl.
  pose proof Hc as (Heq&Hreach&Hval&Henv1&Henv2).
  assert (Heq'' : eqv (wG W'') (η δ) t) by (eapply wle_eqv3; [exact HW|exact Heq]).
  induction k as [|k IH]; intros Hk; unfold Vn; eapply VItypat.
  - exact Hl.
  - exact (proj2 Heq'').
  - exact (proj1 Heq'').
  - exact I.
  - cbn [guarded]. eexists _, _, _. split; [done|]. split; [done|]. intros. exact I.
  - exact Hl.
  - exact (proj2 Heq'').
  - exact (proj1 Heq'').
  - rewrite LV_lvlb_S. apply IH. lia.
  - cbn [guarded]. eexists _, _, _. split; [done|]. split; [done|].
    intros W3 ts t' HW3 Hts Htl Hts' Heqv Hval' vs Hvs. rewrite LE_lvlb_S. rewrite LV_lvlb_S in Hvs.
    rewrite substs'_ssubst.
    assert (HW'3 : wle W W3) by (eapply wle_trans; [exact HW|exact HW3]).
    set (η' := ext δs ts η).
    assert (Hη' : forall y, reach (wG W3) (η' y) t').
    { intros y. unfold η', ext. destruct (blookup δs ts y) as [t0|] eqn:E.
      - apply blookup_elem3 in E. by eapply Forall_forall in Hts'; [|exact E].
      - eapply reach_trans; [|exact Htl]. eapply wle_reach3; [exact HW'3|apply Hreach]. }
    assert (Hηeq : forall y, y ∉ binders_set δs -> η' y = η y) by (intros; by apply ext_notin3).
    assert (Hlv : length bs = length vs) by (rewrite Hlen; by eapply Forall2_length).
    assert (HF : Forall2 (fun ρ v => Vn k t' ρ η' ξ [] W3 v)
                   (TTypat (TArrow δs Δ' δ' ρs ρ) δ :: ρs) (VLoc l :: vs)).
    { constructor; [|exact Hvs].
      refine (proj1 (SE_fv (wG W3) _ η ξ η' ξ _ _ k W3 t' [] [] _ _ _) _).
      - intros y Hy. rewrite Hηeq; [apply eqv_refl|]. simpl in Hy. set_solver.
      - done.
      - done.
      - constructor.
      - eapply Vn_mono_b; [exact HW3|exact Htl|]. apply IH. lia. }
    eapply sem_typed_elim; [exact He|].
    split; [exact Heqv|]. split; [exact Hη'|]. split; [|split].
    + intros a b Hab. rewrite !elem_of_union in Hab. destruct Hab as [[Hab|Hab]|Hab].
      * apply elem_of_singleton in Hab. injection Hab as -> ->. rewrite Hηeq; last done.
        eapply reach_trans; [|apply Heqv]. eapply reach_trans; [|exact Htl].
        eapply wle_reach3; [exact HW'3|exact (proj1 Heq)].
      * by apply Hval'.
      * refine (validates_fv3 (wG W3) η η' Δ _ _ a b Hab).
        -- intros y Hy. rewrite Hηeq; [apply eqv_refl|]. set_solver.
        -- eapply validates_mono; [apply HW'3|exact Hval].
    + intros x ρx Hx. rewrite extend_lookup in Hx. rewrite substs_map_lookup; last (simpl; by f_equal).
      destruct (blookup (self::bs) (TTypat (TArrow δs Δ' δ' ρs ρ) δ :: ρs) x) as [ρ0|] eqn:E.
      * injection Hx as <-. destruct (blookup_Forall2 _ _ _ _ _ _ HF E) as (v&->&Hv). by exists v.
      * rewrite (blookup_None_Forall2 _ _ _ _ _ HF E).
        destruct (Henv1 x ρx Hx) as (v&Hγ&Hv). exists v. split; [done|].
        refine (proj1 (SE_fv (wG W3) _ η ξ η' ξ _ _ k W3 t' [] [] _ _ _) _).
        -- intros y Hy. apply fv_env_lookup3 in Hx. rewrite Hηeq; [apply eqv_refl|]. set_solver.
        -- done.
        -- done.
        -- constructor.
        -- eapply Vn_mono_b; [exact HW'3|exact Htl|]. eapply Vn_le; [|exact Hv]. lia.
    + intros x v Hx. rewrite substs_map_lookup in Hx; last (simpl; by f_equal).
      destruct (blookup (self::bs) (VLoc l :: vs) x) as [v0|] eqn:E.
      * injection Hx as ->. apply Forall2_flip in HF.
        destruct (blookup_Forall2 _ _ _ _ _ _ HF E) as (ρx&_&Hv).
        by eapply Vn_locs.
      * eapply locs_le_reach; [exact Htl|]. eapply locs_le_mono; [exact HW'3|]. by eapply Henv2.
Qed.

Lemma compat_abs δ Δ Ω Γ δs Δ' δ' ρ self e bs ρs :
  locs e = ∅ ->
  length bs = length ρs -> δ ∉ binders_set δs -> binders_set δs ## fv_constraints Δ ->
  binders_set δs ## fv_env Γ ->
  ST δ' ({[(δ,δ')]} ∪ Δ' ∪ Δ) Ω (extend (self::bs) (TTypat (TArrow δs Δ' δ' ρs ρ) δ::ρs) Γ) e ρ ->
  ST δ Δ Ω Γ (Clo (Lam self bs e)) (TTypat (TArrow δs Δ' δ' ρs ρ) δ).
Proof.
  intros Hle Hlen Hδ HΔ HΓ He. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  pose proof Hc as (Heq&Hreach&Hval&Henv1&Henv2).
  apply En_step; [done|apply head_redex_clo3| |].
  { intros l Hl. apply (locs_ssubst (bdeletes (self::bs) γ) e) in Hl as [Hl|(x&v&Hx&Hl)]; [set_solver|].
    rewrite lookup_bdeletes in Hx. case_bool_decide; [done|]. by eapply Henv2. }
  intros m W' σ α G Hm HW' HI. split.
  { destruct (fresh_loc σ α) as (l&Hl1&Hl2). eapply RedSched. eapply SchedHead.
    eapply HeadFunc; [exact Hl1|exact Hl2|reflexivity|reflexivity]. }
  intros σ' α' G' T' e' Hst.
  apply sched_step_leaf_inv in Hst as [(Hh&->&->)|(?&?&?&?&Hpar&_)]; [|discriminate].
  apply head_step_clo_inv3 in Hh as (l&Hl1&Hl2&->&->&->).
  assert (Hσl : σ !! l = None) by (by apply not_elem_of_dom).
  set (body := ssubst (bdeletes (self::bs) γ) e).
  destruct (Inv_alloc m W' σ α G G l t (IClo self bs body) (SClo self bs body) HI Hσl
              ltac:(set_solver) eq_refl) as (HW''&HI'').
  eexists. split; [exact HW''|]. split; [by apply Inv_lvlb|].
  destruct m as [|k]; [exact I|]. rewrite LE_lvlb_S.
  apply En_val.
  - eapply abs_V3; [exact Hlen|exact Hδ|exact HΔ|exact HΓ|exact He|exact Hc| |simpl; by rewrite lookup_insert_eq|lia].
    by eapply wle_trans.
  - intros l' Hl'. change (l' ∈ ({[l]} : gset loc)) in Hl'. apply elem_of_singleton in Hl' as ->.
    eexists _, _. split; [simpl; by rewrite lookup_insert_eq|apply reach_refl].
Qed.

(* ------------------------------------------------------------------ *)
(* Par *)

Lemma par_child3 n m W2 W4 t t1 η ξ δ δ1 δ' ψ l tl i :
  S n <= m -> wle W2 W4 ->
  wM W2 !! l = Some (tl, i) ->
  reach (wG W2) tl (η δ1) -> reach (wG W2) (η δ1) t -> eqv (wG W2) (η δ) t -> reach (wG W4) t t1 ->
  guarded (lvlb m) (TArrow [BNamed δ'] {[(δ,δ')]} δ' [TBase TBUnit] (TApp ψ δ')) η ξ W2 l tl i (η δ1) ->
  En n (TApp ψ δ') (ext [BNamed δ'] [t1] η) ξ W4 t1 (Leaf t1) (Call (Val (VLoc l)) [Val VUnit]).
Proof.
  intros Hnm HW Hl Hr1 Hr2 Heq Ht1 Hg.
  destruct Hg as (f&xs&body&->&Hlen&Hcall).
  assert (Htl : reach (wG W4) tl t1).
  { eapply reach_trans; [|exact Ht1]. eapply wle_reach3; [exact HW|]. by eapply reach_trans. }
  change [Val VUnit] with (Val <$> [VUnit]).
  eapply En_call.
  - by eapply wle_lookup3.
  - done.
  - intros l' Hl'. apply locs_call in Hl' as [->|(v&Hv&Hv')].
    + eexists _, _. split; [by eapply wle_lookup3|done].
    + apply list_elem_of_singleton in Hv as ->. simpl in Hv'. set_solver.
  - intros m' W' Hm' HW'. destruct m as [|m0]; [lia|].
    eapply En_le; last first.
    { rewrite -LE_lvlb_S. apply (Hcall W' [t1] t1).
      - by eapply wle_trans.
      - done.
      - by eapply wle_reach3.
      - constructor; [apply reach_refl|constructor].
      - rewrite ext1_eq3. apply eqv_refl.
      - intros a b Hab. apply elem_of_singleton in Hab. injection Hab as -> ->.
        destruct (decide (δ = δ')) as [->|Hne].
        + rewrite ext1_eq3. apply reach_refl.
        + rewrite ext1_eq3 ext1_ne3; last done. eapply reach_trans; [|eapply wle_reach3; [exact HW'|exact Ht1]].
          eapply wle_reach3; [|exact (proj1 Heq)]. by eapply wle_trans.
      - constructor; [|constructor]. rewrite LV_lvlb_S. constructor. }
    lia.
Qed.

Lemma pair_V3 m W η ξ δ ψ1 ψ2 δ' t t1 t2 l w1 w2 :
  δ' ∉ fv_typ ψ1 -> δ' ∉ fv_typ ψ2 ->
  eqv (wG W) (η δ) t -> eqv (wG W) t t1 -> eqv (wG W) t t2 ->
  wM W !! l = Some (t, IProd w1 w2) ->
  Vn m t1 (TApp ψ1 δ') (ext [BNamed δ'] [t1] η) ξ [] W w1 ->
  Vn m t2 (TApp ψ2 δ') (ext [BNamed δ'] [t2] η) ξ [] W w2 ->
  Vn m t (TTypat (TProd (TApp ψ1 δ) (TApp ψ2 δ)) δ) η ξ [] W (VLoc l).
Proof.
  intros Hf1 Hf2 Heq Ht1 Ht2 Hl.
  assert (Hc : forall k ψ t' w, δ' ∉ fv_typ ψ -> eqv (wG W) t t' ->
    Vn k t' (TApp ψ δ') (ext [BNamed δ'] [t'] η) ξ [] W w -> Vn k (η δ) (TApp ψ δ) η ξ [] W w).
  { intros k ψ t' w Hf Ht' Hw.
    assert (Hw' : Vn k (η δ) (TApp ψ δ') (ext [BNamed δ'] [t'] η) ξ [] W w).
    { eapply Vn_mono_b; [apply wle_refl| |exact Hw].
      eapply reach_trans; [exact (proj2 Ht')|exact (proj2 Heq)]. }
    apply Vn_app_iff3 in Hw'. apply Vn_app_iff3. rewrite ext1_eq3 in Hw'.
    refine (proj1 (SE_fv (wG W) ψ (ext [BNamed δ'] [t'] η) ξ η ξ _ _ k W (η δ) [t'] [η δ] w _ _) Hw').
    - intros y Hy. rewrite ext1_ne3; [apply eqv_refl|set_solver].
    - done.
    - done.
    - constructor; [|constructor]. eapply eqv_trans; apply eqv_sym; [exact Ht'|exact Heq]. }
  induction m as [|m IH]; intros H1 H2; unfold Vn; eapply VItypat.
  - exact Hl.
  - exact (proj2 Heq).
  - exact (proj1 Heq).
  - exact I.
  - simpl. eexists _, _. split; [done|]. done.
  - exact Hl.
  - exact (proj2 Heq).
  - exact (proj1 Heq).
  - rewrite LV_lvlb_S. apply IH; by apply Vn_down.
  - cbn [guarded]. eexists _, _. split; [done|]. rewrite LV_lvlb_S. split; [eapply (Hc _ _ t1)|eapply (Hc _ _ t2)]; eauto using Vn_down.
Qed.

Lemma compat_par δ Δ Ω Γ ψ1 ψ2 δ' δ1 δ2 e1 e2 :
  locs e1 = ∅ -> locs e2 = ∅ ->
  δ' ∉ fv_typ ψ1 -> δ' ∉ fv_typ ψ2 ->
  ST δ Δ Ω Γ e1 (TTypat (TArrow [BNamed δ'] {[(δ,δ')]} δ' [TBase TBUnit] (TApp ψ1 δ')) δ1) ->
  ST δ Δ Ω Γ e2 (TTypat (TArrow [BNamed δ'] {[(δ,δ')]} δ' [TBase TBUnit] (TApp ψ2 δ')) δ2) ->
  ST δ Δ Ω Γ (Par e1 e2) (TTypat (TProd (TApp ψ1 δ) (TApp ψ2 δ)) δ).
Proof.
  intros Hl1 Hl2 Hf1 Hf2 H1 H2. apply sem_typed_intro. intros n W t η ξ γ Hc. simpl.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxPar1 (ssubst γ e2)) (ssubst γ e1)); [done| |by eapply sem_typed_elim| |done].
  { simpl. by eapply ctxok_locs. }
  intros m1 W1 v1 Hm1 HW1 Hc1 HV1 HL1 _.
  eapply (En_bind_ctx _ _ _ _ _ _ _ _ _ (CtxPar2 v1) (ssubst γ e2)); [done|done|by eapply sem_typed_elim| |done].
  intros m2 W2 v2 Hm2 HW2 Hc2 HV2 HL2 HLK. simpl.
  assert (HV1' : Vn m2 t (TTypat (TArrow [BNamed δ'] {[(δ,δ')]} δ' [TBase TBUnit] (TApp ψ1 δ')) δ1)
                    η ξ [] W2 v1).
  { eapply Vn_mono; [exact HW2|]. by eapply Vn_le. }
  apply Vn_typat_inv3 in HV1' as (l1&tl1&i1&->&Hw1&Hr1&Hb1&Hg1).
  apply Vn_typat_inv3 in HV2 as (l2&tl2&i2&->&Hw2&Hr2&Hb2&Hg2).
  pose proof Hc2 as (Heq&Hreach&_&_).
  apply En_step; [done|apply head_redex_par3| |].
  { intros l Hl. simpl in Hl. rewrite elem_of_union !elem_of_singleton in Hl.
    destruct Hl as [->| ->]; (eexists _, _; split; [done|]); by eapply reach_trans. }
  intros m3 W3 σ α G Hm3 HW3 HI. split.
  { destruct (fresh_ts2 G) as (t1&t2&Hn1&Hn2&Hne). eapply RedSched. eapply SchedFork; [exact Hn1|exact Hn2|exact Hne|reflexivity]. }
  intros σ' α' G' T' e' Hst.
  apply sched_step_leaf_inv in Hst as [(Hh&_&_)|(t1&t2&w1&w2&Heq'&Ht1&Ht2&Ht12&->&->&->&->&->)].
  { inversion Hh; repeat match goal with b : bool |- _ => destruct b end; simplify_eq. }
  injection Heq' as <- <-.
  assert (HW3G : wG W3 = G) by apply HI.
  destruct (Inv_graph _ _ _ _ _ (graph_fork G t t1 t2) HI (graph_fork_sub _ _ _ _)) as (HW4&HI4).
  set (W4 := mkW (wM W3) (graph_fork G t t1 t2)) in *.
  exists W4. split; [done|]. split; [by apply Inv_lvlb|].
  destruct m3 as [|k]; [exact I|]. rewrite LE_lvlb_S.
  assert (HW24 : wle W2 W4) by (eapply wle_trans; [exact HW3|exact HW4]).
  assert (Hr1' : reach (wG W4) t t1) by (apply reach_edge, graph_fork_edge1).
  assert (Hr2' : reach (wG W4) t t2) by (apply reach_edge, graph_fork_edge2).
  apply (En_runpar _ _ _ t1 t2 _ _ _ _ (TApp ψ1 δ') (ext [BNamed δ'] [t1] η) ξ
           (TApp ψ2 δ') (ext [BNamed δ'] [t2] η) ξ); [done|done| | |].
  - eapply par_child3; [|exact HW24|exact Hw1|exact Hr1|exact Hb1|exact Heq|exact Hr1'|exact Hg1]. lia.
  - eapply par_child3; [|exact HW24|exact Hw2|exact Hr2|exact Hb2|exact Heq|exact Hr2'|exact Hg2]. lia.
  - intros m4 W6 w1 w2 l Hm4 HW6 Hv1 Hv2 He1 He2 Hl.
    eapply pair_V3; [exact Hf1|exact Hf2| |exact He1|exact He2|exact Hl|exact Hv1|exact Hv2].
    eapply wle_eqv3; [|exact Heq]. by eapply wle_trans.
Qed.
(* ===== fundamental ===== *)
Scheme typed_mind := Induction for typed Sort Prop
with Forall2_typed_mind := Induction for Forall2_typed Sort Prop.

Theorem fundamental δ Δ Ω Γ e ρ : typed δ Δ Ω Γ e ρ -> ST δ Δ Ω Γ e ρ.
Proof.
  intros Ht.
  induction Ht using typed_mind with
    (P0 := fun δ Δ Ω Γ es ρs _ => Forall2 (fun e ρ => ST δ Δ Ω Γ e ρ) es ρs /\ Forall (fun e => locs e = ∅) es).
  all: repeat match goal with H : typed _ _ _ _ ?e _ |- _ =>
         let Hl := fresh "Hl" in assert (Hl := typed_no_locs _ _ _ _ _ _ H); clear H end.
  - by apply compat_var.
  - apply compat_unit.
  - apply compat_int.
  - apply compat_bool.
  - by apply compat_alloc.
  - by eapply compat_get.
  - by eapply compat_set.
  - by eapply compat_length.
  - by eapply compat_cas.
  - by apply compat_tabs.
  - by eapply compat_tapp.
  - by eapply compat_fold.
  - by eapply compat_unfold.
  - by eapply compat_callprim.
  - subst. destruct IHHt as [? ?]. by eapply compat_app.
  - subst. by eapply compat_abs.
  - by eapply compat_let.
  - by eapply compat_if.
  - by eapply compat_par.
  - by eapply compat_prod.
  - by eapply compat_fst.
  - by eapply compat_snd.
  - by eapply compat_inl.
  - by eapply compat_inr.
  - by eapply compat_case.
  - by eapply compat_beta.
  - by eapply compat_alpha.
  - by eapply compat_alphat.
  - by eapply compat_alphajudg.
  - by eapply compat_weakcons.
  - by eapply compat_weakenv.
  - by eapply compat_getinfo.
  - by eapply compat_subtime.
  - split; constructor.
  - destruct IHHt0. split; by constructor.
Qed.
(* ===== adequacy ===== *)

Definition tstep '(σ,α,G,T,e) '(σ',α',G',T',e') :=
  lang.semantics.step σ α G T e σ' α' G' T' e'.

Definition GInv ρ η ξ t0 n (c : store * amap * graph * task_tree * expr) :=
  match c with (σ,α,G,T,e) => exists W, Inv (Vn n) W σ α G /\ En n ρ η ξ W t0 T e end.

Lemma GInv_step ρ η ξ t0 m c c' :
  GInv ρ η ξ t0 (S m) c -> tstep c c' -> GInv ρ η ξ t0 m c'.
Proof.
  destruct c as [[[[σ α] G] T] e], c' as [[[[σ' α'] G'] T'] e']. simpl.
  intros (W&HI&HE) Hs. destruct (is_val e) eqn:Hv.
  - destruct e; try discriminate. by apply step_val in Hs.
  - destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv HE W σ α G (wle_refl _) HI) as (_&_&_&Hst).
    destruct (Hst _ _ _ _ _ Hs) as (W''&_&HI''&HE''). by exists W''.
Qed.

Lemma GInv_nsteps ρ η ξ t0 k c c' :
  nsteps tstep k c c' -> forall n0, GInv ρ η ξ t0 (k + n0) c -> GInv ρ η ξ t0 n0 c'.
Proof.
  induction 1 as [|k0 c0 c1 c2 Hs Hn IH]; intros n0 Hg; [done|]. apply IH. eapply GInv_step; [|done]. done.
Qed.

Lemma GInv_safe ρ η ξ t0 σ α G T e :
  GInv ρ η ξ t0 0 (σ,α,G,T,e) ->
  ((is_val e /\ is_leaf T) \/ reducible true σ α G T e) /\ disentangled G α T e.
Proof.
  intros (W&HI&HE). destruct (is_val e) eqn:Hv.
  - destruct e; try discriminate. destruct (En_elim_val _ _ _ _ _ _ _ _ HE W σ α G (wle_refl _) HI) as (->&?&_).
    split; [left; done|by apply dis_leaf].
  - destruct (En_elim_nonval _ _ _ _ _ _ _ _ Hv HE W σ α G (wle_refl _) HI) as (_&?&?&_).
    split; [by right|done].
Qed.

Lemma adequacy δ e ρ t0 :
  locs e = ∅ -> typed δ ∅ ∅ ∅ e ρ ->
  forall c, rtc tstep (∅,∅,{[(t0,t0)]},Leaf t0,e) c ->
  match c with (σ',α',G',T',e') =>
    ((is_val e' /\ is_leaf T') \/ reducible true σ' α' G' T' e') /\ disentangled G' α' T' e' end.
Proof.
  intros Hl Ht c Hc. apply rtc_nsteps in Hc as [k Hk].
  set (η := fun _ : string => t0). set (ξ := fun _ : string => (None : option sclo)).
  assert (HG : GInv ρ η ξ t0 (k + 0) (∅,∅,{[(t0,t0)]},Leaf t0,e)).
  { exists (mkW ∅ {[(t0,t0)]}). split.
    - split; [done|]. intros l. simpl. rewrite !lookup_empty. done.
    - rewrite -(ssubst_empty e). eapply sem_typed_elim; [by apply fundamental|].
      split; [apply eqv_refl|]. split; [intros; apply reach_refl|].
      split; [intros a b Hab; set_solver|].
      split; [intros x ρ' Hx; done|intros x v Hx; done]. }
  pose proof (GInv_nsteps ρ η ξ t0 k _ _ Hk 0 HG) as Hfin.
  destruct c as [[[[σ' α'] G'] T'] e']. exact (GInv_safe ρ η ξ t0 _ _ _ _ _ Hfin).
Qed.
End TypeDisSound.

From stdpp Require Import relations gmap.
From dislog.lang Require Import syntax semantics reducible disentangled.
From dislog.types Require Import syntactical.

(* Pure operational definitions from src/logic/wpg_adequacy.v. *)
Definition step '(σ,α,G,T,e) '(σ',α',G',T',e') :=
  lang.semantics.step σ α G T e σ' α' G' T' e'.

Definition safe he σ α G T e :=
  (is_val e /\ is_leaf T) \/ reducible he σ α G T e.

Definition always_safe_and_disentangled (allow_oob:bool) (e:expr) :=
  forall t0 σ' α' G' T' e',
  rtc step (∅,∅,{[(t0,t0)]},(Leaf t0),e) (σ',α',G',T',e') ->
  safe allow_oob σ' α' G' T' e' /\ disentangled G' α' T' e'.

Theorem soundness δ e ρ :
  locs e = ∅ ->
  syntactical.typed δ ∅ ∅ ∅ e ρ ->
  always_safe_and_disentangled true e.
Proof.
  intros Hl Ht t0 σ' α' G' T' e' Hs.
  exact (TypeDisSound.adequacy δ e ρ t0 Hl Ht (σ',α',G',T',e') Hs).
Qed.
