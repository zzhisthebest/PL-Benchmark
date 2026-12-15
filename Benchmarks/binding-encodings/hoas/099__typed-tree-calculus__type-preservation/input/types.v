Require Import String Arith Lia Bool List Nat Datatypes.

Require Import terms.

Open Scope string_scope.

Open Scope nat_scope.

Open Scope tree_scope.

Set Default Proof Using "Type".

Inductive shape (D:Type) := sv (x:nat) | sq (f:D->D) | sa (s t:D) | sl | ss (s:D) | sk (s t:D) | sf (s:D).
Arguments sv {D}. Arguments sq {D}. Arguments sa {D}. Arguments sl {D}.
Arguments ss {D}. Arguments sk {D}. Arguments sf {D}.

Module Type BINDING.
Parameter dtype : Type.
Parameter Var : nat -> dtype.
Parameter Leaf : dtype.
Parameter Stem Asf : dtype -> dtype.
Parameter Fork Funty : dtype -> dtype -> dtype.
Parameter All : (dtype->dtype)->dtype.
Parameter Body : (dtype->dtype)->Prop.
Parameter view : dtype->shape dtype.
Parameter fresh : dtype -> nat.
Parameter free : nat -> dtype -> bool.
Parameter positive : bool -> nat -> dtype -> bool.
Parameter replace : nat -> dtype -> dtype -> dtype.
Definition pack (v:shape dtype) := match v with sv x=>Var x | sq f=>All f | sa a b=>Funty a b | sl=>Leaf | ss a=>Stem a | sk a b=>Fork a b | sf a=>Asf a end.
Parameter pack_view : forall t, pack (view t)=t.
Parameter body_view : forall t f, view t=sq f -> Body f.
Parameter view_all : forall f, Body f -> exists g, view (All f)=sq g /\ forall u,g u=f u.
Parameter view_var : forall x, view (Var x)=sv x.
Parameter view_leaf : view Leaf=sl.
Parameter view_fun : forall a b, view (Funty a b)=sa a b.
Parameter view_stem : forall a, view (Stem a)=ss a.
Parameter view_fork : forall a b, view (Fork a b)=sk a b.
Parameter view_asf : forall a, view (Asf a)=sf a.
Parameter size : dtype -> nat.
Parameter view_smaller : forall t, match view t with
| sq f => forall x, size (f (Var x)) < size t
| ss a | sf a => size a < size t | sk a b | sa a b => size a < size t /\ size b < size t | _=> True end.
Parameter body_id : Body (fun t=>t).
Parameter body_var : forall x, Body (fun _=>Var x).
Parameter body_leaf : Body (fun _=>Leaf).
Parameter body_fun : forall f g, Body f -> Body g -> Body (fun u=>Funty (f u) (g u)).
Parameter body_fork : forall f g, Body f -> Body g -> Body (fun u=>Fork (f u) (g u)).
Parameter body_stem : forall f, Body f -> Body (fun u=>Stem (f u)).
Parameter body_asf : forall f, Body f -> Body (fun u=>Asf (f u)).
Parameter body_const : forall t, Body (fun _=>t).
Parameter body_replace : forall x t, Body (fun u=>replace x u t).
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=replace x u t.
Parameter positive_open : forall x y f, Body f -> x<>y -> forall p, positive p x (All f) = positive p x (f (Var y)).
Parameter positive_free : forall x t, free x t = negb (positive true x (Funty t Leaf) && positive true x t).
Parameter positive_node : forall p x t, positive p x t =
 match view t with sv y=>if Nat.eqb x y then p else true | sq f=>positive p x (f (Var (S x)))
 | sa a b=> positive (negb p) x a && positive p x b | sl=>true | ss a|sf a=>positive p x a
 | sk a b=>positive p x a && positive p x b end.
Parameter replace_node : forall x u t, replace x u t =
 match view t with sv y=>if Nat.eqb x y then u else Var y | sq _=>replace x u t
 | sa a b=>Funty (replace x u a) (replace x u b) | sl=>Leaf | ss a=>Stem (replace x u a)
 | sf a=>Asf (replace x u a) | sk a b=>Fork (replace x u a) (replace x u b) end.
Parameter replace_all_shape : forall x u t f, view t = sq f -> exists g, view (replace x u t)=sq g.
Parameter all_ext : forall f g, (forall u, f u = g u) -> All f = All g.
Parameter fresh_bound : forall t x, fresh t <= x -> free x t = false.
Parameter body_const_binder : forall f, Body f -> Body (fun u=>All (fun _=>f u)).
Parameter Body2 : (dtype -> dtype -> dtype) -> Prop.
Parameter body2_first : Body2 (fun a _ => a).
Parameter body2_second : Body2 (fun _ b => b).
Parameter body2_fun : forall f g, Body2 f -> Body2 g ->
  Body2 (fun a b => Funty (f a b) (g a b)).
Parameter body2_fork : forall f g, Body2 f -> Body2 g ->
  Body2 (fun a b => Fork (f a b) (g a b)).
Parameter body2_apply : forall f g, Body f -> Body2 g ->
  Body2 (fun a b => f (g a b)).
Parameter body2_all : forall f, Body2 f -> Body (fun a => All (f a)).
Parameter replace_all : forall x u f, Body f ->
  exists g, Body g /\ replace x u (All f) = All g /\
    forall v, g (replace x u v) = replace x u (f v).
End BINDING.

Module Export Syntax : BINDING.
(* Under a binder, None is the nearest bound variable and Some moves
   outward one binder. At the root, variables are free atoms, never offsets. *)
Inductive syn (A:Set) : Set :=
| V (x:A) | Q (body:syn (option A)) | Arr (l r:syn A) | Lf
| St (a:syn A) | Fk (a b:syn A) | Af (a:syn A).
Arguments V {A}. Arguments Q {A}. Arguments Arr {A}. Arguments Lf {A}.
Arguments St {A}. Arguments Fk {A}. Arguments Af {A}.
Fixpoint ren {A B:Set} (f:A->B) (t:syn A) : syn B :=
  match t with
  | V x => V (f x) | Q b => Q (ren (option_map f) b)
  | Arr a b => Arr (ren f a) (ren f b) | Lf => Lf | St a => St (ren f a)
  | Fk a b => Fk (ren f a) (ren f b) | Af a => Af (ren f a) end.
Fixpoint bind {A B:Set} (f:A->syn B) (t:syn A) : syn B :=
  match t with
  | V x => f x | Q b => Q (bind (fun x => match x with None => V None
                              | Some y => ren (@Some B) (f y) end) b)
  | Arr a b => Arr (bind f a) (bind f b) | Lf => Lf | St a => St (bind f a)
  | Fk a b => Fk (bind f a) (bind f b) | Af a => Af (bind f a) end.
Fixpoint maxatom {A:Set} (key:A->nat) (t:syn A) : nat :=
  match t with V x => key x | Q b => maxatom (fun x => match x with None => 0
                                     | Some y => key y end) b
  | Arr a b | Fk a b => Nat.max (maxatom key a) (maxatom key b)
  | Lf => 0 | St a | Af a => maxatom key a end.
Fixpoint polarity {A:Set} (hit:A->bool) (p:bool) (t:syn A) : bool :=
  match t with V y => if hit y then p else true | Lf => true
  | Q b => polarity (fun y => match y with None => false | Some z => hit z end) p b
  | Arr a b => polarity hit (negb p) a && polarity hit p b
  | Fk a b => polarity hit p a && polarity hit p b
  | St a | Af a => polarity hit p a end.
Definition dtype := syn nat.
Definition Var := @V nat. Definition Funty := @Arr nat. Definition Leaf := @Lf nat.
Definition Stem := @St nat. Definition Fork := @Fk nat. Definition Asf := @Af nat.
Definition abstract_atom x (t:dtype) := Q (ren (fun y => if Nat.eqb x y then None else Some y) t).
Definition replace x (u t:dtype) := bind (fun y => if Nat.eqb x y then u else V y) t.
Definition free x (t:dtype) := Nat.ltb 0 (maxatom (fun y => if Nat.eqb x y then 1 else 0) t).
Definition positive p x (t:dtype) := polarity (Nat.eqb x) p t.

Definition inst (b:syn (option nat)) (u:dtype) :=
  bind (fun a => match a with None => u | Some x => Var x end) b.
Definition Body (f:dtype->dtype) := exists b, forall u, f u = inst b u.
Definition fresh (t:dtype) := maxatom S t.
Definition All (f:dtype->dtype) := let x := fresh (f Leaf) in abstract_atom x (f (Var x)).
Definition view (t:dtype) : shape dtype := match t with
| V x => sv x | Q b => sq (inst b) | Arr a b => sa a b | Lf => sl
| St a => ss a | Fk a b => sk a b | Af a => sf a end.
Fixpoint Every {A:Set} (P:A->Prop) (t:syn A) : Prop :=
 match t with V x => P x | Q b => Every (fun o=>match o with None=>True|Some a=>P a end) b
 | Arr a b | Fk a b => Every P a /\ Every P b | Lf => True | St a | Af a => Every P a end.

Lemma every_mono {C} (s:syn C) : forall (P Q:C->Prop), (forall a,P a->Q a)-> Every P s -> Every Q s.
Proof. induction s; simpl; intros; try tauto; eauto; try (split; [eapply IHs1 | eapply IHs2]; eauto; tauto).
 eapply IHs; [|eassumption]. intros [v|]; simpl; auto.
Qed.

Lemma ren_comp {A} (t:syn A) : forall (B C:Set) (f:A->B) (g:B->C) (h:A->C),
  (forall a, g (f a)=h a) -> ren g (ren f t)=ren h t.
Proof. induction t; intros; simpl; f_equal; eauto.
  apply IHt. intros [a|]; simpl; f_equal; auto.
Qed.

Lemma undo {A} (t:syn A) : forall (B:Set) (f:A->syn B) (g:B->A),
 Every (fun a=>ren g (f a)=V a) t -> ren g (bind f t)=t.
Proof. induction t; intros B f g E; simpl in *; try tauto; f_equal; try (apply IHt1; tauto); try (apply IHt2; tauto); try (apply IHt; assumption).
 apply IHt. clear IHt. revert E. 

 eapply every_mono. intros [v|]; simpl; auto. intros E.
 transitivity (ren (@Some A) (ren g (f v))).
 - transitivity (ren (fun a=>Some(g a)) (f v)); [apply ren_comp|symmetry; apply ren_comp]; reflexivity.
 - now rewrite E.
Qed.

Lemma max_ren {A} (t:syn A) : forall (B:Set) (k:B->nat) (f:A->B) h,
 (forall x,k (f x)=h x) -> maxatom k (ren f t)=maxatom h t.
Proof. induction t; intros; simpl; try reflexivity; try now f_equal; try (f_equal; eauto).
 apply IHt. intros [v|]; simpl; auto.
Qed.
Lemma bound_inst {A} (t:syn A) : forall (B:Set) (f:A->syn B) (key:B->nat) n,
 maxatom key (bind f t)<=n -> Every (fun x=>maxatom key (f x)<=n) t.
Proof.
 induction t; intros B f key n H; simpl in *; try tauto;
 try (split; [apply IHt1|apply IHt2]; lia); try (apply IHt; assumption).
 specialize (IHt _ (fun o=>match o with None=>V None|Some a=>ren (@Some B) (f a) end)
   (fun o=>match o with None=>0|Some a=>key a end) n H).
 clear H. revert IHt.

 eapply every_mono. intros [v|]; simpl; auto. 
 rewrite (max_ren (f v) _ _ (@Some B) key); auto.
Qed.

Lemma repack b : All (inst b)=Q b.
Proof. unfold All, abstract_atom. f_equal.
 set (n := fresh (inst b Leaf)).
 apply undo. 
 assert (M: Every (fun x=>match x with None=>True|Some a=> S a <= n end) b).
 { pose proof (bound_inst b nat (fun o=>match o with None=>Leaf|Some v=>Var v end) S n (Nat.le_refl n)) as H.
   revert H. 

   eapply every_mono. intros [v|]; simpl; auto. }
 revert M.

 eapply every_mono. intros [v|]; simpl.
 - intros H. destruct (n =? v) eqn:E; auto; apply Nat.eqb_eq in E; lia.
 - now rewrite Nat.eqb_refl.
Qed.

Definition pack (v:shape dtype) := match v with sv x=>Var x | sq f=>All f | sa a b=>Funty a b | sl=>Leaf | ss a=>Stem a | sk a b=>Fork a b | sf a=>Asf a end.
Lemma pack_view t : pack (view t)=t.
Proof. destruct t; try reflexivity; apply repack. Qed.
Lemma body_view t f : view t=sq f -> Body f.
Proof. destruct t; simpl; intros H; try discriminate; inversion H; subst. eexists; reflexivity. Qed.
Lemma view_all f : Body f -> exists g, view (All f)=sq g /\ forall u,g u=f u.
Proof. intros [b H]. exists (inst b); split; [|intros; symmetry; apply H].
 assert (E:All f=All(inst b)) by (unfold All; repeat rewrite H; reflexivity).
 rewrite E, repack; reflexivity. Qed.
Lemma view_var x : view (Var x)=sv x. Proof. reflexivity. Qed.
Lemma view_leaf : view Leaf=sl. Proof. reflexivity. Qed.
Lemma view_fun a b : view (Funty a b)=sa a b. Proof. reflexivity. Qed.
Lemma view_stem a : view (Stem a)=ss a. Proof. reflexivity. Qed.
Lemma view_fork a b : view (Fork a b)=sk a b. Proof. reflexivity. Qed.
Lemma view_asf a : view (Asf a)=sf a. Proof. reflexivity. Qed.
Fixpoint depth {A} (t:syn A) : nat := match t with V _|Lf=>0 | Q a=>S(depth a)
| St a|Af a=>S(depth a) | Arr a b|Fk a b=>S(Nat.max (depth a) (depth b)) end.
Lemma depth_ren {A} (t:syn A) : forall (B:Set) (f:A->B), depth (ren f t)=depth t.
Proof. induction t; intros; simpl; f_equal; eauto; f_equal; eauto. Qed.
Lemma depth_bind {A} (t:syn A) : forall (B:Set) (f:A->syn B), (forall x,depth (f x)=0) -> depth (bind f t)=depth t.
Proof. induction t; intros; simpl; try reflexivity; auto; f_equal; try (f_equal; eauto).
 apply IHt. intros [a|]; simpl; auto. rewrite depth_ren; auto. Qed.
Definition size (t:dtype) := depth t.
Lemma view_smaller t : match view t with
| sq f => forall x, size (f (Var x)) < size t
| ss a | sf a => size a < size t | sk a b | sa a b => size a < size t /\ size b < size t | _=> True end.
Proof. destruct t; simpl; unfold size, inst; simpl; try lia; try tauto.
 intro x. rewrite depth_bind; [lia|intros [y|]; reflexivity]. Qed.
Lemma body_id : Body (fun t=>t). Proof. exists (V None); reflexivity. Qed.
Lemma body_var x : Body (fun _=>Var x). Proof. exists (V (Some x)); reflexivity. Qed.
Lemma body_leaf : Body (fun _=>Leaf). Proof. exists Lf; reflexivity. Qed.
Lemma body_fun f g : Body f -> Body g -> Body (fun u=>Funty (f u) (g u)).
Proof. intros [a A] [b B]; exists (Arr a b); intros; now rewrite A,B. Qed.
Lemma body_fork f g : Body f -> Body g -> Body (fun u=>Fork (f u) (g u)).
Proof. intros [a A] [b B]; exists (Fk a b); intros; now rewrite A,B. Qed.
Lemma body_stem f : Body f -> Body (fun u=>Stem (f u)).
Proof. intros [a A]; exists (St a); intros; now rewrite A. Qed.
Lemma body_asf f : Body f -> Body (fun u=>Asf (f u)).
Proof. intros [a A]; exists (Af a); intros; now rewrite A. Qed.

Lemma bind_ren {A} (t:syn A) : forall (B C:Set) (f:A->B) (g:B->syn C) (h:A->syn C),
  (forall a, g (f a)=h a) -> bind g (ren f t)=bind h t.
Proof. induction t; intros; simpl; f_equal; eauto. apply IHt. intros [a|]; simpl; f_equal; auto. Qed.
Lemma bind_id {A} (t:syn A) : forall f, (forall a,f a=V a) -> bind f t=t.
Proof. induction t; intros; simpl; f_equal; eauto. apply IHt. intros [a|]; simpl; auto. rewrite H; auto. Qed.
Definition close_var x (t:dtype) := ren (fun y=>if Nat.eqb x y then None else Some y) t.
Lemma open_close x t u : inst (close_var x t) u = replace x u t.
Proof. apply bind_ren. intro a; simpl. destruct (x =? a); reflexivity. Qed.
Lemma body_replace x t : Body (fun u=>replace x u t).
Proof. exists (close_var x t); intro u; symmetry; apply open_close. Qed.
Lemma body_const t : Body (fun _=>t).
Proof. exists (ren (@Some nat) t). intros u; unfold inst.
 rewrite (bind_ren t _ _ (@Some nat) _ (fun a=>V a)); [|reflexivity].
 symmetry; apply bind_id; reflexivity. Qed.
Lemma body_template f : Body f <-> exists x t, forall u,f u=replace x u t.
Proof. split.
 - intros [b H]. exists (fresh (inst b Leaf)), (inst b (Var (fresh (inst b Leaf)))).
   pose proof (repack b) as E; unfold All, abstract_atom in E; injection E as E.
   intro u. rewrite <-open_close. unfold close_var. rewrite E. apply H.
 - intros [x [t H]]. exists (close_var x t); intro u; rewrite open_close; apply H.
Qed.

Lemma polarity_bind {A} (t:syn A) : forall (B:Set) (f:A->syn B) (k:B->bool) (h:A->bool),
 (forall p a,polarity k p (f a) = if h a then p else true) ->
 forall p,polarity k p (bind f t)=polarity h p t.
Proof.
 assert (ren_pol: forall (C D:Set) (s:syn C) (f:C->D) k h, (forall a,k (f a)=h a)->
 forall p, polarity k p (ren f s)=polarity h p s).
 { intros C D s; revert D; induction s; intros D f k h H p; simpl.
 - now rewrite H.
 - apply IHs. intros [a|]; simpl; auto.
 - f_equal; [apply IHs1|apply IHs2]; auto.
 - reflexivity.
 - apply IHs; auto.
 - f_equal; [apply IHs1|apply IHs2]; auto.
 - apply IHs; auto. }
 induction t; intros; simpl; try (f_equal; eauto); try reflexivity; auto.
 apply IHt. intros p' [v|]; simpl; auto.
 rewrite (ren_pol _ _ _ (@Some B) _ k); auto.
Qed.
Lemma positive_open x y f : Body f -> x<>y -> forall p, positive p x (All f) = positive p x (f (Var y)).
Proof. intros [b E] D p. unfold All. repeat rewrite E. change (positive p x (All (inst b)) = positive p x (inst b (Var y))).
 rewrite repack. unfold positive; simpl. symmetry. unfold inst; apply polarity_bind.
 intros p' [v|]; simpl; auto. apply Nat.eqb_neq in D; now rewrite D.
Qed.
Lemma positive_free x t : free x t = negb (positive true x (Funty t Leaf) && positive true x t).
Proof.
 unfold free, positive; simpl; rewrite andb_true_r.
 assert (M: forall (A:Set) (s:syn A) (hit:A->bool),
 maxatom (fun y=> if hit y then 1 else 0) s = if polarity hit false s && polarity hit true s then 0 else 1).
 { intros A s; induction s; intros h; simpl.
 - destruct (h x0); auto.
 - set (h' := fun o:option A => match o with None=>false|Some a=>h a end).
   transitivity (maxatom (fun y=>if h' y then 1 else 0) s).
   + transitivity (maxatom (fun o=>match o with None=>0|Some a=>if h a then 1 else 0 end) s); [reflexivity|].
     assert (ext:forall (B:Set)(q:syn B) k k', (forall x,k x=k' x)->maxatom k q=maxatom k' q).
     { intros B q; induction q; intros; simpl; auto; try(solve [f_equal; eauto]). apply IHq. intros [v|]; simpl; auto. }
     apply ext; intros [v|]; reflexivity.
   + apply IHs.
 - rewrite IHs1, IHs2. destruct (polarity h false s1),(polarity h true s1),(polarity h false s2),(polarity h true s2); reflexivity.
 - reflexivity.
 - apply IHs.
 - rewrite IHs1, IHs2. destruct (polarity h false s1),(polarity h true s1),(polarity h false s2),(polarity h true s2); reflexivity.
 - apply IHs. }
 rewrite (M nat t (Nat.eqb x)). destruct (polarity (Nat.eqb x) false t && polarity (Nat.eqb x) true t); reflexivity.
Qed.

Lemma positive_node p x t : positive p x t =
 match view t with sv y=>if Nat.eqb x y then p else true | sq f=>positive p x (f (Var (S x)))
 | sa a b=> positive (negb p) x a && positive p x b | sl=>true | ss a|sf a=>positive p x a
 | sk a b=>positive p x a && positive p x b end.
Proof. destruct t; try reflexivity. simpl. rewrite <-(repack t) at 1. apply positive_open; [eexists; reflexivity|lia]. Qed.

Lemma replace_node x u t : replace x u t =
 match view t with sv y=>if Nat.eqb x y then u else Var y | sq _=>replace x u t
 | sa a b=>Funty (replace x u a) (replace x u b) | sl=>Leaf | ss a=>Stem (replace x u a)
 | sf a=>Asf (replace x u a) | sk a b=>Fork (replace x u a) (replace x u b) end.
Proof. destruct t; reflexivity. Qed.

Lemma replace_all_shape x u t f : view t = sq f -> exists g, view (replace x u t)=sq g.
Proof. destruct t; simpl; try discriminate. intro; eexists; reflexivity. Qed.
Lemma all_ext f g : (forall u, f u = g u) -> All f = All g.
Proof. intros E; unfold All; repeat rewrite E; reflexivity. Qed.
Lemma fresh_bound (t:dtype) x : fresh t <= x -> free x t = false.
Proof.
 assert (M:forall (A:Set)(s:syn A)(k:A->nat)(hit:A->bool),
 (forall y, hit y=true -> x < k y) -> maxatom k s<=x ->
 maxatom (fun a=>if hit a then 1 else 0) s=0).
 { intros A s; induction s; intros k hit H B; simpl in *.
 - destruct (hit x0) eqn:E; auto; specialize(H x0 E); lia.
 - specialize (IHs (fun o=>match o with None=>0|Some a=>k a end)
                   (fun o=>match o with None=>false|Some a=>hit a end)).
   assert (K:forall o, (match o with None=>false|Some a=>hit a end)=true ->
                        x < match o with None=>0|Some a=>k a end).
   { intros [v|]; simpl; auto; discriminate. }
   specialize(IHs K B). transitivity (maxatom (fun o=>if match o with None=>false|Some a=>hit a end then 1 else 0) s); [|exact IHs].
   assert (ext:forall (C:Set)(s:syn C) a b,(forall v,a v=b v)->maxatom a s=maxatom b s).
   { intros C r; induction r; intros; simpl; auto; try(solve [f_equal; eauto]). apply IHr. intros [v|]; simpl; auto. }
   apply ext; intros [v|]; reflexivity.
 - rewrite (IHs1 k hit H), (IHs2 k hit H); lia.
 - reflexivity.
 - eauto.
 - rewrite (IHs1 k hit H), (IHs2 k hit H); lia.
 - eauto. }
 unfold fresh,free; intro B. rewrite (M nat t S (Nat.eqb x)); auto.
 intros a H; apply Nat.eqb_eq in H; lia.
Qed.

Lemma ren_bind {A:Set} (t:syn A) : forall (B C:Set) (f:A->syn B) (g:B->C) h,
 (forall a,ren g (f a)=h a) -> ren g (bind f t)=bind h t.
Proof. induction t; intros; simpl; f_equal; eauto.
 apply IHt. intros [a|]; simpl; auto.
 transitivity (ren (fun b=>Some(g b)) (f a)); [apply ren_comp; reflexivity|].
 rewrite <-H. symmetry; apply ren_comp; reflexivity.
Qed.
Lemma const_all t : All (fun _=>t) = Q (ren (@Some nat) t).
Proof. rewrite <-(repack (ren (@Some nat) t)). apply all_ext.
 intro u. unfold inst. rewrite (bind_ren t _ _ (@Some nat) _ (fun a=>V a)); [|reflexivity].
 symmetry; apply bind_id; reflexivity.
Qed.
Lemma body_const_binder f : Body f -> Body (fun u=>All (fun _=>f u)).
Proof. intros [b H]. exists (Q (ren (@Some (option nat)) b)); intro u.
 rewrite const_all, H. unfold inst; simpl. f_equal.
 rewrite (ren_bind b _ _ _ (@Some nat) (fun o=>ren (@Some nat) (match o with None=>u|Some x=>Var x end))); [|reflexivity].
 symmetry; apply bind_ren. reflexivity.
Qed.

(* Two holes describe a syntactic body shared by two nested binders. *)
Local Definition inst2 (t:syn (option (option nat))) (a b:dtype) :=
  bind (fun o => match o with
    | None => b | Some None => a | Some (Some x) => Var x end) t.
Definition Body2 (f:dtype -> dtype -> dtype) :=
  exists t, forall a b, f a b = inst2 t a b.

Lemma body2_first : Body2 (fun a _ => a).
Proof. exists (V (Some None)); reflexivity. Qed.
Lemma body2_second : Body2 (fun _ b => b).
Proof. exists (V None); reflexivity. Qed.
Lemma body2_fun f g : Body2 f -> Body2 g ->
  Body2 (fun a b => Funty (f a b) (g a b)).
Proof. intros [s F] [t G]. exists (Arr s t). intros a b. rewrite F,G. reflexivity. Qed.
Lemma body2_fork f g : Body2 f -> Body2 g ->
  Body2 (fun a b => Fork (f a b) (g a b)).
Proof. intros [s F] [t G]. exists (Fk s t). intros a b. rewrite F,G. reflexivity. Qed.

Local Lemma bind_comp {A:Set} (t:syn A) :
  forall (B C:Set) (f:A->syn B) (g:B->syn C) h,
    (forall a, bind g (f a) = h a) -> bind g (bind f t) = bind h t.
Proof.
  induction t; intros; simpl; auto; try solve [f_equal; eauto].
  f_equal. apply IHt. intros [a|]; simpl; auto.
  transitivity (bind (fun x => ren (@Some C) (g x)) (f a)).
  - apply bind_ren; reflexivity.
  - rewrite <- H. symmetry. apply ren_bind; reflexivity.
Qed.

Lemma body2_apply f g : Body f -> Body2 g ->
  Body2 (fun a b => f (g a b)).
Proof.
  intros [s F] [t G].
  exists (bind (fun o => match o with
    | None => t | Some x => V (Some (Some x)) end) s).
  intros a b. rewrite F, G. unfold inst, inst2.
  symmetry. apply bind_comp. intros [x|]; reflexivity.
Qed.

Lemma body2_all f : Body2 f -> Body (fun a => All (f a)).
Proof.
  intros [s F]. exists (Q s). intros a.
  change (All (f a) = Q (bind (fun o => match o with
    | None => V None
    | Some v => ren (@Some nat) (match v with
      | None => a | Some x => Var x end) end) s)).
  rewrite <- repack. apply all_ext. intros b. rewrite F.
  unfold inst, inst2. symmetry. apply bind_comp.
  intros [[x|]|]; try reflexivity.
  rewrite bind_ren with (h:=@V nat); [apply bind_id; reflexivity | reflexivity].
Qed.

Lemma replace_all : forall x u f, Body f ->
  exists g, Body g /\ replace x u (All f) = All g /\
    forall v, g (replace x u v) = replace x u (f v).
Proof.
  intros x u f [b E].
  rewrite (all_ext f (inst b) E), repack.
  set (b' := bind (fun o => match o with
    | Some a => ren (@Some nat) (replace x u (Var a))
    | None => V None end) b).
  exists (inst b'). split; [eexists; reflexivity |].
  split; [rewrite repack; reflexivity |].
  intro v. rewrite E. unfold b', inst.
  rewrite bind_comp with (h:=fun a => match a with
    | Some z => replace x u (Var z) | None => replace x u v end).
  - symmetry. apply bind_comp. intros [y|]; simpl; auto.
  - intros [y|]; simpl; auto.
    rewrite bind_ren with (h:=@V nat); [apply bind_id; reflexivity | reflexivity].
Qed.
End Syntax.

Fixpoint bind_many (xs:list nat) (t:dtype) : dtype := match xs with nil=>t | x::r=>All (fun u=>replace x u (bind_many r t)) end.

Fixpoint  program_type p :=
  match p with
  | Node => Leaf
  | p1 @ p2 =>
    match view (program_type p1) with
      sl => Stem (program_type p2)
    | ss ty1 => Fork ty1 (program_type p2)
    | _ => Funty Leaf Leaf
    end
  | _ => Funty Leaf Leaf
  end.

Fixpoint get x (gamma: list (string * dtype)) :=
  match gamma with
  | (s,ty)::gamma1 => if (s =? x)%string then Some ty else get x gamma1
  | _ => None
  end.
