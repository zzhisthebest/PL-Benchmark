From Stdlib Require Import Arith Lia Bool List.
Module Type CONSTANTS. Parameter label : Set. End CONSTANTS.
Module Kernel (C:CONSTANTS).
Inductive shape (T:Type) := sc (c:C.label) | sv (i:nat) | sq (f:T->T) | sa (l r:T).
Arguments sc {T}. Arguments sv {T}. Arguments sq {T}. Arguments sa {T}.
Module Type SYNTAX.
Parameter dtype : Set.
Parameter Const : C.label -> dtype.
Parameter support : dtype -> list C.label.
Parameter Var : nat->dtype.
Parameter Funty : dtype->dtype->dtype.
Parameter All : (dtype->dtype)->dtype.
Parameter Body : (dtype->dtype)->Prop.
Parameter view : dtype->shape dtype.
Parameter free : nat->dtype->bool.
Parameter fresh : dtype->nat.
Parameter replace : nat->dtype->dtype->dtype.
Definition pack (s:shape dtype) := match s with sc c=>Const c | sv i=>Var i | sq f=>All f | sa a b=>Funty a b end.
Parameter pack_view : forall t, pack (view t)=t.
Parameter body_view : forall t f, view t=sq f -> Body f.
Parameter view_all : forall f, Body f -> exists g, view (All f)=sq g /\ forall u,g u=f u.
Parameter view_var : forall x, view (Var x)=sv x.
Parameter view_fun : forall a b, view (Funty a b)=sa a b.
Parameter body_id : Body (fun t=>t).
Parameter body_var : forall x, Body (fun _=>Var x).
Parameter body_fun : forall f g, Body f -> Body g -> Body (fun u=>Funty (f u) (g u)).
Parameter body_const : forall t, Body (fun _=>t).
Parameter body_replace : forall x t, Body (fun u=>replace x u t).
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=replace x u t.
Parameter all_ext : forall f g, (forall u, f u = g u) -> All f = All g.
Parameter fresh_bound : forall t x, fresh t <= x -> free x t = false.
Parameter body_const_binder : forall f, Body f -> Body (fun u=>All (fun _=>f u)).
Parameter free_var : forall x y, free x (Var y)=Nat.eqb x y.
Parameter free_arr : forall x a b, free x (Funty a b)=orb (free x a) (free x b).
Parameter free_all : forall f x y, Body f -> x<>y -> free x (All f)=free x (f (Var y)).
Parameter size : dtype->nat.
Parameter view_smaller : forall t, match view t with
| sq f=>forall x,size (f(Var x)) < size t
| sa a b=>size a<size t /\ size b<size t | sc _|sv _=>True end.
Parameter view_const : forall c, view (Const c)=sc c.
Parameter support_var : forall i,support (Var i)=nil.
Parameter support_const : forall c,support (Const c)=c::nil.
Parameter support_arr : forall a b,support (Funty a b)=support a ++ support b.
Parameter support_mu : forall f u,Body f -> support u=nil -> support (All f)=support (f u).
Parameter all_inj : forall f g, Body f -> Body g -> All f=All g -> forall u,f u=g u.
Parameter replace_fresh_open : forall f x, Body f -> fresh (All f) <= x ->
  forall u, replace x u (f (Var x)) = f u.
Parameter size_const : forall c,size(Const c)=0.
Parameter under_mu : forall f u, Body f -> size u=0 -> size(f u)<size(All f).
(* Object-language names are labels, distinct from the kernel's probes [Var].
   Opening at a fresh name must determine opening at every argument. *)
Parameter replace_label : (C.label -> bool) -> dtype -> dtype -> dtype.
Parameter replace_label_const : forall hit u c, replace_label hit u (Const c) =
  if hit c then u else Const c.
Parameter replace_label_arr : forall hit u a b, replace_label hit u (Funty a b) =
  Funty (replace_label hit u a) (replace_label hit u b).
Parameter instantiate_label : forall f hit c u, Body f ->
  (forall d, List.In d (support (All f)) -> hit d = false) -> hit c = true ->
  replace_label hit u (f (Const c)) = f u.
(* Renaming object-language labels preserves structure, also under binders. *)
Parameter rename_labels : (C.label -> C.label) -> dtype -> dtype.
Parameter rename_const : forall r c, rename_labels r (Const c) = Const (r c).
Parameter rename_var : forall r i, rename_labels r (Var i) = Var i.
Parameter rename_fun : forall r a b, rename_labels r (Funty a b) =
  Funty (rename_labels r a) (rename_labels r b).
Parameter rename_fixed : forall r t,
  (forall c, List.In c (support t) -> r c = c) -> rename_labels r t = t.
Parameter rename_all : forall r f, Body f -> exists g, Body g /\
  rename_labels r (All f) = All g /\ forall u, rename_labels r (f u) = g (rename_labels r u).
End SYNTAX.
Module Export Syntax : SYNTAX.
Inductive syn (A:Set) : Set := V (x:A) | Q (b:syn (option A)) | Arr (a b:syn A) | K (c:C.label).
Arguments K {A}. Arguments V {A}. Arguments Q {A}. Arguments Arr {A}.
Fixpoint ren {A B:Set} (f:A->B) (s:syn A) : syn B :=
 match s with K c=>K c | V x=>V(f x) | Q b=>Q(ren (option_map f) b) | Arr a b=>Arr (ren f a) (ren f b) end.
Fixpoint bind {A B:Set} (f:A->syn B) (s:syn A) : syn B :=
 match s with K c=>K c | V x=>f x | Arr a b=>Arr (bind f a) (bind f b)
 | Q b=>Q(bind (fun o=>match o with None=>V None|Some y=>ren (@Some B) (f y) end) b) end.
Fixpoint maxatom {A:Set} (k:A->nat) (s:syn A) : nat :=
 match s with K _=>0 | V x=>k x | Q b=>maxatom (fun o=>match o with None=>0|Some y=>k y end) b
 | Arr a b=>Nat.max (maxatom k a) (maxatom k b) end.
Definition dtype:=syn nat. Definition Const := @K nat. Definition Var:=@V nat. Definition Funty:=@Arr nat.
Definition seed : dtype := Q (V None).
Definition abstract_atom x (s:dtype) := Q(ren (fun a=>if Nat.eqb x a then None else Some a) s).
Definition replace x (u s:dtype) := bind (fun y=>if Nat.eqb x y then u else V y) s.
Definition free x (s:dtype) := Nat.ltb 0 (maxatom (fun y=>if Nat.eqb x y then 1 else 0) s).
Definition inst (b:syn (option nat)) (u:dtype) :=
  bind (fun a => match a with None => u | Some x => Var x end) b.
Definition Body (f:dtype->dtype) := exists b, forall u, f u = inst b u.
Definition fresh (t:dtype) := maxatom S t.
Definition All (f:dtype->dtype) := let x := fresh (f seed) in abstract_atom x (f (Var x)).

Definition view (t:dtype) : shape dtype := match t with K c=>sc c | V i=>sv i|Q b=>sq(inst b)|Arr a b=>sa a b end.
Fixpoint Every {A:Set} (P:A->Prop) (t:syn A) : Prop :=
 match t with K _=>True | V x=>P x | Q b=>Every (fun o=>match o with None=>True|Some y=>P y end) b
 | Arr a b=>Every P a /\ Every P b end.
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
 set (n := fresh (inst b seed)).
 apply undo. 
 assert (M: Every (fun x=>match x with None=>True|Some a=> S a <= n end) b).
 { pose proof (bound_inst b nat (fun o=>match o with None=>seed|Some v=>Var v end) S n (Nat.le_refl n)) as H.
   revert H. 

   eapply every_mono. intros [v|]; simpl; auto. }
 revert M.

 eapply every_mono. intros [v|]; simpl.
 - intros H. destruct (n =? v) eqn:E; auto; apply Nat.eqb_eq in E; lia.
 - now rewrite Nat.eqb_refl.
Qed.

Definition pack (s:shape dtype) := match s with sc c=>Const c | sv i=>Var i | sq f=>All f | sa a b=>Funty a b end.
Lemma pack_view t : pack (view t)=t.
Proof. destruct t; try reflexivity; apply repack. Qed.
Lemma body_view t f : view t=sq f -> Body f.
Proof. destruct t; simpl; intros H; try discriminate; inversion H; subst. eexists; reflexivity. Qed.
Lemma view_all f : Body f -> exists g, view (All f)=sq g /\ forall u,g u=f u.
Proof. intros [b H]. exists (inst b); split; [|intros; symmetry; apply H].
 assert (E:All f=All(inst b)) by (unfold All; repeat rewrite H; reflexivity).
 rewrite E, repack; reflexivity. Qed.
Lemma view_var x : view (Var x)=sv x. Proof. reflexivity. Qed.
Lemma view_fun a b : view (Funty a b)=sa a b. Proof. reflexivity. Qed.
Fixpoint depth {A:Set} (s:syn A) := match s with K _|V _=>0 | Q b=>S(depth b) | Arr a b=>S(Nat.max(depth a)(depth b)) end.
Lemma depth_ren {A} (t:syn A) : forall (B:Set) (f:A->B), depth (ren f t)=depth t.
Proof. induction t; intros; simpl; f_equal; eauto; f_equal; eauto. Qed.
Lemma depth_bind {A} (t:syn A) : forall (B:Set) (f:A->syn B), (forall x,depth (f x)=0) -> depth (bind f t)=depth t.
Proof. induction t; intros; simpl; try reflexivity; auto; f_equal; try (f_equal; eauto).
 apply IHt. intros [a|]; simpl; auto. rewrite depth_ren; auto. Qed.
Definition size (t:dtype) := depth t.
Lemma view_smaller t : match view t with sq f=>forall x,size(f(Var x))<size t
| sa a b=>size a<size t /\ size b<size t | sc _|sv _=>True end.
Proof. destruct t; simpl; unfold size, inst; simpl; try lia; try tauto.
 intro x; rewrite depth_bind; [lia|intros [y|]; reflexivity]. Qed.
Lemma body_id : Body (fun t=>t). Proof. exists (V None); reflexivity. Qed.
Lemma body_var x : Body (fun _=>Var x). Proof. exists (V (Some x)); reflexivity. Qed.
Lemma body_fun f g : Body f -> Body g -> Body (fun u=>Funty (f u) (g u)).
Proof. intros [a A] [b B]; exists (Arr a b); intros; now rewrite A,B. Qed.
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
 - intros [b H]. exists (fresh (inst b seed)), (inst b (Var (fresh (inst b seed)))).
   pose proof (repack b) as E; unfold All, abstract_atom in E; injection E as E.
   intro u. rewrite <-open_close. unfold close_var. rewrite E. apply H.
 - intros [x [t H]]. exists (close_var x t); intro u; rewrite open_close; apply H.
Qed.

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
 }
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


Lemma free_var x y : free x (Var y)=Nat.eqb x y.
Proof. unfold free; simpl; destruct (x =? y); reflexivity. Qed.
Lemma free_arr x a b : free x (Funty a b)=orb (free x a) (free x b).
Proof. unfold free; simpl. destruct (maxatom _ a), (maxatom _ b); reflexivity. Qed.
Lemma max_bind {A:Set} (s:syn A) : forall (B:Set) (f:A->syn B) k h,
  (forall a,maxatom k (f a)=h a) -> maxatom k (bind f s)=maxatom h s.
Proof. induction s; intros; simpl; auto; try(solve [f_equal;eauto]).
 apply IHs; intros [a|]; simpl; auto. rewrite (max_ren _ _ _ (@Some B) k); auto. Qed.
Lemma free_all f x y : Body f -> x<>y -> free x (All f)=free x (f (Var y)).
Proof. intros [b H] D. rewrite (all_ext f (inst b) H),repack,H.
 unfold free,inst; simpl. f_equal. symmetry; apply max_bind. intros [a|]; simpl; auto.
 apply Nat.eqb_neq in D; now rewrite D. Qed.
Lemma view_const c : view (Const c)=sc c. Proof. reflexivity. Qed.
Fixpoint collect {A:Set} (s:syn A) : list C.label := match s with
 | V _=>nil | K c=>c::nil | Arr a b=>collect a++collect b | Q b=>collect b end.
Definition support := @collect nat.
Lemma support_var i : support (Var i)=nil. Proof. reflexivity. Qed.
Lemma support_const c : support (Const c)=c::nil. Proof. reflexivity. Qed.
Lemma support_arr a b : support(Funty a b)=support a++support b. Proof. reflexivity. Qed.
Lemma collect_ren {A:Set} (s:syn A) : forall (B:Set)(f:A->B),collect (ren f s)=collect s.
Proof. induction s; intros; simpl; auto; f_equal; eauto. Qed.
Lemma collect_bind {A:Set}(s:syn A) : forall (B:Set)(f:A->syn B),
 (forall a,collect (f a)=nil)->collect(bind f s)=collect s.
Proof. induction s; intros; simpl; auto; try(solve [f_equal; eauto]).
 apply IHs. intros [a|]; simpl; auto. rewrite collect_ren; auto. Qed.
Lemma support_mu f u : Body f -> support u=nil -> support (All f)=support(f u).
Proof. intros [b E] H. rewrite (all_ext f (inst b) E),repack,E.
 unfold support,inst; simpl. symmetry. apply collect_bind. intros [a|]; simpl; auto. Qed.
Lemma all_inj f g : Body f -> Body g -> All f=All g -> forall u,f u=g u.
Proof. intros F G H u. destruct (view_all _ F) as [p [P E]], (view_all _ G) as [q [Q' D]].
 rewrite H,Q' in P. injection P as P. subst; congruence. Qed.
Local Lemma all_atoms_bounded {A:Set} (b:syn A) :
  forall k n, maxatom k b <= n -> Every (fun a => k a <= n) b.
Proof.
  induction b; intros k n H; simpl in *; try tauto; auto.
  - specialize (IHb (fun o => match o with Some a => k a | None => 0 end) n H).
    eapply every_mono; [|exact IHb]. intros [a|]; simpl; auto.
  - split; [apply IHb1 | apply IHb2]; lia.
Qed.
Lemma replace_fresh_open f x : Body f -> fresh (All f) <= x ->
  forall u, replace x u (f (Var x)) = f u.
Proof.
  intros [b E] H u.
  rewrite (all_ext f (inst b) E), repack in H.
  rewrite !E, <- open_close.
  assert (C : close_var x (inst b (Var x)) = b).
  { unfold close_var, inst. apply undo.
    unfold fresh in H; simpl in H.
    eapply every_mono; [|apply all_atoms_bounded; exact H].
    intros [a|] Ha; simpl in *.
    - assert (x =? a = false) as N by (apply Nat.eqb_neq; lia).
      now rewrite N.
    - now rewrite Nat.eqb_refl. }
  now rewrite C.
Qed.
Lemma size_const c : size(Const c)=0. Proof. reflexivity. Qed.
Lemma under_mu f u : Body f -> size u=0 -> size(f u)<size(All f).
Proof. intros [b E] H. rewrite (all_ext f (inst b) E),repack,E.
 unfold size,inst; simpl. rewrite depth_bind; [lia|intros [a|]; auto]. Qed.
Fixpoint map_label {A:Set} (hit:C.label->bool) (u t:syn A) : syn A :=
  match t with
  | K c => if hit c then u else K c
  | V x => V x
  | Arr a b => Arr (map_label hit u a) (map_label hit u b)
  | Q b => Q (map_label hit (ren (@Some A) u) b)
  end.
Definition replace_label := @map_label nat.
Lemma replace_label_const : forall hit u c, replace_label hit u (Const c) =
  if hit c then u else Const c.
Proof. reflexivity. Qed.
Lemma replace_label_arr : forall hit u a b, replace_label hit u (Funty a b) =
  Funty (replace_label hit u a) (replace_label hit u b).
Proof. reflexivity. Qed.
Local Lemma map_label_ren {A:Set} (t:syn A) : forall (B:Set) (g:A->B) hit u,
  map_label hit (ren g u) (ren g t) = ren g (map_label hit u t).
Proof.
  induction t; intros; simpl; try reflexivity.
  - f_equal. rewrite <- IHt. f_equal.
    transitivity (ren (fun x => Some (g x)) u);
      [apply ren_comp|symmetry; apply ren_comp]; reflexivity.
  - now rewrite IHt1, IHt2.
  - destruct (hit c); reflexivity.
Qed.
Local Lemma map_label_bind {A:Set} (b:syn A) : forall (B:Set)
  (f g:A->syn B) hit u,
  (forall c, List.In c (collect b) -> hit c=false) ->
  (forall x, map_label hit u (f x)=g x) ->
  map_label hit u (bind f b)=bind g b.
Proof.
  induction b; intros B f g hit u H E; simpl; auto.
  - f_equal. apply IHb; [exact H|]. intros [x|]; simpl; auto.
    now rewrite map_label_ren, E.
  - f_equal; [apply IHb1|apply IHb2]; auto;
      intros d D; apply H; simpl; apply in_or_app; auto.
  - rewrite H; simpl; auto.
Qed.
Lemma instantiate_label : forall f hit c u, Body f ->
  (forall d, List.In d (support (All f)) -> hit d = false) -> hit c = true ->
  replace_label hit u (f (Const c)) = f u.
Proof.
  intros f hit c u [b E] H C0. rewrite (all_ext f (inst b) E), repack in H.
  rewrite !E. apply map_label_bind; [exact H|]. intros [a|]; simpl; [reflexivity|now rewrite C0].
Qed.
Fixpoint relabel {A:Set} (r:C.label -> C.label) (t:syn A) : syn A :=
  match t with V x => V x | K c => K (r c) | Arr a b => Arr (relabel r a) (relabel r b)
             | Q b => Q (relabel r b) end.
Definition rename_labels := @relabel nat.
Lemma rename_const r c : rename_labels r (Const c) = Const (r c). Proof. reflexivity. Qed.
Lemma rename_var r i : rename_labels r (Var i) = Var i. Proof. reflexivity. Qed.
Lemma rename_fun r a b : rename_labels r (Funty a b) = Funty (rename_labels r a) (rename_labels r b).
Proof. reflexivity. Qed.
Local Lemma relabel_fixed {A:Set} (t:syn A) r :
  (forall c, List.In c (collect t) -> r c = c) -> relabel r t = t.
Proof.
  induction t; simpl; intros H; f_equal; auto.
  - apply IHt1. intros c Hc. apply H, in_or_app. now left.
  - apply IHt2. intros c Hc. apply H, in_or_app. now right.
Qed.
Lemma rename_fixed r t : (forall c, List.In c (support t) -> r c = c) -> rename_labels r t = t.
Proof. apply relabel_fixed. Qed.
Local Lemma relabel_ren {A:Set} (t:syn A) r : forall (B:Set) (h:A->B),
  relabel r (ren h t) = ren h (relabel r t).
Proof. induction t; intros; simpl; f_equal; auto. Qed.
Local Lemma relabel_bind {A:Set} (t:syn A) r : forall (B:Set) (f g:A->syn B),
  (forall x, relabel r (f x)=g x) -> relabel r (bind f t)=bind g (relabel r t).
Proof.
  induction t; intros B f g E; simpl; auto; f_equal; auto.
  apply IHt. intros [x|]; simpl; auto. now rewrite relabel_ren, E.
Qed.
Lemma rename_all r f : Body f -> exists g, Body g /\
  rename_labels r (All f) = All g /\ forall u, rename_labels r (f u) = g (rename_labels r u).
Proof.
  intros [b E]. exists (inst (relabel r b)). split.
  - exists (relabel r b); reflexivity.
  - split.
    + rewrite (all_ext f (inst b) E), !repack. reflexivity.
    + intro u. rewrite E. apply relabel_bind. intros [x|]; reflexivity.
Qed.
End Syntax.
End Kernel.
