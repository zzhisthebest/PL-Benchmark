Require Language Original.
Require Import Metalib.Metatheory.
From Stdlib Require Import Lia.
Module N := Language.
Module B := Binding.
Module O := Original.
Definition read_flag (r:B.relflag) := match r with B.Rel=>O.Rel | B.Irrel=>O.Irrel end.
Definition write_flag (r:O.relflag) := match r with O.Rel=>B.Rel | O.Irrel=>B.Irrel end.
Fixpoint whereis (x:atom) (s:list atom) := match s with
 | nil=>None | y::tl=>if Atom.eq_dec x y then Some 0 else option_map S (whereis x tl) end.
Definition read_name s x := match whereis x s with Some i=>O.a_Var_b i | None=>O.a_Var_f x end.
Definition write_slot (s:list atom) i := match nth_error s i with Some x=>B.a_Var_f x | None=>B.a_Dangling (i-length s) end.
Fixpoint read_tm (s:list atom) (e:B.tm) {struct e} : O.tm := match e with
 | B.a_Star => O.a_Star
 | B.a_Dangling p0 => O.a_Var_b (length s+p0)
 | B.a_Var_f p0 => read_name s p0
 | B.a_Abs p0 p1 binder p2 => O.a_Abs (read_flag p0) (read_tm s  p1) (read_tm (binder::s)  p2)
 | B.a_UAbs p0 binder p1 => O.a_UAbs (read_flag p0) (read_tm (binder::s)  p1)
 | B.a_App p0 p1 p2 => O.a_App (read_tm s  p0) (read_flag p1) (read_tm s  p2)
 | B.a_Fam p0 => O.a_Fam p0
 | B.a_Const p0 => O.a_Const p0
 | B.a_Pi p0 p1 binder p2 => O.a_Pi (read_flag p0) (read_tm s  p1) (read_tm (binder::s)  p2)
 | B.a_Conv p0 p1 => O.a_Conv (read_tm s  p0) (read_co s  p1)
 | B.a_CPi p0 p1 => O.a_CPi (read_constraint s  p0) (read_tm s  p1)
 | B.a_CAbs p0 p1 => O.a_CAbs (read_constraint s  p0) (read_tm s  p1)
 | B.a_UCAbs p0 => O.a_UCAbs (read_tm s  p0)
 | B.a_CApp p0 p1 => O.a_CApp (read_tm s  p0) (read_co s  p1)
 | B.a_Bullet => O.a_Bullet
 | B.a_DataCon p0 => O.a_DataCon p0
 | B.a_Case p0 p1 => O.a_Case (read_tm s  p0) (read_brs s  p1)
 end
with read_brs (s:list atom) (e:B.brs) {struct e} : O.brs := match e with
 | B.br_None => O.br_None
 | B.br_One p0 p1 p2 => O.br_One p0 (read_tm s  p1) (read_brs s  p2)
 end
with read_co (s:list atom) (e:B.co) {struct e} : O.co := match e with
 | B.g_Triv => O.g_Triv
 | B.g_Var_b p0 => O.g_Var_b p0
 | B.g_Var_f p0 => O.g_Var_f p0
 | B.g_Beta p0 p1 => O.g_Beta (read_tm s  p0) (read_tm s  p1)
 | B.g_Refl p0 => O.g_Refl (read_tm s  p0)
 | B.g_Refl2 p0 p1 p2 => O.g_Refl2 (read_tm s  p0) (read_tm s  p1) (read_co s  p2)
 | B.g_Sym p0 => O.g_Sym (read_co s  p0)
 | B.g_Trans p0 p1 => O.g_Trans (read_co s  p0) (read_co s  p1)
 | B.g_PiCong p0 p1 binder p2 => O.g_PiCong (read_flag p0) (read_co s  p1) (read_co (binder::s)  p2)
 | B.g_AbsCong p0 p1 binder p2 => O.g_AbsCong (read_flag p0) (read_co s  p1) (read_co (binder::s)  p2)
 | B.g_AppCong p0 p1 p2 => O.g_AppCong (read_co s  p0) (read_flag p1) (read_co s  p2)
 | B.g_PiFst p0 => O.g_PiFst (read_co s  p0)
 | B.g_CPiFst p0 => O.g_CPiFst (read_co s  p0)
 | B.g_IsoSnd p0 => O.g_IsoSnd (read_co s  p0)
 | B.g_PiSnd p0 p1 => O.g_PiSnd (read_co s  p0) (read_co s  p1)
 | B.g_CPiCong p0 p1 => O.g_CPiCong (read_co s  p0) (read_co s  p1)
 | B.g_CAbsCong p0 p1 p2 => O.g_CAbsCong (read_co s  p0) (read_co s  p1) (read_co s  p2)
 | B.g_CAppCong p0 p1 p2 => O.g_CAppCong (read_co s  p0) (read_co s  p1) (read_co s  p2)
 | B.g_CPiSnd p0 p1 p2 => O.g_CPiSnd (read_co s  p0) (read_co s  p1) (read_co s  p2)
 | B.g_Cast p0 p1 => O.g_Cast (read_co s  p0) (read_co s  p1)
 | B.g_EqCong p0 p1 p2 => O.g_EqCong (read_co s  p0) (read_tm s  p1) (read_co s  p2)
 | B.g_IsoConv p0 p1 p2 => O.g_IsoConv (read_constraint s  p0) (read_constraint s  p1) (read_co s  p2)
 | B.g_Eta p0 => O.g_Eta (read_tm s  p0)
 | B.g_Left p0 p1 => O.g_Left (read_co s  p0) (read_co s  p1)
 | B.g_Right p0 p1 => O.g_Right (read_co s  p0) (read_co s  p1)
 end
with read_constraint (s:list atom) (e:B.constraint) {struct e} : O.constraint := match e with
 | B.Eq p0 p1 p2 => O.Eq (read_tm s  p0) (read_tm s  p1) (read_tm s  p2)
 end.
Fixpoint write_tm (s:list atom) (avoid:atoms) (e:O.tm) {struct e} : B.tm := match e with
 | O.a_Star => B.a_Star
 | O.a_Var_b p0 => write_slot s p0
 | O.a_Var_f p0 => B.a_Var_f p0
 | O.a_Abs p0 p1 p2 => let binder:=proj1_sig (atom_fresh avoid) in B.a_Abs (write_flag p0) (write_tm s avoid p1) binder (write_tm (binder::s) (add binder avoid) p2)
 | O.a_UAbs p0 p1 => let binder:=proj1_sig (atom_fresh avoid) in B.a_UAbs (write_flag p0) binder (write_tm (binder::s) (add binder avoid) p1)
 | O.a_App p0 p1 p2 => B.a_App (write_tm s avoid p0) (write_flag p1) (write_tm s avoid p2)
 | O.a_Fam p0 => B.a_Fam p0
 | O.a_Const p0 => B.a_Const p0
 | O.a_Pi p0 p1 p2 => let binder:=proj1_sig (atom_fresh avoid) in B.a_Pi (write_flag p0) (write_tm s avoid p1) binder (write_tm (binder::s) (add binder avoid) p2)
 | O.a_Conv p0 p1 => B.a_Conv (write_tm s avoid p0) (write_co s avoid p1)
 | O.a_CPi p0 p1 => B.a_CPi (write_constraint s avoid p0) (write_tm s avoid p1)
 | O.a_CAbs p0 p1 => B.a_CAbs (write_constraint s avoid p0) (write_tm s avoid p1)
 | O.a_UCAbs p0 => B.a_UCAbs (write_tm s avoid p0)
 | O.a_CApp p0 p1 => B.a_CApp (write_tm s avoid p0) (write_co s avoid p1)
 | O.a_Bullet => B.a_Bullet
 | O.a_DataCon p0 => B.a_DataCon p0
 | O.a_Case p0 p1 => B.a_Case (write_tm s avoid p0) (write_brs s avoid p1)
 end
with write_brs (s:list atom) (avoid:atoms) (e:O.brs) {struct e} : B.brs := match e with
 | O.br_None => B.br_None
 | O.br_One p0 p1 p2 => B.br_One p0 (write_tm s avoid p1) (write_brs s avoid p2)
 end
with write_co (s:list atom) (avoid:atoms) (e:O.co) {struct e} : B.co := match e with
 | O.g_Triv => B.g_Triv
 | O.g_Var_b p0 => B.g_Var_b p0
 | O.g_Var_f p0 => B.g_Var_f p0
 | O.g_Beta p0 p1 => B.g_Beta (write_tm s avoid p0) (write_tm s avoid p1)
 | O.g_Refl p0 => B.g_Refl (write_tm s avoid p0)
 | O.g_Refl2 p0 p1 p2 => B.g_Refl2 (write_tm s avoid p0) (write_tm s avoid p1) (write_co s avoid p2)
 | O.g_Sym p0 => B.g_Sym (write_co s avoid p0)
 | O.g_Trans p0 p1 => B.g_Trans (write_co s avoid p0) (write_co s avoid p1)
 | O.g_PiCong p0 p1 p2 => let binder:=proj1_sig (atom_fresh avoid) in B.g_PiCong (write_flag p0) (write_co s avoid p1) binder (write_co (binder::s) (add binder avoid) p2)
 | O.g_AbsCong p0 p1 p2 => let binder:=proj1_sig (atom_fresh avoid) in B.g_AbsCong (write_flag p0) (write_co s avoid p1) binder (write_co (binder::s) (add binder avoid) p2)
 | O.g_AppCong p0 p1 p2 => B.g_AppCong (write_co s avoid p0) (write_flag p1) (write_co s avoid p2)
 | O.g_PiFst p0 => B.g_PiFst (write_co s avoid p0)
 | O.g_CPiFst p0 => B.g_CPiFst (write_co s avoid p0)
 | O.g_IsoSnd p0 => B.g_IsoSnd (write_co s avoid p0)
 | O.g_PiSnd p0 p1 => B.g_PiSnd (write_co s avoid p0) (write_co s avoid p1)
 | O.g_CPiCong p0 p1 => B.g_CPiCong (write_co s avoid p0) (write_co s avoid p1)
 | O.g_CAbsCong p0 p1 p2 => B.g_CAbsCong (write_co s avoid p0) (write_co s avoid p1) (write_co s avoid p2)
 | O.g_CAppCong p0 p1 p2 => B.g_CAppCong (write_co s avoid p0) (write_co s avoid p1) (write_co s avoid p2)
 | O.g_CPiSnd p0 p1 p2 => B.g_CPiSnd (write_co s avoid p0) (write_co s avoid p1) (write_co s avoid p2)
 | O.g_Cast p0 p1 => B.g_Cast (write_co s avoid p0) (write_co s avoid p1)
 | O.g_EqCong p0 p1 p2 => B.g_EqCong (write_co s avoid p0) (write_tm s avoid p1) (write_co s avoid p2)
 | O.g_IsoConv p0 p1 p2 => B.g_IsoConv (write_constraint s avoid p0) (write_constraint s avoid p1) (write_co s avoid p2)
 | O.g_Eta p0 => B.g_Eta (write_tm s avoid p0)
 | O.g_Left p0 p1 => B.g_Left (write_co s avoid p0) (write_co s avoid p1)
 | O.g_Right p0 p1 => B.g_Right (write_co s avoid p0) (write_co s avoid p1)
 end
with write_constraint (s:list atom) (avoid:atoms) (e:O.constraint) {struct e} : B.constraint := match e with
 | O.Eq p0 p1 p2 => B.Eq (write_tm s avoid p0) (write_tm s avoid p1) (write_tm s avoid p2)
 end.
Scheme indNt := Induction for B.tm Sort Prop
 with indNb := Induction for B.brs Sort Prop
 with indNc := Induction for B.co Sort Prop
 with indNp := Induction for B.constraint Sort Prop.
Combined Scheme allN from indNt,indNb,indNc,indNp.
Lemma erase_agrees_all :
 (forall t s, read_tm s (N.erase_tm t) = O.erase_tm (read_tm s t)) /\
 (forall b s, read_brs s (N.erase_brs b) = O.erase_brs (read_brs s b)) /\
 (forall g:B.co, True) /\
 (forall p s, read_constraint s (N.erase_constraint p) = O.erase_constraint (read_constraint s p)).
Proof.
 apply allN; intros; repeat match goal with r:B.relflag |- _ => destruct r end;
 cbn; try reflexivity; try exact I;
 try (unfold read_name; destruct (whereis _ _); reflexivity);
 f_equal; auto.
Qed.
Lemma absent x s : ~ In x s -> whereis x s = None.
Proof. induction s as [|y tl I]; cbn; intros H; auto.
 destruct (Atom.eq_dec x y); [subst; tauto|rewrite I by tauto; reflexivity]. Qed.
Lemma nth_pos s i x : NoDup s -> nth_error s i=Some x -> whereis x s=Some i.
Proof. revert i; induction s as [|y tl IH]; intros [|i] U K; cbn in *; try discriminate; inversion U; subst.
 - inversion K; subst; destruct (Atom.eq_dec x x); congruence.
 - destruct (Atom.eq_dec x y); [subst; exfalso; eauto using nth_error_In|].
   rewrite IH with (i:=i) by assumption; reflexivity.
Qed.
Lemma slot_roundtrip s i : NoDup s -> read_tm s (write_slot s i)=O.a_Var_b i.
Proof. intros U; unfold write_slot; destruct (nth_error s i) as [x|] eqn:E; cbn.
 - unfold read_name; rewrite (nth_pos _ _ _ U E); reflexivity.
 - apply nth_error_None in E; f_equal; lia.
Qed.
Definition separated (s:list atom) (support avoid:atoms) := NoDup s /\
 (forall x, In x s -> x \in avoid /\ x \notin support) /\ support [<=] avoid.
Lemma less_support s f g a : f [<=] g -> separated s g a -> separated s f a.
Proof. intros I [U [H K]]; split; [assumption|]; split.
 - intros z M. destruct (H z M); split; [assumption|fsetdec].
 - fsetdec.
Qed.
Lemma under_binder s f a : separated s f a ->
 separated (proj1_sig (atom_fresh a)::s) f (add (proj1_sig (atom_fresh a)) a).
Proof. destruct (atom_fresh a) as [b Fresh]; cbn; intros [U [H K]]; split.
 - constructor; [intro M; destruct (H _ M); contradiction|assumption].
 - split; [intros z [->|M]; [split; fsetdec | destruct (H _ M); split; fsetdec]| fsetdec].
Qed.
Scheme indOt := Induction for O.tm Sort Prop
 with indOb := Induction for O.brs Sort Prop
 with indOc := Induction for O.co Sort Prop
 with indOp := Induction for O.constraint Sort Prop.
Combined Scheme allO from indOt,indOb,indOc,indOp.
Lemma roundtrip_all :
 (forall e s avoid, separated s (O.fv_tm_tm_tm e) avoid ->
 read_tm s (write_tm s avoid e)=e) /\
 (forall e s avoid, separated s (O.fv_tm_tm_brs e) avoid ->
 read_brs s (write_brs s avoid e)=e) /\
 (forall e s avoid, separated s (O.fv_tm_tm_co e) avoid ->
 read_co s (write_co s avoid e)=e) /\
 (forall e s avoid, separated s (O.fv_tm_tm_constraint e) avoid ->
 read_constraint s (write_constraint s avoid e)=e).
Proof.
 apply allO; intros; cbn in *;
 try match goal with r:O.relflag |- _ => destruct r end;
 try reflexivity.
 all: try solve [apply slot_roundtrip; apply H].
 all: try solve [unfold read_name; rewrite absent; [reflexivity|];
   intro M; destruct H as [_ [K _]]; destruct (K _ M); fsetdec].
 all: f_equal; match goal with IH: forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply IH end.
 all: try apply under_binder.
 all: match goal with H:separated _ _ _ |- _ => eapply less_support; [|exact H]; fsetdec end.
Qed.

Lemma empty_scope support : separated nil support support.
Proof. split; [constructor|split; [contradiction|fsetdec]]. Qed.
Example all_original_terms e :
 read_tm nil (write_tm nil (O.fv_tm_tm_tm e) e)=e.
Proof. apply (proj1 roundtrip_all); apply empty_scope. Qed.
Example all_original_evidence g :
 read_co nil (write_co nil (O.fv_tm_tm_co g) g)=g.
Proof. apply (proj1 (proj2 (proj2 roundtrip_all))); apply empty_scope. Qed.

Fixpoint along (xs ys:list atom) z := match xs,ys with
 | x::xt,y::yt=>if Atom.eq_dec z x then y else along xt yt z
 | _,_=>z end.
Lemma round_name xs ys z : length xs=length ys ->
 write_tm ys empty (read_name xs z)=B.a_Var_f (along xs ys z).
Proof.
 revert ys; induction xs as [|x xs IH]; intros [|y ys] H; cbn in *; try discriminate; try reflexivity.
 unfold read_name in *; cbn. destruct (Atom.eq_dec z x); cbn; [reflexivity|].
 specialize (IH ys ltac:(lia)). destruct (whereis z xs) as [i|] eqn:P; cbn in *; [|exact IH].
 unfold write_slot in *; cbn; destruct (nth_error ys i); [exact IH| discriminate].
Qed.
Lemma at_root_slot (xs ys:list atom) i : length xs=length ys ->
 write_slot ys (length xs+i)= B.a_Dangling i.
Proof. intro L; unfold write_slot. rewrite (proj2 (nth_error_None ys (length xs+i)) ltac:(lia)).
 f_equal; lia. Qed.
Definition charts (xs ys: list atom) (a f:atoms) (rho:atom->atom) :=
 length xs=length ys /\ (forall z, z \in f -> rho z=along xs ys z /\ rho z \in a).
Lemma charts_sub xs ys a f h rho : f [<=] h -> charts xs ys a h rho -> charts xs ys a f rho.
Proof. intros S [E K]; split; [assumption|intros; apply K; fsetdec]. Qed.
Lemma chart_variable xs ys avoid support rho z :
 charts xs ys avoid support rho -> z \in support ->
 B.a_Var_f (rho z)=write_tm ys avoid (read_name xs z).
Proof. intros [E H] I; destruct (H _ I) as [-> _].
 unfold read_name; destruct (whereis z xs) eqn:P; cbn;
 pose proof (round_name xs ys z E) as K; unfold read_name in K; rewrite P in K; cbn in K; symmetry; exact K.
Qed.
