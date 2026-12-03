Require uni.def_ott uni.official.
Require Import Metalib.Metatheory.
From Stdlib Require Import Lia.
Module N := def_ott.
Module O := official.
Fixpoint whereis (x:atom) (s:list atom) := match s with
 | nil=>None | y::tl=>if Atom.eq_dec x y then Some 0 else option_map S (whereis x tl) end.
Definition read_name s x := match whereis x s with Some i=>O.typ_var_b i | None=>O.typ_var_f x end.
Definition write_slot (s:list atom) i := match nth_error s i with Some x=>N.typ_var_f x | None=>N.typ_exterior (i-length s) end.
Fixpoint read_typ (s:list atom) (e:N.typ) {struct e} : O.typ := match e with
 | N.typ_unit  => O.typ_unit
 | N.typ_top  => O.typ_top
 | N.typ_bot  => O.typ_bot
 | N.typ_exterior p0 => O.typ_var_b (length s+p0)
 | N.typ_var_f p0 => read_name s p0
 | N.typ_arrow p0 p1 => O.typ_arrow (read_typ s p0) (read_typ s p1)
 | N.typ_all binder p0 => O.typ_all (read_typ (binder::s) p0)
 | N.typ_union p0 p1 => O.typ_union (read_typ s p0) (read_typ s p1)
 | N.typ_intersection p0 p1 => O.typ_intersection (read_typ s p0) (read_typ s p1)
 end.
Fixpoint read_exp (s:list atom) (e:N.exp) {struct e} : O.exp := match e with
 | N.exp_unit  => O.exp_unit
 | N.exp_var_b p0 => O.exp_var_b p0
 | N.exp_var_f p0 => O.exp_var_f p0
 | N.exp_abs p0 => O.exp_abs (read_exp s p0)
 | N.exp_app p0 p1 => O.exp_app (read_exp s p0) (read_exp s p1)
 | N.exp_tabs binder p0 => O.exp_tabs (read_exp (binder::s) p0)
 | N.exp_tapp p0 p1 => O.exp_tapp (read_exp s p0) (read_typ s p1)
 | N.exp_anno p0 p1 => O.exp_anno (read_exp s p0) (read_typ s p1)
 end.
Fixpoint read_conts (s:list atom) (e:N.conts) {struct e} : O.conts := match e with
 | N.conts_infabs p0 => O.conts_infabs (read_contd s p0)
 | N.conts_inftapp p0 p1 => O.conts_inftapp (read_typ s p0) (read_conts s p1)
 | N.conts_inftappunion p0 p1 p2 => O.conts_inftappunion (read_typ s p0) (read_typ s p1) (read_conts s p2)
 | N.conts_unioninftapp p0 p1 => O.conts_unioninftapp (read_typ s p0) (read_conts s p1)
 | N.conts_sub p0 => O.conts_sub (read_typ s p0)
 end
with read_contd (s:list atom) (e:N.contd) {struct e} : O.contd := match e with
 | N.contd_infabsunion p0 p1 => O.contd_infabsunion (read_typ s p0) (read_contd s p1)
 | N.contd_infapp p0 p1 => O.contd_infapp (read_exp s p0) (read_conts s p1)
 | N.contd_unioninfabs p0 p1 p2 => O.contd_unioninfabs (read_typ s p0) (read_typ s p1) (read_contd s p2)
 end.
Fixpoint read_dbind (s:list atom) (e:N.dbind) {struct e} : O.dbind := match e with
 | N.dbind_tvar_empty  => O.dbind_tvar_empty
 | N.dbind_stvar_empty  => O.dbind_stvar_empty
 | N.dbind_typ p0 => O.dbind_typ (read_typ s p0)
 end.
Fixpoint read_abind (s:list atom) (e:N.abind) {struct e} : O.abind := match e with
 | N.abind_tvar_empty  => O.abind_tvar_empty
 | N.abind_stvar_empty  => O.abind_stvar_empty
 | N.abind_etvar_empty  => O.abind_etvar_empty
 | N.abind_var_typ p0 => O.abind_var_typ (read_typ s p0)
 end.
Fixpoint read_work (s:list atom) (e:N.work) {struct e} : O.work := match e with
 | N.work_infer p0 p1 => O.work_infer (read_exp s p0) (read_conts s p1)
 | N.work_check p0 p1 => O.work_check (read_exp s p0) (read_typ s p1)
 | N.work_infabs p0 p1 => O.work_infabs (read_typ s p0) (read_contd s p1)
 | N.work_infabsunion p0 p1 p2 p3 => O.work_infabsunion (read_typ s p0) (read_typ s p1) (read_typ s p2) (read_contd s p3)
 | N.work_infapp p0 p1 p2 p3 => O.work_infapp (read_typ s p0) (read_typ s p1) (read_exp s p2) (read_conts s p3)
 | N.work_inftapp p0 p1 p2 => O.work_inftapp (read_typ s p0) (read_typ s p1) (read_conts s p2)
 | N.work_sub p0 p1 => O.work_sub (read_typ s p0) (read_typ s p1)
 | N.work_inftappunion p0 p1 p2 p3 => O.work_inftappunion (read_typ s p0) (read_typ s p1) (read_typ s p2) (read_conts s p3)
 | N.work_unioninftapp p0 p1 p2 => O.work_unioninftapp (read_typ s p0) (read_typ s p1) (read_conts s p2)
 | N.work_unioninfabs p0 p1 p2 p3 p4 => O.work_unioninfabs (read_typ s p0) (read_typ s p1) (read_typ s p2) (read_typ s p3) (read_contd s p4)
 | N.work_applys p0 p1 => O.work_applys (read_conts s p0) (read_typ s p1)
 | N.work_applyd p0 p1 p2 => O.work_applyd (read_contd s p0) (read_typ s p1) (read_typ s p2)
 end.
Fixpoint read_aworklist (s:list atom) (e:N.aworklist) {struct e} : O.aworklist := match e with
 | N.aworklist_empty  => O.aworklist_empty
 | N.aworklist_cons_var p0 p1 p2 => O.aworklist_cons_var (read_aworklist s p0) p1 (read_abind s p2)
 | N.aworklist_cons_work p0 p1 => O.aworklist_cons_work (read_aworklist s p0) (read_work s p1)
 end.
Fixpoint write_typ (s:list atom) (avoid:atoms) (e:O.typ) {struct e} : N.typ := match e with
 | O.typ_unit  => N.typ_unit
 | O.typ_top  => N.typ_top
 | O.typ_bot  => N.typ_bot
 | O.typ_var_b p0 => write_slot s p0
 | O.typ_var_f p0 => N.typ_var_f p0
 | O.typ_arrow p0 p1 => N.typ_arrow (write_typ s avoid p0) (write_typ s avoid p1)
 | O.typ_all p0 => let binder:=proj1_sig (atom_fresh avoid) in N.typ_all binder (write_typ (binder::s) (add binder avoid) p0)
 | O.typ_union p0 p1 => N.typ_union (write_typ s avoid p0) (write_typ s avoid p1)
 | O.typ_intersection p0 p1 => N.typ_intersection (write_typ s avoid p0) (write_typ s avoid p1)
 end.
Fixpoint write_exp (s:list atom) (avoid:atoms) (e:O.exp) {struct e} : N.exp := match e with
 | O.exp_unit  => N.exp_unit
 | O.exp_var_b p0 => N.exp_var_b p0
 | O.exp_var_f p0 => N.exp_var_f p0
 | O.exp_abs p0 => N.exp_abs (write_exp s avoid p0)
 | O.exp_app p0 p1 => N.exp_app (write_exp s avoid p0) (write_exp s avoid p1)
 | O.exp_tabs p0 => let binder:=proj1_sig (atom_fresh avoid) in N.exp_tabs binder (write_exp (binder::s) (add binder avoid) p0)
 | O.exp_tapp p0 p1 => N.exp_tapp (write_exp s avoid p0) (write_typ s avoid p1)
 | O.exp_anno p0 p1 => N.exp_anno (write_exp s avoid p0) (write_typ s avoid p1)
 end.
Fixpoint write_conts (s:list atom) (avoid:atoms) (e:O.conts) {struct e} : N.conts := match e with
 | O.conts_infabs p0 => N.conts_infabs (write_contd s avoid p0)
 | O.conts_inftapp p0 p1 => N.conts_inftapp (write_typ s avoid p0) (write_conts s avoid p1)
 | O.conts_inftappunion p0 p1 p2 => N.conts_inftappunion (write_typ s avoid p0) (write_typ s avoid p1) (write_conts s avoid p2)
 | O.conts_unioninftapp p0 p1 => N.conts_unioninftapp (write_typ s avoid p0) (write_conts s avoid p1)
 | O.conts_sub p0 => N.conts_sub (write_typ s avoid p0)
 end
with write_contd (s:list atom) (avoid:atoms) (e:O.contd) {struct e} : N.contd := match e with
 | O.contd_infabsunion p0 p1 => N.contd_infabsunion (write_typ s avoid p0) (write_contd s avoid p1)
 | O.contd_infapp p0 p1 => N.contd_infapp (write_exp s avoid p0) (write_conts s avoid p1)
 | O.contd_unioninfabs p0 p1 p2 => N.contd_unioninfabs (write_typ s avoid p0) (write_typ s avoid p1) (write_contd s avoid p2)
 end.
Fixpoint write_dbind (s:list atom) (avoid:atoms) (e:O.dbind) {struct e} : N.dbind := match e with
 | O.dbind_tvar_empty  => N.dbind_tvar_empty
 | O.dbind_stvar_empty  => N.dbind_stvar_empty
 | O.dbind_typ p0 => N.dbind_typ (write_typ s avoid p0)
 end.
Fixpoint write_abind (s:list atom) (avoid:atoms) (e:O.abind) {struct e} : N.abind := match e with
 | O.abind_tvar_empty  => N.abind_tvar_empty
 | O.abind_stvar_empty  => N.abind_stvar_empty
 | O.abind_etvar_empty  => N.abind_etvar_empty
 | O.abind_var_typ p0 => N.abind_var_typ (write_typ s avoid p0)
 end.
Fixpoint write_work (s:list atom) (avoid:atoms) (e:O.work) {struct e} : N.work := match e with
 | O.work_infer p0 p1 => N.work_infer (write_exp s avoid p0) (write_conts s avoid p1)
 | O.work_check p0 p1 => N.work_check (write_exp s avoid p0) (write_typ s avoid p1)
 | O.work_infabs p0 p1 => N.work_infabs (write_typ s avoid p0) (write_contd s avoid p1)
 | O.work_infabsunion p0 p1 p2 p3 => N.work_infabsunion (write_typ s avoid p0) (write_typ s avoid p1) (write_typ s avoid p2) (write_contd s avoid p3)
 | O.work_infapp p0 p1 p2 p3 => N.work_infapp (write_typ s avoid p0) (write_typ s avoid p1) (write_exp s avoid p2) (write_conts s avoid p3)
 | O.work_inftapp p0 p1 p2 => N.work_inftapp (write_typ s avoid p0) (write_typ s avoid p1) (write_conts s avoid p2)
 | O.work_sub p0 p1 => N.work_sub (write_typ s avoid p0) (write_typ s avoid p1)
 | O.work_inftappunion p0 p1 p2 p3 => N.work_inftappunion (write_typ s avoid p0) (write_typ s avoid p1) (write_typ s avoid p2) (write_conts s avoid p3)
 | O.work_unioninftapp p0 p1 p2 => N.work_unioninftapp (write_typ s avoid p0) (write_typ s avoid p1) (write_conts s avoid p2)
 | O.work_unioninfabs p0 p1 p2 p3 p4 => N.work_unioninfabs (write_typ s avoid p0) (write_typ s avoid p1) (write_typ s avoid p2) (write_typ s avoid p3) (write_contd s avoid p4)
 | O.work_applys p0 p1 => N.work_applys (write_conts s avoid p0) (write_typ s avoid p1)
 | O.work_applyd p0 p1 p2 => N.work_applyd (write_contd s avoid p0) (write_typ s avoid p1) (write_typ s avoid p2)
 end.
Fixpoint write_aworklist (s:list atom) (avoid:atoms) (e:O.aworklist) {struct e} : N.aworklist := match e with
 | O.aworklist_empty  => N.aworklist_empty
 | O.aworklist_cons_var p0 p1 p2 => N.aworklist_cons_var (write_aworklist s avoid p0) p1 (write_abind s avoid p2)
 | O.aworklist_cons_work p0 p1 => N.aworklist_cons_work (write_aworklist s avoid p0) (write_work s avoid p1)
 end.
Fixpoint support_typ  (e:O.typ) {struct e} : atoms := match e with
 | O.typ_unit  => empty
 | O.typ_top  => empty
 | O.typ_bot  => empty
 | O.typ_var_b p0 => empty
 | O.typ_var_f p0 => singleton p0
 | O.typ_arrow p0 p1 => (union (support_typ p0) (support_typ p1))
 | O.typ_all p0 => (support_typ p0)
 | O.typ_union p0 p1 => (union (support_typ p0) (support_typ p1))
 | O.typ_intersection p0 p1 => (union (support_typ p0) (support_typ p1))
 end.
Fixpoint support_exp  (e:O.exp) {struct e} : atoms := match e with
 | O.exp_unit  => empty
 | O.exp_var_b p0 => empty
 | O.exp_var_f p0 => empty
 | O.exp_abs p0 => (support_exp p0)
 | O.exp_app p0 p1 => (union (support_exp p0) (support_exp p1))
 | O.exp_tabs p0 => (support_exp p0)
 | O.exp_tapp p0 p1 => (union (support_exp p0) (support_typ p1))
 | O.exp_anno p0 p1 => (union (support_exp p0) (support_typ p1))
 end.
Fixpoint support_conts  (e:O.conts) {struct e} : atoms := match e with
 | O.conts_infabs p0 => (support_contd p0)
 | O.conts_inftapp p0 p1 => (union (support_typ p0) (support_conts p1))
 | O.conts_inftappunion p0 p1 p2 => (union (union (support_typ p0) (support_typ p1)) (support_conts p2))
 | O.conts_unioninftapp p0 p1 => (union (support_typ p0) (support_conts p1))
 | O.conts_sub p0 => (support_typ p0)
 end
with support_contd  (e:O.contd) {struct e} : atoms := match e with
 | O.contd_infabsunion p0 p1 => (union (support_typ p0) (support_contd p1))
 | O.contd_infapp p0 p1 => (union (support_exp p0) (support_conts p1))
 | O.contd_unioninfabs p0 p1 p2 => (union (union (support_typ p0) (support_typ p1)) (support_contd p2))
 end.
Fixpoint support_dbind  (e:O.dbind) {struct e} : atoms := match e with
 | O.dbind_tvar_empty  => empty
 | O.dbind_stvar_empty  => empty
 | O.dbind_typ p0 => (support_typ p0)
 end.
Fixpoint support_abind  (e:O.abind) {struct e} : atoms := match e with
 | O.abind_tvar_empty  => empty
 | O.abind_stvar_empty  => empty
 | O.abind_etvar_empty  => empty
 | O.abind_var_typ p0 => (support_typ p0)
 end.
Fixpoint support_work  (e:O.work) {struct e} : atoms := match e with
 | O.work_infer p0 p1 => (union (support_exp p0) (support_conts p1))
 | O.work_check p0 p1 => (union (support_exp p0) (support_typ p1))
 | O.work_infabs p0 p1 => (union (support_typ p0) (support_contd p1))
 | O.work_infabsunion p0 p1 p2 p3 => (union (union (union (support_typ p0) (support_typ p1)) (support_typ p2)) (support_contd p3))
 | O.work_infapp p0 p1 p2 p3 => (union (union (union (support_typ p0) (support_typ p1)) (support_exp p2)) (support_conts p3))
 | O.work_inftapp p0 p1 p2 => (union (union (support_typ p0) (support_typ p1)) (support_conts p2))
 | O.work_sub p0 p1 => (union (support_typ p0) (support_typ p1))
 | O.work_inftappunion p0 p1 p2 p3 => (union (union (union (support_typ p0) (support_typ p1)) (support_typ p2)) (support_conts p3))
 | O.work_unioninftapp p0 p1 p2 => (union (union (support_typ p0) (support_typ p1)) (support_conts p2))
 | O.work_unioninfabs p0 p1 p2 p3 p4 => (union (union (union (union (support_typ p0) (support_typ p1)) (support_typ p2)) (support_typ p3)) (support_contd p4))
 | O.work_applys p0 p1 => (union (support_conts p0) (support_typ p1))
 | O.work_applyd p0 p1 p2 => (union (union (support_contd p0) (support_typ p1)) (support_typ p2))
 end.
Fixpoint support_aworklist  (e:O.aworklist) {struct e} : atoms := match e with
 | O.aworklist_empty  => empty
 | O.aworklist_cons_var p0 p1 p2 => (union (support_aworklist p0) (support_abind p2))
 | O.aworklist_cons_work p0 p1 => (union (support_aworklist p0) (support_work p1))
 end.
Lemma absent x s : ~ In x s -> whereis x s = None.
Proof. induction s as [|y tl I]; cbn; intros H; auto.
 destruct (Atom.eq_dec x y); [subst; tauto|rewrite I by tauto; reflexivity]. Qed.
Lemma nth_pos s i x : NoDup s -> nth_error s i=Some x -> whereis x s=Some i.
Proof. revert i; induction s as [|y tl IH]; intros [|i] U K; cbn in *; try discriminate; inversion U; subst.
 - inversion K; subst; destruct (Atom.eq_dec x x); congruence.
 - destruct (Atom.eq_dec x y); [subst; exfalso; eauto using nth_error_In|].
   rewrite IH with (i:=i) by assumption; reflexivity.
Qed.
Lemma slot_roundtrip s i : NoDup s -> read_typ s (write_slot s i)=O.typ_var_b i.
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
Lemma empty_scope support : separated nil support support.
Proof. split; [constructor|split; [contradiction|fsetdec]]. Qed.

Ltac shrink := match goal with H:separated _ _ _ |- separated _ _ _ => eapply less_support; [|exact H]; fsetdec end.
Ltac child := first [assumption | apply under_binder; shrink | shrink].
Lemma round_typ : forall e s avoid, separated s (support_typ e) avoid ->
 read_typ s (write_typ s avoid e)=e.
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: try solve [apply slot_roundtrip; apply H].
  all: try solve [unfold read_name; rewrite absent; [reflexivity|]; intro M; destruct H as [_ [K _]]; destruct (K _ M); fsetdec].
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end]; child.
Qed.
Lemma round_exp : forall e s avoid, separated s (support_exp e) avoid ->
 read_exp s (write_exp s avoid e)=e.
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end | apply round_typ]; child.
Qed.
Scheme indS := Induction for O.conts Sort Prop with indD := Induction for O.contd Sort Prop.
Combined Scheme both from indS,indD.
Lemma round_conts : (forall e s avoid, separated s (support_conts e) avoid ->
 read_conts s (write_conts s avoid e)=e) /\ (forall e s avoid, separated s (support_contd e) avoid ->
 read_contd s (write_contd s avoid e)=e).
Proof.
  apply both; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end | apply round_typ | apply round_exp]; child.
Qed.
Definition round_single := proj1 round_conts.
Definition round_double := proj2 round_conts.
Lemma round_dbind : forall e s avoid, separated s (support_dbind e) avoid ->
 read_dbind s (write_dbind s avoid e)=e.
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end | apply round_typ | apply round_exp | apply round_single | apply round_double]; child.
Qed.
Lemma round_abind : forall e s avoid, separated s (support_abind e) avoid ->
 read_abind s (write_abind s avoid e)=e.
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end | apply round_typ | apply round_exp | apply round_single | apply round_double | apply round_dbind]; child.
Qed.
Lemma round_work : forall e s avoid, separated s (support_work e) avoid ->
 read_work s (write_work s avoid e)=e.
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end | apply round_typ | apply round_exp | apply round_single | apply round_double | apply round_dbind | apply round_abind]; child.
Qed.
Lemma round_aworklist : forall e s avoid, separated s (support_aworklist e) avoid ->
 read_aworklist s (write_aworklist s avoid e)=e.
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall s a, separated s _ a -> _ = ?e |- _ = ?e => apply I end | apply round_typ | apply round_exp | apply round_single | apply round_double | apply round_dbind | apply round_abind | apply round_work]; child.
Qed.
Example every_original_worklist w : read_aworklist nil (write_aworklist nil (support_aworklist w) w)=w.
Proof. apply round_aworklist, empty_scope. Qed.

Example opening_consumes_one_slot x i :
 read_typ nil (N.open_typ_wrt_typ x (N.typ_arrow (N.typ_var_f x) (N.typ_exterior i)) N.typ_unit) =
 O.open_typ_wrt_typ (O.typ_arrow (O.typ_var_b 0) (O.typ_var_b (S i))) O.typ_unit.
Proof. cbn [N.open_typ_wrt_typ N.subst_typ_in_typ N.walk_typ N.at_site_typ read_typ O.open_typ_wrt_typ O.open_typ_wrt_typ_rec].
 destruct (eq_var x x); [|contradiction].
 destruct (lt_eq_lt_dec 0 0) as [[?|?]|?]; try lia;
 destruct (lt_eq_lt_dec (S i) 0) as [[?|?]|?]; try lia;
 cbn; f_equal; f_equal; lia. Qed.
Print Assumptions every_original_worklist.
Print Assumptions opening_consumes_one_slot.
