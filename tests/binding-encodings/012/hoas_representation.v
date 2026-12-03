Require Official Inspect.
Require Import Metalib.Metatheory.
Module O:=Official.
Module N:=Inspect.Syntax.
Module T:=Inspect.
Fixpoint read_typ (e:T.typ) : O.typ := match e with
 | T.t_tvar_b p0 => O.t_tvar_b p0
 | T.t_tvar_f p0 => O.t_tvar_f p0
 | T.t_int  => O.t_int 
 | T.t_top  => O.t_top 
 | T.t_bot  => O.t_bot 
 | T.t_forall p0 p1 => O.t_forall (read_typ p0) (read_typ p1)
 | T.t_arrow p0 p1 => O.t_arrow (read_typ p0) (read_typ p1)
 | T.t_and p0 p1 => O.t_and (read_typ p0) (read_typ p1)
 | T.t_rcd p0 p1 => O.t_rcd p0 (read_typ p1)
 end.
Fixpoint write_typ (e:O.typ) : T.typ := match e with
 | O.t_tvar_b p0 => T.t_tvar_b p0
 | O.t_tvar_f p0 => T.t_tvar_f p0
 | O.t_int  => T.t_int 
 | O.t_top  => T.t_top 
 | O.t_bot  => T.t_bot 
 | O.t_forall p0 p1 => T.t_forall (write_typ p0) (write_typ p1)
 | O.t_arrow p0 p1 => T.t_arrow (write_typ p0) (write_typ p1)
 | O.t_and p0 p1 => T.t_and (write_typ p0) (write_typ p1)
 | O.t_rcd p0 p1 => T.t_rcd p0 (write_typ p1)
 end.
Lemma read_after_write_typ : forall t, read_typ (write_typ t)=t.
Proof. induction t; cbn; f_equal; auto. Qed.
Lemma write_after_read_typ : forall t, write_typ (read_typ t)=t.
Proof. induction t; cbn; f_equal; auto. Qed.
Fixpoint read_exp (e:N.raw) : O.exp := match e with
 | N.r_e_var_b p0 => O.e_var_b p0
 | N.r_e_var_f p0 => O.e_var_f p0
 | N.r_e_top  => O.e_top 
 | N.r_e_lit p0 => O.e_lit p0
 | N.r_e_abs p0 p1 => O.e_abs (read_typ p0) (read_exp p1)
 | N.r_e_fixpoint p0 p1 => O.e_fixpoint (read_typ p0) (read_exp p1)
 | N.r_e_app p0 p1 => O.e_app (read_exp p0) (read_exp p1)
 | N.r_e_merge p0 p1 => O.e_merge (read_exp p0) (read_exp p1)
 | N.r_e_anno p0 p1 => O.e_anno (read_exp p0) (read_typ p1)
 | N.r_e_rcd p0 p1 => O.e_rcd p0 (read_exp p1)
 | N.r_e_proj p0 p1 => O.e_proj (read_exp p0) p1
 | N.r_e_tabs p0 => O.e_tabs (read_exp p0)
 | N.r_e_tapp p0 p1 => O.e_tapp (read_exp p0) (read_typ p1)
 end.
Fixpoint write_exp (e:O.exp) : N.raw := match e with
 | O.e_var_b p0 => N.r_e_var_b p0
 | O.e_var_f p0 => N.r_e_var_f p0
 | O.e_top  => N.r_e_top 
 | O.e_lit p0 => N.r_e_lit p0
 | O.e_abs p0 p1 => N.r_e_abs (write_typ p0) (write_exp p1)
 | O.e_fixpoint p0 p1 => N.r_e_fixpoint (write_typ p0) (write_exp p1)
 | O.e_app p0 p1 => N.r_e_app (write_exp p0) (write_exp p1)
 | O.e_merge p0 p1 => N.r_e_merge (write_exp p0) (write_exp p1)
 | O.e_anno p0 p1 => N.r_e_anno (write_exp p0) (write_typ p1)
 | O.e_rcd p0 p1 => N.r_e_rcd p0 (write_exp p1)
 | O.e_proj p0 p1 => N.r_e_proj (write_exp p0) p1
 | O.e_tabs p0 => N.r_e_tabs (write_exp p0)
 | O.e_tapp p0 p1 => N.r_e_tapp (write_exp p0) (write_typ p1)
 end.
Lemma read_after_write_exp : forall t, read_exp (write_exp t)=t.
Proof. induction t; cbn; f_equal; auto using read_after_write_typ. Qed.
Lemma write_after_read_exp : forall t, write_exp (read_exp t)=t.
Proof. induction t; cbn; f_equal; auto using write_after_read_typ. Qed.
Lemma open_typ_wrt_typ_rec_agrees : forall e k u,read_typ (T.open_typ_wrt_typ_rec k u e)=O.open_typ_wrt_typ_rec k (read_typ u) (read_typ e).
Proof. induction e; intros; cbn; try match goal with |- context [lt_eq_lt_dec ?i ?k] => destruct (lt_eq_lt_dec i k) as [[?|?]|?] end; cbn; f_equal; auto. Qed.
Lemma open_exp_wrt_typ_rec_agrees : forall e k u,read_exp (N.open_type k u e)=O.open_exp_wrt_typ_rec k (read_typ u) (read_exp e).
Proof. induction e; intros; cbn; try match goal with |- context [lt_eq_lt_dec ?i ?k] => destruct (lt_eq_lt_dec i k) as [[?|?]|?] end; cbn; f_equal; auto using open_typ_wrt_typ_rec_agrees. Qed.
Lemma open_exp_wrt_exp_rec_agrees : forall e k u,read_exp (N.fill k u e)=O.open_exp_wrt_exp_rec k (read_exp u) (read_exp e).
Proof. induction e; intros; cbn; try match goal with |- context [lt_eq_lt_dec ?i ?k] => destruct (lt_eq_lt_dec i k) as [[?|?]|?] end; cbn; f_equal; auto. Qed.
Example all_binding_bodies (e:O.exp) : let f:=N.run (write_exp e) in N.Body f /\ read_exp (N.bind f)=e /\ forall u,read_exp (N.run (N.bind f) u)=O.open_exp_wrt_exp e (read_exp u).
Proof. cbn zeta; split; [exists (write_exp e); reflexivity|]. rewrite N.bind_run,read_after_write_exp. split; [reflexivity|intro u; unfold N.run,O.open_exp_wrt_exp; rewrite open_exp_wrt_exp_rec_agrees,read_after_write_exp; reflexivity]. Qed.

Example outer_slot_after_fix (x:atom) :
 read_exp (N.run (N.bind (N.run (N.r_e_fixpoint T.t_int (N.r_e_merge (N.r_e_var_b 0) (N.r_e_tabs (N.r_e_merge (N.r_e_var_b 1) (N.r_e_var_b 2))))))) (N.e_var_f x)) =
 O.e_fixpoint O.t_int (O.e_merge (O.e_var_b 0) (O.e_tabs (O.e_merge (O.e_var_f x) (O.e_var_b 1)))).
Proof. rewrite N.bind_run. reflexivity. Qed.
Print Assumptions all_binding_bodies.
Print Assumptions outer_slot_after_fix.
