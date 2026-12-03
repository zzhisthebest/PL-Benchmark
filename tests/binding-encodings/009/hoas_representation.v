Require Official Inspect.
Require Import Metalib.Metatheory.
Module O := Official.
Module N := Inspect.Syntax.

Fixpoint read_typ (v:N.raw_typ) : O.typ := match v with
 | N.r_typ_nat  => O.typ_nat 
 | N.r_typ_top  => O.typ_top 
 | N.r_typ_bvar p => O.typ_bvar p
 | N.r_typ_fvar p => O.typ_fvar p
 | N.r_typ_arrow p q => O.typ_arrow (read_typ p) (read_typ q)
 | N.r_typ_all p q => O.typ_all (read_typ p) (read_typ q)
 | N.r_typ_mu p => O.typ_mu (read_typ p)
 | N.r_typ_label p q => O.typ_label p (read_typ q)
 | N.r_typ_rcd_nil  => O.typ_rcd_nil 
 | N.r_typ_rcd_cons p q r => O.typ_rcd_cons p (read_typ q) (read_typ r)
 end.
Fixpoint write_typ (v:O.typ) : N.raw_typ := match v with
 | O.typ_nat  => N.r_typ_nat 
 | O.typ_top  => N.r_typ_top 
 | O.typ_bvar p => N.r_typ_bvar p
 | O.typ_fvar p => N.r_typ_fvar p
 | O.typ_arrow p q => N.r_typ_arrow (write_typ p) (write_typ q)
 | O.typ_all p q => N.r_typ_all (write_typ p) (write_typ q)
 | O.typ_mu p => N.r_typ_mu (write_typ p)
 | O.typ_label p q => N.r_typ_label p (write_typ q)
 | O.typ_rcd_nil  => N.r_typ_rcd_nil 
 | O.typ_rcd_cons p q r => N.r_typ_rcd_cons p (write_typ q) (write_typ r)
 end.
Lemma read_after_write_typ : forall t, read_typ (write_typ t)=t.
Proof. induction t; cbn; f_equal; auto. Qed.
Lemma write_after_read_typ : forall t, write_typ (read_typ t)=t.
Proof. induction t; cbn; f_equal; auto. Qed.
Fixpoint read_exp (v:N.raw_exp) : O.exp := match v with
 | N.r_exp_bvar p => O.exp_bvar p
 | N.r_exp_fvar p => O.exp_fvar p
 | N.r_exp_abs p q => O.exp_abs (read_typ p) (read_exp q)
 | N.r_exp_app p q => O.exp_app (read_exp p) (read_exp q)
 | N.r_exp_tabs p q => O.exp_tabs (read_typ p) (read_exp q)
 | N.r_exp_tapp p q => O.exp_tapp (read_exp p) (read_typ q)
 | N.r_exp_nat  => O.exp_nat 
 | N.r_exp_unfold p q => O.exp_unfold (read_typ p) (read_exp q)
 | N.r_exp_fold p q => O.exp_fold (read_typ p) (read_exp q)
 | N.r_exp_rcd_nil  => O.exp_rcd_nil 
 | N.r_exp_rcd_cons p q r => O.exp_rcd_cons p (read_exp q) (read_exp r)
 | N.r_exp_rcd_proj p q => O.exp_rcd_proj (read_exp p) q
 end.
Fixpoint write_exp (v:O.exp) : N.raw_exp := match v with
 | O.exp_bvar p => N.r_exp_bvar p
 | O.exp_fvar p => N.r_exp_fvar p
 | O.exp_abs p q => N.r_exp_abs (write_typ p) (write_exp q)
 | O.exp_app p q => N.r_exp_app (write_exp p) (write_exp q)
 | O.exp_tabs p q => N.r_exp_tabs (write_typ p) (write_exp q)
 | O.exp_tapp p q => N.r_exp_tapp (write_exp p) (write_typ q)
 | O.exp_nat  => N.r_exp_nat 
 | O.exp_unfold p q => N.r_exp_unfold (write_typ p) (write_exp q)
 | O.exp_fold p q => N.r_exp_fold (write_typ p) (write_exp q)
 | O.exp_rcd_nil  => N.r_exp_rcd_nil 
 | O.exp_rcd_cons p q r => N.r_exp_rcd_cons p (write_exp q) (write_exp r)
 | O.exp_rcd_proj p q => N.r_exp_rcd_proj (write_exp p) q
 end.
Lemma read_after_write_exp : forall t, read_exp (write_exp t)=t.
Proof. induction t; cbn; f_equal; auto using read_after_write_typ. Qed.
Lemma write_after_read_exp : forall t, write_exp (read_exp t)=t.
Proof. induction t; cbn; f_equal; auto using write_after_read_typ. Qed.
Lemma open_tt_rec_agrees : forall t k u,
 read_typ (N.open_tt_rec k u t)=O.open_tt_rec k (read_typ u) (read_typ t).
Proof. induction t; intros; cbn; try match goal with |- context [if ?d then _ else _] => destruct d end;
 f_equal; eauto. Qed.
Lemma open_te_rec_agrees : forall t k u,
 read_exp (N.open_te_rec k u t)=O.open_te_rec k (read_typ u) (read_exp t).
Proof. induction t; intros; cbn; try match goal with |- context [if ?d then _ else _] => destruct d end;
 f_equal; eauto using open_tt_rec_agrees. Qed.
Lemma open_ee_rec_agrees : forall t k u,
 read_exp (N.open_ee_rec k u t)=O.open_ee_rec k (read_exp u) (read_exp t).
Proof. induction t; intros; cbn; try match goal with |- context [if ?d then _ else _] => destruct d end;
 f_equal; eauto. Qed.
Example all_bodies_t (t:O.typ) :
 let f:=N.run_t (write_typ t) in
 N.Body_t f /\ read_typ (N.bind_t f)=t /\
 forall u, read_typ (N.run_t (N.bind_t f) u) = O.open_tt_rec 0 (read_typ u) t.
Proof. cbn zeta; split; [exists (write_typ t); reflexivity|]. rewrite N.bind_run_t, read_after_write_typ.
 split; [reflexivity|intro u; unfold N.run_t; rewrite open_tt_rec_agrees,read_after_write_typ; reflexivity]. Qed.
Example all_bodies_e (t:O.exp) :
 let f:=N.run_e (write_exp t) in
 N.Body_e f /\ read_exp (N.bind_e f)=t /\
 forall u, read_exp (N.run_e (N.bind_e f) u) = O.open_te_rec 0 (read_typ u) t.
Proof. cbn zeta; split; [exists (write_exp t); reflexivity|]. rewrite N.bind_run_e, read_after_write_exp.
 split; [reflexivity|intro u; unfold N.run_e; rewrite open_te_rec_agrees,read_after_write_exp; reflexivity]. Qed.
Print Assumptions all_bodies_t.
Print Assumptions all_bodies_e.
Print Assumptions open_ee_rec_agrees.
