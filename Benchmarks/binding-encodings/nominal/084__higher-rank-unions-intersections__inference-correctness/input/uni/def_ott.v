Require Import Bool.

Require Import Metalib.Metatheory.

Require Import List.

Definition typvar : Set := var.

Definition expvar : Set := var.

Inductive typ : Set :=
 | typ_unit : typ
 | typ_top : typ
 | typ_bot : typ
 | typ_exterior (_:nat) (* unbound slots of raw input only *)
 | typ_var_f (X:typvar)
 | typ_arrow (A1:typ) (A2:typ)
 | typ_all (binder:typvar) (A:typ)
 | typ_union (A1:typ) (A2:typ)
 | typ_intersection (A1:typ) (A2:typ).

Inductive exp : Set :=
 | exp_unit : exp
 | exp_var_b (_:nat)
 | exp_var_f (x:expvar)
 | exp_abs (e:exp)
 | exp_app (e1:exp) (e2:exp)
 | exp_tabs (binder:typvar) (e:exp)
 | exp_tapp (e:exp) (A:typ)
 | exp_anno (e:exp) (A:typ).

Inductive conts : Set :=
 | conts_infabs (cd:contd)
 | conts_inftapp (A:typ) (cs:conts)
 | conts_inftappunion (A1:typ) (A2:typ) (cs:conts)
 | conts_unioninftapp (A2:typ) (cs:conts)
 | conts_sub (A:typ)
with contd : Set :=
 | contd_infabsunion (A:typ) (cd:contd)
 | contd_infapp (e:exp) (cs:conts)
 | contd_unioninfabs (A:typ) (B:typ) (cd:contd).

Inductive dbind : Set :=
 | dbind_tvar_empty : dbind
 | dbind_stvar_empty : dbind
 | dbind_typ (A:typ).

Inductive abind : Set :=
 | abind_tvar_empty : abind
 | abind_stvar_empty : abind
 | abind_etvar_empty : abind
 | abind_var_typ (A:typ).

Inductive work : Set :=
 | work_infer (e:exp) (cs:conts)
 | work_check (e:exp) (A:typ)
 | work_infabs (A:typ) (cd:contd)
 | work_infabsunion (A1:typ) (B1:typ) (A2:typ) (cd:contd)
 | work_infapp (A:typ) (B:typ) (e:exp) (cs:conts)
 | work_inftapp (A1:typ) (A2:typ) (cs:conts)
 | work_sub (A1:typ) (A2:typ)
 | work_inftappunion (A1:typ) (A2:typ) (B:typ) (cs:conts)
 | work_unioninftapp (A1:typ) (A2:typ) (cs:conts)
 | work_unioninfabs (A1:typ) (B1:typ) (A2:typ) (B2:typ) (cd:contd)
 | work_applys (cs:conts) (A:typ)
 | work_applyd (cd:contd) (A:typ) (B:typ).

Definition denv : Set := list (atom*dbind).

Definition aenv : Set := list (atom*abind).

Inductive aworklist : Set :=
 | aworklist_empty : aworklist
 | aworklist_cons_var (Γ:aworklist) (X:typvar) (ab:abind)
 | aworklist_cons_work (Γ:aworklist) (w:work).

Fixpoint names_typ  (v:typ) {struct v} : atoms := match v with
 | typ_unit => empty
 | typ_top => empty
 | typ_bot => empty
 | typ_exterior p0 => empty
 | typ_var_f p0 => singleton p0
 | typ_arrow p0 p1 => (union (names_typ p0) (names_typ p1))
 | typ_all binder p0 => add binder (names_typ p0)
 | typ_union p0 p1 => (union (names_typ p0) (names_typ p1))
 | typ_intersection p0 p1 => (union (names_typ p0) (names_typ p1))
 end.

Fixpoint names_exp  (v:exp) {struct v} : atoms := match v with
 | exp_unit => empty
 | exp_var_b p0 => empty
 | exp_var_f p0 => empty
 | exp_abs p0 => (names_exp p0)
 | exp_app p0 p1 => (union (names_exp p0) (names_exp p1))
 | exp_tabs binder p0 => add binder (names_exp p0)
 | exp_tapp p0 p1 => (union (names_exp p0) (names_typ p1))
 | exp_anno p0 p1 => (union (names_exp p0) (names_typ p1))
 end.

Fixpoint names_conts  (v:conts) {struct v} : atoms := match v with
 | conts_infabs p0 => (names_contd p0)
 | conts_inftapp p0 p1 => (union (names_typ p0) (names_conts p1))
 | conts_inftappunion p0 p1 p2 => (union (union (names_typ p0) (names_typ p1)) (names_conts p2))
 | conts_unioninftapp p0 p1 => (union (names_typ p0) (names_conts p1))
 | conts_sub p0 => (names_typ p0)
 end

with names_contd  (v:contd) {struct v} : atoms := match v with
 | contd_infabsunion p0 p1 => (union (names_typ p0) (names_contd p1))
 | contd_infapp p0 p1 => (union (names_exp p0) (names_conts p1))
 | contd_unioninfabs p0 p1 p2 => (union (union (names_typ p0) (names_typ p1)) (names_contd p2))
 end.

Fixpoint names_dbind  (v:dbind) {struct v} : atoms := match v with
 | dbind_tvar_empty => empty
 | dbind_stvar_empty => empty
 | dbind_typ p0 => (names_typ p0)
 end.

Fixpoint names_abind  (v:abind) {struct v} : atoms := match v with
 | abind_tvar_empty => empty
 | abind_stvar_empty => empty
 | abind_etvar_empty => empty
 | abind_var_typ p0 => (names_typ p0)
 end.

Fixpoint names_work  (v:work) {struct v} : atoms := match v with
 | work_infer p0 p1 => (union (names_exp p0) (names_conts p1))
 | work_check p0 p1 => (union (names_exp p0) (names_typ p1))
 | work_infabs p0 p1 => (union (names_typ p0) (names_contd p1))
 | work_infabsunion p0 p1 p2 p3 => (union (union (union (names_typ p0) (names_typ p1)) (names_typ p2)) (names_contd p3))
 | work_infapp p0 p1 p2 p3 => (union (union (union (names_typ p0) (names_typ p1)) (names_exp p2)) (names_conts p3))
 | work_inftapp p0 p1 p2 => (union (union (names_typ p0) (names_typ p1)) (names_conts p2))
 | work_sub p0 p1 => (union (names_typ p0) (names_typ p1))
 | work_inftappunion p0 p1 p2 p3 => (union (union (union (names_typ p0) (names_typ p1)) (names_typ p2)) (names_conts p3))
 | work_unioninftapp p0 p1 p2 => (union (union (names_typ p0) (names_typ p1)) (names_conts p2))
 | work_unioninfabs p0 p1 p2 p3 p4 => (union (union (union (union (names_typ p0) (names_typ p1)) (names_typ p2)) (names_typ p3)) (names_contd p4))
 | work_applys p0 p1 => (union (names_conts p0) (names_typ p1))
 | work_applyd p0 p1 p2 => (union (union (names_contd p0) (names_typ p1)) (names_typ p2))
 end.

Fixpoint names_aworklist  (v:aworklist) {struct v} : atoms := match v with
 | aworklist_empty => empty
 | aworklist_cons_var p0 p1 p2 => (union (names_aworklist p0) (names_abind p2))
 | aworklist_cons_work p0 p1 => (union (names_aworklist p0) (names_work p1))
 end.
Fixpoint at_site_typ (site:list atom) (v:typ) {struct v} : typ := match v with
 | typ_unit => typ_unit
 | typ_top => typ_top
 | typ_bot => typ_bot
 | typ_exterior p0 => match nth_error site p0 with Some z=>typ_var_f z | None=>typ_exterior (p0-length site) end
 | typ_var_f p0 => typ_var_f p0
 | typ_arrow p0 p1 => typ_arrow (at_site_typ site p0) (at_site_typ site p1)
 | typ_all binder p0 => typ_all binder (at_site_typ site p0)
 | typ_union p0 p1 => typ_union (at_site_typ site p0) (at_site_typ site p1)
 | typ_intersection p0 p1 => typ_intersection (at_site_typ site p0) (at_site_typ site p1)
 end.

Fixpoint at_site_exp (site:list atom) (v:exp) {struct v} : exp := match v with
 | exp_unit => exp_unit
 | exp_var_b p0 => exp_var_b p0
 | exp_var_f p0 => exp_var_f p0
 | exp_abs p0 => exp_abs (at_site_exp site p0)
 | exp_app p0 p1 => exp_app (at_site_exp site p0) (at_site_exp site p1)
 | exp_tabs binder p0 => exp_tabs binder (at_site_exp site p0)
 | exp_tapp p0 p1 => exp_tapp (at_site_exp site p0) (at_site_typ site p1)
 | exp_anno p0 p1 => exp_anno (at_site_exp site p0) (at_site_typ site p1)
 end.
Definition exchange x y (a:atom) := if Atom.eq_dec x a then y else if Atom.eq_dec y a then x else a.
Fixpoint walk_typ (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:typ) {struct v} : typ := match v with
 | typ_unit => typ_unit
 | typ_top => typ_top
 | typ_bot => typ_bot
 | typ_exterior p0 => typ_exterior p0
 | typ_var_f p0 => free (ren p0) site
 | typ_arrow p0 p1 => typ_arrow (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 | typ_all binder p0 => let fresh:=proj1_sig (atom_fresh avoid) in typ_all fresh (walk_typ (add fresh avoid) (fun z=>exchange (ren binder) fresh (ren z)) (fresh::site) depth free term_slot p0)
 | typ_union p0 p1 => typ_union (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 | typ_intersection p0 p1 => typ_intersection (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 end.

Fixpoint walk_exp (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:exp) {struct v} : exp := match v with
 | exp_unit => exp_unit
 | exp_var_b p0 => term_slot p0 site depth
 | exp_var_f p0 => exp_var_f p0
 | exp_abs p0 => exp_abs (walk_exp avoid ren site (S depth) free term_slot p0)
 | exp_app p0 p1 => exp_app (walk_exp avoid ren site depth free term_slot p0) (walk_exp avoid ren site depth free term_slot p1)
 | exp_tabs binder p0 => let fresh:=proj1_sig (atom_fresh avoid) in exp_tabs fresh (walk_exp (add fresh avoid) (fun z=>exchange (ren binder) fresh (ren z)) (fresh::site) depth free term_slot p0)
 | exp_tapp p0 p1 => exp_tapp (walk_exp avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 | exp_anno p0 p1 => exp_anno (walk_exp avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 end.

Fixpoint walk_conts (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:conts) {struct v} : conts := match v with
 | conts_infabs p0 => conts_infabs (walk_contd avoid ren site depth free term_slot p0)
 | conts_inftapp p0 p1 => conts_inftapp (walk_typ avoid ren site depth free term_slot p0) (walk_conts avoid ren site depth free term_slot p1)
 | conts_inftappunion p0 p1 p2 => conts_inftappunion (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_conts avoid ren site depth free term_slot p2)
 | conts_unioninftapp p0 p1 => conts_unioninftapp (walk_typ avoid ren site depth free term_slot p0) (walk_conts avoid ren site depth free term_slot p1)
 | conts_sub p0 => conts_sub (walk_typ avoid ren site depth free term_slot p0)
 end

with walk_contd (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:contd) {struct v} : contd := match v with
 | contd_infabsunion p0 p1 => contd_infabsunion (walk_typ avoid ren site depth free term_slot p0) (walk_contd avoid ren site depth free term_slot p1)
 | contd_infapp p0 p1 => contd_infapp (walk_exp avoid ren site depth free term_slot p0) (walk_conts avoid ren site depth free term_slot p1)
 | contd_unioninfabs p0 p1 p2 => contd_unioninfabs (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_contd avoid ren site depth free term_slot p2)
 end.

Fixpoint walk_dbind (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:dbind) {struct v} : dbind := match v with
 | dbind_tvar_empty => dbind_tvar_empty
 | dbind_stvar_empty => dbind_stvar_empty
 | dbind_typ p0 => dbind_typ (walk_typ avoid ren site depth free term_slot p0)
 end.

Fixpoint walk_abind (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:abind) {struct v} : abind := match v with
 | abind_tvar_empty => abind_tvar_empty
 | abind_stvar_empty => abind_stvar_empty
 | abind_etvar_empty => abind_etvar_empty
 | abind_var_typ p0 => abind_var_typ (walk_typ avoid ren site depth free term_slot p0)
 end.

Fixpoint walk_work (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:work) {struct v} : work := match v with
 | work_infer p0 p1 => work_infer (walk_exp avoid ren site depth free term_slot p0) (walk_conts avoid ren site depth free term_slot p1)
 | work_check p0 p1 => work_check (walk_exp avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 | work_infabs p0 p1 => work_infabs (walk_typ avoid ren site depth free term_slot p0) (walk_contd avoid ren site depth free term_slot p1)
 | work_infabsunion p0 p1 p2 p3 => work_infabsunion (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_typ avoid ren site depth free term_slot p2) (walk_contd avoid ren site depth free term_slot p3)
 | work_infapp p0 p1 p2 p3 => work_infapp (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_exp avoid ren site depth free term_slot p2) (walk_conts avoid ren site depth free term_slot p3)
 | work_inftapp p0 p1 p2 => work_inftapp (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_conts avoid ren site depth free term_slot p2)
 | work_sub p0 p1 => work_sub (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 | work_inftappunion p0 p1 p2 p3 => work_inftappunion (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_typ avoid ren site depth free term_slot p2) (walk_conts avoid ren site depth free term_slot p3)
 | work_unioninftapp p0 p1 p2 => work_unioninftapp (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_conts avoid ren site depth free term_slot p2)
 | work_unioninfabs p0 p1 p2 p3 p4 => work_unioninfabs (walk_typ avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_typ avoid ren site depth free term_slot p2) (walk_typ avoid ren site depth free term_slot p3) (walk_contd avoid ren site depth free term_slot p4)
 | work_applys p0 p1 => work_applys (walk_conts avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1)
 | work_applyd p0 p1 p2 => work_applyd (walk_contd avoid ren site depth free term_slot p0) (walk_typ avoid ren site depth free term_slot p1) (walk_typ avoid ren site depth free term_slot p2)
 end.

Fixpoint walk_aworklist (avoid:atoms) (ren:atom->atom) (site:list atom) (depth:nat)
 (free:atom -> list atom -> typ) (term_slot:nat -> list atom -> nat -> exp) (v:aworklist) {struct v} : aworklist := match v with
 | aworklist_empty => aworklist_empty
 | aworklist_cons_var p0 p1 p2 => aworklist_cons_var (walk_aworklist avoid ren site depth free term_slot p0) p1 (walk_abind avoid ren site depth free term_slot p2)
 | aworklist_cons_work p0 p1 => aworklist_cons_work (walk_aworklist avoid ren site depth free term_slot p0) (walk_work avoid ren site depth free term_slot p1)
 end.
Definition keep_term (i:nat) (_:list atom) (_:nat) := exp_var_b i.
Definition keep_type (x:atom) (_:list atom) := typ_var_f x.
Definition open_exp_wrt_exp body arg :=
 walk_exp (union (names_exp body) (names_exp arg)) (fun x=>x) nil 0 keep_type
 (fun i s k=>match Nat.compare i k with Lt=>exp_var_b i | Eq=>at_site_exp s arg | Gt=>exp_var_b (Nat.pred i) end) body.
Definition alpha_typ (p q:typ) :=
 let avoid:=union (names_typ p) (names_typ q) in
 walk_typ avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_typ avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition subst_typ_in_typ (arg:typ) (x:atom) (body:typ) :=
 walk_typ (add x (union (names_typ body) (names_typ arg))) (fun z=>z) nil 0
 (fun z s => if eq_var z x then at_site_typ s arg else typ_var_f z) keep_term body.
Definition open_typ_wrt_typ (binder:atom) (body:typ) (arg:typ) := subst_typ_in_typ arg binder body.
Definition alpha_exp (p q:exp) :=
 let avoid:=union (names_exp p) (names_exp q) in
 walk_exp avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_exp avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition subst_typ_in_exp (arg:typ) (x:atom) (body:exp) :=
 walk_exp (add x (union (names_exp body) (names_typ arg))) (fun z=>z) nil 0
 (fun z s => if eq_var z x then at_site_typ s arg else typ_var_f z) keep_term body.
Definition open_exp_wrt_typ (binder:atom) (body:exp) (arg:typ) := subst_typ_in_exp arg binder body.
Definition alpha_conts (p q:conts) :=
 let avoid:=union (names_conts p) (names_conts q) in
 walk_conts avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_conts avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition alpha_contd (p q:contd) :=
 let avoid:=union (names_contd p) (names_contd q) in
 walk_contd avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_contd avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition alpha_dbind (p q:dbind) :=
 let avoid:=union (names_dbind p) (names_dbind q) in
 walk_dbind avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_dbind avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition alpha_abind (p q:abind) :=
 let avoid:=union (names_abind p) (names_abind q) in
 walk_abind avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_abind avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition alpha_work (p q:work) :=
 let avoid:=union (names_work p) (names_work q) in
 walk_work avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_work avoid (fun z=>z) nil 0 keep_type keep_term q.
Definition alpha_aworklist (p q:aworklist) :=
 let avoid:=union (names_aworklist p) (names_aworklist q) in
 walk_aworklist avoid (fun z=>z) nil 0 keep_type keep_term p =
 walk_aworklist avoid (fun z=>z) nil 0 keep_type keep_term q.
Inductive lc_typ : typ -> Prop :=
 | lc_typ_unit :
     (lc_typ typ_unit)
 | lc_typ_top :
     (lc_typ typ_top)
 | lc_typ_bot :
     (lc_typ typ_bot)
 | lc_typ_var_f : forall (X:typvar),
     (lc_typ (typ_var_f X))
 | lc_typ_arrow : forall (A1 A2:typ),
     (lc_typ A1) ->
     (lc_typ A2) ->
     (lc_typ (typ_arrow A1 A2))
 | lc_typ_all : forall (bn_A:atom) (A:typ),
      ( forall X , lc_typ  ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
     (lc_typ (typ_all bn_A A))
 | lc_typ_union : forall (A1 A2:typ),
     (lc_typ A1) ->
     (lc_typ A2) ->
     (lc_typ (typ_union A1 A2))
 | lc_typ_intersection : forall (A1 A2:typ),
     (lc_typ A1) ->
     (lc_typ A2) ->
     (lc_typ (typ_intersection A1 A2)).

Fixpoint ftvar_in_typ (A_5:typ) : vars :=
  match A_5 with
  | typ_unit => {}
  | typ_top => {}
  | typ_bot => {}
  | (typ_exterior nat) => {}
  | (typ_var_f X) => {{X}}
  | (typ_arrow A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
  | (typ_all binder A) => AtomSetImpl.remove binder (ftvar_in_typ A)
  | (typ_union A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
  | (typ_intersection A1 A2) => (ftvar_in_typ A1) \u (ftvar_in_typ A2)
end.

Fixpoint subst_typ_in_contd (A5:typ) (X5:typvar) (cd5:contd) {struct cd5} : contd :=
  match cd5 with
  | (contd_infabsunion A cd) => contd_infabsunion (subst_typ_in_typ A5 X5 A) (subst_typ_in_contd A5 X5 cd)
  | (contd_infapp e cs) => contd_infapp (subst_typ_in_exp A5 X5 e) (subst_typ_in_conts A5 X5 cs)
  | (contd_unioninfabs A B cd) => contd_unioninfabs (subst_typ_in_typ A5 X5 A) (subst_typ_in_typ A5 X5 B) (subst_typ_in_contd A5 X5 cd)
end
with subst_typ_in_conts (A_5:typ) (X5:typvar) (cs5:conts) {struct cs5} : conts :=
  match cs5 with
  | (conts_infabs cd) => conts_infabs (subst_typ_in_contd A_5 X5 cd)
  | (conts_inftapp A cs) => conts_inftapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_conts A_5 X5 cs)
  | (conts_inftappunion A1 A2 cs) => conts_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (conts_unioninftapp A2 cs) => conts_unioninftapp (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (conts_sub A) => conts_sub (subst_typ_in_typ A_5 X5 A)
end.

Definition subst_typ_in_work (A_5:typ) (X5:typvar) (w5:work) : work :=
  match w5 with
  | (work_infer e cs) => work_infer (subst_typ_in_exp A_5 X5 e) (subst_typ_in_conts A_5 X5 cs)
  | (work_check e A) => work_check (subst_typ_in_exp A_5 X5 e) (subst_typ_in_typ A_5 X5 A)
  | (work_infabs A cd) => work_infabs (subst_typ_in_typ A_5 X5 A) (subst_typ_in_contd A_5 X5 cd)
  | (work_infabsunion A1 B1 A2 cd) => work_infabsunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 B1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_contd A_5 X5 cd)
  | (work_infapp A B e cs) => work_infapp (subst_typ_in_typ A_5 X5 A) (subst_typ_in_typ A_5 X5 B) (subst_typ_in_exp A_5 X5 e) (subst_typ_in_conts A_5 X5 cs)
  | (work_inftapp A1 A2 cs) => work_inftapp (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (work_sub A1 A2) => work_sub (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2)
  | (work_inftappunion A1 A2 B cs) => work_inftappunion (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_typ A_5 X5 B) (subst_typ_in_conts A_5 X5 cs)
  | (work_unioninftapp A1 A2 cs) => work_unioninftapp (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_conts A_5 X5 cs)
  | (work_unioninfabs A1 B1 A2 B2 cd) => work_unioninfabs (subst_typ_in_typ A_5 X5 A1) (subst_typ_in_typ A_5 X5 B1) (subst_typ_in_typ A_5 X5 A2) (subst_typ_in_typ A_5 X5 B2) (subst_typ_in_contd A_5 X5 cd)
  | (work_applys cs A) => work_applys (subst_typ_in_conts A_5 X5 cs) (subst_typ_in_typ A_5 X5 A)
  | (work_applyd cd A B) => work_applyd (subst_typ_in_contd A_5 X5 cd) (subst_typ_in_typ A_5 X5 A) (subst_typ_in_typ A_5 X5 B)
end.

Definition subst_typ_in_abind (A5:typ) (X5:typvar) (ab5:abind) : abind :=
  match ab5 with
  | abind_tvar_empty => abind_tvar_empty
  | abind_stvar_empty => abind_stvar_empty
  | abind_etvar_empty => abind_etvar_empty
  | (abind_var_typ A) => abind_var_typ (subst_typ_in_typ A5 X5 A)
end.

Fixpoint subst_typ_in_aworklist (A5:typ) (X5:typvar) (Γ_5:aworklist) {struct Γ_5} : aworklist :=
  match Γ_5 with
  | aworklist_empty => aworklist_empty
  | (aworklist_cons_var Γ X ab) => aworklist_cons_var (subst_typ_in_aworklist A5 X5 Γ) X (subst_typ_in_abind A5 X5 ab)
  | (aworklist_cons_work Γ w) => aworklist_cons_work (subst_typ_in_aworklist A5 X5 Γ) (subst_typ_in_work A5 X5 w)
end.

Fixpoint awl_to_aenv (Γ : aworklist) : aenv :=
  match Γ with
  | aworklist_empty => nil
  | aworklist_cons_work Γ' _ => awl_to_aenv Γ'
  | aworklist_cons_var Γ' x b => x ~ b ++ awl_to_aenv Γ'
  end.

Inductive s_in : typvar -> typ -> Prop :=
 | s_in__var : forall (X:typvar),
     s_in X (typ_var_f X)
 | s_in__arrow1 : forall (X:typvar) (A1 A2:typ),
     lc_typ A2 ->
     s_in X A1 ->
     s_in X (typ_arrow A1 A2)
 | s_in__arrow2 : forall (X:typvar) (A1 A2:typ),
     lc_typ A1 ->
     s_in X A2 ->
     s_in X (typ_arrow A1 A2)
 | s_in__all : forall (bn_A:atom) (L:vars) (X:typvar) (A:typ),
      ( forall Y , Y \notin  L  -> s_in X  ( open_typ_wrt_typ bn_A A (typ_var_f Y) )  )  ->
     s_in X (typ_all bn_A A)
 | s_in__union : forall (X:typvar) (A1 A2:typ),
     s_in X A1 ->
     s_in X A2 ->
     s_in X (typ_union A1 A2)
 | s_in__intersection : forall (X:typvar) (A1 A2:typ),
     s_in X A1 ->
     s_in X A2 ->
     s_in X (typ_intersection A1 A2).

Inductive d_wneq_all : denv -> typ -> Prop :=
 | d_wneq_all__unit : forall (Ψ:denv),
     d_wneq_all Ψ typ_unit
 | d_wneq_all__top : forall (Ψ:denv),
     d_wneq_all Ψ typ_top
 | d_wneq_all__tvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_tvar_empty ) ( Ψ )  ->
     d_wneq_all Ψ (typ_var_f X)
 | d_wneq_all__arrow : forall (Ψ:denv) (A1 A2:typ),
     lc_typ A1 ->
     lc_typ A2 ->
     d_wneq_all Ψ (typ_arrow A1 A2)
 | d_wneq_all__union1 : forall (Ψ:denv) (A1 A2:typ),
     lc_typ A2 ->
     d_wneq_all Ψ A1 ->
     d_wneq_all Ψ (typ_union A1 A2)
 | d_wneq_all__union2 : forall (Ψ:denv) (A1 A2:typ),
     lc_typ A1 ->
     d_wneq_all Ψ A2 ->
     d_wneq_all Ψ (typ_union A1 A2)
 | d_wneq_all__intersection2 : forall (Ψ:denv) (A1 A2:typ),
     d_wneq_all Ψ A1 ->
     d_wneq_all Ψ A2 ->
     d_wneq_all Ψ (typ_intersection A1 A2).

Inductive d_wf_typ : denv -> typ -> Prop :=
 | d_wf_typ__unit : forall (Ψ:denv),
     d_wf_typ Ψ typ_unit
 | d_wf_typ__bot : forall (Ψ:denv),
     d_wf_typ Ψ typ_bot
 | d_wf_typ__top : forall (Ψ:denv),
     d_wf_typ Ψ typ_top
 | d_wf_typ__tvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_tvar_empty ) ( Ψ )  ->
     d_wf_typ Ψ (typ_var_f X)
 | d_wf_typ__stvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_stvar_empty ) ( Ψ )  ->
     d_wf_typ Ψ (typ_var_f X)
 | d_wf_typ__arrow : forall (Ψ:denv) (A1 A2:typ),
     d_wf_typ Ψ A1 ->
     d_wf_typ Ψ A2 ->
     d_wf_typ Ψ (typ_arrow A1 A2)
 | d_wf_typ__all : forall (bn_A:atom) (L:vars) (Ψ:denv) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> d_wf_typ  ( X ~ dbind_tvar_empty  ++  Ψ )   ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
     d_wf_typ Ψ (typ_all bn_A A)
 | d_wf_typ__union : forall (Ψ:denv) (A1 A2:typ),
     d_wf_typ Ψ A1 ->
     d_wf_typ Ψ A2 ->
     d_wf_typ Ψ (typ_union A1 A2)
 | d_wf_typ__intersection : forall (Ψ:denv) (A1 A2:typ),
     d_wf_typ Ψ A1 ->
     d_wf_typ Ψ A2 ->
     d_wf_typ Ψ (typ_intersection A1 A2).

Inductive d_wf_exp : denv -> exp -> Prop :=
 | d_wf_exp__unit : forall (Ψ:denv),
     d_wf_exp Ψ exp_unit
 | d_wf_exp__var : forall (Ψ:denv) (x:expvar) (A:typ),
      binds ( x )  ( (dbind_typ A) ) ( Ψ )  ->
     d_wf_exp Ψ (exp_var_f x)
 | d_wf_exp__abs : forall (L:vars) (Ψ:denv) (e:exp) (T:typ),
     d_wf_typ Ψ T ->
      ( forall x , x \notin  L  -> d_wf_exp  ( x ~ (dbind_typ T)  ++  Ψ )   ( open_exp_wrt_exp e (exp_var_f x) )  )  ->
     d_wf_exp Ψ (exp_abs e)
 | d_wf_exp__app : forall (Ψ:denv) (e1 e2:exp),
     d_wf_exp Ψ e1 ->
     d_wf_exp Ψ e2 ->
     d_wf_exp Ψ (exp_app e1 e2)
 | d_wf_exp__tabs : forall (bn_A:atom) (L:vars) (Ψ:denv) (e:exp) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> d_wf_exp  ( X ~ dbind_tvar_empty  ++  Ψ )  (exp_anno  ( open_exp_wrt_typ bn_A e (typ_var_f X) )   ( open_typ_wrt_typ bn_A A (typ_var_f X) ) ) )  ->
     d_wf_exp Ψ (exp_tabs bn_A ( (exp_anno e A) ) )
 | d_wf_exp__tapp : forall (Ψ:denv) (e:exp) (A:typ),
     d_wf_typ Ψ A ->
     d_wf_exp Ψ e ->
     d_wf_exp Ψ (exp_tapp e A)
 | d_wf_exp__anno : forall (Ψ:denv) (e:exp) (A:typ),
     d_wf_typ Ψ A ->
     d_wf_exp Ψ e ->
     d_wf_exp Ψ (exp_anno e A).

Inductive d_wf_tenv : denv -> Prop :=
 | d_wf_tenv__empty :
     d_wf_tenv  nil
 | d_wf_tenv__tvar : forall (Ψ:denv) (X:typvar),
     d_wf_tenv Ψ ->
      ( X   `notin` dom ( Ψ ))  ->
     d_wf_tenv  ( X ~ dbind_tvar_empty  ++  Ψ )
 | d_wf_tenv__typ : forall (Ψ:denv) (x:expvar) (A:typ),
     d_wf_tenv Ψ ->
     d_wf_typ Ψ A ->
      ( x   `notin` dom ( Ψ ))  ->
     d_wf_tenv  ( x ~ (dbind_typ A)  ++  Ψ ) .

Inductive d_wf_env : denv -> Prop :=
 | d_wf_env__empty : forall (Ψ:denv),
     d_wf_tenv Ψ ->
     d_wf_env Ψ
 | d_wf_env__stvar : forall (Ψ:denv) (X:typvar),
     d_wf_env Ψ ->
      ( X   `notin` dom ( Ψ ))  ->
     d_wf_env  ( X ~ dbind_stvar_empty  ++  Ψ ) .

Inductive d_mono_typ : denv -> typ -> Prop :=
 | d_mono_typ__unit : forall (Ψ:denv),
     d_mono_typ Ψ typ_unit
 | d_mono_typ__tvar : forall (Ψ:denv) (X:typvar),
      binds ( X )  ( dbind_tvar_empty ) ( Ψ )  ->
     d_mono_typ Ψ (typ_var_f X)
 | d_mono_typ__arrow : forall (Ψ:denv) (A1 A2:typ),
     d_mono_typ Ψ A1 ->
     d_mono_typ Ψ A2 ->
     d_mono_typ Ψ (typ_arrow A1 A2).

Inductive a_wneq_all : aenv -> typ -> Prop :=
 | a_wneq_all__unit : forall (Σ:aenv),
     a_wneq_all Σ typ_unit
 | a_wneq_all__top : forall (Σ:aenv),
     a_wneq_all Σ typ_top
 | a_wneq_all__tvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_tvar_empty ) ( Σ )  ->
     a_wneq_all Σ (typ_var_f X)
 | a_wneq_all__etvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_etvar_empty ) ( Σ )  ->
     a_wneq_all Σ (typ_var_f X)
 | a_wneq_all__arrow : forall (Σ:aenv) (A1 A2:typ),
     lc_typ A1 ->
     lc_typ A2 ->
     a_wneq_all Σ (typ_arrow A1 A2)
 | a_wneq_all__union1 : forall (Σ:aenv) (A1 A2:typ),
     lc_typ A2 ->
     a_wneq_all Σ A1 ->
     a_wneq_all Σ (typ_union A1 A2)
 | a_wneq_all__union2 : forall (Σ:aenv) (A1 A2:typ),
     lc_typ A1 ->
     a_wneq_all Σ A2 ->
     a_wneq_all Σ (typ_union A1 A2)
 | a_wneq_all__intersection2 : forall (Σ:aenv) (A1 A2:typ),
     a_wneq_all Σ A1 ->
     a_wneq_all Σ A2 ->
     a_wneq_all Σ (typ_intersection A1 A2).

Inductive a_wf_typ : aenv -> typ -> Prop :=
 | a_wf_typ__unit : forall (Σ:aenv),
     a_wf_typ Σ typ_unit
 | a_wf_typ__bot : forall (Σ:aenv),
     a_wf_typ Σ typ_bot
 | a_wf_typ__top : forall (Σ:aenv),
     a_wf_typ Σ typ_top
 | a_wf_typ__tvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_tvar_empty ) ( Σ )  ->
     a_wf_typ Σ (typ_var_f X)
 | a_wf_typ__stvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_stvar_empty ) ( Σ )  ->
     a_wf_typ Σ (typ_var_f X)
 | a_wf_typ__etvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_etvar_empty ) ( Σ )  ->
     a_wf_typ Σ (typ_var_f X)
 | a_wf_typ__arrow : forall (Σ:aenv) (A1 A2:typ),
     a_wf_typ Σ A1 ->
     a_wf_typ Σ A2 ->
     a_wf_typ Σ (typ_arrow A1 A2)
 | a_wf_typ__all : forall (bn_A:atom) (L:vars) (Σ:aenv) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> a_wf_typ  ( X ~ abind_tvar_empty  ++  Σ )   ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
     a_wf_typ Σ (typ_all bn_A A)
 | a_wf_typ__union : forall (Σ:aenv) (A1 A2:typ),
     a_wf_typ Σ A1 ->
     a_wf_typ Σ A2 ->
     a_wf_typ Σ (typ_union A1 A2)
 | a_wf_typ__intersection : forall (Σ:aenv) (A1 A2:typ),
     a_wf_typ Σ A1 ->
     a_wf_typ Σ A2 ->
     a_wf_typ Σ (typ_intersection A1 A2).

Inductive a_mono_typ : aenv -> typ -> Prop :=
 | a_mono_typ__unit : forall (Σ:aenv),
     a_mono_typ Σ typ_unit
 | a_mono_typ__tvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_tvar_empty ) ( Σ )  ->
     a_mono_typ Σ (typ_var_f X)
 | a_mono_typ__etvar : forall (Σ:aenv) (X:typvar),
      binds ( X )  ( abind_etvar_empty ) ( Σ )  ->
     a_mono_typ Σ (typ_var_f X)
 | a_mono_typ__arrow : forall (Σ:aenv) (A1 A2:typ),
     a_mono_typ Σ A1 ->
     a_mono_typ Σ A2 ->
     a_mono_typ Σ (typ_arrow A1 A2).

Inductive a_wf_exp : aenv -> exp -> Prop :=
 | a_wf_exp__unit : forall (Σ:aenv),
     a_wf_exp Σ exp_unit
 | a_wf_exp__var : forall (Σ:aenv) (x:expvar) (A:typ),
      binds ( x )  ( (abind_var_typ A) ) ( Σ )  ->
     a_wf_exp Σ (exp_var_f x)
 | a_wf_exp__abs : forall (L:vars) (Σ:aenv) (e:exp) (T:typ),
     a_wf_typ Σ T ->
      ( forall x , x \notin  L  -> a_wf_exp  ( x ~ (abind_var_typ T)  ++  Σ )   ( open_exp_wrt_exp e (exp_var_f x) )  )  ->
     a_wf_exp Σ (exp_abs e)
 | a_wf_exp__app : forall (Σ:aenv) (e1 e2:exp),
     a_wf_exp Σ e1 ->
     a_wf_exp Σ e2 ->
     a_wf_exp Σ (exp_app e1 e2)
 | a_wf_exp__tabs : forall (bn_A:atom) (L:vars) (Σ:aenv) (e:exp) (A:typ),
      ( forall X , X \notin  L  -> s_in X  ( open_typ_wrt_typ bn_A A (typ_var_f X) )  )  ->
      ( forall X , X \notin  L  -> a_wf_exp  ( X ~ abind_tvar_empty  ++  Σ )  (exp_anno  ( open_exp_wrt_typ bn_A e (typ_var_f X) )   ( open_typ_wrt_typ bn_A A (typ_var_f X) ) ) )  ->
     a_wf_exp Σ (exp_tabs bn_A ( (exp_anno e A) ) )
 | a_wf_exp__tapp : forall (Σ:aenv) (e:exp) (A:typ),
     a_wf_typ Σ A ->
     a_wf_exp Σ e ->
     a_wf_exp Σ (exp_tapp e A)
 | a_wf_exp__anno : forall (Σ:aenv) (e:exp) (A:typ),
     a_wf_typ Σ A ->
     a_wf_exp Σ e ->
     a_wf_exp Σ (exp_anno e A).
