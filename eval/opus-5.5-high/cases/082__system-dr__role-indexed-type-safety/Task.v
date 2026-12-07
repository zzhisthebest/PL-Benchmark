Require Import Language.

Fixpoint ctx_nom (G : context) := match G with
  | nil => nil
  | (x, Tm _) :: G' => (x, Nom) :: ctx_nom G'
  | (x, Co _) :: G' => ctx_nom G'
  end.

Definition Good (G : context) (D : available_props):=
  forall c1 A B1 T1 R,
    binds c1 (Co (Eq A B1 T1 R)) G
    -> c1 `in` D
    -> exists C, Par (ctx_nom G) A C R /\ Par (ctx_nom G) B1 C R.

Definition irrelevant G D (a : tm) :=
  (forall x A, binds x (Tm A) G -> x `notin` fv_tm_tm_tm a) /\ Good G D.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.
Set Warnings "-non-reference-hint-using".

(* ================================================================== *)
(* Helper development                                                  *)
(* ================================================================== *)

(* ---- Infra ---- *)

(* ------------------------------------------------------------------ *)
(* Generic syntax infrastructure                                       *)
(* ------------------------------------------------------------------ *)

Scheme tm_ind2 := Induction for tm Sort Prop
  with co_ind2 := Induction for co Sort Prop
  with brs_ind2 := Induction for brs Sort Prop
  with constraint_ind2 := Induction for constraint Sort Prop.
Combined Scheme tm_mutind from tm_ind2, co_ind2, brs_ind2, constraint_ind2.


Fixpoint dt_tm (k:nat) (t:tm) {struct t} : Prop :=
  match t with
  | a_Star => True
  | (a_Var_b v0) => v0 < k
  | (a_Var_f v0) => True
  | (a_Abs v0 v1 v2) => dt_tm k v1 /\ dt_tm (S k) v2
  | (a_UAbs v0 v1) => dt_tm (S k) v1
  | (a_App v0 v1 v2) => dt_tm k v0 /\ dt_tm k v2
  | (a_Pi v0 v1 v2) => dt_tm k v1 /\ dt_tm (S k) v2
  | (a_CAbs v0 v1) => dt_con k v0 /\ dt_tm k v1
  | (a_UCAbs v0) => dt_tm k v0
  | (a_CApp v0 v1) => dt_tm k v0 /\ dt_co k v1
  | (a_CPi v0 v1) => dt_con k v0 /\ dt_tm k v1
  | (a_Conv v0 v1 v2) => dt_tm k v0 /\ dt_co k v2
  | (a_Fam v0) => True
  | a_Bullet => True
  | (a_Pattern v0 v1 v2 v3 v4 v5) => dt_tm k v1 /\ dt_tm k v4 /\ dt_tm k v5
  | (a_DataCon v0) => True
  | (a_Case v0 v1) => dt_tm k v0 /\ dt_brs k v1
  | (a_Sub v0 v1) => dt_tm k v1
  | a_Coerce => True
  | (a_SrcApp v0 v1) => dt_tm k v0 /\ dt_tm k v1
  end
with dt_co (k:nat) (t:co) {struct t} : Prop :=
  match t with
  | g_Triv => True
  | (g_Var_b v0) => True
  | (g_Var_f v0) => True
  | (g_Beta v0 v1) => dt_tm k v0 /\ dt_tm k v1
  | (g_Refl v0) => dt_tm k v0
  | (g_Refl2 v0 v1 v2) => dt_tm k v0 /\ dt_tm k v1 /\ dt_co k v2
  | (g_Sym v0) => dt_co k v0
  | (g_Trans v0 v1) => dt_co k v0 /\ dt_co k v1
  | (g_Sub v0) => dt_co k v0
  | (g_PiCong v0 v1 v2 v3) => dt_co k v2 /\ dt_co (S k) v3
  | (g_AbsCong v0 v1 v2 v3) => dt_co k v2 /\ dt_co (S k) v3
  | (g_AppCong v0 v1 v2 v3) => dt_co k v0 /\ dt_co k v3
  | (g_PiFst v0) => dt_co k v0
  | (g_CPiFst v0) => dt_co k v0
  | (g_IsoSnd v0) => dt_co k v0
  | (g_PiSnd v0 v1) => dt_co k v0 /\ dt_co k v1
  | (g_CPiCong v0 v1) => dt_co k v0 /\ dt_co k v1
  | (g_CAbsCong v0 v1 v2) => dt_co k v0 /\ dt_co k v1 /\ dt_co k v2
  | (g_CAppCong v0 v1 v2) => dt_co k v0 /\ dt_co k v1 /\ dt_co k v2
  | (g_CPiSnd v0 v1 v2) => dt_co k v0 /\ dt_co k v1 /\ dt_co k v2
  | (g_Cast v0 v1 v2) => dt_co k v0 /\ dt_co k v2
  | (g_EqCong v0 v1 v2) => dt_co k v0 /\ dt_tm k v1 /\ dt_co k v2
  | (g_IsoConv v0 v1 v2) => dt_con k v0 /\ dt_con k v1 /\ dt_co k v2
  | (g_Eta v0) => dt_tm k v0
  | (g_Left v0 v1) => dt_co k v0 /\ dt_co k v1
  | (g_Right v0 v1) => dt_co k v0 /\ dt_co k v1
  end
with dt_brs (k:nat) (t:brs) {struct t} : Prop :=
  match t with
  | br_None => True
  | (br_One v0 v1 v2) => dt_tm k v1 /\ dt_brs k v2
  end
with dt_con (k:nat) (t:constraint) {struct t} : Prop :=
  match t with
  | (Eq v0 v1 v2 v3) => dt_tm k v0 /\ dt_tm k v1 /\ dt_tm k v2
  end
.

Fixpoint dc_tm (k:nat) (t:tm) {struct t} : Prop :=
  match t with
  | a_Star => True
  | (a_Var_b v0) => True
  | (a_Var_f v0) => True
  | (a_Abs v0 v1 v2) => dc_tm k v1 /\ dc_tm k v2
  | (a_UAbs v0 v1) => dc_tm k v1
  | (a_App v0 v1 v2) => dc_tm k v0 /\ dc_tm k v2
  | (a_Pi v0 v1 v2) => dc_tm k v1 /\ dc_tm k v2
  | (a_CAbs v0 v1) => dc_con k v0 /\ dc_tm (S k) v1
  | (a_UCAbs v0) => dc_tm (S k) v0
  | (a_CApp v0 v1) => dc_tm k v0 /\ dc_co k v1
  | (a_CPi v0 v1) => dc_con k v0 /\ dc_tm (S k) v1
  | (a_Conv v0 v1 v2) => dc_tm k v0 /\ dc_co k v2
  | (a_Fam v0) => True
  | a_Bullet => True
  | (a_Pattern v0 v1 v2 v3 v4 v5) => dc_tm k v1 /\ dc_tm k v4 /\ dc_tm k v5
  | (a_DataCon v0) => True
  | (a_Case v0 v1) => dc_tm k v0 /\ dc_brs k v1
  | (a_Sub v0 v1) => dc_tm k v1
  | a_Coerce => True
  | (a_SrcApp v0 v1) => dc_tm k v0 /\ dc_tm k v1
  end
with dc_co (k:nat) (t:co) {struct t} : Prop :=
  match t with
  | g_Triv => True
  | (g_Var_b v0) => v0 < k
  | (g_Var_f v0) => True
  | (g_Beta v0 v1) => dc_tm k v0 /\ dc_tm k v1
  | (g_Refl v0) => dc_tm k v0
  | (g_Refl2 v0 v1 v2) => dc_tm k v0 /\ dc_tm k v1 /\ dc_co k v2
  | (g_Sym v0) => dc_co k v0
  | (g_Trans v0 v1) => dc_co k v0 /\ dc_co k v1
  | (g_Sub v0) => dc_co k v0
  | (g_PiCong v0 v1 v2 v3) => dc_co k v2 /\ dc_co k v3
  | (g_AbsCong v0 v1 v2 v3) => dc_co k v2 /\ dc_co k v3
  | (g_AppCong v0 v1 v2 v3) => dc_co k v0 /\ dc_co k v3
  | (g_PiFst v0) => dc_co k v0
  | (g_CPiFst v0) => dc_co k v0
  | (g_IsoSnd v0) => dc_co k v0
  | (g_PiSnd v0 v1) => dc_co k v0 /\ dc_co k v1
  | (g_CPiCong v0 v1) => dc_co k v0 /\ dc_co (S k) v1
  | (g_CAbsCong v0 v1 v2) => dc_co k v0 /\ dc_co (S k) v1 /\ dc_co k v2
  | (g_CAppCong v0 v1 v2) => dc_co k v0 /\ dc_co k v1 /\ dc_co k v2
  | (g_CPiSnd v0 v1 v2) => dc_co k v0 /\ dc_co k v1 /\ dc_co k v2
  | (g_Cast v0 v1 v2) => dc_co k v0 /\ dc_co k v2
  | (g_EqCong v0 v1 v2) => dc_co k v0 /\ dc_tm k v1 /\ dc_co k v2
  | (g_IsoConv v0 v1 v2) => dc_con k v0 /\ dc_con k v1 /\ dc_co k v2
  | (g_Eta v0) => dc_tm k v0
  | (g_Left v0 v1) => dc_co k v0 /\ dc_co k v1
  | (g_Right v0 v1) => dc_co k v0 /\ dc_co k v1
  end
with dc_brs (k:nat) (t:brs) {struct t} : Prop :=
  match t with
  | br_None => True
  | (br_One v0 v1 v2) => dc_tm k v1 /\ dc_brs k v2
  end
with dc_con (k:nat) (t:constraint) {struct t} : Prop :=
  match t with
  | (Eq v0 v1 v2 v3) => dc_tm k v0 /\ dc_tm k v1 /\ dc_tm k v2
  end
.

Fixpoint sz_tm (t:tm) {struct t} : nat :=
  match t with
  | a_Star => 1
  | (a_Var_b v0) => 1
  | (a_Var_f v0) => 1
  | (a_Abs v0 v1 v2) => 1 + sz_tm v1 + sz_tm v2
  | (a_UAbs v0 v1) => 1 + sz_tm v1
  | (a_App v0 v1 v2) => 1 + sz_tm v0 + sz_tm v2
  | (a_Pi v0 v1 v2) => 1 + sz_tm v1 + sz_tm v2
  | (a_CAbs v0 v1) => 1 + sz_con v0 + sz_tm v1
  | (a_UCAbs v0) => 1 + sz_tm v0
  | (a_CApp v0 v1) => 1 + sz_tm v0 + sz_co v1
  | (a_CPi v0 v1) => 1 + sz_con v0 + sz_tm v1
  | (a_Conv v0 v1 v2) => 1 + sz_tm v0 + sz_co v2
  | (a_Fam v0) => 1
  | a_Bullet => 1
  | (a_Pattern v0 v1 v2 v3 v4 v5) => 1 + sz_tm v1 + sz_tm v4 + sz_tm v5
  | (a_DataCon v0) => 1
  | (a_Case v0 v1) => 1 + sz_tm v0 + sz_brs v1
  | (a_Sub v0 v1) => 1 + sz_tm v1
  | a_Coerce => 1
  | (a_SrcApp v0 v1) => 1 + sz_tm v0 + sz_tm v1
  end
with sz_co (t:co) {struct t} : nat :=
  match t with
  | g_Triv => 1
  | (g_Var_b v0) => 1
  | (g_Var_f v0) => 1
  | (g_Beta v0 v1) => 1 + sz_tm v0 + sz_tm v1
  | (g_Refl v0) => 1 + sz_tm v0
  | (g_Refl2 v0 v1 v2) => 1 + sz_tm v0 + sz_tm v1 + sz_co v2
  | (g_Sym v0) => 1 + sz_co v0
  | (g_Trans v0 v1) => 1 + sz_co v0 + sz_co v1
  | (g_Sub v0) => 1 + sz_co v0
  | (g_PiCong v0 v1 v2 v3) => 1 + sz_co v2 + sz_co v3
  | (g_AbsCong v0 v1 v2 v3) => 1 + sz_co v2 + sz_co v3
  | (g_AppCong v0 v1 v2 v3) => 1 + sz_co v0 + sz_co v3
  | (g_PiFst v0) => 1 + sz_co v0
  | (g_CPiFst v0) => 1 + sz_co v0
  | (g_IsoSnd v0) => 1 + sz_co v0
  | (g_PiSnd v0 v1) => 1 + sz_co v0 + sz_co v1
  | (g_CPiCong v0 v1) => 1 + sz_co v0 + sz_co v1
  | (g_CAbsCong v0 v1 v2) => 1 + sz_co v0 + sz_co v1 + sz_co v2
  | (g_CAppCong v0 v1 v2) => 1 + sz_co v0 + sz_co v1 + sz_co v2
  | (g_CPiSnd v0 v1 v2) => 1 + sz_co v0 + sz_co v1 + sz_co v2
  | (g_Cast v0 v1 v2) => 1 + sz_co v0 + sz_co v2
  | (g_EqCong v0 v1 v2) => 1 + sz_co v0 + sz_tm v1 + sz_co v2
  | (g_IsoConv v0 v1 v2) => 1 + sz_con v0 + sz_con v1 + sz_co v2
  | (g_Eta v0) => 1 + sz_tm v0
  | (g_Left v0 v1) => 1 + sz_co v0 + sz_co v1
  | (g_Right v0 v1) => 1 + sz_co v0 + sz_co v1
  end
with sz_brs (t:brs) {struct t} : nat :=
  match t with
  | br_None => 1
  | (br_One v0 v1 v2) => 1 + sz_tm v1 + sz_brs v2
  end
with sz_con (t:constraint) {struct t} : nat :=
  match t with
  | (Eq v0 v1 v2 v3) => 1 + sz_tm v0 + sz_tm v1 + sz_tm v2
  end
.

Fixpoint cl_tm (k:nat) (x:var) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b v0) => a_Var_b v0
  | (a_Var_f v0) => if eq_var v0 x then a_Var_b k else a_Var_f v0
  | (a_Abs v0 v1 v2) => a_Abs v0 (cl_tm k x v1) (cl_tm (S k) x v2)
  | (a_UAbs v0 v1) => a_UAbs v0 (cl_tm (S k) x v1)
  | (a_App v0 v1 v2) => a_App (cl_tm k x v0) v1 (cl_tm k x v2)
  | (a_Pi v0 v1 v2) => a_Pi v0 (cl_tm k x v1) (cl_tm (S k) x v2)
  | (a_CAbs v0 v1) => a_CAbs (cl_con k x v0) (cl_tm k x v1)
  | (a_UCAbs v0) => a_UCAbs (cl_tm k x v0)
  | (a_CApp v0 v1) => a_CApp (cl_tm k x v0) (cl_co k x v1)
  | (a_CPi v0 v1) => a_CPi (cl_con k x v0) (cl_tm k x v1)
  | (a_Conv v0 v1 v2) => a_Conv (cl_tm k x v0) v1 (cl_co k x v2)
  | (a_Fam v0) => a_Fam v0
  | a_Bullet => a_Bullet
  | (a_Pattern v0 v1 v2 v3 v4 v5) => a_Pattern v0 (cl_tm k x v1) v2 v3 (cl_tm k x v4) (cl_tm k x v5)
  | (a_DataCon v0) => a_DataCon v0
  | (a_Case v0 v1) => a_Case (cl_tm k x v0) (cl_brs k x v1)
  | (a_Sub v0 v1) => a_Sub v0 (cl_tm k x v1)
  | a_Coerce => a_Coerce
  | (a_SrcApp v0 v1) => a_SrcApp (cl_tm k x v0) (cl_tm k x v1)
  end
with cl_co (k:nat) (x:var) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b v0) => g_Var_b v0
  | (g_Var_f v0) => g_Var_f v0
  | (g_Beta v0 v1) => g_Beta (cl_tm k x v0) (cl_tm k x v1)
  | (g_Refl v0) => g_Refl (cl_tm k x v0)
  | (g_Refl2 v0 v1 v2) => g_Refl2 (cl_tm k x v0) (cl_tm k x v1) (cl_co k x v2)
  | (g_Sym v0) => g_Sym (cl_co k x v0)
  | (g_Trans v0 v1) => g_Trans (cl_co k x v0) (cl_co k x v1)
  | (g_Sub v0) => g_Sub (cl_co k x v0)
  | (g_PiCong v0 v1 v2 v3) => g_PiCong v0 v1 (cl_co k x v2) (cl_co (S k) x v3)
  | (g_AbsCong v0 v1 v2 v3) => g_AbsCong v0 v1 (cl_co k x v2) (cl_co (S k) x v3)
  | (g_AppCong v0 v1 v2 v3) => g_AppCong (cl_co k x v0) v1 v2 (cl_co k x v3)
  | (g_PiFst v0) => g_PiFst (cl_co k x v0)
  | (g_CPiFst v0) => g_CPiFst (cl_co k x v0)
  | (g_IsoSnd v0) => g_IsoSnd (cl_co k x v0)
  | (g_PiSnd v0 v1) => g_PiSnd (cl_co k x v0) (cl_co k x v1)
  | (g_CPiCong v0 v1) => g_CPiCong (cl_co k x v0) (cl_co k x v1)
  | (g_CAbsCong v0 v1 v2) => g_CAbsCong (cl_co k x v0) (cl_co k x v1) (cl_co k x v2)
  | (g_CAppCong v0 v1 v2) => g_CAppCong (cl_co k x v0) (cl_co k x v1) (cl_co k x v2)
  | (g_CPiSnd v0 v1 v2) => g_CPiSnd (cl_co k x v0) (cl_co k x v1) (cl_co k x v2)
  | (g_Cast v0 v1 v2) => g_Cast (cl_co k x v0) v1 (cl_co k x v2)
  | (g_EqCong v0 v1 v2) => g_EqCong (cl_co k x v0) (cl_tm k x v1) (cl_co k x v2)
  | (g_IsoConv v0 v1 v2) => g_IsoConv (cl_con k x v0) (cl_con k x v1) (cl_co k x v2)
  | (g_Eta v0) => g_Eta (cl_tm k x v0)
  | (g_Left v0 v1) => g_Left (cl_co k x v0) (cl_co k x v1)
  | (g_Right v0 v1) => g_Right (cl_co k x v0) (cl_co k x v1)
  end
with cl_brs (k:nat) (x:var) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One v0 v1 v2) => br_One v0 (cl_tm k x v1) (cl_brs k x v2)
  end
with cl_con (k:nat) (x:var) (t:constraint) {struct t} : constraint :=
  match t with
  | (Eq v0 v1 v2 v3) => Eq (cl_tm k x v0) (cl_tm k x v1) (cl_tm k x v2) v3
  end
.

Fixpoint cf_tm (t:tm) {struct t} : Prop :=
  match t with
  | a_Star => True
  | (a_Var_b v0) => True
  | (a_Var_f v0) => True
  | (a_Abs v0 v1 v2) => cf_tm v1 /\ cf_tm v2
  | (a_UAbs v0 v1) => cf_tm v1
  | (a_App v0 v1 v2) => cf_tm v0 /\ cf_tm v2
  | (a_Pi v0 v1 v2) => cf_tm v1 /\ cf_tm v2
  | (a_CAbs v0 v1) => cf_con v0 /\ cf_tm v1
  | (a_UCAbs v0) => cf_tm v0
  | (a_CApp v0 v1) => cf_tm v0 /\ v1 = g_Triv
  | (a_CPi v0 v1) => cf_con v0 /\ cf_tm v1
  | (a_Conv v0 v1 v2) => cf_tm v0 /\ v2 = g_Triv
  | (a_Fam v0) => True
  | a_Bullet => True
  | (a_Pattern v0 v1 v2 v3 v4 v5) => cf_tm v1 /\ cf_tm v4 /\ cf_tm v5
  | (a_DataCon v0) => True
  | (a_Case v0 v1) => cf_tm v0 /\ cf_brs v1
  | (a_Sub v0 v1) => cf_tm v1
  | a_Coerce => True
  | (a_SrcApp v0 v1) => cf_tm v0 /\ cf_tm v1
  end
with cf_co (t:co) {struct t} : Prop :=
  True
with cf_brs (t:brs) {struct t} : Prop :=
  match t with
  | br_None => True
  | (br_One v0 v1 v2) => cf_tm v1 /\ cf_brs v2
  end
with cf_con (t:constraint) {struct t} : Prop :=
  match t with
  | (Eq v0 v1 v2 v3) => cf_tm v0 /\ cf_tm v1 /\ cf_tm v2
  end
.

(* ---- A ---- *)

Ltac dands := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac case_ifs := repeat (match goal with
  | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | |- context [@eq_dec ?A ?i ?a ?b] => destruct (@eq_dec A i a b)
  | H : context [@eq_dec ?A ?i ?a ?b] |- _ => destruct (@eq_dec A i a b)
  end; simpl in *; subst).
Ltac mut := apply tm_mutind; intros; simpl in *; dands; case_ifs;
  try solve [repeat split; f_equal; eauto; lia | exfalso; lia | lia | auto].

Lemma dt_mono : (forall t k j, dt_tm k t -> k <= j -> dt_tm j t) /\
  (forall t k j, dt_co k t -> k <= j -> dt_co j t) /\
  (forall t k j, dt_brs k t -> k <= j -> dt_brs j t) /\
  (forall t k j, dt_con k t -> k <= j -> dt_con j t).
Proof. mut; repeat split; eauto using le_n_S. Qed.

Lemma dc_mono : (forall t k j, dc_tm k t -> k <= j -> dc_tm j t) /\
  (forall t k j, dc_co k t -> k <= j -> dc_co j t) /\
  (forall t k j, dc_brs k t -> k <= j -> dc_brs j t) /\
  (forall t k j, dc_con k t -> k <= j -> dc_con j t).
Proof. mut; repeat split; eauto using le_n_S. Qed.

Lemma dt_S : forall t k, dt_tm k t -> dt_tm (S k) t.
Proof. intros; eapply dt_mono; eauto. Qed.
Lemma dc_S : forall t k, dc_tm k t -> dc_tm (S k) t.
Proof. intros; eapply dc_mono; eauto. Qed.
Lemma dtco_S : forall t k, dt_co k t -> dt_co (S k) t.
Proof. intros; eapply dt_mono; eauto. Qed.
Lemma dcco_S : forall t k, dc_co k t -> dc_co (S k) t.
Proof. intros; eapply dc_mono; eauto. Qed.

Lemma dt_open_id : (forall t k u, dt_tm k t -> open_tm_wrt_tm_rec k u t = t) /\
  (forall t k u, dt_co k t -> open_co_wrt_tm_rec k u t = t) /\
  (forall t k u, dt_brs k t -> open_brs_wrt_tm_rec k u t = t) /\
  (forall t k u, dt_con k t -> open_constraint_wrt_tm_rec k u t = t).
Proof. mut. Qed.

Lemma dc_open_id : (forall t k u, dc_tm k t -> open_tm_wrt_co_rec k u t = t) /\
  (forall t k u, dc_co k t -> open_co_wrt_co_rec k u t = t) /\
  (forall t k u, dc_brs k t -> open_brs_wrt_co_rec k u t = t) /\
  (forall t k u, dc_con k t -> open_constraint_wrt_co_rec k u t = t).
Proof. mut. Qed.

Lemma dt_open_inv : (forall t k u, dt_tm k (open_tm_wrt_tm_rec k u t) -> dt_tm (S k) t) /\
  (forall t k u, dt_co k (open_co_wrt_tm_rec k u t) -> dt_co (S k) t) /\
  (forall t k u, dt_brs k (open_brs_wrt_tm_rec k u t) -> dt_brs (S k) t) /\
  (forall t k u, dt_con k (open_constraint_wrt_tm_rec k u t) -> dt_con (S k) t).
Proof. mut. Qed.

Lemma dt_open_co_inv : (forall t k j u, dt_tm k (open_tm_wrt_co_rec j u t) -> dt_tm k t) /\
  (forall t k j u, dt_co k (open_co_wrt_co_rec j u t) -> dt_co k t) /\
  (forall t k j u, dt_brs k (open_brs_wrt_co_rec j u t) -> dt_brs k t) /\
  (forall t k j u, dt_con k (open_constraint_wrt_co_rec j u t) -> dt_con k t).
Proof. mut. Qed.

Lemma dc_open_co_inv : (forall t k u, dc_tm k (open_tm_wrt_co_rec k u t) -> dc_tm (S k) t) /\
  (forall t k u, dc_co k (open_co_wrt_co_rec k u t) -> dc_co (S k) t) /\
  (forall t k u, dc_brs k (open_brs_wrt_co_rec k u t) -> dc_brs (S k) t) /\
  (forall t k u, dc_con k (open_constraint_wrt_co_rec k u t) -> dc_con (S k) t).
Proof. mut. Qed.

Lemma dc_open_tm_inv : (forall t k j u, dc_tm k (open_tm_wrt_tm_rec j u t) -> dc_tm k t) /\
  (forall t k j u, dc_co k (open_co_wrt_tm_rec j u t) -> dc_co k t) /\
  (forall t k j u, dc_brs k (open_brs_wrt_tm_rec j u t) -> dc_brs k t) /\
  (forall t k j u, dc_con k (open_constraint_wrt_tm_rec j u t) -> dc_con k t).
Proof. mut. Qed.

Lemma dt_open : (forall t k u, dt_tm (S k) t -> dt_tm k u -> dt_tm k (open_tm_wrt_tm_rec k u t)) /\
  (forall t k u, dt_co (S k) t -> dt_tm k u -> dt_co k (open_co_wrt_tm_rec k u t)) /\
  (forall t k u, dt_brs (S k) t -> dt_tm k u -> dt_brs k (open_brs_wrt_tm_rec k u t)) /\
  (forall t k u, dt_con (S k) t -> dt_tm k u -> dt_con k (open_constraint_wrt_tm_rec k u t)).
Proof. mut; repeat split; eauto using dt_S. Qed.

Lemma dc_open_tm : (forall t k j u, dc_tm k t -> dc_tm k u -> dc_tm k (open_tm_wrt_tm_rec j u t)) /\
  (forall t k j u, dc_co k t -> dc_tm k u -> dc_co k (open_co_wrt_tm_rec j u t)) /\
  (forall t k j u, dc_brs k t -> dc_tm k u -> dc_brs k (open_brs_wrt_tm_rec j u t)) /\
  (forall t k j u, dc_con k t -> dc_tm k u -> dc_con k (open_constraint_wrt_tm_rec j u t)).
Proof. mut; repeat split; eauto using dc_S. Qed.

Lemma dt_open_co : (forall t k j u, dt_tm k t -> dt_co k u -> dt_tm k (open_tm_wrt_co_rec j u t)) /\
  (forall t k j u, dt_co k t -> dt_co k u -> dt_co k (open_co_wrt_co_rec j u t)) /\
  (forall t k j u, dt_brs k t -> dt_co k u -> dt_brs k (open_brs_wrt_co_rec j u t)) /\
  (forall t k j u, dt_con k t -> dt_co k u -> dt_con k (open_constraint_wrt_co_rec j u t)).
Proof. mut; repeat split; eauto using dtco_S. Qed.

Lemma dc_open_co : (forall t k u, dc_tm (S k) t -> dc_co k u -> dc_tm k (open_tm_wrt_co_rec k u t)) /\
  (forall t k u, dc_co (S k) t -> dc_co k u -> dc_co k (open_co_wrt_co_rec k u t)) /\
  (forall t k u, dc_brs (S k) t -> dc_co k u -> dc_brs k (open_brs_wrt_co_rec k u t)) /\
  (forall t k u, dc_con (S k) t -> dc_co k u -> dc_con k (open_constraint_wrt_co_rec k u t)).
Proof. mut; repeat split; eauto using dcco_S. Qed.

Lemma dt_subst : (forall t k u x, dt_tm k t -> dt_tm k u -> dt_tm k (tm_subst_tm_tm u x t)) /\
  (forall t k u x, dt_co k t -> dt_tm k u -> dt_co k (tm_subst_tm_co u x t)) /\
  (forall t k u x, dt_brs k t -> dt_tm k u -> dt_brs k (tm_subst_tm_brs u x t)) /\
  (forall t k u x, dt_con k t -> dt_tm k u -> dt_con k (tm_subst_tm_constraint u x t)).
Proof. mut; repeat split; eauto using dt_S. Qed.

Lemma dc_subst : (forall t k u x, dc_tm k t -> dc_tm k u -> dc_tm k (tm_subst_tm_tm u x t)) /\
  (forall t k u x, dc_co k t -> dc_tm k u -> dc_co k (tm_subst_tm_co u x t)) /\
  (forall t k u x, dc_brs k t -> dc_tm k u -> dc_brs k (tm_subst_tm_brs u x t)) /\
  (forall t k u x, dc_con k t -> dc_tm k u -> dc_con k (tm_subst_tm_constraint u x t)).
Proof. mut; repeat split; eauto using dc_S. Qed.

Lemma dt_close : (forall t k x, dt_tm k t -> dt_tm (S k) (cl_tm k x t)) /\
  (forall t k x, dt_co k t -> dt_co (S k) (cl_co k x t)) /\
  (forall t k x, dt_brs k t -> dt_brs (S k) (cl_brs k x t)) /\
  (forall t k x, dt_con k t -> dt_con (S k) (cl_con k x t)).
Proof. mut. Qed.

Lemma dc_close : (forall t k j x, dc_tm k t -> dc_tm k (cl_tm j x t)) /\
  (forall t k j x, dc_co k t -> dc_co k (cl_co j x t)) /\
  (forall t k j x, dc_brs k t -> dc_brs k (cl_brs j x t)) /\
  (forall t k j x, dc_con k t -> dc_con k (cl_con j x t)).
Proof. mut. Qed.

Lemma sz_open : (forall t k x, sz_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = sz_tm t) /\
  (forall t k x, sz_co (open_co_wrt_tm_rec k (a_Var_f x) t) = sz_co t) /\
  (forall t k x, sz_brs (open_brs_wrt_tm_rec k (a_Var_f x) t) = sz_brs t) /\
  (forall t k x, sz_con (open_constraint_wrt_tm_rec k (a_Var_f x) t) = sz_con t).
Proof. mut. Qed.

Lemma sz_open_co : (forall t k x, sz_tm (open_tm_wrt_co_rec k (g_Var_f x) t) = sz_tm t) /\
  (forall t k x, sz_co (open_co_wrt_co_rec k (g_Var_f x) t) = sz_co t) /\
  (forall t k x, sz_brs (open_brs_wrt_co_rec k (g_Var_f x) t) = sz_brs t) /\
  (forall t k x, sz_con (open_constraint_wrt_co_rec k (g_Var_f x) t) = sz_con t).
Proof. mut. Qed.

(* ---- B ---- *)

Scheme lc_tm_min := Minimality for lc_tm Sort Prop
  with lc_co_min := Minimality for lc_co Sort Prop
  with lc_brs_min := Minimality for lc_brs Sort Prop
  with lc_constraint_min := Minimality for lc_constraint Sort Prop.
Combined Scheme lc_mutind from lc_tm_min, lc_co_min, lc_brs_min, lc_constraint_min.

Lemma lc_deg : (forall t, lc_tm t -> dt_tm 0 t /\ dc_tm 0 t) /\
  (forall t, lc_co t -> dt_co 0 t /\ dc_co 0 t) /\
  (forall t, lc_brs t -> dt_brs 0 t /\ dc_brs 0 t) /\
  (forall t, lc_constraint t -> dt_con 0 t /\ dc_con 0 t).
Proof.
  apply lc_mutind; intros; simpl in *; dands;
  repeat match goal with H : _ |- _ => specialize (H Fix) end; dands;
  unfold open_tm_wrt_tm, open_co_wrt_tm, open_tm_wrt_co, open_co_wrt_co in *;
  repeat split; eauto using (proj1 dt_open_inv), (proj1 dc_open_tm_inv),
     (proj1 dt_open_co_inv), (proj1 dc_open_co_inv),
     (proj1 (proj2 dt_open_inv)), (proj1 (proj2 dc_open_tm_inv)),
     (proj1 (proj2 dt_open_co_inv)), (proj1 (proj2 dc_open_co_inv)).
Qed.

Lemma deg_lc_aux : forall n, (forall t, sz_tm t < n -> dt_tm 0 t -> dc_tm 0 t -> lc_tm t) /\
  (forall t, sz_co t < n -> dt_co 0 t -> dc_co 0 t -> lc_co t) /\
  (forall t, sz_brs t < n -> dt_brs 0 t -> dc_brs 0 t -> lc_brs t) /\
  (forall t, sz_con t < n -> dt_con 0 t -> dc_con 0 t -> lc_constraint t).
Proof.
  induction n.
  - repeat split; intros; lia.
  - destruct IHn as (IH1 & IH2 & IH3 & IH4).
    repeat split; intros t Hs Ht Hc; destruct t; simpl in *; dands; try lia;
    constructor; intros;
    unfold open_tm_wrt_tm, open_co_wrt_tm, open_tm_wrt_co, open_co_wrt_co;
    first [ apply IH1 | apply IH2 | apply IH3 | apply IH4 ];
    try rewrite (proj1 sz_open); try rewrite (proj1 (proj2 sz_open));
    try rewrite (proj1 sz_open_co); try rewrite (proj1 (proj2 sz_open_co)); try lia;
    first [ apply (proj1 dt_open) | apply (proj1 (proj2 dt_open)) | apply (proj1 dc_open_tm)
      | apply (proj1 (proj2 dc_open_tm)) | apply (proj1 dt_open_co) | apply (proj1 (proj2 dt_open_co))
      | apply (proj1 dc_open_co) | apply (proj1 (proj2 dc_open_co)) | idtac ]; simpl; auto.
Qed.

Lemma deg_lc : forall t, dt_tm 0 t -> dc_tm 0 t -> lc_tm t.
Proof. intros; eapply deg_lc_aux; eauto. Qed.
Lemma deg_lc_co : forall t, dt_co 0 t -> dc_co 0 t -> lc_co t.
Proof. intros; eapply deg_lc_aux; eauto. Qed.
Lemma deg_lc_con : forall t, dt_con 0 t -> dc_con 0 t -> lc_constraint t.
Proof. intros; eapply deg_lc_aux; eauto. Qed.
Lemma lc_dt : forall t, lc_tm t -> dt_tm 0 t.
Proof. apply lc_deg. Qed.
Lemma lc_dc : forall t, lc_tm t -> dc_tm 0 t.
Proof. apply lc_deg. Qed.
Lemma lc_iff : forall t, lc_tm t <-> dt_tm 0 t /\ dc_tm 0 t.
Proof. split; [apply lc_deg | intros []; apply deg_lc; auto]. Qed.

(* ---- C ---- *)

Lemma dt0_open_id : forall u k v, dt_tm 0 u -> open_tm_wrt_tm_rec k v u = u.
Proof. intros; apply dt_open_id; eapply dt_mono; eauto; lia. Qed.
Lemma dc0_open_id : forall u k v, dc_tm 0 u -> open_tm_wrt_co_rec k v u = u.
Proof. intros; apply dc_open_id; eapply dc_mono; eauto; lia. Qed.

Ltac mutx := apply tm_mutind; intros; simpl in *; dands; try destruct_notin; case_ifs;
  try solve [repeat split; f_equal; eauto using dt0_open_id, dc0_open_id; lia | symmetry; eauto using dt0_open_id, dc0_open_id | exfalso; lia | lia | auto | fsetdec].

Lemma subst_fresh : (forall t u x, x `notin` fv_tm_tm_tm t -> tm_subst_tm_tm u x t = t) /\
  (forall t u x, x `notin` fv_tm_tm_co t -> tm_subst_tm_co u x t = t) /\
  (forall t u x, x `notin` fv_tm_tm_brs t -> tm_subst_tm_brs u x t = t) /\
  (forall t u x, x `notin` fv_tm_tm_constraint t -> tm_subst_tm_constraint u x t = t).
Proof. mutx. Qed.

Lemma subst_open_rec : (forall t u x k v, dt_tm 0 u -> tm_subst_tm_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_tm u x t)) /\
  (forall t u x k v, dt_tm 0 u -> tm_subst_tm_co u x (open_co_wrt_tm_rec k v t) = open_co_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_co u x t)) /\
  (forall t u x k v, dt_tm 0 u -> tm_subst_tm_brs u x (open_brs_wrt_tm_rec k v t) = open_brs_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_brs u x t)) /\
  (forall t u x k v, dt_tm 0 u -> tm_subst_tm_constraint u x (open_constraint_wrt_tm_rec k v t) = open_constraint_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_constraint u x t)).
Proof. mutx. Qed.

Lemma subst_open_co_rec : (forall t u x k v, dc_tm 0 u -> tm_subst_tm_tm u x (open_tm_wrt_co_rec k v t) = open_tm_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_tm u x t)) /\
  (forall t u x k v, dc_tm 0 u -> tm_subst_tm_co u x (open_co_wrt_co_rec k v t) = open_co_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_co u x t)) /\
  (forall t u x k v, dc_tm 0 u -> tm_subst_tm_brs u x (open_brs_wrt_co_rec k v t) = open_brs_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_brs u x t)) /\
  (forall t u x k v, dc_tm 0 u -> tm_subst_tm_constraint u x (open_constraint_wrt_co_rec k v t) = open_constraint_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_constraint u x t)).
Proof. mutx. Qed.

Lemma subst_intro_rec : (forall t u x k, x `notin` fv_tm_tm_tm t -> open_tm_wrt_tm_rec k u t = tm_subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t)) /\
  (forall t u x k, x `notin` fv_tm_tm_co t -> open_co_wrt_tm_rec k u t = tm_subst_tm_co u x (open_co_wrt_tm_rec k (a_Var_f x) t)) /\
  (forall t u x k, x `notin` fv_tm_tm_brs t -> open_brs_wrt_tm_rec k u t = tm_subst_tm_brs u x (open_brs_wrt_tm_rec k (a_Var_f x) t)) /\
  (forall t u x k, x `notin` fv_tm_tm_constraint t -> open_constraint_wrt_tm_rec k u t = tm_subst_tm_constraint u x (open_constraint_wrt_tm_rec k (a_Var_f x) t)).
Proof. mutx. Qed.

Ltac inst2 a b := repeat match goal with H : forall _ _, _ [<=] _ |- _ =>
   pose proof (H a b); pose proof (H (S a) b); clear H end.

Lemma fv_open_upper : (forall t k u, fv_tm_tm_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_tm t) /\
  (forall t k u, fv_tm_tm_co (open_co_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_co t) /\
  (forall t k u, fv_tm_tm_brs (open_brs_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_brs t) /\
  (forall t k u, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_constraint t).
Proof. apply tm_mutind; intros; simpl; inst2 k u; case_ifs; fsetdec. Qed.

Lemma fv_open_lower : (forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k u t)) /\
  (forall t k u, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_tm_rec k u t)) /\
  (forall t k u, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k u t)) /\
  (forall t k u, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t)).
Proof. apply tm_mutind; intros; simpl; inst2 k u; case_ifs; fsetdec. Qed.

Lemma fv_open_co_upper : (forall t k u, fv_tm_tm_tm (open_tm_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_tm t) /\
  (forall t k u, fv_tm_tm_co (open_co_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_co t) /\
  (forall t k u, fv_tm_tm_brs (open_brs_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_brs t) /\
  (forall t k u, fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_constraint t).
Proof. apply tm_mutind; intros; simpl; inst2 k u; case_ifs; fsetdec. Qed.

Lemma fv_open_co_lower : (forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k u t)) /\
  (forall t k u, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_co_rec k u t)) /\
  (forall t k u, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k u t)) /\
  (forall t k u, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t)).
Proof. apply tm_mutind; intros; simpl; inst2 k u; case_ifs; fsetdec. Qed.

Lemma fv_subst_upper : (forall t u x, fv_tm_tm_tm (tm_subst_tm_tm u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_tm t)) /\
  (forall t u x, fv_tm_tm_co (tm_subst_tm_co u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_co t)) /\
  (forall t u x, fv_tm_tm_brs (tm_subst_tm_brs u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_brs t)) /\
  (forall t u x, fv_tm_tm_constraint (tm_subst_tm_constraint u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_constraint t)).
Proof. apply tm_mutind; intros; simpl; inst2 u x;
  repeat match goal with H : forall _ _, _ [<=] _ |- _ => specialize (H u x) end; case_ifs; fsetdec. Qed.

Lemma fv_close : (forall t k x, x `notin` fv_tm_tm_tm (cl_tm k x t)) /\
  (forall t k x, x `notin` fv_tm_tm_co (cl_co k x t)) /\
  (forall t k x, x `notin` fv_tm_tm_brs (cl_brs k x t)) /\
  (forall t k x, x `notin` fv_tm_tm_constraint (cl_con k x t)).
Proof. apply tm_mutind; intros; simpl; case_ifs; auto. Qed.

Lemma open_close : (forall t k x, dt_tm k t -> open_tm_wrt_tm_rec k (a_Var_f x) (cl_tm k x t) = t) /\
  (forall t k x, dt_co k t -> open_co_wrt_tm_rec k (a_Var_f x) (cl_co k x t) = t) /\
  (forall t k x, dt_brs k t -> open_brs_wrt_tm_rec k (a_Var_f x) (cl_brs k x t) = t) /\
  (forall t k x, dt_con k t -> open_constraint_wrt_tm_rec k (a_Var_f x) (cl_con k x t) = t).
Proof. mutx. Qed.

(* ---- D ---- *)

Lemma co_open_co_triv : forall g k c, open_co_wrt_co_rec k (g_Var_f c) g = g_Triv -> g = g_Triv.
Proof. destruct g; simpl; intros; case_ifs; try discriminate; auto. Qed.
Lemma co_open_tm_triv : forall g k u, open_co_wrt_tm_rec k u g = g_Triv -> g = g_Triv.
Proof. destruct g; simpl; intros; try discriminate; auto. Qed.
Lemma co_subst_triv : forall g u x, tm_subst_tm_co u x g = g_Triv -> g = g_Triv.
Proof. destruct g; simpl; intros; try discriminate; auto. Qed.

Ltac mutc := apply tm_mutind; intros; simpl in *; dands; case_ifs; subst; simpl in *;
  try solve [repeat split; f_equal; eauto using co_open_co_triv, co_open_tm_triv, co_subst_triv].

Lemma cf_open_co_id : (forall t k g, cf_tm t -> open_tm_wrt_co_rec k g t = t) /\ (forall t:co, True) /\
  (forall t k g, cf_brs t -> open_brs_wrt_co_rec k g t = t) /\
  (forall t k g, cf_con t -> open_constraint_wrt_co_rec k g t = t).
Proof. mutc. Qed.

Lemma cf_open_co_inv : (forall t k c, cf_tm (open_tm_wrt_co_rec k (g_Var_f c) t) -> cf_tm t) /\ (forall t:co, True) /\
  (forall t k c, cf_brs (open_brs_wrt_co_rec k (g_Var_f c) t) -> cf_brs t) /\
  (forall t k c, cf_con (open_constraint_wrt_co_rec k (g_Var_f c) t) -> cf_con t).
Proof. mutc. Qed.

Lemma cf_open : (forall t k u, cf_tm t -> cf_tm u -> cf_tm (open_tm_wrt_tm_rec k u t)) /\ (forall t:co, True) /\
  (forall t k u, cf_brs t -> cf_tm u -> cf_brs (open_brs_wrt_tm_rec k u t)) /\
  (forall t k u, cf_con t -> cf_tm u -> cf_con (open_constraint_wrt_tm_rec k u t)).
Proof. mutc. Qed.

Lemma cf_open_inv : (forall t k u, cf_tm (open_tm_wrt_tm_rec k u t) -> cf_tm t) /\ (forall t:co, True) /\
  (forall t k u, cf_brs (open_brs_wrt_tm_rec k u t) -> cf_brs t) /\
  (forall t k u, cf_con (open_constraint_wrt_tm_rec k u t) -> cf_con t).
Proof. mutc. Qed.

Lemma cf_subst : (forall t u x, cf_tm t -> cf_tm u -> cf_tm (tm_subst_tm_tm u x t)) /\ (forall t:co, True) /\
  (forall t u x, cf_brs t -> cf_tm u -> cf_brs (tm_subst_tm_brs u x t)) /\
  (forall t u x, cf_con t -> cf_tm u -> cf_con (tm_subst_tm_constraint u x t)).
Proof. mutc. Qed.

Lemma cf_close : (forall t k x, cf_tm t -> cf_tm (cl_tm k x t)) /\ (forall t:co, True) /\
  (forall t k x, cf_brs t -> cf_brs (cl_brs k x t)) /\
  (forall t k x, cf_con t -> cf_con (cl_con k x t)).
Proof. mutc. Qed.

(* ---- E ---- *)

(* top-level versions *)
Lemma lc_subst : forall t u x, lc_tm t -> lc_tm u -> lc_tm (tm_subst_tm_tm u x t).
Proof. intros. rewrite lc_iff in *. dands. split; [apply dt_subst | apply dc_subst]; auto. Qed.

Lemma lc_open_var_body : forall b x u, lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm u -> lc_tm (open_tm_wrt_tm b u).
Proof. unfold open_tm_wrt_tm; intros. rewrite lc_iff in *. dands. split.
  - apply dt_open; auto. eapply dt_open_inv; eauto.
  - apply dc_open_tm; auto. eapply dc_open_tm_inv; eauto. Qed.

Lemma lc_body_forall : forall b x, lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> forall y, lc_tm (open_tm_wrt_tm b (a_Var_f y)).
Proof. intros. eapply lc_open_var_body; eauto. constructor. Qed.

Lemma subst_intro : forall t u x, x `notin` fv_tm_tm_tm t ->
  open_tm_wrt_tm t u = tm_subst_tm_tm u x (open_tm_wrt_tm t (a_Var_f x)).
Proof. intros. apply subst_intro_rec. auto. Qed.

Lemma subst_open : forall t u x v, lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_tm t v) = open_tm_wrt_tm (tm_subst_tm_tm u x t) (tm_subst_tm_tm u x v).
Proof. intros. apply subst_open_rec. apply lc_dt; auto. Qed.

Lemma subst_open_var : forall t u x y, x <> y -> lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (tm_subst_tm_tm u x t) (a_Var_f y).
Proof. intros. rewrite subst_open; auto. simpl. destruct (y == x); subst; tauto. Qed.

Lemma subst_tm_fresh : forall t u x, x `notin` fv_tm_tm_tm t -> tm_subst_tm_tm u x t = t.
Proof. intros. apply subst_fresh; auto. Qed.

Lemma subst_rename : forall t x y, x `notin` fv_tm_tm_tm t ->
  tm_subst_tm_tm (a_Var_f y) x (open_tm_wrt_tm t (a_Var_f x)) = open_tm_wrt_tm t (a_Var_f y).
Proof. intros. rewrite <- subst_intro; auto. Qed.

Definition close_tm x t := cl_tm 0 x t.

Lemma open_close_tm : forall t x, lc_tm t -> open_tm_wrt_tm (close_tm x t) (a_Var_f x) = t.
Proof. intros. apply open_close. apply lc_dt; auto. Qed.

Lemma fv_close_tm : forall t x, x `notin` fv_tm_tm_tm (close_tm x t).
Proof. intros. apply fv_close. Qed.

Lemma open_close_subst : forall t x y, lc_tm t ->
  open_tm_wrt_tm (close_tm x t) (a_Var_f y) = tm_subst_tm_tm (a_Var_f y) x t.
Proof. intros. rewrite (subst_intro _ _ x). rewrite open_close_tm; auto. apply fv_close_tm. Qed.

Lemma fv_open_up : forall t u, fv_tm_tm_tm (open_tm_wrt_tm t u) [<=] fv_tm_tm_tm u \u fv_tm_tm_tm t.
Proof. intros. apply fv_open_upper. Qed.
Lemma fv_open_low : forall t u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm t u).
Proof. intros. apply fv_open_lower. Qed.
Lemma fv_subst_up : forall t u x, fv_tm_tm_tm (tm_subst_tm_tm u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_tm t).
Proof. intros. apply fv_subst_upper. Qed.

Lemma notin_open_var : forall t x y, x `notin` fv_tm_tm_tm t -> x <> y -> x `notin` fv_tm_tm_tm (open_tm_wrt_tm t (a_Var_f y)).
Proof. intros. pose proof (fv_open_up t (a_Var_f y)). simpl in *. fsetdec. Qed.

Lemma notin_subst : forall t u x y, y `notin` fv_tm_tm_tm t -> y `notin` fv_tm_tm_tm u -> y `notin` fv_tm_tm_tm (tm_subst_tm_tm u x t).
Proof. intros. pose proof (fv_subst_up t u x). fsetdec. Qed.

Lemma notin_subst_self : forall t u x, x `notin` fv_tm_tm_tm u -> x `notin` fv_tm_tm_tm (tm_subst_tm_tm u x t).
Proof. intros. pose proof (fv_subst_up t u x). fsetdec. Qed.

Lemma cf_open_co_eq : forall t g, cf_tm t -> open_tm_wrt_co t g = t.
Proof. intros. apply cf_open_co_id; auto. Qed.

Lemma cf_open_co_var : forall t c, cf_tm (open_tm_wrt_co t (g_Var_f c)) -> cf_tm t.
Proof. intros. eapply cf_open_co_inv; eauto. Qed.

Lemma cf_open_tm : forall t u, cf_tm t -> cf_tm u -> cf_tm (open_tm_wrt_tm t u).
Proof. intros. apply cf_open; auto. Qed.

Lemma cf_open_tm_inv : forall t u, cf_tm (open_tm_wrt_tm t u) -> cf_tm t.
Proof. intros. eapply cf_open_inv; eauto. Qed.

Lemma cf_subst_tm : forall t u x, cf_tm t -> cf_tm u -> cf_tm (tm_subst_tm_tm u x t).
Proof. intros. apply cf_subst; auto. Qed.

Lemma cf_close_tm : forall t x, cf_tm t -> cf_tm (close_tm x t).
Proof. intros. apply cf_close; auto. Qed.

(* lc and co-opening for cofree terms *)
Lemma lc_open_co_cf : forall t g, cf_tm t -> lc_tm (open_tm_wrt_co t g) <-> lc_tm t.
Proof. intros. rewrite cf_open_co_eq; tauto. Qed.

Ltac gather_atoms ::=
  let A1 := gather_atoms_with (fun x : vars => x) in
  let B1 := gather_atoms_with (fun x : var => {{ x }}) in
  let C1 := gather_atoms_with (fun x : tm => fv_tm_tm_tm x) in
  let D1 := gather_atoms_with (fun x : role_context => dom x) in
  let E1 := gather_atoms_with (fun x : context => dom x) in
  constr:(A1 \u B1 \u C1 \u D1 \u E1).

(* ---- F ---- *)

(* ------------------------------------------------------------------ *)
(* Facts about the concrete signature                                  *)
(* ------------------------------------------------------------------ *)

Lemma top_Cs : forall F A Rs, binds F (Cs A Rs) toplevel -> False.
Proof. intros. unfold toplevel in H. inversion H as [H'|H']; inversion H'. Qed.

Lemma top_Ax : forall F p b A R1 Rs, binds F (Ax p b A R1 Rs) toplevel ->
  F = Fix /\ p = FixPat /\ b = FixDef /\ A = FixTy /\ R1 = Nom /\ Rs = [Nom].
Proof. intros. unfold toplevel in H. inversion H as [H'|H']; inversion H'; subst; auto 10. Qed.

Lemma SatApp_false : forall F Apps, SatApp F Apps -> False.
Proof. intros. inversion H; subst.
  - eapply top_Cs; eauto.
  - apply top_Ax in H0. dands; subst. apply H1. apply Refl. Qed.

Lemma AppsPath_false : forall a F Apps, AppsPath Nom a F Apps -> False.
Proof. intros. induction H; auto.
  - eapply top_Cs; eauto.
  - apply top_Ax in H. dands; subst. apply H0. apply NomBot. Qed.

Definition fixrhs (u : tm) : tm :=
  a_App u (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) u).

Lemma Rename_fix : forall p' b' D D', Rename FixPat FixDef p' b' D D' ->
  exists y, p' = a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Role Nom) (a_Var_f y) /\
            b' = a_App (a_Var_f y) (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) (a_Var_f y)).
Proof.
  intros. unfold FixPat in H. inversion H; subst.
  inversion H8; subst. inversion H1; subst.
  exists y. split; auto. unfold FixDef. simpl.
  case_ifs; try congruence; auto.
Qed.

Lemma MatchSubst_fix : forall p' b' D D' t a2, Rename FixPat FixDef p' b' D D' ->
  MatchSubst t p' b' a2 ->
  exists t1 u, t = a_App (a_App (a_Fam Fix) (Rho Irrel) t1) (Role Nom) u /\ lc_tm t1 /\ lc_tm u /\ a2 = fixrhs u.
Proof.
  intros. apply Rename_fix in H. destruct H as [y [? ?]]; subst.
  inversion H0; subst.
  match goal with H : MatchSubst _ (a_App _ _ _) _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : MatchSubst _ (a_Fam _) _ _ |- _ => inversion H; subst; clear H end.
  eexists _, _. repeat split; auto. simpl. case_ifs; try congruence; auto.
Qed.

Lemma Rename_fix_ex : forall D, exists p' b' D', Rename FixPat FixDef p' b' D D' /\
   forall t1 u, lc_tm t1 -> lc_tm u -> MatchSubst (a_App (a_App (a_Fam Fix) (Rho Irrel) t1) (Role Nom) u) p' b' (fixrhs u).
Proof.
  intros. pick fresh y for D.
  exists (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Role Nom) (a_Var_f y)).
  exists (a_App (a_Var_f y) (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) (a_Var_f y))).
  exists (singleton y \u empty). split.
  - unfold FixPat. 
    match goal with |- Rename _ _ _ ?b _ _ => replace b with (tm_subst_tm_tm (a_Var_f y) FixVar2 FixDef) end.
    + apply Rename_AppRel. apply Rename_AppIrrel. apply Rename_Base. unfold FixDef. repeat constructor. fsetdec.
    + unfold FixDef. simpl. case_ifs; try congruence; auto.
  - intros.
    match goal with |- MatchSubst _ _ _ ?b => replace b with (tm_subst_tm_tm u y
       (a_App (a_Var_f y) (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) (a_Var_f y)))) end.
    + apply MatchSubst_AppRelR; auto. apply MatchSubst_AppIrrel; auto. apply MatchSubst_Const.
      repeat constructor.
    + simpl. case_ifs; try congruence; auto.
Qed.

Lemma lc_fixrhs : forall u, lc_tm u -> lc_tm (fixrhs u).
Proof. intros. unfold fixrhs. repeat constructor; auto. Qed.

Lemma Beta_fix : forall t1 u R, lc_tm t1 -> lc_tm u ->
  Beta (a_App (a_App (a_Fam Fix) (Rho Irrel) t1) (Role Nom) u) (fixrhs u) R.
Proof.
  intros. destruct (Rename_fix_ex (fv_tm_tm_tm (a_App (a_App (a_Fam Fix) (Rho Irrel) t1) (Role Nom) u) \u fv_tm_tm_tm FixPat))
    as (p' & b' & D' & HR & HM).
  eapply Beta_Axiom; eauto. unfold toplevel. simpl. auto. apply NomBot.
Qed.

Lemma Beta_inv : forall a b R, Beta a b R ->
  (exists rho v c, a = a_App (a_UAbs rho v) (Rho rho) c /\ b = open_tm_wrt_tm v c /\ lc_tm c /\ Value R (a_UAbs rho v)) \/
  (exists a', a = a_CApp (a_UCAbs a') g_Triv /\ b = open_tm_wrt_co a' g_Triv /\ lc_tm (a_UCAbs a')) \/
  (exists t1 u, a = a_App (a_App (a_Fam Fix) (Rho Irrel) t1) (Role Nom) u /\ lc_tm t1 /\ lc_tm u /\ b = fixrhs u) \/
  (exists a0 F Apps b1 b2, a = a_Pattern Nom a0 F Apps b1 b2).
Proof.
  intros. inversion H; subst.
  - left. eauto 10.
  - right; left. eauto.
  - apply top_Ax in H0. dands; subst. right; right; left. eapply MatchSubst_fix; eauto.
  - right; right; right. do 5 eexists; eauto.
  - right; right; right. do 5 eexists; eauto.
Qed.

(* paths *)
Fixpoint has_fix (t : tm) : Prop :=
  match t with
  | a_App a nu b => (nu = Role Nom /\ exists t1, a = a_App (a_Fam Fix) (Rho Irrel) t1) \/ has_fix a
  | a_CApp a g => has_fix a
  | _ => False
  end.

Lemma subtm_has_fix : forall a, subtm_pattern_agree a FixPat -> has_fix a.
Proof.
  intros. remember FixPat as p. induction H; simpl; auto. subst.
  unfold FixPat in H. inversion H; subst. left. split; auto.
  match goal with H : tm_pattern_agree _ (a_App _ _ _) |- _ => inversion H; subst end.
  match goal with H : tm_pattern_agree _ (a_Fam _) |- _ => inversion H; subst end. eauto.
Qed.

Lemma has_fix_subtm : forall a F, ValuePath a F -> has_fix a -> subtm_pattern_agree a FixPat.
Proof.
  intros a F H. induction H; simpl; intros; try tauto.
  - destruct H1 as [[? [t1 ?]]|?]; subst.
    + apply subtm_pattern_agree_Base. unfold FixPat. constructor; auto.
      inversion H0; subst. constructor; auto. constructor.
    + apply subtm_pattern_agree_App; auto.
  - apply subtm_pattern_agree_CAppp; auto.
Qed.

Lemma CasePath_iff : forall R a F, CasePath R a F <-> (F = Fix /\ ValuePath a F /\ ~ has_fix a).
Proof.
  split; intros.
  - inversion H; subst.
    + exfalso; eapply top_Cs; eauto.
    + apply top_Ax in H1; dands; subst. exfalso. apply H2. apply NomBot.
    + pose proof H1. apply top_Ax in H1; dands; subst. repeat split; auto.
      intro. apply H2. eapply has_fix_subtm; eauto.
  - dands; subst. eapply CasePath_UnMatch; eauto. unfold toplevel; simpl; auto.
    intro HH. match goal with H : ~ has_fix _ |- _ => apply H end. apply subtm_has_fix; auto.
Qed.

Lemma ValuePath_Fix : forall a F, ValuePath a F -> F = Fix.
Proof. intros. induction H; auto. eapply top_Cs in H; tauto. apply top_Ax in H; tauto. Qed.

Lemma ValuePath_lc : forall a F, ValuePath a F -> lc_tm a.
Proof. intros. induction H; repeat constructor; auto. Qed.

Inductive same_spine : tm -> tm -> Prop :=
 | ss_Fam : forall F, same_spine (a_Fam F) (a_Fam F)
 | ss_App : forall a a' nu b b', same_spine a a' -> same_spine (a_App a nu b) (a_App a' nu b')
 | ss_CApp : forall a a' g g', same_spine a a' -> same_spine (a_CApp a g) (a_CApp a' g').

Lemma same_spine_has_fix : forall a a', same_spine a a' -> has_fix a -> has_fix a'.
Proof.
  intros a a' H; induction H; simpl; intros; auto.
  destruct H0 as [[? [t1 ?]]|?]; subst; auto.
  left. inversion H; subst. inversion H4; subst. eauto.
Qed.

Lemma same_spine_sym : forall a a', same_spine a a' -> same_spine a' a.
Proof. intros; induction H; constructor; auto. Qed.

Lemma ValuePath_not_fix_no_red : forall a F, ValuePath a F -> ~ has_fix a -> forall a' R, reduction_in_one a a' R -> False.
Proof.
  intros a F H. induction H; intros Hf a0 R0 Hr; inversion Hr; subst;
  try (match goal with Hb : Beta _ _ _ |- _ => apply Beta_inv in Hb;
     destruct Hb as [(?&?&?&?&?&?&?)|[(?&?&?)|[(?&?&?&?&?&?)|(?&?&?&?&?&?)]]] end); try discriminate.
  all: try match goal with Heq : a_App _ _ _ = a_App _ _ _ |- _ => inversion Heq; subst end.
  all: try match goal with Heq : a_CApp _ _ = a_CApp _ _ |- _ => inversion Heq; subst end.
  all: try match goal with Hv : ValuePath (a_UAbs _ _) _ |- _ => inversion Hv end.
  all: try match goal with Hv : ValuePath (a_UCAbs _) _ |- _ => inversion Hv end.
  all: try (apply Hf; simpl; eauto; fail).
  all: eapply IHValuePath; eauto; intro; apply Hf; simpl; auto.
Qed.

Lemma RolePath_inv : forall b Rs, RolePath b Rs -> ValuePath b Fix /\ (Rs = nil \/ (Rs = [Nom] /\ ~ has_fix b)).
Proof.
  intros. induction H.
  - exfalso; eapply top_Cs; eauto.
  - apply top_Ax in H; dands; subst. split. econstructor 2. unfold toplevel; simpl; eauto.
    right; simpl; auto.
  - destruct IHRolePath as [? [?|[? ?]]]; try discriminate. inversion H2; subst.
    split. constructor; auto. auto.
  - destruct IHRolePath as [? [?|[? ?]]]; try discriminate. inversion H2; subst.
    split. constructor; auto. auto.
  - destruct IHRolePath as [? [?|[? ?]]]; subst. split. constructor; auto. constructor. auto.
    split. constructor; auto. constructor. right; split; auto. simpl. intros [[? ?]|?]. discriminate. auto.
  - destruct IHRolePath as [? [?|[? ?]]]; subst; (split; [constructor; auto|]); auto.
Qed.

(* ---- G ---- *)

Lemma subst_open_co : forall t u x g, lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_co t g) = open_tm_wrt_co (tm_subst_tm_tm u x t) (tm_subst_tm_co u x g).
Proof. intros. apply subst_open_co_rec. apply lc_dc; auto. Qed.

Lemma subrole_iff : forall R1 R2, SubRole R1 R2 <-> (R1 = Nom \/ R2 = Rep).
Proof.
  split; intros.
  - induction H; auto. destruct R; auto. intuition; subst; auto; discriminate.
  - destruct H; subst. apply NomBot. apply RepTop.
Qed.

Lemma subrole_nom : forall R, SubRole Nom R.
Proof. apply NomBot. Qed.
Lemma subrole_refl : forall R, SubRole R R.
Proof. apply Refl. Qed.
Lemma subrole_trans : forall R1 R2 R3, SubRole R1 R2 -> SubRole R2 R3 -> SubRole R1 R3.
Proof. intros. eapply Trans; eauto. Qed.
#[global] Hint Resolve subrole_nom subrole_refl : core.

Lemma param_mono : forall R R1 R2, SubRole R1 R2 -> SubRole (param R R1) (param R R2).
Proof. intros. rewrite subrole_iff in *. destruct R, R1, R2; simpl; intuition; try discriminate. Qed.

Lemma app_role_mono : forall nu R1 R2, SubRole R1 R2 -> SubRole (app_role nu R1) (app_role nu R2).
Proof. intros. destruct nu; simpl; auto. apply param_mono; auto. Qed.

Lemma app_role_nom : forall nu, app_role nu Nom = Nom.
Proof. destruct nu; simpl; auto. destruct R; auto. Qed.

Lemma roleing_uniq : forall W t R, roleing W t R -> uniq W.
Proof. intros. induction H; auto. pick fresh x. specialize (H0 x ltac:(auto)). inversion H0; auto. pick fresh c. eauto. Qed.

Lemma roleing_cf : forall W t R, roleing W t R -> cf_tm t.
Proof.
  intros. induction H; simpl; repeat split; auto;
  pick fresh x; first [ eapply cf_open_tm_inv; eapply H1 with (x := x) | eapply cf_open_tm_inv; eapply H0 with (x := x)
    | eapply cf_open_co_var; eapply H3 with (c := x) | eapply cf_open_co_var; eapply H0 with (c := x) ]; auto.
Qed.

Lemma roleing_lc : forall W t R, roleing W t R -> lc_tm t.
Proof.
  intros. induction H; try solve [constructor; auto; constructor].
  - constructor. pick fresh x. eapply lc_body_forall; eauto.
  - constructor; auto. pick fresh x. eapply lc_body_forall; eauto.
  - assert (cf_tm B). { pick fresh c. eapply cf_open_co_var. eapply roleing_cf. eauto. }
    constructor. constructor; auto. intros c0. rewrite cf_open_co_eq; auto.
    pick fresh c. specialize (H3 c ltac:(auto)). rewrite cf_open_co_eq in H3; auto.
  - assert (cf_tm b). { pick fresh c. eapply cf_open_co_var. eapply roleing_cf. eauto. }
    constructor. intros c0. rewrite cf_open_co_eq; auto.
    pick fresh c. specialize (H0 c ltac:(auto)). rewrite cf_open_co_eq in H0; auto.
Qed.

Lemma roleing_weaken : forall W0 t R, roleing W0 t R -> forall W1 W2 W, W0 = W1 ++ W ->
  uniq (W1 ++ W2 ++ W) -> roleing (W1 ++ W2 ++ W) t R.
Proof.
  intros W0 t R H. induction H; intros; subst.
  all: try match goal with |- roleing _ (a_UAbs _ _) _ => fail 1 | |- roleing _ (a_Pi _ _ _) _ => fail 1
         | _ => solve [econstructor; eauto using binds_weaken] end.
  all: match goal with |- roleing (?A ++ ?B ++ ?C) _ _ =>
    first [eapply role_a_Abs with (L := L \u dom (A ++ B ++ C)) | eapply role_a_Pi with (L := L \u dom (A ++ B ++ C)); [eauto|]];
    intros x Hx; rewrite_env ((x ~ Nom ++ A) ++ B ++ C);
    match goal with IH : forall y, y `notin` _ -> forall _ _ _, _ -> _ -> roleing _ (open_tm_wrt_tm _ (a_Var_f y)) _ |- _ =>
      eapply IH; [auto | simpl_env; reflexivity | simpl_env; solve_uniq] end end.
Qed.

Lemma roleing_weaken_front : forall W t R W1, roleing W t R -> uniq (W1 ++ W) -> roleing (W1 ++ W) t R.
Proof. intros. eapply (roleing_weaken _ _ _ H nil W1 W); simpl; auto. Qed.

Lemma roleing_sub : forall W t R1, roleing W t R1 -> forall R2, SubRole R1 R2 -> roleing W t R2.
Proof.
  intros W t R1 H. induction H; intros; try solve [econstructor; eauto using app_role_mono, param_mono].
  - econstructor; eauto. eapply Trans; eauto.
Qed.

Lemma roleing_subst : forall W0 t R, roleing W0 t R -> forall W1 W x u, W0 = W1 ++ x ~ Nom ++ W ->
  roleing W u Nom -> roleing (W1 ++ W) (tm_subst_tm_tm u x t) R.
Proof.
  intros W0 t R H. assert (Hu0 : uniq W0) by (eapply roleing_uniq; eauto).
  induction H; intros W1' W' x' u' Heq Hu; subst; simpl;
    try solve [econstructor; eauto using uniq_remove_mid].
  - case_ifs.
    + apply binds_mid_eq in H0; auto. subst. eapply roleing_sub; [|apply NomBot].
      apply roleing_weaken_front; auto. solve_uniq.
    + econstructor; [solve_uniq | eapply binds_remove_mid with (y := x') (b := Nom); eauto | eauto].
  - assert (lc_tm u') by (eapply roleing_lc; eauto).
    eapply role_a_Abs with (L := L \u singleton x' \u dom (W1' ++ W')). intros.
    rewrite <- subst_open_var; auto. rewrite_env ((x ~ Nom ++ W1') ++ W').
    eapply H0; [auto | solve_uniq | simpl_env; reflexivity | auto].
  - assert (lc_tm u') by (eapply roleing_lc; eauto).
    eapply role_a_Pi with (L := L \u singleton x' \u dom (W1' ++ W')); eauto. intros.
    rewrite <- subst_open_var; auto. rewrite_env ((x ~ Nom ++ W1') ++ W').
    eapply H1; [auto | solve_uniq | simpl_env; reflexivity | auto].
  - assert (lc_tm u') by (eapply roleing_lc; eauto).
    eapply role_a_CPi with (L := L); eauto. intros.
    replace (g_Var_f c) with (tm_subst_tm_co u' x' (g_Var_f c)) by auto.
    rewrite <- subst_open_co; auto.
  - assert (lc_tm u') by (eapply roleing_lc; eauto).
    eapply role_a_CAbs with (L := L); eauto. intros.
    replace (g_Var_f c) with (tm_subst_tm_co u' x' (g_Var_f c)) by auto.
    rewrite <- subst_open_co; auto.
Qed.

(* ---- H ---- *)

Lemma binds_Fix : binds Fix (Ax FixPat FixDef FixTy Nom [Nom]) toplevel.
Proof. unfold toplevel. simpl. auto. Qed.
#[global] Hint Resolve binds_Fix : core.

Lemma roleing_Fix : forall W R, uniq W -> roleing W (a_Fam Fix) R.
Proof. intros. eapply role_a_Fam; eauto. Qed.

Lemma not_pattern_agree_Fix1 : forall t, ~ tm_pattern_agree (a_App (a_Fam Fix) (Rho Irrel) t) FixPat.
Proof. intros t H. unfold FixPat in H. inversion H. Qed.

Lemma subpattern_Fix1 : forall t, lc_tm t -> tm_subpattern_agree (a_App (a_Fam Fix) (Rho Irrel) t) FixPat.
Proof. intros. unfold FixPat. apply tm_subpattern_agree_AppRelR. apply tm_subpattern_agree_Base.
  constructor; auto. constructor. Qed.

Lemma roleing_fixrhs : forall W u R, roleing W u Nom -> roleing W (fixrhs u) R.
Proof.
  intros. assert (uniq W) by (eapply roleing_uniq; eauto). unfold fixrhs.
  constructor. eapply roleing_sub; eauto. constructor; auto. constructor; auto.
  apply roleing_Fix; auto. constructor; auto.
Qed.

Lemma roleing_UAbs_inv : forall W rho a R, roleing W (a_UAbs rho a) R ->
  exists L, forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) R.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma roleing_UCAbs_inv : forall W a R, roleing W (a_UCAbs a) R -> cf_tm a /\ roleing W a R.
Proof. intros. inversion H; subst.
  match goal with Hb : forall c, c `notin` _ -> roleing _ _ _ |- _ => pick fresh c; specialize (Hb c ltac:(auto));
  assert (cf_tm a) by (eapply cf_open_co_var; eapply roleing_cf; eauto); rewrite cf_open_co_eq in Hb; auto end. Qed.

Lemma roleing_open : forall W a b R, roleing W (a_UAbs Rel a) R \/ roleing W (a_UAbs Irrel a) R ->
  roleing W b Nom -> roleing W (open_tm_wrt_tm a b) R.
Proof.
  intros. destruct H as [H|H]; apply roleing_UAbs_inv in H; destruct H as [L H];
  pick fresh x; rewrite (subst_intro _ _ x); auto;
  rewrite_env (nil ++ W); eapply roleing_subst; eauto; simpl_env; eauto.
Qed.

Lemma Par_roleing : forall W a b R, Par W a b R -> roleing W a R /\ roleing W b R.
Proof.
  intros. induction H; dands.
  - auto.
  - split. constructor; auto.
    match goal with Hr : roleing _ (a_UAbs _ _) _ |- _ => apply roleing_UAbs_inv in Hr; destruct Hr as [L Hr] end.
    pick fresh x; rewrite (subst_intro _ _ x); auto.
    rewrite_env (nil ++ W); eapply roleing_subst; eauto; simpl_env; eauto.
  - destruct nu; split; constructor; auto.
  - split. constructor; auto. apply roleing_UCAbs_inv in H1. dands. rewrite cf_open_co_eq; auto.
  - split; constructor; auto.
  - split; eapply role_a_Abs; intros; eapply H0; eauto.
  - split; eapply role_a_Pi; eauto; intros; eapply H1; eauto.
  - split; eapply role_a_CAbs; intros; eapply H0; eauto.
  - split; eapply role_a_CPi; eauto; intros; eapply H3; eauto.
  - apply top_Ax in H. dands. discriminate.
  - pose proof H as Hb. apply top_Ax in H. dands; subst.
    match goal with HM : MatchSubst _ _ _ _ |- _ => eapply MatchSubst_fix in HM; eauto end.
    destruct H4 as (t1 & u & Heq & ? & ? & ?). inversion Heq; subst. split.
    + constructor; auto.
    + apply roleing_fixrhs. simpl in *. auto.
  - pose proof H as Hb. apply top_Ax in H. dands; subst.
    match goal with HM : MatchSubst _ _ _ _ |- _ => eapply MatchSubst_fix in HM; eauto end.
    destruct H3 as (t1 & u & Heq & ? & ? & ?). inversion Heq.
  - split; constructor; auto.
  - exfalso; eapply AppsPath_false; eauto.
  - split; auto. constructor; auto.
Qed.

Lemma Par_roleing1 : forall W a b R, Par W a b R -> roleing W a R.
Proof. intros. edestruct Par_roleing; eauto. Qed.
Lemma Par_roleing2 : forall W a b R, Par W a b R -> roleing W b R.
Proof. intros. edestruct Par_roleing; eauto. Qed.
Lemma Par_lc1 : forall W a b R, Par W a b R -> lc_tm a.
Proof. intros. edestruct Par_roleing; eauto using roleing_lc. Qed.
Lemma Par_lc2 : forall W a b R, Par W a b R -> lc_tm b.
Proof. intros. edestruct Par_roleing; eauto using roleing_lc. Qed.
Lemma Par_uniq : forall W a b R, Par W a b R -> uniq W.
Proof. intros. edestruct Par_roleing; eauto using roleing_uniq. Qed.
#[global] Hint Resolve Par_lc1 Par_lc2 Par_roleing1 Par_roleing2 Par_uniq : core.

Lemma Par_fix : forall W t1 u u' R, roleing W t1 Nom -> Par W u u' Nom ->
  Par W (a_App (a_App (a_Fam Fix) (Rho Irrel) t1) (Role Nom) u) (fixrhs u') R.
Proof.
  intros. assert (uniq W) by (eapply roleing_uniq; eauto).
  destruct (Rename_fix_ex (dom W \u fv_tm_tm_tm FixPat)) as (p' & b' & D' & HR & HM).
  eapply Par_AxiomApp with (a' := a_App (a_Fam Fix) (Rho Irrel) t1); eauto.
  - split. apply subpattern_Fix1. eapply roleing_lc; eauto. apply not_pattern_agree_Fix1.
  - apply Par_Refl. constructor. apply roleing_Fix; auto. auto.
  - apply HM. eapply roleing_lc; eauto. eauto.
Qed.

Ltac top_ax := match goal with Hb : binds _ (Ax _ _ _ _ _) toplevel |- _ => apply top_Ax in Hb; dands; subst end.
Ltac match_fix := match goal with
  | HR : Rename FixPat FixDef _ _ _ _, HM : MatchSubst _ _ _ _ |- _ =>
      let t1 := fresh "t1" in let u := fresh "u" in let Heq := fresh "Heq" in
      let Hl1 := fresh "Hl" in let Hl2 := fresh "Hl" in let Ha := fresh "Ha" in
      destruct (MatchSubst_fix _ _ _ _ _ _ HR HM) as (t1 & u & Heq & Hl1 & Hl2 & Ha); clear HM
  end.

(* ---- I ---- *)

Lemma subpattern_fix_inv : forall a, tm_subpattern_agree a FixPat ->
  tm_pattern_agree a FixPat \/ (exists t, a = a_App (a_Fam Fix) (Rho Irrel) t) \/ a = a_Fam Fix.
Proof.
  intros. unfold FixPat in H. inversion H; subst; auto.
  match goal with H : tm_subpattern_agree _ (a_App _ _ _) |- _ => inversion H; subst end.
  - match goal with H : tm_pattern_agree _ (a_App _ _ _) |- _ => inversion H; subst end.
    match goal with H : tm_pattern_agree _ (a_Fam _) |- _ => inversion H; subst end. eauto.
  - match goal with H : tm_subpattern_agree _ (a_Fam _) |- _ => inversion H; subst end.
    match goal with H : tm_pattern_agree _ (a_Fam _) |- _ => inversion H; subst end. auto.
Qed.

Lemma par_Fam : forall W F X R, Par W (a_Fam F) X R -> X = a_Fam F.
Proof. intros. inversion H; subst; auto. top_ax. discriminate. Qed.

Lemma par_Star : forall W X R, Par W a_Star X R -> X = a_Star.
Proof. intros. inversion H; subst; auto. Qed.

Lemma axiomapp_inv : forall W a nu a2 R F p b A R1 Rs a' a1' p' b' D',
  binds F (Ax p b A R1 Rs) toplevel ->
  tm_subpattern_agree a p /\ ~ tm_pattern_agree a p ->
  Par W a a' R ->
  Rename p b p' b' (dom W \u fv_tm_tm_tm p) D' ->
  MatchSubst (a_App a' nu a1') p' b' a2 ->
  exists t1, a = a_App (a_Fam Fix) (Rho Irrel) t1 /\ nu = Role Nom /\ roleing W t1 Nom /\ a2 = fixrhs a1'.
Proof.
  intros. top_ax. match_fix. inversion Heq; subst.
  destruct (subpattern_fix_inv _ H0) as [?|[[t0 ?]|?]]; subst; try tauto.
  - exists t0. repeat split; auto. apply Par_roleing1 in H1. inversion H1; subst; auto.
  - apply par_Fam in H1. discriminate.
Qed.

Lemma par_App : forall W a nu b X R, Par W (a_App a nu b) X R ->
  (exists a' b', X = a_App a' nu b' /\ Par W a a' R /\ Par W b b' (app_role nu R)) \/
  (exists rho a' b', nu = Rho rho /\ Par W a (a_UAbs rho a') R /\ Par W b b' Nom /\ X = open_tm_wrt_tm a' b') \/
  (exists t1 u', a = a_App (a_Fam Fix) (Rho Irrel) t1 /\ nu = Role Nom /\ roleing W t1 Nom /\ Par W b u' Nom /\ X = fixrhs u').
Proof.
  intros. inversion H; subst.
  - left. inversion H0; subst; do 2 eexists; repeat split; apply Par_Refl; eauto.
  - right; left. eauto 10.
  - left. eauto 10.
  - right; right. edestruct axiomapp_inv as (t1 & ? & ? & ? & ?); eauto. subst.
    exists t1, a1'. repeat split; auto.
Qed.

Lemma par_UAbs : forall W rho a X R, Par W (a_UAbs rho a) X R ->
  exists a', X = a_UAbs rho a' /\ exists L, forall x, x `notin` L -> Par (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R.
Proof.
  intros. inversion H; subst.
  - exists a. split; auto. inversion H0; subst. exists L. intros. apply Par_Refl. auto.
  - exists a'. split; auto. exists L. auto.
Qed.

Lemma par_Pi : forall W rho A B X R, Par W (a_Pi rho A B) X R ->
  exists A' B', X = a_Pi rho A' B' /\ Par W A A' R /\ exists L, forall x, x `notin` L -> Par (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R.
Proof.
  intros. inversion H; subst.
  - exists A, B. split; auto. inversion H0; subst. split. apply Par_Refl; auto. exists L. intros. apply Par_Refl. auto.
  - exists A', B'. split; auto. split; auto. exists L. auto.
Qed.

Lemma par_UCAbs : forall W a X R, Par W (a_UCAbs a) X R ->
  exists a', X = a_UCAbs a' /\ Par W a a' R /\ cf_tm a /\ cf_tm a'.
Proof.
  intros. inversion H; subst.
  - apply roleing_UCAbs_inv in H0. dands. exists a. repeat split; auto. apply Par_Refl; auto.
  - exists a'. match goal with Hb : forall c, c `notin` _ -> Par _ _ _ _ |- _ =>
      pick fresh c; specialize (Hb c ltac:(auto)); rename Hb into Hc end.
    assert (cf_tm a) by (eapply cf_open_co_var; eapply roleing_cf; eauto).
    assert (cf_tm a') by (eapply cf_open_co_var; eapply roleing_cf; eauto).
    rewrite !cf_open_co_eq in Hc; auto.
Qed.

Lemma par_CPi : forall W a b A R1 B X R, Par W (a_CPi (Eq a b A R1) B) X R ->
  exists a' b' A' B', X = a_CPi (Eq a' b' A' R1) B' /\ Par W A A' Rep /\ Par W a a' R1 /\ Par W b b' R1 /\
     Par W B B' R /\ cf_tm B /\ cf_tm B'.
Proof.
  intros. inversion H; subst.
  - match goal with Hr : roleing _ _ _ |- _ => inversion Hr; subst end.
    match goal with Hb : forall c, c `notin` _ -> roleing _ _ _ |- _ =>
      pick fresh c; specialize (Hb c ltac:(auto)); rename Hb into Hc end.
    assert (cf_tm B) by (eapply cf_open_co_var; eapply roleing_cf; eauto).
    rewrite cf_open_co_eq in Hc; auto.
    exists a, b, A, B. repeat split; auto; apply Par_Refl; auto.
  - exists a', b', A', B'. match goal with Hb : forall c, c `notin` _ -> Par _ _ _ _ |- _ =>
      pick fresh c; specialize (Hb c ltac:(auto)); rename Hb into Hc end.
    assert (cf_tm B) by (eapply cf_open_co_var; eapply roleing_cf; eauto).
    assert (cf_tm B') by (eapply cf_open_co_var; eapply roleing_cf; eauto).
    rewrite !cf_open_co_eq in Hc; auto. repeat split; auto.
Qed.

Lemma par_CApp : forall W a g X R, Par W (a_CApp a g) X R ->
  (exists a', X = a_CApp a' g_Triv /\ g = g_Triv /\ Par W a a' R) \/
  (exists a', g = g_Triv /\ Par W a (a_UCAbs a') R /\ X = open_tm_wrt_co a' g_Triv).
Proof.
  intros. inversion H; subst.
  - left. inversion H0; subst. exists a. repeat split; auto. apply Par_Refl; auto.
  - right. eauto.
  - left. eauto.
  - exfalso. top_ax. match_fix. discriminate.
Qed.

Lemma par_Pattern : forall W R0 a F Apps b1 b2 X R, Par W (a_Pattern R0 a F Apps b1 b2) X R ->
  R0 = Nom /\
  ((exists a' b1' b2', X = a_Pattern Nom a' F Apps b1' b2' /\ Par W a a' Nom /\ Par W b1 b1' R /\ Par W b2 b2' R) \/
   (exists a' b1', Par W a a' Nom /\ Par W b1 b1' R /\ Par W b2 X R /\ Value Nom a')).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. split; auto. left. do 3 eexists; repeat split; apply Par_Refl; eauto.
  - split; auto. left. eauto 10.
  - exfalso; eapply AppsPath_false; eauto.
  - split; auto. right. eauto 10.
Qed.

Lemma Par_sub : forall W a b R1, Par W a b R1 -> forall R2, SubRole R1 R2 -> Par W a b R2.
Proof.
  intros W a b R1 H. induction H; intros.
  - apply Par_Refl. eapply roleing_sub; eauto.
  - eapply Par_Beta; eauto.
  - eapply Par_App; eauto using app_role_mono.
  - eapply Par_CBeta; eauto.
  - eapply Par_CApp; eauto.
  - eapply Par_Abs; eauto.
  - eapply Par_Pi; eauto.
  - eapply Par_CAbs; eauto.
  - eapply Par_CPi; eauto.
  - eapply Par_AxiomBase; eauto using subrole_trans.
  - eapply Par_AxiomApp; eauto using subrole_trans, app_role_mono.
  - eapply Par_AxiomCApp; eauto using subrole_trans.
  - eapply Par_Pattern; eauto.
  - eapply Par_PatternTrue; eauto.
  - eapply Par_PatternFalse; eauto.
Qed.

(* ---- J ---- *)

Lemma Par_weaken : forall W0 a b R, Par W0 a b R -> forall W1 W2 W, W0 = W1 ++ W ->
  uniq (W1 ++ W2 ++ W) -> Par (W1 ++ W2 ++ W) a b R.
Proof.
  intros W0 a b R H. induction H; intros W1' W2' W' Heq Hu; subst;
  repeat match goal with IH : forall _ _ _, _ = _ ++ _ -> _ |- _ => specialize (IH W1' W2' W' eq_refl Hu) end.
  all: try match goal with |- Par _ (a_UAbs _ _) _ _ => fail 1 | |- Par _ (a_Pi _ _ _) _ _ => fail 1
    | _ => solve [econstructor; eauto using roleing_weaken] end.
  - eapply Par_Abs with (L := L \u dom (W1' ++ W2' ++ W')). intros x Hx.
    rewrite_env ((x ~ Nom ++ W1') ++ W2' ++ W').
    match goal with IH : forall y, y `notin` _ -> forall _ _ _, _ -> _ -> Par _ (open_tm_wrt_tm _ (a_Var_f y)) _ _ |- _ =>
      eapply IH; [auto | simpl_env; reflexivity | simpl_env; solve_uniq] end.
  - eapply Par_Pi with (L := L \u dom (W1' ++ W2' ++ W')); auto. intros x Hx.
    rewrite_env ((x ~ Nom ++ W1') ++ W2' ++ W').
    match goal with IH : forall y, y `notin` _ -> forall _ _ _, _ -> _ -> Par _ (open_tm_wrt_tm _ (a_Var_f y)) _ _ |- _ =>
      eapply IH; [auto | simpl_env; reflexivity | simpl_env; solve_uniq] end.
  - edestruct (axiomapp_inv (W1' ++ W')) as (t1 & ? & ? & ? & ?); eauto. subst.
    apply Par_fix; auto. eapply roleing_weaken; eauto.
  - top_ax. match_fix. discriminate.
Qed.

Lemma Par_weaken_front : forall W a b R W1, Par W a b R -> uniq (W1 ++ W) -> Par (W1 ++ W) a b R.
Proof. intros. eapply (Par_weaken _ _ _ _ H nil W1 W); simpl; auto. Qed.

Lemma ValuePath_subst : forall a F, ValuePath a F -> forall b x, lc_tm b ->
  ValuePath (tm_subst_tm_tm b x a) F /\ same_spine a (tm_subst_tm_tm b x a).
Proof.
  intros a F H. induction H; intros; simpl.
  - split; [econstructor; eauto | constructor].
  - split; [econstructor 2; eauto | constructor].
  - destruct (IHValuePath b x H1). split; [constructor; auto; apply lc_subst; auto | constructor; auto].
  - destruct (IHValuePath b x H0). split; [constructor; auto | constructor; auto].
Qed.

Lemma CasePath_subst : forall R a F b x, CasePath R a F -> lc_tm b -> CasePath R (tm_subst_tm_tm b x a) F.
Proof.
  intros. rewrite CasePath_iff in *. dands; subst.
  destruct (ValuePath_subst _ _ H1 b x H0). repeat split; auto.
  intro. apply H2. eapply same_spine_has_fix; eauto. apply same_spine_sym; auto.
Qed.

Lemma lc_UAbs_body : forall rho a x, lc_tm (a_UAbs rho a) -> lc_tm (open_tm_wrt_tm a (a_Var_f x)).
Proof. intros. inversion H; auto. Qed.

Lemma Value_lc : forall R a, Value R a -> lc_tm a.
Proof.
  intros. induction H; auto.
  - constructor.
  - constructor. pick fresh x. eapply lc_body_forall. eauto.
  - rewrite CasePath_iff in H. dands. eapply ValuePath_lc; eauto.
Qed.

Lemma Value_subst : forall R a, Value R a -> forall b x, lc_tm b -> Value R (tm_subst_tm_tm b x a).
Proof.
  intros R a H. induction H; intros; simpl.
  - constructor.
  - constructor. apply lc_subst; auto. apply (lc_subst _ _ _ H0 H1).
  - constructor. inversion H; subst; constructor; apply lc_subst; auto. apply (lc_subst _ _ _ H0 H1).
  - constructor. apply lc_subst; auto. apply (lc_subst _ _ _ H0 H1).
  - constructor. apply (lc_subst _ _ _ H H0).
  - apply Value_UAbsIrrel with (L := L \u singleton x). intros.
    rewrite <- subst_open_var; auto.
  - constructor. inversion H; subst; constructor; apply lc_subst; auto. apply (lc_subst _ _ _ H0 H1).
  - constructor. apply (lc_subst _ _ _ H H0).
  - eapply Value_Path. apply CasePath_subst; eauto.
Qed.

Lemma roleing_par_subst : forall W0 t R, roleing W0 t R -> forall W1 W x b b', W0 = W1 ++ x ~ Nom ++ W ->
  Par W b b' Nom -> Par (W1 ++ W) (tm_subst_tm_tm b x t) (tm_subst_tm_tm b' x t) R.
Proof.
  intros W0 t R H. assert (Hu0 : uniq W0) by (eapply roleing_uniq; eauto).
  induction H; intros W1' W' x' bb bb' Heq Hp; subst; simpl;
  repeat match goal with IH : uniq _ -> forall _ _ _ _ _, _ = _ ++ _ -> _ |- _ =>
     specialize (IH Hu0 W1' W' x' bb bb' eq_refl Hp) end.
  all: try solve [econstructor; eauto using uniq_remove_mid].
  all: try solve [apply Par_Refl; constructor; solve_uniq].
  - case_ifs.
    + match goal with Hb : binds _ _ _ |- _ => apply binds_mid_eq in Hb; auto end. subst.
      eapply Par_sub; [|apply NomBot]. apply Par_weaken_front; auto. solve_uniq.
    + apply Par_Refl. econstructor; [solve_uniq | eapply binds_remove_mid with (y := x') (b := Nom); eauto | eauto].
  - eapply Par_Abs with (L := L \u singleton x' \u dom (W1' ++ W')). intros.
    rewrite <- !subst_open_var; eauto. rewrite_env ((x ~ Nom ++ W1') ++ W').
    eapply H0; [auto | solve_uniq | simpl_env; reflexivity | auto].
  - eapply Par_Pi with (L := L \u singleton x' \u dom (W1' ++ W')); eauto. intros.
    rewrite <- !subst_open_var; eauto. rewrite_env ((x ~ Nom ++ W1') ++ W').
    eapply H1; [auto | solve_uniq | simpl_env; reflexivity | auto].
  - eapply Par_CPi with (L := L); eauto. intros.
    replace (g_Var_f c) with (tm_subst_tm_co bb x' (g_Var_f c)) at 1 by auto.
    replace (g_Var_f c) with (tm_subst_tm_co bb' x' (g_Var_f c)) at 2 by auto.
    rewrite <- !subst_open_co; eauto.
  - eapply Par_CAbs with (L := L); eauto. intros.
    replace (g_Var_f c) with (tm_subst_tm_co bb x' (g_Var_f c)) at 1 by auto.
    replace (g_Var_f c) with (tm_subst_tm_co bb' x' (g_Var_f c)) at 2 by auto.
    rewrite <- !subst_open_co; eauto.
  - exfalso; eapply top_Cs; eauto.
  - apply Par_Refl. eapply role_a_Fam; eauto. all: solve_uniq.
Qed.

(* ---- K ---- *)

Lemma Par_subst : forall W0 a a' R, Par W0 a a' R -> forall W1 W x b b', W0 = W1 ++ x ~ Nom ++ W ->
  Par W b b' Nom -> Par (W1 ++ W) (tm_subst_tm_tm b x a) (tm_subst_tm_tm b' x a') R.
Proof.
  intros W0 a a' R H. induction H; intros W1' W' x' bb bb' Heq Hp; subst;
  repeat match goal with IH : forall _ _ _ _ _, _ = _ ++ _ -> _ |- _ =>
     specialize (IH W1' W' x' bb bb' eq_refl Hp) end.
  - eapply roleing_par_subst; eauto.
  - rewrite subst_open; eauto. simpl in *. eapply Par_Beta; eauto.
  - simpl. eapply Par_App; eauto.
  - rewrite subst_open_co; eauto. simpl in *. eapply Par_CBeta; eauto.
  - simpl. eapply Par_CApp; eauto.
  - simpl. eapply Par_Abs with (L := L \u singleton x' \u dom (W1' ++ W')). intros.
    rewrite <- !subst_open_var; eauto. rewrite_env ((x ~ Nom ++ W1') ++ W').
    eapply H0; [auto | simpl_env; reflexivity | auto].
  - simpl. eapply Par_Pi with (L := L \u singleton x' \u dom (W1' ++ W')); eauto. intros.
    rewrite <- !subst_open_var; eauto. rewrite_env ((x ~ Nom ++ W1') ++ W').
    eapply H1; [auto | simpl_env; reflexivity | auto].
  - simpl. eapply Par_CAbs with (L := L); eauto. intros.
    replace (g_Var_f c) with (tm_subst_tm_co bb x' (g_Var_f c)) at 1 by auto.
    replace (g_Var_f c) with (tm_subst_tm_co bb' x' (g_Var_f c)) at 2 by auto.
    rewrite <- !subst_open_co; eauto.
  - simpl. eapply Par_CPi with (L := L); eauto. intros.
    replace (g_Var_f c) with (tm_subst_tm_co bb x' (g_Var_f c)) at 1 by auto.
    replace (g_Var_f c) with (tm_subst_tm_co bb' x' (g_Var_f c)) at 2 by auto.
    rewrite <- !subst_open_co; eauto.
  - top_ax. discriminate.
  - edestruct (axiomapp_inv (W1' ++ x' ~ Nom ++ W')) as (t1 & ? & ? & ? & ?); eauto. subst.
    simpl. apply Par_fix; auto. eapply roleing_subst; eauto.
  - top_ax. match_fix. discriminate.
  - simpl. eapply Par_Pattern; eauto.
  - exfalso; eapply AppsPath_false; eauto.
  - simpl. eapply Par_PatternFalse; eauto. apply Value_subst; eauto.
    intro. eapply AppsPath_false; eauto.
Qed.

Lemma Par_path : forall a F, ValuePath a F -> ~ has_fix a -> forall W a' R, Par W a a' R ->
  ValuePath a' F /\ same_spine a a'.
Proof.
  intros a F H. induction H; intros Hf W a0 R0 Hp.
  - apply par_Fam in Hp; subst. split; [econstructor; eauto | constructor].
  - apply par_Fam in Hp; subst. split; [econstructor 2; eauto | constructor].
  - apply par_App in Hp. destruct Hp as [(a' & b'' & ? & ? & ?)|[(rho & a' & b'' & ? & ? & ? & ?)|(t1 & u' & ? & ? & ? & ? & ?)]]; subst.
    + edestruct IHValuePath; eauto. intro; apply Hf; simpl; auto.
      split; constructor; eauto.
    + edestruct IHValuePath as [Hv _]; [intro; apply Hf; simpl; auto | eauto | inversion Hv].
    + exfalso. apply Hf. simpl. eauto.
  - apply par_CApp in Hp. destruct Hp as [(a' & ? & ? & ?)|(a' & ? & ? & ?)]; subst.
    + edestruct IHValuePath; eauto. split; constructor; eauto.
    + edestruct IHValuePath as [Hv _]; [auto | eauto | inversion Hv].
Qed.

Lemma Value_par : forall R0 a, Value R0 a -> forall W a' R, Par W a a' R -> Value R0 a'.
Proof.
  intros R0 a H. induction H; intros W a0 R0' Hp; assert (Hl : lc_tm a0) by eauto.
  - apply par_Star in Hp; subst. constructor.
  - apply par_Pi in Hp. destruct Hp as (A' & B' & ? & ? & _); subst.
    constructor; eauto. 
  - destruct phi. apply par_CPi in Hp. destruct Hp as (a' & b' & A' & B' & ? & _); subst.
    constructor; auto. inversion Hl; auto.
  - inversion Hp; subst. match goal with Hr : roleing _ _ _ |- _ => inversion Hr end.
  - apply par_UAbs in Hp. destruct Hp as (a' & ? & _); subst. constructor; eauto.
  - apply par_UAbs in Hp. destruct Hp as (a' & ? & L' & ?); subst.
    apply Value_UAbsIrrel with (L := L \u L'). intros. eauto.
  - inversion Hp; subst. match goal with Hr : roleing _ _ _ |- _ => inversion Hr end.
  - apply par_UCAbs in Hp. destruct Hp as (a' & ? & _); subst. constructor; eauto.
  - rewrite CasePath_iff in H. dands; subst. edestruct Par_path; eauto.
    eapply Value_Path. rewrite CasePath_iff. repeat split; eauto.
    intro HH. apply H1. eapply same_spine_has_fix; eauto. apply same_spine_sym; auto.
Qed.

Lemma par_open : forall W rho a c b d R, Par W (a_UAbs rho a) (a_UAbs rho c) R -> Par W b d Nom ->
  Par W (open_tm_wrt_tm a b) (open_tm_wrt_tm c d) R.
Proof.
  intros. apply par_UAbs in H. destruct H as (c' & Heq & L & H). inversion Heq; subst.
  pick fresh x. rewrite (subst_intro a b x); auto. rewrite (subst_intro c' d x); auto.
  rewrite_env (nil ++ W). eapply Par_subst; eauto.
Qed.

Lemma par_rename : forall W x y t t' R, Par (x ~ Nom ++ W) t t' R -> y `notin` dom W -> y <> x ->
  Par (y ~ Nom ++ W) (tm_subst_tm_tm (a_Var_f y) x t) (tm_subst_tm_tm (a_Var_f y) x t') R.
Proof.
  intros. assert (uniq (x ~ Nom ++ W)) by eauto.
  assert (Par (x ~ Nom ++ y ~ Nom ++ W) t t' R).
  { rewrite_env (x ~ Nom ++ y ~ Nom ++ W). eapply Par_weaken; eauto. all: simpl_env; solve_uniq. }
  rewrite_env (nil ++ y ~ Nom ++ W). eapply Par_subst; eauto.
  apply Par_Refl. econstructor; eauto. solve_uniq.
Qed.

Lemma par_abs_close : forall W x rho a t R, x `notin` fv_tm_tm_tm a \u dom W ->
  Par (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) t R ->
  Par W (a_UAbs rho a) (a_UAbs rho (close_tm x t)) R.
Proof.
  intros. apply Par_Abs with (L := singleton x \u dom W \u fv_tm_tm_tm a). intros y Hy.
  rewrite (subst_intro a (a_Var_f y) x); auto. rewrite open_close_subst; eauto.
  apply par_rename; auto.
Qed.

Lemma par_pi_close : forall W x rho A A' B t R, x `notin` fv_tm_tm_tm B \u dom W ->
  Par W A A' R ->
  Par (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) t R ->
  Par W (a_Pi rho A B) (a_Pi rho A' (close_tm x t)) R.
Proof.
  intros. apply Par_Pi with (L := singleton x \u dom W \u fv_tm_tm_tm B); auto. intros y Hy.
  rewrite (subst_intro B (a_Var_f y) x); auto. rewrite open_close_subst; eauto.
  apply par_rename; auto.
Qed.

Lemma par_ucabs : forall W a b R, Par W a b R -> Par W (a_UCAbs a) (a_UCAbs b) R.
Proof.
  intros. apply Par_CAbs with (L := empty). intros.
  rewrite !cf_open_co_eq; eauto using roleing_cf.
Qed.

Lemma par_cpi : forall W a b A R1 B a' b' A' B' R, Par W A A' Rep -> Par W a a' R1 -> Par W b b' R1 ->
  Par W B B' R -> Par W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a' b' A' R1) B') R.
Proof.
  intros. apply Par_CPi with (L := empty); auto. intros.
  rewrite !cf_open_co_eq; eauto using roleing_cf.
Qed.

Lemma par_fixrhs : forall W u d R, Par W u d Nom -> Par W (fixrhs u) (fixrhs d) R.
Proof.
  intros. unfold fixrhs. assert (uniq W) by eauto.
  apply Par_App. eapply Par_sub; eauto. simpl.
  apply Par_App; auto. apply Par_Refl. constructor. apply roleing_Fix; auto. constructor; auto.
Qed.

Lemma par_fix_inner : forall W t1 X R, Par W (a_App (a_Fam Fix) (Rho Irrel) t1) X R ->
  exists t1', X = a_App (a_Fam Fix) (Rho Irrel) t1' /\ roleing W t1' Nom.
Proof.
  intros. apply par_App in H.
  destruct H as [(a' & b'' & ? & ? & ?)|[(rho & a' & b'' & ? & ? & ? & ?)|(t0 & u' & ? & ? & ? & ? & ?)]]; subst.
  - apply par_Fam in H0; subst. eauto.
  - apply par_Fam in H0; discriminate.
  - discriminate.
Qed.

(* ---- L ---- *)

Lemma Par_CBeta' : forall W a a' R, Par W a (a_UCAbs a') R -> cf_tm a' -> Par W (a_CApp a g_Triv) a' R.
Proof. intros. rewrite <- (cf_open_co_eq a' g_Triv); auto. apply Par_CBeta; auto. Qed.

Ltac invApp H := apply par_App in H;
  destruct H as [(?a2' & ?b2' & ?Heq & ?Hpa & ?Hpb)|[(?rho' & ?a2' & ?b2' & ?Heq & ?Hpa & ?Hpb & ?Heq')|(?t1 & ?u' & ?Heq & ?Heq' & ?Hrt & ?Hpb & ?Heq'')]].

Lemma diamond : forall W a a1 R, Par W a a1 R -> forall a2, Par W a a2 R -> exists b, Par W a1 b R /\ Par W a2 b R.
Proof.
  intros W a a1 R H. induction H; intros a2x Hsec.
  - (* Refl *) exists a2x. split; auto. apply Par_Refl; eauto.
  - (* Beta *) invApp Hsec; subst.
    + try (inversion Heq; subst). simpl in Hpb.
      destruct (IHPar1 _ Hpa) as (c & Hc1 & Hc2).
      destruct (par_UAbs _ _ _ _ _ Hc1) as (c' & ? & _); subst.
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (open_tm_wrt_tm c' d). split. eapply par_open; eauto. eapply Par_Beta; eauto.
    + try (inversion Heq; subst).
      destruct (IHPar1 _ Hpa) as (c & Hc1 & Hc2).
      destruct (par_UAbs _ _ _ _ _ Hc1) as (c' & ? & _); subst.
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (open_tm_wrt_tm c' d). split; eapply par_open; eauto.
    + discriminate.
  - (* App *) invApp Hsec; subst.
    + try (inversion Heq; subst).
      destruct (IHPar1 _ Hpa) as (c & Hc1 & Hc2).
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (a_App c nu d). split; apply Par_App; auto.
    + simpl in *.
      destruct (IHPar1 _ Hpa) as (c & Hc1 & Hc2).
      destruct (par_UAbs _ _ _ _ _ Hc2) as (c' & ? & _); subst.
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (open_tm_wrt_tm c' d). split. eapply Par_Beta; eauto. eapply par_open; eauto.
    + simpl in *. destruct (par_fix_inner _ _ _ _ H) as (t1' & ? & ?); subst.
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (fixrhs d). split. apply Par_fix; auto. apply par_fixrhs; auto.
  - (* CBeta *) apply par_CApp in Hsec.
    destruct Hsec as [(a2' & ? & _ & Hpa)|(a2' & _ & Hpa & ?)]; subst.
    + destruct (IHPar _ Hpa) as (c & Hc1 & Hc2).
      destruct (par_UCAbs _ _ _ _ Hc1) as (c' & ? & Hc' & Hcf1 & Hcf2); subst.
      exists c'. split. rewrite cf_open_co_eq; auto.
      apply Par_CBeta'; auto.
    + destruct (IHPar _ Hpa) as (c & Hc1 & Hc2).
      destruct (par_UCAbs _ _ _ _ Hc1) as (c' & ? & Hc' & Hcf1 & Hcf2); subst.
      destruct (par_UCAbs _ _ _ _ Hc2) as (c'' & Heq & Hc'' & Hcf3 & Hcf4). try (inversion Heq; subst).
      exists c''. rewrite !cf_open_co_eq; auto.
  - (* CApp *) apply par_CApp in Hsec.
    destruct Hsec as [(a2' & ? & _ & Hpa)|(a2' & _ & Hpa & ?)]; subst.
    + destruct (IHPar _ Hpa) as (c & Hc1 & Hc2).
      exists (a_CApp c g_Triv). split; apply Par_CApp; auto.
    + destruct (IHPar _ Hpa) as (c & Hc1 & Hc2).
      destruct (par_UCAbs _ _ _ _ Hc2) as (c' & ? & Hc' & Hcf1 & Hcf2); subst.
      exists c'. split.
      apply Par_CBeta'; auto. rewrite cf_open_co_eq; auto.
  - (* Abs *) apply par_UAbs in Hsec. destruct Hsec as (a'' & ? & L' & Hsec); subst.
    pick fresh x.
    destruct (H0 x ltac:(auto) _ (Hsec x ltac:(auto))) as (b & Hb1 & Hb2).
    exists (a_UAbs rho (close_tm x b)). split; eapply par_abs_close; eauto.
  - (* Pi *) apply par_Pi in Hsec. destruct Hsec as (A'' & B'' & ? & HA & L' & Hsec); subst.
    destruct (IHPar _ HA) as (c & Hc1 & Hc2).
    pick fresh x.
    destruct (H1 x ltac:(auto) _ (Hsec x ltac:(auto))) as (b & Hb1 & Hb2).
    exists (a_Pi rho c (close_tm x b)). split; eapply par_pi_close; eauto.
  - (* CAbs *) apply par_UCAbs in Hsec. destruct Hsec as (a'' & ? & Ha'' & Hcf1 & Hcf2); subst.
    pick fresh c.
    assert (cf_tm a').
    { eapply cf_open_co_var. eapply roleing_cf. eapply Par_roleing2. apply H with (c := c). auto. }
    rewrite <- (cf_open_co_eq a (g_Var_f c)) in Ha''; auto.
    destruct (H0 c ltac:(auto) _ Ha'') as (b & Hb1 & Hb2).
    rewrite cf_open_co_eq in Hb1; auto.
    exists (a_UCAbs b). split; apply par_ucabs; auto.
  - (* CPi *) apply par_CPi in Hsec.
    destruct Hsec as (a'' & b'' & A'' & B'' & ? & HA & Ha & Hb & HB & Hcf1 & Hcf2); subst.
    destruct (IHPar1 _ HA) as (cA & ? & ?).
    destruct (IHPar2 _ Ha) as (ca & ? & ?).
    destruct (IHPar3 _ Hb) as (cb & ? & ?).
    pick fresh c.
    assert (cf_tm B').
    { eapply cf_open_co_var. eapply roleing_cf. eapply Par_roleing2. apply H2 with (c := c). auto. }
    rewrite <- (cf_open_co_eq B (g_Var_f c)) in HB; auto.
    destruct (H3 c ltac:(auto) _ HB) as (cB & HB1 & HB2).
    rewrite cf_open_co_eq in HB1; auto.
    exists (a_CPi (Eq ca cb cA R1) cB). split; apply par_cpi; auto.
  - (* AxiomBase *) top_ax. discriminate.
  - (* AxiomApp *)
    edestruct (axiomapp_inv W) as (t1 & ? & ? & ? & ?); eauto. subst. simpl in *.
    invApp Hsec; subst.
    + try (inversion Heq; subst). simpl in Hpb. destruct (par_fix_inner _ _ _ _ Hpa) as (t1' & ? & ?); subst.
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (fixrhs d). split. apply par_fixrhs; auto. apply Par_fix; auto.
    + discriminate.
    + try (inversion Heq; subst).
      destruct (IHPar2 _ Hpb) as (d & Hd1 & Hd2).
      exists (fixrhs d). split; apply par_fixrhs; auto.
  - (* AxiomCApp *) top_ax. match_fix. discriminate.
  - (* Pattern *) apply par_Pattern in Hsec. destruct Hsec as [_ [(a'' & b1'' & b2'' & ? & Ha & Hb1 & Hb2)|(a'' & b1'' & Ha & Hb1 & Hb2 & Hv)]]; subst.
    + destruct (IHPar1 _ Ha) as (c & ? & ?).
      destruct (IHPar2 _ Hb1) as (d1 & ? & ?).
      destruct (IHPar3 _ Hb2) as (d2 & ? & ?).
      exists (a_Pattern Nom c F Apps5 d1 d2). split; apply Par_Pattern; auto.
    + destruct (IHPar1 _ Ha) as (c & ? & ?).
      destruct (IHPar3 _ Hb2) as (d2 & ? & ?).
      exists d2. split; auto. eapply Par_PatternFalse with (a' := c) (b1' := b1');
        [eauto | apply Par_Refl; eauto | eauto | eapply Value_par; eauto | intro; eapply AppsPath_false; eauto].
  - (* PatternTrue *) exfalso; eapply AppsPath_false; eauto.
  - (* PatternFalse *) apply par_Pattern in Hsec. destruct Hsec as [_ [(a'' & b1'' & b2'' & ? & Ha & Hb1 & Hb2)|(a'' & b1'' & Ha & Hb1 & Hb2 & Hv)]]; subst.
    + destruct (IHPar1 _ Ha) as (c & ? & ?).
      destruct (IHPar3 _ Hb2) as (d2 & ? & ?).
      exists d2. split; auto. eapply Par_PatternFalse with (a' := c) (b1' := b1'');
        [eauto | apply Par_Refl; eauto | eauto | eapply Value_par; eauto | intro; eapply AppsPath_false; eauto].
    + destruct (IHPar3 _ Hb2) as (d2 & ? & ?). eauto.
Qed.

Theorem confluence : forall W a a1 R,
  Par W a a1 R ->
  forall a2, Par W a a2 R -> exists b, Par W a1 b R /\ Par W a2 b R.
Proof. intros. eapply diamond; eauto. Qed.

(* ---- M ---- *)

Scheme typing_min := Minimality for Typing Sort Prop
  with propwff_min := Minimality for PropWff Sort Prop
  with iso_min := Minimality for Iso Sort Prop
  with defeq_min := Minimality for DefEq Sort Prop
  with ctx_min := Minimality for Ctx Sort Prop.
Combined Scheme typing_mutind from typing_min, propwff_min, iso_min, defeq_min, ctx_min.

Lemma ctx_mut : (forall G a A, Typing G a A -> Ctx G) /\ (forall G phi, PropWff G phi -> Ctx G) /\
  (forall G D p1 p2, Iso G D p1 p2 -> Ctx G) /\ (forall G D a b A R, DefEq G D a b A R -> Ctx G) /\
  (forall G, Ctx G -> True).
Proof. apply typing_mutind; intros; auto. Qed.

Lemma Typing_Ctx : forall G a A, Typing G a A -> Ctx G.
Proof. apply ctx_mut. Qed.
Lemma DefEq_Ctx : forall G D a b A R, DefEq G D a b A R -> Ctx G.
Proof. apply ctx_mut. Qed.
Lemma PropWff_Ctx : forall G phi, PropWff G phi -> Ctx G.
Proof. apply ctx_mut. Qed.

Lemma Ctx_uniq : forall G, Ctx G -> uniq G.
Proof. intros. induction H; auto. Qed.
#[global] Hint Resolve Typing_Ctx DefEq_Ctx PropWff_Ctx Ctx_uniq : core.

Definition sort_cf (s : sort) : Prop := match s with Tm A => cf_tm A | Co phi => cf_con phi end.
Definition ctx_cf (G : context) := forall x s, binds x s G -> sort_cf s.

Ltac pick_cf := match goal with
  | H : forall x, x `notin` ?L -> cf_tm (open_tm_wrt_tm ?B (a_Var_f x)) /\ _ |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_tm_inv; apply (proj1 (H x ltac:(auto)))
  | H : forall x, x `notin` ?L -> _ /\ cf_tm (open_tm_wrt_tm ?B (a_Var_f x)) |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_tm_inv; apply (proj2 (H x ltac:(auto)))
  | H : forall x, x `notin` ?L -> cf_tm (open_tm_wrt_tm ?B (a_Var_f x)) /\ _ /\ _ |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_tm_inv; apply (proj1 (H x ltac:(auto)))
  | H : forall x, x `notin` ?L -> _ /\ cf_tm (open_tm_wrt_tm ?B (a_Var_f x)) /\ _ |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_tm_inv; apply (proj1 (proj2 (H x ltac:(auto))))
  | H : forall x, x `notin` ?L -> _ /\ _ /\ cf_tm (open_tm_wrt_tm ?B (a_Var_f x)) |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_tm_inv; apply (proj2 (proj2 (H x ltac:(auto))))
  | H : forall x, x `notin` ?L -> cf_tm (open_tm_wrt_co ?B (g_Var_f x)) /\ _ |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_co_var; apply (proj1 (H x ltac:(auto)))
  | H : forall x, x `notin` ?L -> _ /\ cf_tm (open_tm_wrt_co ?B (g_Var_f x)) |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_co_var; apply (proj2 (H x ltac:(auto)))
  | H : forall x, x `notin` ?L -> cf_tm (open_tm_wrt_co ?B (g_Var_f x)) /\ _ /\ _ |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_co_var; apply (proj1 (H x ltac:(auto)))
  | H : forall x, x `notin` ?L -> _ /\ cf_tm (open_tm_wrt_co ?B (g_Var_f x)) /\ _ |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_co_var; apply (proj1 (proj2 (H x ltac:(auto))))
  | H : forall x, x `notin` ?L -> _ /\ _ /\ cf_tm (open_tm_wrt_co ?B (g_Var_f x)) |- cf_tm ?B =>
      let x := fresh "x" in pick fresh x for L; eapply cf_open_co_var; apply (proj2 (proj2 (H x ltac:(auto))))
  end.

Lemma cf_triv : forall t, cf_tm t -> cf_tm (open_tm_wrt_co t g_Triv).
Proof. intros. rewrite cf_open_co_eq; auto. Qed.

Lemma cf_mut : (forall G a A, Typing G a A -> cf_tm a /\ cf_tm A) /\ (forall G phi, PropWff G phi -> cf_con phi) /\
  (forall G D p1 p2, Iso G D p1 p2 -> cf_con p1 /\ cf_con p2) /\
  (forall G D a b A R, DefEq G D a b A R -> cf_tm a /\ cf_tm b /\ cf_tm A) /\
  (forall G, Ctx G -> ctx_cf G).
Proof.
  apply typing_mutind; intros; simpl in *; dands; repeat split; auto;
  try solve [pick_cf]; try solve [apply cf_open_tm; auto]; try solve [apply cf_triv; auto];
  try solve [match goal with H : ctx_cf _ , Hb : binds _ _ _ |- _ => apply H in Hb; auto end].
  all: try solve [match goal with H : cf_tm (a_Pi _ _ _) |- _ => simpl in H; dands; apply cf_open_tm; auto end].
  all: try solve [match goal with H : cf_tm (a_CPi _ _) |- _ => simpl in H; dands; apply cf_triv; auto end].
  all: try solve [match goal with H : cf_con (Eq _ _ _ _) |- _ => simpl in H; dands; auto end].
  - match goal with H : ctx_cf _ , Hb : binds _ _ _ |- _ => apply H in Hb; simpl in Hb; tauto end.
  - match goal with H : ctx_cf _ , Hb : binds _ _ _ |- _ => apply H in Hb; simpl in Hb; tauto end.
  - match goal with H : ctx_cf _ , Hb : binds _ _ _ |- _ => apply H in Hb; simpl in Hb; tauto end.
  - intros x s Hb. inversion Hb.
  - intros y s Hb. inversion Hb as [Heq|Hb']. inversion Heq; subst; simpl; auto. eauto.
  - intros y s Hb. inversion Hb as [Heq|Hb']. inversion Heq; subst; simpl; auto. eauto.
Qed.

(* ---- M2 ---- *)

Lemma ctx_nom_binds : forall G x A, binds x (Tm A) G -> binds x Nom (ctx_nom G).
Proof.
  induction G as [|[y s] G]; intros; simpl in *. inversion H.
  destruct s; inversion H as [Heq|Hb]; try (inversion Heq; subst); simpl; eauto.
Qed.

Lemma ctx_nom_dom : forall G, dom (ctx_nom G) [<=] dom G.
Proof. induction G as [|[y s] G]; simpl; try fsetdec. destruct s; simpl; fsetdec. Qed.

Lemma ctx_nom_uniq : forall G, uniq G -> uniq (ctx_nom G).
Proof.
  induction G as [|[y s] G]; intros; simpl; auto. inversion H; subst.
  destruct s; auto. constructor; auto. pose proof (ctx_nom_dom G). fsetdec.
Qed.

Lemma typing_roleing_mut :
  (forall G a A, Typing G a A -> forall R, roleing (ctx_nom G) a R) /\
  (forall G phi, PropWff G phi -> forall a b A R1, phi = Eq a b A R1 -> forall R,
      roleing (ctx_nom G) a R /\ roleing (ctx_nom G) b R /\ roleing (ctx_nom G) A R) /\
  (forall G D p1 p2, Iso G D p1 p2 -> True) /\ (forall G D a b A R, DefEq G D a b A R -> True) /\
  (forall G, Ctx G -> uniq (ctx_nom G)).
Proof.
  apply typing_mutind; intros; simpl in *; auto.
  - constructor; auto.
  - econstructor; eauto using ctx_nom_binds.
  - eapply role_a_Pi with (L := L); eauto; intros; simpl; eauto.
  - eapply role_a_Abs with (L := L); intros; simpl; eauto.
  - constructor; auto.
  - econstructor; auto.
  - constructor; auto. constructor. apply (roleing_uniq _ _ _ (H2 Nom)).
  - destruct phi. eapply role_a_CPi with (L := L); eauto.
    apply (proj1 (H2 _ _ _ _ eq_refl R0)). apply (proj1 (proj2 (H2 _ _ _ _ eq_refl R0))). apply (proj2 (proj2 (H2 _ _ _ _ eq_refl Rep))).
  - eapply role_a_CAbs with (L := L); eauto.
  - constructor; auto.
  - exfalso; eapply top_Cs; eauto.
  - eapply role_a_Fam; eauto.
  - constructor; auto.
  - inversion H5; subst. repeat split; auto.
  - constructor; auto. pose proof (ctx_nom_dom G). fsetdec.
Qed.

Lemma Typing_roleing : forall G a A R, Typing G a A -> roleing (ctx_nom G) a R.
Proof. intros. eapply (proj1 typing_roleing_mut); eauto. Qed.

Lemma Typing_lc : forall G a A, Typing G a A -> lc_tm a.
Proof. intros. eapply roleing_lc. eapply Typing_roleing with (R := Nom); eauto. Qed.

Lemma Typing_cf : forall G a A, Typing G a A -> cf_tm a /\ cf_tm A.
Proof. apply (proj1 cf_mut). Qed.

Lemma respects_mut : (forall G a A, Typing G a A -> True) /\ (forall G phi, PropWff G phi -> True) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall D', (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> Iso G D' p1 p2) /\
  (forall G D a b A R, DefEq G D a b A R -> forall D', (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> DefEq G D' a b A R) /\
  (forall G, Ctx G -> True).
Proof.
  apply typing_mutind; intros; auto.
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  - eapply E_Assn; eauto.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto.
  - eapply E_PiCong with (L := L); [eauto | | eauto | eauto | eauto]. intros x0 Hx0. match goal with IH : forall y, y `notin` _ -> forall D0, _ -> DefEq _ D0 _ _ _ _ |- _ => apply IH; [auto|] end. intros.
    match goal with Hb : binds _ (Co _) (_ ++ _) |- _ => simpl in Hb; inversion Hb as [Heq|Hb']; [inversion Heq | eauto] end.
  - eapply E_AbsCong with (L := L); [ | eauto | eauto | eauto]. intros x0 Hx0. match goal with IH : forall y, y `notin` _ -> forall D0, _ -> DefEq _ D0 _ _ _ _ |- _ => apply IH; [auto|] end. intros.
    match goal with Hb : binds _ (Co _) (_ ++ _) |- _ => simpl in Hb; inversion Hb as [Heq|Hb']; [inversion Heq | eauto] end.
  - eapply E_AppCong; eauto.
  - eapply E_TAppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - eapply E_CPiCong with (L := L \u D); [eauto | | eauto | eauto | eauto]. intros x0 Hx0. match goal with IH : forall y, y `notin` _ -> forall D0, _ -> DefEq _ D0 _ _ _ _ |- _ => apply IH; [auto|] end. intros.
    match goal with Hb : binds _ (Co _) (_ ++ _) |- _ => simpl in Hb; inversion Hb as [Heq|Hb']; [inversion Heq; subst; fsetdec | eauto] end.
  - eapply E_CAbsCong with (L := L \u D); [ | eauto]. intros x0 Hx0. match goal with IH : forall y, y `notin` _ -> forall D0, _ -> DefEq _ D0 _ _ _ _ |- _ => apply IH; [auto|] end. intros.
    match goal with Hb : binds _ (Co _) (_ ++ _) |- _ => simpl in Hb; inversion Hb as [Heq|Hb']; [inversion Heq; subst; fsetdec | eauto] end.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
  - eapply E_PatCong; eauto.
  - eapply E_LeftRel with (b := b) (b' := b'); eauto.
  - eapply E_LeftIrrel with (b := b) (b' := b'); eauto.
  - eapply E_Right with (a := a) (a' := a'); eauto.
  - eapply E_CLeft; eauto.
Qed.

Lemma DefEq_respects : forall G D a b A R D', DefEq G D a b A R ->
  (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> DefEq G D' a b A R.
Proof. intros. eapply respects_mut; eauto. Qed.

Lemma DefEq_dom : forall G D a b A R, DefEq G D a b A R -> DefEq G (dom G) a b A R.
Proof. intros. eapply DefEq_respects; [eassumption|]. intros c phi Hb _. eapply binds_In; eauto. Qed.

Lemma DefEq_any_dom : forall G D a b A R, DefEq G (dom G) a b A R -> DefEq G D a b A R \/ True.
Proof. auto. Qed.

(* ---- M3 ---- *)

Definition fv_sort (s : sort) : atoms := match s with Tm A => fv_tm_tm_tm A | Co phi => fv_tm_tm_constraint phi end.
Definition ctx_fv (G : context) := forall x s, binds x s G -> fv_sort s [<=] dom G.

Ltac spec_all x := repeat match goal with H : forall y, y `notin` _ -> _ |- _ => specialize (H x ltac:(auto)) end.

Lemma fv_bind_tm : forall B x (s:sort) (G:context), fv_tm_tm_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] dom (x ~ s ++ G) ->
  x `notin` fv_tm_tm_tm B -> fv_tm_tm_tm B [<=] dom G.
Proof. intros. pose proof (fv_open_low B (a_Var_f x)). simpl in *. fsetdec. Qed.

Lemma fv_bind_co : forall B x (s:sort) (G:context), fv_tm_tm_tm (open_tm_wrt_co B (g_Var_f x)) [<=] dom (x ~ s ++ G) ->
  x `notin` fv_tm_tm_tm B -> fv_tm_tm_tm B [<=] dom G.
Proof. intros. pose proof ((proj1 fv_open_co_lower) B 0 (g_Var_f x)). unfold open_tm_wrt_co in *. simpl in *. fsetdec. Qed.

Lemma fv_bind_co2 : forall B x (G:context), fv_tm_tm_tm (open_tm_wrt_co B (g_Var_f x)) [<=] dom G ->
  fv_tm_tm_tm B [<=] dom G.
Proof. intros. pose proof ((proj1 fv_open_co_lower) B 0 (g_Var_f x)). unfold open_tm_wrt_co in *. fsetdec. Qed.

Ltac bind_fv x :=
  repeat match goal with
  | H : fv_tm_tm_tm (open_tm_wrt_tm ?B (a_Var_f x)) [<=] dom (x ~ _ ++ _) |- _ =>
      apply fv_bind_tm in H; [|auto]
  | H : fv_tm_tm_tm (open_tm_wrt_co ?B (g_Var_f x)) [<=] dom (x ~ _ ++ _) |- _ =>
      apply fv_bind_co in H; [|auto]
  | H : fv_tm_tm_tm (open_tm_wrt_co ?B (g_Var_f x)) [<=] _ |- _ =>
      apply fv_bind_co2 in H
  end.

Lemma fv_open_co_triv : forall B, fv_tm_tm_tm (open_tm_wrt_co B g_Triv) [<=] fv_tm_tm_tm B.
Proof. intros. pose proof ((proj1 fv_open_co_upper) B 0 g_Triv). simpl in H. unfold open_tm_wrt_co. fsetdec. Qed.

Ltac clear_nonset := repeat match goal with
  | H : Typing _ _ _ |- _ => clear H | H : DefEq _ _ _ _ _ _ |- _ => clear H
  | H : Iso _ _ _ _ |- _ => clear H | H : PropWff _ _ |- _ => clear H | H : Ctx _ |- _ => clear H
  | H : RhoCheck _ _ _ |- _ => clear H | H : RolePath _ _ |- _ => clear H | H : CasePath _ _ _ |- _ => clear H
  | H : BranchTyping _ _ _ _ _ _ _ _ _ _ |- _ => clear H | H : SatApp _ _ |- _ => clear H
  | H : Beta _ _ _ |- _ => clear H | H : SubRole _ _ |- _ => clear H
  | H : forall _, _ |- _ => clear H end.

Lemma fv_mut : (forall G a A, Typing G a A -> fv_tm_tm_tm a [<=] dom G /\ fv_tm_tm_tm A [<=] dom G) /\
 (forall G phi, PropWff G phi -> fv_tm_tm_constraint phi [<=] dom G) /\
 (forall G D p1 p2, Iso G D p1 p2 -> fv_tm_tm_constraint p1 [<=] dom G /\ fv_tm_tm_constraint p2 [<=] dom G) /\
 (forall G D a b A R, DefEq G D a b A R -> fv_tm_tm_tm a [<=] dom G /\ fv_tm_tm_tm b [<=] dom G /\ fv_tm_tm_tm A [<=] dom G) /\
 (forall G, Ctx G -> ctx_fv G).
Proof.
  apply typing_mutind; intros.
  all: try (let x := fresh "x" in pick fresh x; spec_all x; dands; bind_fv x; clear Fr).
  all: try solve [intros y s Hb; inversion Hb].
  all: try solve [intros y s Hb; inversion Hb as [Heq|Hb']; [inversion Heq; subst; simpl in *; fsetdec
         | match goal with H : ctx_fv _ |- _ => apply H in Hb'; simpl; fsetdec end]].
  all: simpl in *; dands.
  all: repeat match goal with
    | Hb : binds _ _ _ |- _ => pose proof (binds_In _ _ _ _ Hb);
        try match goal with H : ctx_fv _ |- _ => pose proof (H _ _ Hb) end; simpl in *; clear Hb end.
  all: repeat match goal with |- context [fv_tm_tm_tm (open_tm_wrt_tm ?B ?a)] =>
     lazymatch goal with _ : fv_tm_tm_tm (open_tm_wrt_tm B a) [<=] _ |- _ => fail | _ =>
     pose proof (fv_open_up B a) end end.
  all: repeat match goal with |- context [fv_tm_tm_tm (open_tm_wrt_co ?B g_Triv)] =>
     lazymatch goal with _ : fv_tm_tm_tm (open_tm_wrt_co B g_Triv) [<=] _ |- _ => fail | _ =>
     pose proof (fv_open_co_triv B) end end.
  all: clear_nonset.
  all: try solve [repeat split; fsetdec].
Qed.

Lemma Typing_fv : forall G a A, Typing G a A -> fv_tm_tm_tm a [<=] dom G /\ fv_tm_tm_tm A [<=] dom G.
Proof. apply (proj1 fv_mut). Qed.

Lemma Ctx_fv : forall G, Ctx G -> ctx_fv G.
Proof. apply fv_mut. Qed.

(* ---- N ---- *)

Ltac dom_fix := repeat match goal with H : DefEq ?G ?D _ _ _ _ |- _ =>
  lazymatch D with dom G => fail | dom _ => apply DefEq_dom in H | union (dom _) _ => apply DefEq_dom in H end end.

Ltac wk_bind L rule := match goal with |- context [?G1 ++ ?G2 ++ ?G] =>
  eapply rule with (L := L \u dom (G1 ++ G2 ++ G)); eauto;
  intros x0 Hx0; rewrite List.app_assoc;
  match goal with IH : forall y, y `notin` _ -> forall _ _ _, _ = _ ++ _ -> Ctx _ -> _ |- _ =>
    eapply IH; [auto | simpl_env; reflexivity | simpl_env; econstructor; eauto] end end.

Lemma weaken_mut :
 (forall G0 a A, Typing G0 a A -> forall G1 G2 G, G0 = G1 ++ G -> Ctx (G1 ++ G2 ++ G) -> Typing (G1 ++ G2 ++ G) a A) /\
 (forall G0 phi, PropWff G0 phi -> forall G1 G2 G, G0 = G1 ++ G -> Ctx (G1 ++ G2 ++ G) -> PropWff (G1 ++ G2 ++ G) phi) /\
 (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall G1 G2 G, G0 = G1 ++ G -> Ctx (G1 ++ G2 ++ G) -> Iso (G1 ++ G2 ++ G) D p1 p2) /\
 (forall G0 D a b A R, DefEq G0 D a b A R -> forall G1 G2 G, G0 = G1 ++ G -> Ctx (G1 ++ G2 ++ G) -> DefEq (G1 ++ G2 ++ G) D a b A R) /\
 (forall G0, Ctx G0 -> True).
Proof.
  apply typing_mutind; auto; intros; subst;
  match goal with |- context [?A1 ++ ?A2 ++ ?A3] =>
  repeat match goal with IH : forall _ _ _, _ = _ ++ _ -> Ctx _ -> _ |- _ =>
     specialize (IH A1 A2 A3 eq_refl ltac:(auto)) end end; dom_fix.
  (* Typing *)
  - eapply E_Star; eauto.
  - eapply E_Var; eauto using binds_weaken.
  - wk_bind L E_Pi.
  - wk_bind L E_Abs.
  - eapply E_App; eauto.
  - eapply E_TApp; eauto.
  - eapply E_IApp; eauto.
  - eapply E_Conv; eauto.
  - wk_bind L E_CPi.
  - wk_bind L E_CAbs.
  - eapply E_CApp; eauto.
  - eapply E_Const; eauto.
  - eapply E_Fam; eauto.
  - exfalso; eapply SatApp_false; eauto.
  (* PropWff *)
  - eapply E_Wff; eauto.
  (* Iso *)
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  (* DefEq *)
  - eapply E_Assn; eauto using binds_weaken.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto.
  - wk_bind L E_PiCong.
  - wk_bind L E_AbsCong.
  - eapply E_AppCong; eauto.
  - eapply E_TAppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - wk_bind L E_CPiCong.
  - wk_bind L E_CAbsCong.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
  - exfalso; eapply SatApp_false; eauto.
  - eapply E_LeftRel with (b := b) (b' := b'); eauto.
  - eapply E_LeftIrrel with (b := b) (b' := b'); eauto.
  - eapply E_Right with (a := a) (a' := a'); eauto.
  - eapply E_CLeft; eauto.
Qed.

(* ---- N2 ---- *)

Lemma Typing_weaken_front : forall G a A G1, Typing G a A -> Ctx (G1 ++ G) -> Typing (G1 ++ G) a A.
Proof. intros. eapply ((proj1 weaken_mut) _ _ _ H nil G1 G); simpl; auto. Qed.

Lemma DefEq_weaken_front : forall G D a b A R G1, DefEq G D a b A R -> Ctx (G1 ++ G) -> DefEq (G1 ++ G) D a b A R.
Proof. intros. eapply ((proj1 (proj2 (proj2 (proj2 weaken_mut)))) _ _ _ _ _ _ H nil G1 G); simpl; auto. Qed.

Lemma Ctx_tail : forall G1 G, Ctx (G1 ++ G) -> Ctx G.
Proof. induction G1 as [|[y s] G1]; simpl; intros; auto. inversion H; subst; eauto. Qed.

Definition subst_sort (u : tm) (x : var) (s : sort) : sort :=
  match s with Tm A => Tm (tm_subst_tm_tm u x A) | Co phi => Co (tm_subst_tm_constraint u x phi) end.

Lemma subst_sort_fresh : forall u x s, x `notin` fv_sort s -> subst_sort u x s = s.
Proof. destruct s; simpl; intros; f_equal; apply subst_fresh; auto. Qed.

Lemma binds_subst : forall G1 G x A0 u y s, Ctx (G1 ++ x ~ Tm A0 ++ G) ->
  binds y s (G1 ++ x ~ Tm A0 ++ G) -> y <> x -> binds y (subst_sort u x s) (map (subst_sort u x) G1 ++ G).
Proof.
  intros. apply binds_app_1 in H0. destruct H0.
  - apply binds_app_2. apply binds_map_2. auto.
  - apply binds_app_1 in H0. destruct H0. simpl in H0. destruct H0 as [Heq|[]]. inversion Heq; subst; tauto.
    apply binds_app_3. rewrite subst_sort_fresh; auto.
    apply Ctx_tail in H. inversion H; subst.
    match goal with HC : Ctx G |- _ => apply Ctx_fv in HC; apply HC in H0 end. fsetdec.
Qed.

Lemma Ctx_mid_fresh : forall G1 G x A0, Ctx (G1 ++ x ~ Tm A0 ++ G) -> forall A, Typing G A a_Star \/ True ->
  x `notin` dom G.
Proof. intros. apply Ctx_tail in H. inversion H; auto. Qed.

Lemma Ctx_mid_type_fresh : forall G1 G x A0, Ctx (G1 ++ x ~ Tm A0 ++ G) -> x `notin` fv_tm_tm_tm A0.
Proof. intros. apply Ctx_tail in H. inversion H; subst. apply Typing_fv in H4. dands. fsetdec. Qed.

Lemma RolePath_subst : forall a Rs u x, RolePath a Rs -> lc_tm u -> RolePath (tm_subst_tm_tm u x a) Rs.
Proof.
  intros. induction H; simpl; try solve [econstructor; eauto using lc_subst].
Qed.

Lemma Beta_subst : forall a b R u x, Beta a b R -> lc_tm u -> Beta (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) R.
Proof.
  intros. inversion H; subst.
  - rewrite subst_open; auto. simpl. constructor. apply lc_subst; auto.
    apply (Value_subst _ _ H2 u x H0).
  - rewrite subst_open_co; auto. simpl. constructor. apply (lc_subst _ _ x H1 H0).
  - top_ax. match_fix. subst. simpl. apply Beta_fix; apply lc_subst; auto.
  - exfalso; eapply AppsPath_false; eauto.
  - simpl. apply Beta_PatternFalse; try apply lc_subst; auto. apply Value_subst; auto.
    intro; eapply AppsPath_false; eauto.
Qed.

Lemma subst_open_co_var : forall t u x c, lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_co t (g_Var_f c)) = open_tm_wrt_co (tm_subst_tm_tm u x t) (g_Var_f c).
Proof. intros. rewrite subst_open_co; auto. Qed.

Lemma subst_open_co_triv : forall t u x, lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_co t g_Triv) = open_tm_wrt_co (tm_subst_tm_tm u x t) g_Triv.
Proof. intros. rewrite subst_open_co; auto. Qed.

Lemma subst_nil_typed : forall A u x, Typing nil A a_Star -> tm_subst_tm_tm u x A = A.
Proof. intros. apply Typing_fv in H. dands. simpl in H. apply subst_fresh. fsetdec. Qed.

Ltac sub_spec := match goal with
  | Hu : Typing ?G ?u ?A0 |- context [map (subst_sort ?u ?x) ?G1 ++ ?G] =>
    repeat match goal with IH : forall _ _ _ _ _, _ = _ ++ _ ~ Tm _ ++ _ -> Typing _ _ _ -> _ |- _ =>
       specialize (IH G1 G x A0 u eq_refl Hu) end end.

Ltac sub_bind L rule s := match goal with
  | Hu : Typing ?G ?u ?A0 |- context [map (subst_sort ?u ?x) ?G1 ++ ?G] =>
    let Hlc := fresh "Hlc" in assert (Hlc : lc_tm u) by (eapply Typing_lc; eauto);
    eapply rule with (L := L \u singleton x \u dom (map (subst_sort u x) G1 ++ G)); eauto;
    intros y Hy;
    match goal with IH : forall z, z `notin` _ -> forall _ _ _ _ _, _ = _ ++ _ ~ Tm _ ++ _ -> Typing _ _ _ -> _ |- _ =>
      let HH := fresh "HH" in pose proof (IH y ltac:(auto) (y ~ s ++ G1) G x A0 u eq_refl Hu) as HH;
      rewrite ?(subst_open_var _ u x y), ?(subst_open_co_var _ u x y) in HH by auto;
      exact HH end end.

Lemma RhoCheck_subst : forall rho y t u x, RhoCheck rho y t -> y `notin` fv_tm_tm_tm u -> RhoCheck rho y (tm_subst_tm_tm u x t).
Proof. intros. inversion H; subst; constructor; auto. apply notin_subst; auto. Qed.

Ltac sub_bind_rho L rule s := match goal with
  | Hu : Typing ?G ?u ?A0 |- context [map (subst_sort ?u ?x) ?G1 ++ ?G] =>
    let Hlc := fresh "Hlc" in assert (Hlc : lc_tm u) by (eapply Typing_lc; eauto);
    eapply rule with (L := L \u singleton x \u dom (map (subst_sort u x) G1 ++ G) \u fv_tm_tm_tm u); eauto;
    intros y Hy;
    try (rewrite <- (subst_open_var _ u x y); auto; apply RhoCheck_subst; auto; fail);
    match goal with IH : forall z, z `notin` _ -> forall _ _ _ _ _, _ = _ ++ _ ~ Tm _ ++ _ -> Typing _ _ _ -> _ |- _ =>
      let HH := fresh "HH" in pose proof (IH y ltac:(auto) (y ~ s ++ G1) G x A0 u eq_refl Hu) as HH;
      rewrite ?(subst_open_var _ u x y), ?(subst_open_co_var _ u x y) in HH by auto;
      exact HH end end.

Lemma subst_mut :
 (forall G0 a A, Typing G0 a A -> forall G1 G x A0 u, G0 = G1 ++ x ~ Tm A0 ++ G -> Typing G u A0 ->
     Typing (map (subst_sort u x) G1 ++ G) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x A)) /\
 (forall G0 phi, PropWff G0 phi -> forall G1 G x A0 u, G0 = G1 ++ x ~ Tm A0 ++ G -> Typing G u A0 ->
     PropWff (map (subst_sort u x) G1 ++ G) (tm_subst_tm_constraint u x phi)) /\
 (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall G1 G x A0 u, G0 = G1 ++ x ~ Tm A0 ++ G -> Typing G u A0 ->
     Iso (map (subst_sort u x) G1 ++ G) D (tm_subst_tm_constraint u x p1) (tm_subst_tm_constraint u x p2)) /\
 (forall G0 D a b A R, DefEq G0 D a b A R -> forall G1 G x A0 u, G0 = G1 ++ x ~ Tm A0 ++ G -> Typing G u A0 ->
     DefEq (map (subst_sort u x) G1 ++ G) D (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R) /\
 (forall G0, Ctx G0 -> forall G1 G x A0 u, G0 = G1 ++ x ~ Tm A0 ++ G -> Typing G u A0 ->
     Ctx (map (subst_sort u x) G1 ++ G)).
Proof.
  apply typing_mutind; intros; subst; try sub_spec; dom_fix;
  try (assert (Hlc : lc_tm u) by (eapply Typing_lc; eauto)); simpl;
  rewrite ?(subst_open _ _ _ _ Hlc), ?(subst_open_co_triv _ _ _ Hlc) in *.
  (* Typing *)
  - eapply E_Star; eauto.
  - case_ifs.
    + match goal with Hb : binds _ _ _, HC : Ctx (_ ++ _ :: _) |- _ =>
         pose proof (binds_mid_eq _ _ _ _ _ _ Hb (Ctx_uniq _ HC)) as Heq;
         pose proof (Ctx_mid_type_fresh _ _ _ _ HC) end.
      inversion Heq; subst. rewrite subst_tm_fresh; auto. apply Typing_weaken_front; auto.
    + eapply E_Var; eauto.
      match goal with Hb : binds _ _ _ |- _ => eapply (binds_subst _ _ _ _ u) in Hb; eauto end.
  - sub_bind L E_Pi (Tm A).
  - sub_bind_rho L E_Abs (Tm A).
  - eapply E_App; eauto.
  - eapply E_TApp; eauto using RolePath_subst.
  - eapply E_IApp; eauto.
  - eapply E_Conv; eauto.
  - sub_bind L E_CPi (Co phi).
  - sub_bind L E_CAbs (Co phi).
  - simpl in *; eapply E_CApp; eauto.
  - exfalso; eapply top_Cs; eauto.
  - erewrite subst_nil_typed; eauto. eapply E_Fam; eauto.
  - exfalso; eapply SatApp_false; eauto.
  (* PropWff *)
  - eapply E_Wff; eauto.
  (* Iso *)
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  (* DefEq *)
  - eapply E_Assn; eauto.
    match goal with Hb : binds _ _ _ |- _ => eapply (binds_subst _ _ _ _ u) in Hb; eauto end.
    intro; subst. match goal with Hb : binds _ _ _ |- _ => apply binds_mid_eq in Hb; [discriminate|eauto] end.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto using Beta_subst.
  - sub_bind L E_PiCong (Tm A1).
  - sub_bind_rho L E_AbsCong (Tm A1).
  - eapply E_AppCong; eauto.
  - eapply E_TAppCong; eauto using RolePath_subst.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - sub_bind L E_CPiCong (Co (Eq a1 b1 A1 R)).
  - sub_bind L E_CAbsCong (Co phi1).
  - simpl in *; eapply E_CAppCong; eauto.
  - simpl in *; eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
  - exfalso; eapply SatApp_false; eauto.
  - eapply E_LeftRel with (b := tm_subst_tm_tm u x b) (b' := tm_subst_tm_tm u x b'); eauto;
      try (eapply (CasePath_subst _ _ _ u x) in H; eauto); try (eapply (CasePath_subst _ _ _ u x) in H0; eauto).
  - eapply E_LeftIrrel with (b := tm_subst_tm_tm u x b) (b' := tm_subst_tm_tm u x b'); eauto;
      try (eapply (CasePath_subst _ _ _ u x) in H; eauto); try (eapply (CasePath_subst _ _ _ u x) in H0; eauto).
  - eapply E_Right with (a := tm_subst_tm_tm u x a) (a' := tm_subst_tm_tm u x a'); eauto;
      try (eapply (CasePath_subst _ _ _ u x) in H; eauto); try (eapply (CasePath_subst _ _ _ u x) in H0; eauto).
  - simpl in *; eapply E_CLeft; eauto;
      try (eapply (CasePath_subst _ _ _ u x) in H; eauto); try (eapply (CasePath_subst _ _ _ u x) in H0; eauto).
  (* Ctx *)
  - destruct G1; simpl in *; discriminate.
  - destruct G1 as [|[y s] G1]; simpl in *; inversion H4; subst; auto.
    constructor; eauto. all: try (rewrite dom_app, dom_map; simpl_env in *; fsetdec).
  - destruct G1 as [|[y s] G1]; simpl in *; inversion H4; subst; auto.
    constructor; eauto. all: try (rewrite dom_app, dom_map; simpl_env in *; fsetdec).
Qed.

(* ---- N3 ---- *)

Ltac cs_spec G c := match goal with |- context [?G1 ++ G] =>
  repeat match goal with IH : forall _, _ = _ ++ c ~ _ ++ G -> _ |- _ => specialize (IH G1 eq_refl) end end.

Ltac cs_bind L rule s G c := match goal with |- context [?G1 ++ G] =>
  eapply rule with (L := L \u singleton c \u dom (G1 ++ G)); eauto;
  intros y Hy;
  match goal with IH : forall z, z `notin` _ -> forall _, _ = _ ++ c ~ _ ++ G -> _ |- _ =>
    let HH := fresh "HH" in pose proof (IH y ltac:(auto) (y ~ s ++ G1) eq_refl) as HH; exact HH end end.

Lemma costr_mut : forall (G : context) (c : atom) (a1 b1 A1 : tm) (R1 : role), DefEq G (dom G) a1 b1 A1 R1 ->
 (forall G0 a A, Typing G0 a A -> forall G1, G0 = G1 ++ c ~ Co (Eq a1 b1 A1 R1) ++ G -> Typing (G1 ++ G) a A) /\
 (forall G0 phi, PropWff G0 phi -> forall G1, G0 = G1 ++ c ~ Co (Eq a1 b1 A1 R1) ++ G -> PropWff (G1 ++ G) phi) /\
 (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall G1, G0 = G1 ++ c ~ Co (Eq a1 b1 A1 R1) ++ G -> Iso (G1 ++ G) (D \u dom G) p1 p2) /\
 (forall G0 D a b A R, DefEq G0 D a b A R -> forall G1, G0 = G1 ++ c ~ Co (Eq a1 b1 A1 R1) ++ G -> DefEq (G1 ++ G) (D \u dom G) a b A R) /\
 (forall G0, Ctx G0 -> forall G1, G0 = G1 ++ c ~ Co (Eq a1 b1 A1 R1) ++ G -> Ctx (G1 ++ G)).
Proof.
  intros G c a1 b1 A1 R1 Hd.
  apply typing_mutind; intros; subst; try cs_spec G c; dom_fix.
  (* Typing *)
  - eapply E_Star; eauto.
  - eapply E_Var; eauto. eapply binds_remove_mid; eauto. intro; subst.
    match goal with Hb : binds _ _ _, HC : Ctx _ |- _ => apply binds_mid_eq in Hb; [discriminate | eauto] end.
  - cs_bind L E_Pi (Tm A) G c.
  - cs_bind L E_Abs (Tm A) G c.
  - eapply E_App; eauto.
  - eapply E_TApp; eauto.
  - eapply E_IApp; eauto.
  - eapply E_Conv; eauto.
  - cs_bind L E_CPi (Co phi) G c.
  - cs_bind L E_CAbs (Co phi) G c.
  - eapply E_CApp; eauto.
  - eapply E_Const; eauto.
  - eapply E_Fam; eauto.
  - exfalso; eapply SatApp_false; eauto.
  (* PropWff *)
  - eapply E_Wff; eauto.
  (* Iso *)
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  (* DefEq *)
  - destruct (c0 == c); subst.
    + match goal with Hb : binds _ _ _, HC : Ctx _ |- _ => apply binds_mid_eq in Hb; [|eauto] end.
      match goal with Heq : Co _ = Co _ |- _ => inversion Heq; subst end.
      eapply DefEq_respects. apply DefEq_weaken_front; eauto. intros. fsetdec.
    + eapply E_Assn; eauto. all: try (eapply binds_remove_mid; eauto).
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto.
  - cs_bind L E_PiCong (Tm A0) G c.
  - cs_bind L E_AbsCong (Tm A0) G c.
  - eapply E_AppCong; eauto.
  - eapply E_TAppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - cs_bind L E_CPiCong (Co (Eq a0 b0 A0 R)) G c.
  - cs_bind L E_CAbsCong (Co phi1) G c.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
  - exfalso; eapply SatApp_false; eauto.
  - eapply E_LeftRel with (b := b) (b' := b'); eauto.
  - eapply E_LeftIrrel with (b := b) (b' := b'); eauto.
  - eapply E_Right with (a := a) (a' := a'); eauto.
  - eapply E_CLeft; eauto.
  (* Ctx *)
  - destruct G1; simpl in *; discriminate.
  - destruct G1 as [|[y s] G1]; simpl in *; match goal with Heq : (_ :: _) = _ |- _ => inversion Heq; subst end; auto.
    constructor; eauto. all: try (rewrite dom_app in *; simpl_env in *; fsetdec).
  - destruct G1 as [|[y s] G1]; simpl in *; match goal with Heq : (_ :: _) = _ |- _ => inversion Heq; subst end; auto.
    constructor; eauto. all: try (rewrite dom_app in *; simpl_env in *; fsetdec).
Qed.

(* ---- O ---- *)

Lemma Typing_subst1 : forall L G A v B u,
  (forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm v (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  Typing G u A -> Typing G (open_tm_wrt_tm v u) (open_tm_wrt_tm B u).
Proof.
  intros. pick fresh x. rewrite (subst_intro v u x), (subst_intro B u x); auto.
  pose proof ((proj1 subst_mut) _ _ _ (H x ltac:(auto)) nil G x A u eq_refl H0). simpl in H1. auto.
Qed.

Lemma Typing_costr1 : forall L G a1 b1 A1 R1 a B,
  (forall c, c `notin` L -> Typing (c ~ Co (Eq a1 b1 A1 R1) ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))) ->
  DefEq G (dom G) a1 b1 A1 R1 -> Typing G (open_tm_wrt_co a g_Triv) (open_tm_wrt_co B g_Triv).
Proof.
  intros. pick fresh c. pose proof (H c ltac:(auto)).
  destruct (Typing_cf _ _ _ H1). apply cf_open_co_var in H2. apply cf_open_co_var in H3.
  repeat rewrite (cf_open_co_eq a) in * by auto. repeat rewrite (cf_open_co_eq B) in * by auto.
  apply ((proj1 (costr_mut G c a1 b1 A1 R1 H0)) _ _ _ H1 nil). auto.
Qed.

Definition conv_to G X T := T = X \/ (DefEq G (dom G) X T a_Star Rep /\ Typing G T a_Star).

Lemma conv_to_step : forall G X A B, conv_to G X A -> DefEq G (dom G) A B a_Star Rep -> Typing G B a_Star -> conv_to G X B.
Proof. unfold conv_to; intros. right. destruct H as [?|[? ?]]; subst; split; auto. eapply E_Trans; eauto. Qed.

Lemma inv_UAbs : forall G rho v T, Typing G (a_UAbs rho v) T -> exists A B L,
  (forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm v (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
  Typing G A a_Star /\ (forall x, x `notin` L -> RhoCheck rho x (open_tm_wrt_tm v (a_Var_f x))) /\
  conv_to G (a_Pi rho A B) T.
Proof.
  intros. remember (a_UAbs rho v) as t. induction H; inversion Heqt; subst.
  - exists A, B, L. repeat split; auto. left; auto.
  - destruct IHTyping1 as (A0 & B0 & L & ? & ? & ? & ?); auto. exists A0, B0, L. repeat split; auto.
    eapply conv_to_step; eauto.
Qed.

Lemma inv_UCAbs : forall G a T, Typing G (a_UCAbs a) T -> exists phi B L,
  (forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))) /\
  PropWff G phi /\ conv_to G (a_CPi phi B) T.
Proof.
  intros. remember (a_UCAbs a) as t. induction H; inversion Heqt; subst.
  - destruct IHTyping1 as (phi & B0 & L & ? & ? & ?); auto. exists phi, B0, L. repeat split; auto.
    eapply conv_to_step; eauto.
  - exists phi, B, L. repeat split; auto. left; auto.
Qed.

Lemma inv_Pi : forall G rho A B T, Typing G (a_Pi rho A B) T -> Typing G A a_Star /\
  exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof. intros. remember (a_Pi rho A B) as t. induction H; inversion Heqt; subst; eauto. Qed.

Lemma inv_CPi : forall G phi B T, Typing G (a_CPi phi B) T -> PropWff G phi /\
  exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof. intros. remember (a_CPi phi B) as t. induction H; inversion Heqt; subst; eauto. Qed.

Lemma inv_IApp : forall G b t T, Typing G (a_App b (Rho Irrel) t) T -> t = a_Bullet /\ exists A B a,
  Typing G b (a_Pi Irrel A B) /\ Typing G a A /\ conv_to G (open_tm_wrt_tm B a) T.
Proof.
  intros. remember (a_App b (Rho Irrel) t) as tt. induction H; inversion Heqtt; subst.
  - split; auto. exists A, B, a. repeat split; auto. left; auto.
  - destruct IHTyping1 as (? & A0 & B0 & a0 & ? & ? & ?); auto. split; auto. exists A0, B0, a0. repeat split; auto.
    eapply conv_to_step; eauto.
Qed.

Lemma inv_Fam : forall G F T, Typing G (a_Fam F) T -> F = Fix /\ Ctx G /\ Typing nil FixTy a_Star /\ conv_to G FixTy T.
Proof.
  intros. remember (a_Fam F) as t. induction H; inversion Heqt; subst.
  - destruct IHTyping1 as (? & ? & ? & ?); auto. repeat split; auto. eapply conv_to_step; eauto.
  - exfalso; eapply top_Cs; eauto.
  - top_ax. repeat split; auto. left; auto.
Qed.

Lemma reduction_fv : forall a b R, reduction_in_one a b R -> fv_tm_tm_tm b [<=] fv_tm_tm_tm a.
Proof.
  intros. induction H; simpl.
  - pick fresh x. specialize (H0 x ltac:(auto)).
    pose proof (fv_open_low a' (a_Var_f x)). pose proof (fv_open_up a (a_Var_f x)). simpl in *. fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - pose proof H as Hb0. apply Beta_inv in H. destruct H as [(?&?&?&?&?&?&?)|[(?&?&?&?)|[(?&?&?&?&?&?)|(?&?&?&?&?&?)]]]; subst; simpl.
    + pose proof (fv_open_up x0 x1). fsetdec.
    + pose proof ((proj1 fv_open_co_upper) x 0 g_Triv). simpl in *. unfold open_tm_wrt_co. fsetdec.
    + unfold fixrhs. simpl. fsetdec.
    + inversion Hb0; subst; try (top_ax; match_fix; discriminate); try (exfalso; eapply AppsPath_false; eauto; fail); simpl; fsetdec.
Qed.

(* ---- P ---- *)

Lemma open_lc_id : forall t u, lc_tm t -> open_tm_wrt_tm t u = t.
Proof. intros. apply dt0_open_id. apply lc_dt; auto. Qed.

Lemma open_irrel_eq : forall v x t1 t2, x `notin` fv_tm_tm_tm v -> x `notin` fv_tm_tm_tm (open_tm_wrt_tm v (a_Var_f x)) ->
  open_tm_wrt_tm v t1 = open_tm_wrt_tm v t2.
Proof. intros. rewrite (subst_intro v t1 x), (subst_intro v t2 x); auto. rewrite !subst_tm_fresh; auto. Qed.

Lemma Typing_Star : forall G, Ctx G -> Typing G a_Star a_Star.
Proof. intros. constructor; auto. Qed.

Lemma typing_arrow : forall G a0 b0, Typing G a0 a_Star -> Typing G b0 a_Star -> Typing G (a_Pi Rel a0 b0) a_Star.
Proof.
  intros. assert (lc_tm b0) by (eapply Typing_lc; eauto).
  apply E_Pi with (L := dom G); auto. intros.
  rewrite open_lc_id; auto. apply Typing_weaken_front; auto. constructor; eauto.
Qed.

Lemma conv_typing : forall G t X T, Typing G t X -> conv_to G X T -> Typing G t T.
Proof. unfold conv_to. intros. destruct H0 as [?|[? ?]]; subst; auto. eapply E_Conv; eauto. Qed.

Lemma pi_conv_typing_star : forall G rho A B, conv_to G (a_Pi rho A B) (a_Pi rho A B) \/ True -> True.
Proof. auto. Qed.

(* Beta for a UAbs applied *)
Lemma pres_beta_abs : forall G rho v A B a a',
  Typing G (a_UAbs rho v) (a_Pi rho A B) -> Typing G a A ->
  (rho = Rel /\ a' = a) \/ (rho = Irrel /\ a' = a_Bullet) ->
  Typing G (open_tm_wrt_tm v a') (open_tm_wrt_tm B a).
Proof.
  intros. destruct (inv_UAbs _ _ _ _ H) as (A' & B' & L & Hb & HA' & Hrho & Hc).
  assert (Hsub : Typing G a A' -> Typing G (open_tm_wrt_tm v a') (open_tm_wrt_tm B' a)).
  { intros Ha. destruct H1 as [[? ?]|[? ?]]; subst. eapply Typing_subst1; eauto.
    pick fresh x. specialize (Hrho x ltac:(auto)). inversion Hrho; subst.
    rewrite (open_irrel_eq v x a_Bullet a); auto. eapply Typing_subst1; eauto. }
  destruct Hc as [Heq|[Hd HT]].
  - inversion Heq; subst. apply Hsub; auto.
  - assert (Ha' : Typing G a A').
    { eapply E_Conv; eauto. apply E_Sym. eapply E_PiFst; eauto. }
    pose proof (Hsub Ha') as Hs.
    destruct (inv_Pi _ _ _ _ _ HT) as [HA [L2 HB]].
    eapply E_Conv; eauto.
    + eapply E_PiSnd; eauto. apply E_Refl; auto.
    + replace a_Star with (open_tm_wrt_tm a_Star a) by auto. eapply Typing_subst1; eauto.
Qed.

Lemma pres_beta_cabs : forall G a' a b A R B1,
  Typing G (a_UCAbs a') (a_CPi (Eq a b A R) B1) -> DefEq G (dom G) a b A R ->
  Typing G (open_tm_wrt_co a' g_Triv) (open_tm_wrt_co B1 g_Triv).
Proof.
  intros. destruct (inv_UCAbs _ _ _ H) as (phi & B' & L & Hb & Hp & Hc).
  destruct Hc as [Heq|[Hd HT]].
  - inversion Heq; subst. eapply Typing_costr1; eauto.
  - destruct phi as [a2 b2 A2 R2].
    assert (Hd2 : DefEq G (dom G) a2 b2 A2 R2).
    { eapply E_Cast with (a := a) (b := b) (A := A) (R := R). exact H0. eapply E_CPiFst. apply E_Sym. exact Hd. }
    pose proof (Typing_costr1 _ _ _ _ _ _ _ _ Hb Hd2) as Hs.
    destruct (inv_CPi _ _ _ _ HT) as [Hp2 [L2 HB]].
    eapply E_Conv; eauto.
    + eapply E_CPiSnd; eauto.
    + replace a_Star with (open_tm_wrt_co a_Star g_Triv) by auto.
      eapply (Typing_costr1 L2 G a b A R B1 a_Star); eauto.
Qed.

Definition FixBody := a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1).

Lemma open_FixBody : forall a0, open_tm_wrt_tm FixBody a0 = a_Pi Rel (a_Pi Rel a0 a0) a0.
Proof. intros. reflexivity. Qed.

Lemma pres_fix : forall G t1 A B u,
  Typing G (a_App (a_Fam Fix) (Rho Irrel) t1) (a_Pi Rel A B) -> Typing G u A ->
  Typing G (fixrhs u) (open_tm_wrt_tm B u).
Proof.
  intros. destruct (inv_IApp _ _ _ _ H) as (? & A0 & B0 & a0 & HF & Ha0 & Hc); subst.
  destruct (inv_Fam _ _ _ HF) as (_ & HG & HFT & HcF).
  assert (Hlc0 : lc_tm a0) by (eapply Typing_lc; eauto).
  assert (Hlcu : lc_tm u) by (eapply Typing_lc; eauto).
  (* a0 : Star and X ~ Pi Rel A B *)
  assert (HS : Typing G a0 a_Star /\ conv_to G (a_Pi Rel (a_Pi Rel a0 a0) a0) (a_Pi Rel A B)).
  { destruct HcF as [Heq|[HdF HTF]].
    - unfold FixTy in Heq. inversion Heq; subst. split; auto.
    - unfold FixTy in HdF. fold FixBody in HdF.
      assert (Hs : Typing G a0 a_Star).
      { eapply E_Conv; eauto. apply E_Sym. eapply E_PiFst; eauto. apply Typing_Star; auto. }
      split; auto.
      assert (HX : DefEq G (dom G) (a_Pi Rel (a_Pi Rel a0 a0) a0) (open_tm_wrt_tm B0 a0) a_Star Rep).
      { rewrite <- open_FixBody. eapply E_PiSnd; eauto. apply E_Refl; auto. }
      destruct (inv_Pi _ _ _ _ _ HTF) as [HA0 [L0 HB0]].
      assert (HT0 : Typing G (open_tm_wrt_tm B0 a0) a_Star).
      { replace a_Star with (open_tm_wrt_tm a_Star a0) by auto. eapply Typing_subst1; eauto. }
      destruct Hc as [Heq|[Hd HT]].
      + rewrite Heq. right; split; auto.
      + right; split; auto. eapply E_Trans; eauto. }
  destruct HS as [Ha0s HX].
  assert (HXT : Typing G (a_Pi Rel (a_Pi Rel a0 a0) a0) a_Star) by (apply typing_arrow; auto; apply typing_arrow; auto).
  assert (HXd : DefEq G (dom G) (a_Pi Rel (a_Pi Rel a0 a0) a0) (a_Pi Rel A B) a_Star Rep /\ Typing G (a_Pi Rel A B) a_Star).
  { destruct HX as [Heq|[? ?]]. inversion Heq; subst. split; auto. apply E_Refl; auto. split; auto. }
  destruct HXd as [HXd HPT].
  assert (Hd1 : DefEq G (dom G) (a_Pi Rel a0 a0) A a_Star Rep) by (eapply E_PiFst; eauto).
  assert (Hu' : Typing G u (a_Pi Rel a0 a0)).
  { eapply E_Conv. exact H0. apply E_Sym; exact Hd1. apply typing_arrow; auto. }
  assert (Hd2 : DefEq G (dom G) a0 (open_tm_wrt_tm B u) a_Star Rep).
  { rewrite <- (open_lc_id a0 u); auto. eapply E_PiSnd; eauto. apply E_Refl; auto. }
  assert (T1 : Typing G (a_Fam Fix) (a_Pi Irrel a_Star FixBody)) by (eapply E_Fam; eauto).
  assert (T2 : Typing G (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (a_Pi Rel (a_Pi Rel a0 a0) a0)).
  { rewrite <- open_FixBody. eapply E_IApp; eauto. }
  assert (T4 : Typing G (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) u) a0).
  { rewrite <- (open_lc_id a0 u); auto. eapply E_App; eauto. }
  assert (T5 : Typing G (fixrhs u) a0).
  { unfold fixrhs. rewrite <- (open_lc_id a0 (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) u)); auto.
    eapply E_App; eauto. }
  destruct (inv_Pi _ _ _ _ _ HPT) as [HA [L2 HB]].
  eapply E_Conv; eauto.
  replace a_Star with (open_tm_wrt_tm a_Star u) by auto. eapply Typing_subst1; eauto.
Qed.

Ltac beta_inv_all := match goal with Hb : Beta _ _ _ |- _ => let Hbeta := fresh "Hbeta" in pose proof Hb as Hbeta; apply Beta_inv in Hb;
  destruct Hb as [(?rho & ?v & ?c & ?Heq & ?Heq' & ?Hlc & ?Hv)|[(?a0 & ?Heq & ?Heq' & ?Hlc)|[(?t1 & ?u & ?Heq & ?Hl1 & ?Hl2 & ?Heq')|(?a0 & ?F & ?Apps & ?b1 & ?b2 & ?Heq)]]] end.

Lemma pres_abs_case : forall L L0 G A B a a' R D,
  (forall x, x `notin` L -> forall a' R D, reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) a' R ->
      Typing (x ~ Tm A ++ G) a' (open_tm_wrt_tm B (a_Var_f x)) /\ DefEq (x ~ Tm A ++ G) D (open_tm_wrt_tm a (a_Var_f x)) a' (open_tm_wrt_tm B (a_Var_f x)) R) ->
  Typing G A a_Star ->
  (forall x, x `notin` L -> RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))) ->
  (forall x, x `notin` L0 -> reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R) ->
  Typing G (a_UAbs Irrel a') (a_Pi Irrel A B) /\ DefEq G D (a_UAbs Irrel a) (a_UAbs Irrel a') (a_Pi Irrel A B) R.
Proof.
  intros L L0 G A B a a' R D IH HA Hrho Hred.
  assert (Hrc : forall x, x `notin` L \u L0 -> RhoCheck Irrel x (open_tm_wrt_tm a' (a_Var_f x))).
  { intros x Hx. constructor. pose proof (reduction_fv _ _ _ (Hred x ltac:(auto))).
    specialize (Hrho x ltac:(auto)). inversion Hrho; subst. fsetdec. }
  split.
  - eapply E_Abs with (L := L \u L0); auto. intros. eapply IH; eauto.
  - eapply E_AbsCong with (L := L \u L0); auto. intros. eapply IH; eauto.
Qed.

Lemma pres_aux : forall G a A, Typing G a A -> forall a' R D, reduction_in_one a a' R -> Typing G a' A /\ DefEq G D a a' A R.
Proof.
  intros G a A H. induction H; intros a'' R0 D0 Hr.
  - inversion Hr; subst. beta_inv_all; discriminate.
  - inversion Hr; subst. beta_inv_all; discriminate.
  - inversion Hr; subst. beta_inv_all; discriminate.
  - inversion Hr; subst.
    + eapply pres_abs_case; eauto.
    + beta_inv_all; discriminate.
  - inversion Hr; subst.
    + match goal with Hr' : reduction_in_one _ _ _ |- _ => destruct (IHTyping1 _ _ D0 Hr') as [? ?] end. split.
      * eapply E_App; eauto.
      * eapply E_AppCong; eauto. apply E_Refl; auto.
    + beta_inv_all; try discriminate.
      inversion Heq; subst. split.
      * eapply pres_beta_abs; eauto.
      * eapply E_Beta; [eapply E_App; eauto | eapply pres_beta_abs; eauto | eauto].
  - inversion Hr; subst.
    + exfalso. destruct (RolePath_inv _ _ H1) as [Hvp [?|[? ?]]]; try discriminate.
      eapply ValuePath_not_fix_no_red; eauto.
    + beta_inv_all; try discriminate.
      inversion Heq; subst. assert (Typing G (fixrhs u) (open_tm_wrt_tm B u)) by (eapply pres_fix; eauto).
      split; auto. apply E_Beta; auto. eapply E_TApp; eauto.
  - inversion Hr; subst.
    + match goal with Hr' : reduction_in_one _ _ _ |- _ => destruct (IHTyping1 _ _ D0 Hr') as [? ?] end. split.
      * eapply E_IApp; eauto.
      * eapply E_IAppCong; eauto.
    + beta_inv_all; try discriminate.
      inversion Heq; subst. split.
      * eapply pres_beta_abs; eauto.
      * eapply E_Beta; [eapply E_IApp; eauto | eapply pres_beta_abs; eauto | eauto].
  - destruct (IHTyping1 _ _ D0 Hr) as [? ?]. split.
    + eapply E_Conv; eauto.
    + eapply E_EqConv; eauto.
  - inversion Hr; subst. beta_inv_all; discriminate.
  - inversion Hr; subst. beta_inv_all; discriminate.
  - inversion Hr; subst.
    + match goal with Hr' : reduction_in_one _ _ _ |- _ => destruct (IHTyping _ _ D0 Hr') as [? ?] end. split.
      * eapply E_CApp; eauto.
      * eapply E_CAppCong; eauto.
    + beta_inv_all; try discriminate.
      inversion Heq; subst. split.
      * eapply pres_beta_cabs; eauto.
      * eapply E_Beta; [eapply E_CApp; eauto | eapply pres_beta_cabs; eauto | eauto].
  - inversion Hr; subst. beta_inv_all; discriminate.
  - inversion Hr; subst. beta_inv_all; discriminate.
  - exfalso; eapply SatApp_false; eauto.
Qed.

Lemma reduction_preservation_proof : forall a a' R, reduction_in_one a a' R -> forall G A D,
      Typing G a A -> Typing G a' A /\ DefEq G D a a' A R.
Proof. intros. eapply pres_aux; eauto. Qed.

Theorem reduction_preservation : forall a a' R, reduction_in_one a a' R -> forall G A D,
      Typing G a A -> Typing G a' A /\ DefEq G D a a' A R.
Proof. intros. eapply pres_aux; eauto. Qed.

(* ---- Q ---- *)

Definition nomctx (W : role_context) := forall x R, binds x R W -> R = Nom.

Lemma nomctx_cons : forall x W, nomctx W -> nomctx (x ~ Nom ++ W).
Proof. unfold nomctx; intros. inversion H0 as [Heq|Hb]. inversion Heq; auto. eauto. Qed.

Lemma nomctx_ctx_nom : forall G, nomctx (ctx_nom G).
Proof.
  induction G as [|[y s] G]; simpl; unfold nomctx; intros. inversion H.
  destruct s; simpl in *; [inversion H as [Heq|Hb]; [inversion Heq; auto | eapply IHG; eauto] | eapply IHG; eauto].
Qed.

Lemma roleing_nom_any : forall W t R, roleing W t R -> nomctx W -> forall R', roleing W t R'.
Proof.
  intros W t R H. induction H; intros Hn R'.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto. apply Hn in H0. subst. auto.
  - eapply role_a_Abs. intros. apply H0; auto. apply nomctx_cons; auto.
  - constructor; auto.
  - constructor; auto.
  - eapply role_a_Pi; [auto|]. intros. apply H1; auto. apply nomctx_cons; auto.
  - eapply role_a_CPi; [auto | auto | auto |]. intros. apply H3; auto.
  - eapply role_a_CAbs. intros. apply H0; auto.
  - constructor; auto.
  - eapply role_a_Const; eauto.
  - eapply role_a_Fam; eauto.
  - constructor; auto.
Qed.

Lemma rn : forall G t R R', roleing (ctx_nom G) t R -> roleing (ctx_nom G) t R'.
Proof. intros. eapply roleing_nom_any; eauto. apply nomctx_ctx_nom. Qed.

Definition con_rol (W : role_context) (phi : constraint) : Prop :=
  match phi with Eq a b A R => roleing W a Nom /\ roleing W b Nom /\ roleing W A Nom end.

Definition sort_rol (W : role_context) (s : sort) : Prop :=
  match s with Tm A => roleing W A Nom | Co phi => con_rol W phi end.

Lemma r_pi_inv : forall W rho A B R, roleing W (a_Pi rho A B) R ->
  roleing W A R /\ exists L, forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) R.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma r_open : forall L W B a R, (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) R) ->
  roleing W a Nom -> roleing W (open_tm_wrt_tm B a) R.
Proof.
  intros. pick fresh x. rewrite (subst_intro B a x); auto.
  rewrite_env (nil ++ W). eapply roleing_subst; eauto.
Qed.

Lemma r_co_body : forall L W B R, (forall c, c `notin` L -> roleing W (open_tm_wrt_co B (g_Var_f c)) R) -> roleing W B R.
Proof.
  intros. pick fresh c. specialize (H c ltac:(auto)).
  assert (cf_tm B) by (eapply cf_open_co_var; eapply roleing_cf; eauto).
  rewrite cf_open_co_eq in H; auto.
Qed.

Lemma r_cpi_inv : forall W a b A R1 B R, roleing W (a_CPi (Eq a b A R1) B) R ->
  roleing W a R1 /\ roleing W b R1 /\ roleing W A Rep /\ roleing W B R /\ cf_tm B.
Proof.
  intros. inversion H; subst.
  match goal with Hb : forall c, c `notin` _ -> roleing _ _ _ |- _ => pose proof (r_co_body _ _ _ _ Hb) end.
  repeat split; auto. eapply roleing_cf; eauto.
Qed.

Lemma r_open_co_triv : forall W B R, roleing W B R -> roleing W (open_tm_wrt_co B g_Triv) R.
Proof. intros. rewrite cf_open_co_eq; auto. eapply roleing_cf; eauto. Qed.


Lemma sort_rol_weaken : forall W s x, sort_rol W s -> uniq (x ~ Nom ++ W) -> sort_rol (x ~ Nom ++ W) s.
Proof.
  intros. destruct s as [A|[a b A R]]; unfold sort_rol, con_rol in *; dands; repeat split; apply roleing_weaken_front; auto.
Qed.

Lemma roleing_nil_weaken : forall W t R, roleing nil t R -> uniq W -> roleing W t R.
Proof. intros. rewrite_env (W ++ nil). apply roleing_weaken_front; simpl_env; auto. Qed.

Ltac rn_any := match goal with H : roleing (ctx_nom ?G) ?t _ |- roleing (ctx_nom ?G) ?t _ => eapply rn; exact H end.
Ltac rn_to R := match goal with H : roleing (ctx_nom ?G) ?t _ |- roleing (ctx_nom ?G) ?t R => eapply rn; exact H end.

Ltac pi_open := match goal with H : roleing _ (a_Pi _ _ ?B) _ |- roleing _ (open_tm_wrt_tm ?B _) _ =>
  let L := fresh "L" in let HB := fresh "HB" in destruct (r_pi_inv _ _ _ _ _ H) as [_ [L HB]]; eapply r_open; eauto end.
Ltac cpi_triv := match goal with H : roleing _ (a_CPi (Eq _ _ _ _) ?B) _ |- roleing _ (open_tm_wrt_co ?B g_Triv) _ =>
  let HH := fresh in destruct (r_cpi_inv _ _ _ _ _ _ _ H) as (_ & _ & _ & HH & _); apply r_open_co_triv; exact HH end.
Ltac pi_fst := match goal with H : roleing _ (a_Pi _ ?A _) _ |- roleing _ ?A _ =>
  let HH := fresh in destruct (r_pi_inv _ _ _ _ _ H) as [HH _]; exact HH end.
Ltac cpi_comp := match goal with H : roleing _ (a_CPi (Eq _ _ _ _) _) _ |- _ =>
  let H1 := fresh in let H2 := fresh in let H3 := fresh in
  destruct (r_cpi_inv _ _ _ _ _ _ _ H) as (H1 & H2 & H3 & _); clear H end.

Lemma rreg_mut :
 (forall G a A, Typing G a A -> roleing (ctx_nom G) a Nom /\ roleing (ctx_nom G) A Nom) /\
 (forall G phi, PropWff G phi -> con_rol (ctx_nom G) phi) /\
 (forall G D p1 p2, Iso G D p1 p2 -> con_rol (ctx_nom G) p1 /\ con_rol (ctx_nom G) p2) /\
 (forall G D a b A R, DefEq G D a b A R -> roleing (ctx_nom G) a Nom /\ roleing (ctx_nom G) b Nom /\ roleing (ctx_nom G) A Nom) /\
 (forall G, Ctx G -> uniq (ctx_nom G) /\ forall x s, binds x s G -> sort_rol (ctx_nom G) s).
Proof.
  apply typing_mutind; intros; simpl in *; dands.
  (* Typing *)
  - split; constructor; auto.
  - split. econstructor; eauto using ctx_nom_binds. match goal with HC : forall x s, binds x s _ -> _, Hb : binds _ _ _ |- _ => apply HC in Hb; auto end.
  - split. eapply role_a_Pi; eauto. intros; eapply H0; eauto. constructor. eapply roleing_uniq; eauto.
  - split. eapply role_a_Abs. intros; eapply H0; eauto.
    eapply role_a_Pi; eauto. intros; eapply H0; eauto.
  - split. constructor; auto. pi_open.
  - split. constructor; auto. rn_to (param R Nom). pi_open.
  - split. constructor; auto. constructor. eapply roleing_uniq; eauto.
    pi_open.
  - split; auto.
  - destruct phi as [a b A R]. simpl in *. dands. split.
    eapply role_a_CPi; try rn_to R; try rn_to Rep. intros; eapply H0; eauto.
    constructor. eapply roleing_uniq; eauto.
  - destruct phi as [a0 b A R]. simpl in *. dands. split.
    eapply role_a_CAbs. intros; eapply H0; eauto.
    eapply role_a_CPi; try rn_to R; try rn_to Rep. intros; eapply H0; eauto.
  - split. constructor; auto. cpi_triv.
  - exfalso; eapply top_Cs; eauto.
  - split. eapply role_a_Fam; eauto. apply roleing_nil_weaken; auto.
  - exfalso; eapply SatApp_false; eauto.
  (* PropWff *)
  - repeat split; auto.
  (* Iso *)
  - repeat split; auto.
  - repeat split; auto.
  - repeat cpi_comp.
    repeat split; eapply rn; eauto.
  (* DefEq *)
  - match goal with HC : forall x s, binds x s _ -> _, Hb : binds _ _ _ |- _ => apply HC in Hb; simpl in Hb; auto end.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto. all: try (constructor; eapply roleing_uniq; eauto).
  - repeat split. eapply role_a_Abs. intros; eapply H0; eauto.
    eapply role_a_Abs. intros; eapply H0; eauto.
    eapply role_a_Pi; eauto. intros; eapply H0; eauto.
  - repeat split; try (constructor; auto). pi_open.
  - repeat split; try (constructor; auto; rn_any); auto; pi_open.
  - repeat split; try (constructor; auto; constructor; eapply roleing_uniq; eauto).
    pi_open.
  - repeat split; try pi_fst. all: constructor; eapply roleing_uniq; eauto.
    (* *)
  - repeat split; try pi_open. all: constructor; eapply roleing_uniq; eauto.
    (* *)
  - repeat split; auto. all: try (constructor; eapply roleing_uniq; eauto).
  - destruct phi1 as [a1 b1 A1 R1]. simpl in *. dands. repeat split.
    eapply role_a_CAbs. intros; eapply H0; eauto.
    eapply role_a_CAbs. intros; eapply H0; eauto.
    eapply role_a_CPi; try rn_to R1; try rn_to Rep. intros; eapply H0; eauto.
  - repeat split; try (constructor; auto).
    cpi_triv.
  - repeat split; try cpi_triv. all: constructor; eapply roleing_uniq; eauto.
    (* *)
    (* *)
  - simpl in *. dands. repeat split; auto.
  - repeat split; auto.
  - simpl in *. dands. repeat split; auto. constructor. eapply roleing_uniq; eauto.
  - exfalso; eapply SatApp_false; eauto.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto.
  (* Ctx *)
  - split; auto. intros. inversion H.
  - assert (Hux : uniq (x ~ Nom ++ ctx_nom G)) by (constructor; auto; pose proof (ctx_nom_dom G); fsetdec).
    split. auto.
    intros y s Hb. inversion Hb as [Heq|Hb']. inversion Heq; subst. simpl.
    rewrite_env (y ~ Nom ++ ctx_nom G). apply roleing_weaken_front; auto.
    rewrite_env (x ~ Nom ++ ctx_nom G). apply sort_rol_weaken; auto.
    match goal with HC : forall z w, binds z w G -> _ |- _ => eapply HC; eassumption end.
  - split; auto. intros y s Hb. inversion Hb as [Heq|Hb']. inversion Heq; subst. simpl. auto. eauto.
Qed.

(* ---- Q2 ---- *)

Inductive mpar (W : role_context) : tm -> tm -> role -> Prop :=
 | mp_refl : forall a R, roleing W a R -> mpar W a a R
 | mp_step : forall a b c R, Par W a b R -> mpar W b c R -> mpar W a c R.
#[global] Hint Constructors mpar : core.

Definition joins W a b R := exists c, mpar W a c R /\ mpar W b c R.

Lemma mpar_roleing : forall W a b R, mpar W a b R -> roleing W a R /\ roleing W b R.
Proof. intros. induction H; dands; eauto. Qed.
Lemma mpar_roleing1 : forall W a b R, mpar W a b R -> roleing W a R.
Proof. intros. edestruct mpar_roleing; eauto. Qed.
Lemma mpar_roleing2 : forall W a b R, mpar W a b R -> roleing W b R.
Proof. intros. edestruct mpar_roleing; eauto. Qed.
#[global] Hint Resolve mpar_roleing1 mpar_roleing2 : core.

Lemma mpar_trans : forall W a b c R, mpar W a b R -> mpar W b c R -> mpar W a c R.
Proof. intros. induction H; eauto. Qed.

Lemma mpar_one : forall W a b R, Par W a b R -> mpar W a b R.
Proof. intros. eapply mp_step; eauto. Qed.

Lemma strip : forall W a b c R, Par W a b R -> mpar W a c R -> exists d, mpar W b d R /\ Par W c d R.
Proof.
  intros W a b c R H1 H2. revert b H1. induction H2; intros.
  - exists b. split; eauto.
  - destruct (diamond _ _ _ _ H b0 H1) as (e & He1 & He2).
    destruct (IHmpar e He1) as (d & Hd1 & Hd2).
    exists d. split; eauto.
Qed.

Lemma mpar_confluence : forall W a b c R, mpar W a b R -> mpar W a c R -> exists d, mpar W b d R /\ mpar W c d R.
Proof.
  intros W a b c R H1. revert c. induction H1; intros.
  - exists c. split; eauto.
  - destruct (strip _ _ _ _ _ H H0) as (e & He1 & He2).
    destruct (IHmpar e He1) as (d & Hd1 & Hd2).
    exists d. split; eauto.
Qed.

Lemma joins_sym : forall W a b R, joins W a b R -> joins W b a R.
Proof. unfold joins; intros. destruct H as (c & ? & ?). eauto. Qed.

Lemma joins_trans : forall W a b c R, joins W a b R -> joins W b c R -> joins W a c R.
Proof.
  unfold joins; intros. destruct H as (d & ? & ?). destruct H0 as (e & ? & ?).
  destruct (mpar_confluence _ _ _ _ _ H1 H0) as (f & ? & ?).
  exists f. split; eapply mpar_trans; eauto.
Qed.

Lemma joins_refl : forall W a R, roleing W a R -> joins W a a R.
Proof. unfold joins; intros. eauto. Qed.

Lemma mpar_sub : forall W a b R1, mpar W a b R1 -> forall R2, SubRole R1 R2 -> mpar W a b R2.
Proof. intros W a b R1 H. induction H; intros; eauto using roleing_sub, Par_sub. Qed.

Lemma joins_sub : forall W a b R1 R2, joins W a b R1 -> SubRole R1 R2 -> joins W a b R2.
Proof. unfold joins; intros. destruct H as (c & ? & ?). exists c; split; eapply mpar_sub; eauto. Qed.

Lemma roleing_app : forall W a nu b R, roleing W a R -> roleing W b (app_role nu R) -> roleing W (a_App a nu b) R.
Proof. intros. destruct nu; simpl in *; constructor; auto. Qed.

Lemma mpar_app_l : forall W a a' nu b R, mpar W a a' R -> roleing W b (app_role nu R) ->
  mpar W (a_App a nu b) (a_App a' nu b) R.
Proof. intros. induction H. apply mp_refl. apply roleing_app; auto. eapply mp_step; [apply Par_App; [eassumption | apply Par_Refl; auto] | auto]. Qed.

Lemma mpar_app_r : forall W a nu b b' R, roleing W a R -> mpar W b b' (app_role nu R) ->
  mpar W (a_App a nu b) (a_App a nu b') R.
Proof.
  intros. remember (app_role nu R) as R'. induction H0; subst.
  apply mp_refl. apply roleing_app; auto. eapply mp_step; [apply Par_App; [apply Par_Refl; auto | eassumption] | auto].
Qed.

Lemma mpar_app : forall W a a' nu b b' R, mpar W a a' R -> mpar W b b' (app_role nu R) ->
  mpar W (a_App a nu b) (a_App a' nu b') R.
Proof. intros. eapply mpar_trans. apply mpar_app_l; eauto. apply mpar_app_r; eauto. Qed.

Lemma mpar_capp : forall W a a' R, mpar W a a' R -> mpar W (a_CApp a g_Triv) (a_CApp a' g_Triv) R.
Proof. intros. induction H. apply mp_refl. constructor; auto. eapply mp_step; [apply Par_CApp; eassumption | auto]. Qed.

Lemma mpar_pi_l : forall W rho A A' B R L, mpar W A A' R ->
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) R) ->
  mpar W (a_Pi rho A B) (a_Pi rho A' B) R.
Proof.
  intros. induction H. apply mp_refl. eapply role_a_Pi; eauto.
  eapply mp_step; [eapply Par_Pi; [eassumption | intros; apply Par_Refl; eauto] | auto].
Qed.

Lemma mpar_pi_close : forall W x rho A B t' R, x `notin` fv_tm_tm_tm B \u dom W -> roleing W A R ->
  mpar (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) t' R ->
  mpar W (a_Pi rho A B) (a_Pi rho A (close_tm x t')) R.
Proof.
  intros W x rho A B t' R Hx HA H. remember (open_tm_wrt_tm B (a_Var_f x)) as t. revert B Hx Heqt.
  induction H; intros; subst.
  - apply mpar_one. eapply par_pi_close; eauto; apply Par_Refl; auto.
  - eapply mp_step. eapply par_pi_close; eauto; apply Par_Refl; auto.
    apply IHmpar; auto. pose proof (fv_close_tm b x). fsetdec.
    rewrite open_close_tm; eauto.
Qed.

Lemma mpar_abs_close : forall W x rho B t' R, x `notin` fv_tm_tm_tm B \u dom W ->
  mpar (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) t' R ->
  mpar W (a_UAbs rho B) (a_UAbs rho (close_tm x t')) R.
Proof.
  intros W x rho B t' R Hx H. remember (open_tm_wrt_tm B (a_Var_f x)) as t. revert B Hx Heqt.
  induction H; intros; subst.
  - apply mpar_one. eapply par_abs_close; eauto; apply Par_Refl; auto.
  - eapply mp_step. eapply par_abs_close; eauto.
    apply IHmpar. pose proof (fv_close_tm b x). fsetdec.
    rewrite open_close_tm; eauto.
Qed.

Lemma roleing_ucabs : forall W a R, roleing W a R -> roleing W (a_UCAbs a) R.
Proof. intros. apply role_a_CAbs with (L := empty). intros. rewrite cf_open_co_eq; eauto using roleing_cf. Qed.

Lemma roleing_cpi : forall W a b A R1 B R, roleing W a R1 -> roleing W b R1 -> roleing W A Rep -> roleing W B R ->
  roleing W (a_CPi (Eq a b A R1) B) R.
Proof. intros. apply role_a_CPi with (L := empty); auto. intros. rewrite cf_open_co_eq; eauto using roleing_cf. Qed.

Lemma mpar_ucabs : forall W a a' R, mpar W a a' R -> mpar W (a_UCAbs a) (a_UCAbs a') R.
Proof. intros. induction H. apply mp_refl. apply roleing_ucabs; auto. eapply mp_step; [apply par_ucabs; eassumption | auto]. Qed.

Lemma mpar_cpi : forall W a b A R1 B a' b' A' B' R,
  mpar W A A' Rep -> mpar W a a' R1 -> mpar W b b' R1 -> mpar W B B' R ->
  mpar W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a' b' A' R1) B') R.
Proof.
  intros.
  assert (Ra : roleing W a R1) by eauto. assert (Ra' : roleing W a' R1) by eauto.
  assert (Rb : roleing W b R1) by eauto. assert (Rb' : roleing W b' R1) by eauto.
  assert (RA : roleing W A Rep) by eauto. assert (RA' : roleing W A' Rep) by eauto.
  assert (RB : roleing W B R) by eauto. assert (RB' : roleing W B' R) by eauto.
  assert (S1 : mpar W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a b A' R1) B) R).
  { clear - Ra Rb RB H. remember Rep as RR. induction H; subst. apply mp_refl; apply roleing_cpi; eauto.
    match goal with Hp : Par W _ ?y _ |- _ => eapply mp_step with (b := a_CPi (Eq a b y R1) B); [apply par_cpi; [exact Hp | apply Par_Refl; auto | apply Par_Refl; auto | apply Par_Refl; auto] | apply IHmpar; auto] end. }
  assert (S2 : mpar W (a_CPi (Eq a b A' R1) B) (a_CPi (Eq a' b A' R1) B) R).
  { clear - Rb RA' RB H0. remember R1 as RR. induction H0; subst. apply mp_refl; apply roleing_cpi; eauto.
    match goal with Hp : Par W _ ?y _ |- _ => eapply mp_step with (b := a_CPi (Eq y b A' R1) B); [apply par_cpi; [apply Par_Refl; auto | exact Hp | apply Par_Refl; auto | apply Par_Refl; auto] | apply IHmpar; auto] end. }
  assert (S3 : mpar W (a_CPi (Eq a' b A' R1) B) (a_CPi (Eq a' b' A' R1) B) R).
  { clear - Ra' RA' RB H1. remember R1 as RR. induction H1; subst. apply mp_refl; apply roleing_cpi; eauto.
    match goal with Hp : Par W _ ?y _ |- _ => eapply mp_step with (b := a_CPi (Eq a' y A' R1) B); [apply par_cpi; [apply Par_Refl; auto | apply Par_Refl; auto | exact Hp | apply Par_Refl; auto] | apply IHmpar; auto] end. }
  assert (S4 : mpar W (a_CPi (Eq a' b' A' R1) B) (a_CPi (Eq a' b' A' R1) B') R).
  { clear - Ra' Rb' RA' H2. remember R as RR. induction H2; subst. apply mp_refl; apply roleing_cpi; eauto.
    match goal with Hp : Par W _ ?y _ |- _ => eapply mp_step with (b := a_CPi (Eq a' b' A' R1) y); [apply par_cpi; [apply Par_Refl; auto | apply Par_Refl; auto | apply Par_Refl; auto | exact Hp] | apply IHmpar; auto] end. }
  eauto using mpar_trans.
Qed.

(* ---- Q3 ---- *)

Lemma mpar_subst1 : forall W x t t' R u, mpar (x ~ Nom ++ W) t t' R -> roleing W u Nom ->
  mpar W (tm_subst_tm_tm u x t) (tm_subst_tm_tm u x t') R.
Proof.
  intros. induction H.
  - apply mp_refl. rewrite_env (nil ++ W). eapply roleing_subst; eauto.
  - eapply mp_step; eauto. rewrite_env (nil ++ W). eapply Par_subst; eauto. apply Par_Refl; auto.
Qed.

Lemma mpar_subst2 : forall W x t R u u', roleing (x ~ Nom ++ W) t R -> mpar W u u' Nom ->
  mpar W (tm_subst_tm_tm u x t) (tm_subst_tm_tm u' x t) R.
Proof.
  intros. remember Nom as RN. induction H0; subst.
  - apply mp_refl. rewrite_env (nil ++ W). eapply roleing_subst; eauto.
  - eapply mp_step. rewrite_env (nil ++ W). eapply roleing_par_subst; eauto. auto.
Qed.

Lemma mpar_subst : forall W x t t' R u u', mpar (x ~ Nom ++ W) t t' R -> mpar W u u' Nom ->
  mpar W (tm_subst_tm_tm u x t) (tm_subst_tm_tm u' x t') R.
Proof. intros. eapply mpar_trans. eapply mpar_subst1; eauto. eapply mpar_subst2; eauto. Qed.

Lemma mpar_Star : forall W X R, mpar W a_Star X R -> X = a_Star.
Proof. intros. remember a_Star as s. induction H; subst; auto. apply par_Star in H. subst. auto. Qed.

Lemma mpar_Pi : forall W rho A B X R, mpar W (a_Pi rho A B) X R ->
  exists A' B', X = a_Pi rho A' B' /\ mpar W A A' R /\
    exists L, forall x, x `notin` L -> mpar (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R.
Proof.
  intros. remember (a_Pi rho A B) as t. revert A B Heqt. induction H; intros; subst.
  - destruct (r_pi_inv _ _ _ _ _ H) as [? [L ?]]. exists A, B. repeat split; eauto.
  - destruct (par_Pi _ _ _ _ _ _ H) as (A1 & B1 & ? & ? & L1 & ?). subst.
    destruct (IHmpar A1 B1 eq_refl) as (A' & B' & ? & ? & L2 & ?). subst.
    exists A', B'. repeat split; eauto. exists (L1 \u L2). intros. eauto.
Qed.

Lemma mpar_UAbs : forall W rho B X R, mpar W (a_UAbs rho B) X R ->
  exists B', X = a_UAbs rho B' /\
    exists L, forall x, x `notin` L -> mpar (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R.
Proof.
  intros. remember (a_UAbs rho B) as t. revert B Heqt. induction H; intros; subst.
  - destruct (roleing_UAbs_inv _ _ _ _ H) as [L ?]. exists B. split; eauto.
  - destruct (par_UAbs _ _ _ _ _ H) as (B1 & ? & L1 & ?). subst.
    destruct (IHmpar B1 eq_refl) as (B' & ? & L2 & ?). subst.
    exists B'. split; eauto. exists (L1 \u L2). intros. eauto.
Qed.

Lemma mpar_CPi : forall W a b A R1 B X R, mpar W (a_CPi (Eq a b A R1) B) X R ->
  exists a' b' A' B', X = a_CPi (Eq a' b' A' R1) B' /\ mpar W A A' Rep /\ mpar W a a' R1 /\ mpar W b b' R1 /\ mpar W B B' R.
Proof.
  intros. remember (a_CPi (Eq a b A R1) B) as t. revert a b A B Heqt. induction H; intros; subst.
  - destruct (r_cpi_inv _ _ _ _ _ _ _ H) as (? & ? & ? & ? & _). exists a0, b, A, B. repeat split; eauto.
  - destruct (par_CPi _ _ _ _ _ _ _ _ H) as (a1 & b1 & A1 & B1 & ? & ? & ? & ? & ? & _). subst.
    destruct (IHmpar a1 b1 A1 B1 eq_refl) as (a' & b' & A' & B' & ? & ? & ? & ? & ?). subst.
    exists a', b', A', B'. repeat split; eauto.
Qed.

Lemma mpar_UCAbs : forall W a X R, mpar W (a_UCAbs a) X R -> exists a', X = a_UCAbs a' /\ mpar W a a' R.
Proof.
  intros. remember (a_UCAbs a) as t. revert a Heqt. induction H; intros; subst.
  - destruct (roleing_UCAbs_inv _ _ _ H). exists a0. split; eauto.
  - destruct (par_UCAbs _ _ _ _ H) as (a1 & ? & ? & _). subst.
    destruct (IHmpar a1 eq_refl) as (a' & ? & ?). subst. exists a'. split; eauto.
Qed.

Lemma mpar_path_app : forall W R0 a nu b F X R, CasePath R0 (a_App a nu b) F -> mpar W (a_App a nu b) X R ->
  exists a' b', X = a_App a' nu b' /\ mpar W a a' R /\ mpar W b b' (app_role nu R) /\ CasePath R0 (a_App a' nu b') F.
Proof.
  intros. remember (a_App a nu b) as t. revert a b Heqt H. induction H0; intros; subst.
  - exists a0, b. assert (roleing W a0 R /\ roleing W b (app_role nu R)) by (inversion H; subst; simpl; auto). dands. repeat split; eauto.
  - assert (Hcp := H1). rewrite CasePath_iff in H1. dands; subst.
    destruct (Par_path _ _ H2 H3 _ _ _ H) as [Hv Hs].
    assert (Hcb : CasePath R0 b Fix).
    { rewrite CasePath_iff. repeat split; auto. intro. apply H3. eapply same_spine_has_fix; eauto. apply same_spine_sym; auto. }
    apply par_App in H. destruct H as [(a1 & b1 & ? & ? & ?)|[(rho & a1 & b1 & ? & ? & ? & ?)|(t1 & u' & ? & ? & ? & ? & ?)]]; subst.
    + destruct (IHmpar a1 b1 eq_refl Hcb) as (a' & b' & ? & ? & ? & ?). subst.
      exists a', b'. repeat split; eauto.
    + exfalso. inversion H2; subst.
      match goal with Hvp : ValuePath ?a _, Hp : Par _ ?a (a_UAbs _ _) _ |- _ =>
        destruct (Par_path _ _ Hvp ltac:(intro; apply H3; simpl; auto) _ _ _ Hp) as [Hv' _]; inversion Hv' end.
    + exfalso. apply H3. simpl. eauto.
Qed.

Lemma mpar_path_capp : forall W R0 a F X R, CasePath R0 (a_CApp a g_Triv) F -> mpar W (a_CApp a g_Triv) X R ->
  exists a', X = a_CApp a' g_Triv /\ mpar W a a' R /\ CasePath R0 (a_CApp a' g_Triv) F.
Proof.
  intros. remember (a_CApp a g_Triv) as t. revert a Heqt H. induction H0; intros; subst.
  - inversion H; subst. exists a0. repeat split; eauto.
  - assert (Hcp := H1). rewrite CasePath_iff in H1. dands; subst.
    destruct (Par_path _ _ H2 H3 _ _ _ H) as [Hv Hs].
    assert (Hcb : CasePath R0 b Fix).
    { rewrite CasePath_iff. repeat split; auto. intro. apply H3. eapply same_spine_has_fix; eauto. apply same_spine_sym; auto. }
    apply par_CApp in H. destruct H as [(a1 & ? & _ & ?)|(a1 & _ & ? & ?)]; subst.
    + destruct (IHmpar a1 eq_refl Hcb) as (a' & ? & ? & ?). subst. exists a'. repeat split; eauto.
    + exfalso. inversion H2; subst.
      match goal with Hvp : ValuePath ?a _, Hp : Par _ ?a (a_UCAbs _) _ |- _ =>
        destruct (Par_path _ _ Hvp H3 _ _ _ Hp) as [Hv' _]; inversion Hv' end.
Qed.

Definition hd (t : tm) : nat :=
  match t with a_Star => 1 | a_Pi Rel _ _ => 2 | a_Pi Irrel _ _ => 3 | a_CPi _ _ => 4 | _ => 0 end.

Lemma mpar_hd : forall W a b R, mpar W a b R -> hd a <> 0 -> hd b = hd a.
Proof.
  intros. destruct a; simpl in H0; try congruence.
  - apply mpar_Star in H. subst. auto.
  - apply mpar_Pi in H. destruct H as (? & ? & ? & _). subst. auto.
  - destruct phi. apply mpar_CPi in H. destruct H as (? & ? & ? & ? & ? & _). subst. auto.
Qed.

Lemma joins_hd : forall W a b R, joins W a b R -> hd a <> 0 -> hd b <> 0 -> hd a = hd b.
Proof.
  intros. destruct H as (c & ? & ?). apply mpar_hd in H; auto. apply mpar_hd in H2; auto. congruence.
Qed.

(* ---- Q4 ---- *)

Lemma Beta_Par : forall W a b R, roleing W a R -> Beta a b R -> Par W a b R.
Proof.
  intros. pose proof H0 as Hb. apply Beta_inv in H0.
  destruct H0 as [(rho & v & c & ? & ? & ? & ?)|[(a' & ? & ? & ?)|[(t1 & u & ? & ? & ? & ?)|(a0 & F & Apps & b1 & b2 & ?)]]]; subst.
  - inversion H; subst. eapply Par_Beta; apply Par_Refl; auto.
  - inversion H; subst. eapply Par_CBeta; apply Par_Refl; auto.
  - inversion H; subst. match goal with Hr : roleing _ (a_App _ _ _) _ |- _ => inversion Hr; subst end.
    apply Par_fix; auto. apply Par_Refl; auto.
  - inversion H; subst. inversion Hb; subst.
    + top_ax. match_fix. discriminate.
    + exfalso; eapply AppsPath_false; eauto.
    + eapply Par_PatternFalse; try apply Par_Refl; eauto. all: intro; eapply AppsPath_false; eauto.
Qed.

Lemma Good_ext_tm : forall G D x A, Good G D -> x `notin` dom G -> Good (x ~ Tm A ++ G) D.
Proof.
  unfold Good; intros. simpl in H1. inversion H1 as [Heq|Hb]. inversion Heq.
  destruct (H _ _ _ _ _ Hb H2) as (C & HC1 & HC2). exists C. simpl.
  assert (uniq (x ~ Nom ++ ctx_nom G)). { constructor; eauto. pose proof (ctx_nom_dom G). fsetdec. }
  rewrite_env (x ~ Nom ++ ctx_nom G). split; apply Par_weaken_front; auto.
Qed.

Lemma Good_ext_co : forall G D c phi, Good G D -> c `notin` D -> Good (c ~ Co phi ++ G) D.
Proof.
  unfold Good; intros. simpl in H1. inversion H1 as [Heq|Hb]. inversion Heq; subst. fsetdec.
  simpl. eauto.
Qed.

Lemma Typing_rol : forall G a A R, Typing G a A -> roleing (ctx_nom G) a R.
Proof. intros. eapply rn. apply (proj1 rreg_mut _ _ _ H). Qed.
Lemma Typing_rol_type : forall G a A R, Typing G a A -> roleing (ctx_nom G) A R.
Proof. intros. eapply rn. apply (proj1 rreg_mut _ _ _ H). Qed.
Lemma DefEq_rol : forall G D a b A R R', DefEq G D a b A R -> roleing (ctx_nom G) a R' /\ roleing (ctx_nom G) b R' /\ roleing (ctx_nom G) A R'.
Proof. intros. destruct (proj1 (proj2 (proj2 (proj2 rreg_mut))) _ _ _ _ _ _ H) as (? & ? & ?). repeat split; eapply rn; eauto. Qed.
Lemma PropWff_rol : forall G a b A R1 R', PropWff G (Eq a b A R1) -> roleing (ctx_nom G) a R' /\ roleing (ctx_nom G) b R' /\ roleing (ctx_nom G) A R'.
Proof. intros. pose proof (proj1 (proj2 rreg_mut) _ _ H). simpl in H0. dands. repeat split; eapply rn; eauto. Qed.

Lemma joins_one : forall W a b R, Par W a b R -> joins W a b R.
Proof. intros. exists b. split. apply mpar_one; auto. apply mp_refl; eauto. Qed.

Ltac cprep := repeat match goal with
  | IH : Good ?G ?D -> _, Hg : Good ?G ?D |- _ => specialize (IH Hg)
  | IH : forall _ _ _ _ _ _ _ _, Eq _ _ _ _ = Eq _ _ _ _ -> _ |- _ => specialize (IH _ _ _ _ _ _ _ _ eq_refl eq_refl)
  end.

Lemma cons_mut :
 (forall G a A, Typing G a A -> True) /\
 (forall G phi, PropWff G phi -> True) /\
 (forall G D p1 p2, Iso G D p1 p2 -> Good G D -> forall a b A R a' b' A' R', p1 = Eq a b A R -> p2 = Eq a' b' A' R' ->
     R = R' /\ joins (ctx_nom G) a a' R /\ joins (ctx_nom G) b b' R /\ joins (ctx_nom G) A A' Rep) /\
 (forall G D a b A R, DefEq G D a b A R -> Good G D -> joins (ctx_nom G) a b R) /\
 (forall G, Ctx G -> True).
Proof.
  apply typing_mutind; intros; auto.
  all: try (match goal with H : Eq _ _ _ _ = Eq _ _ _ _ |- _ => inversion H; subst; clear H end;
            match goal with H : Eq _ _ _ _ = Eq _ _ _ _ |- _ => inversion H; subst; clear H end).
  all: cprep.
  (* Iso *)
  - repeat split; auto. apply joins_refl. edestruct DefEq_rol as (_ & _ & ?); eauto.
  - repeat split; auto.
    + apply joins_refl. edestruct PropWff_rol as (? & _ & _); eauto.
    + apply joins_refl. edestruct PropWff_rol as (_ & ? & _); eauto.
    + eapply joins_sub; eauto. apply RepTop.
  - match goal with IH : joins _ _ _ _ |- _ => destruct IH as (C & HC1 & HC2) end.
    destruct (mpar_CPi _ _ _ _ _ _ _ _ HC1) as (c1 & c2 & C3 & C4 & ? & ? & ? & ? & ?). subst.
    destruct (mpar_CPi _ _ _ _ _ _ _ _ HC2) as (d1 & d2 & D3 & D4 & Heq & ? & ? & ? & ?). inversion Heq; subst.
    repeat split; auto; eexists; split; eauto.
  (* DefEq *)
  - match goal with HG : Good _ _, Hb : binds _ _ _, Hin : _ `in` _ |- _ => destruct (HG _ _ _ _ _ Hb Hin) as (C & ? & ?) end.
    exists C. split; apply mpar_one; auto.
  - apply joins_refl. eapply Typing_rol; eauto.
  - apply joins_sym; auto.
  - eapply joins_trans; eauto.
  - eapply joins_sub; eauto.
  - apply joins_one. apply Beta_Par; auto. eapply Typing_rol; eauto.
  - (* PiCong *)
    destruct H0 as (CA & HA1 & HA2).
    destruct (r_pi_inv _ _ _ _ _ (Typing_rol _ _ _ R' H5)) as [_ [L1 HB1]].
    destruct (r_pi_inv _ _ _ _ _ (Typing_rol _ _ _ R' H7)) as [_ [L2 HB2]].
    pose proof (ctx_nom_dom G).
    pick fresh x.
    assert (Hg' : Good (x ~ Tm A1 ++ G) D) by (apply Good_ext_tm; auto).
    destruct (H2 x ltac:(auto) Hg') as (Cx & Hx1 & Hx2). simpl in Hx1, Hx2.
    exists (a_Pi rho CA (close_tm x Cx)). split.
    + eapply mpar_trans. eapply mpar_pi_l; eauto. eapply mpar_pi_close; eauto.
    + eapply mpar_trans. eapply mpar_pi_l; eauto. eapply mpar_pi_close; eauto.
  - (* AbsCong *)
    pose proof (ctx_nom_dom G).
    pick fresh x.
    assert (Hg' : Good (x ~ Tm A1 ++ G) D) by (apply Good_ext_tm; auto).
    destruct (H0 x ltac:(auto) Hg') as (Cx & Hx1 & Hx2). simpl in Hx1, Hx2.
    exists (a_UAbs rho (close_tm x Cx)). split; eapply mpar_abs_close; eauto.
  - (* AppCong *)
    destruct H0 as (C1 & ? & ?). destruct H2 as (C2 & ? & ?).
    exists (a_App C1 (Rho Rel) C2). split; apply mpar_app; auto.
  - (* TAppCong *)
    destruct H0 as (C1 & ? & ?). destruct H2 as (C2 & ? & ?).
    exists (a_App C1 (Role R) C2). split; apply mpar_app; auto.
  - (* IAppCong *)
    destruct H0 as (C1 & ? & ?).
    assert (uniq (ctx_nom G)) by (eapply roleing_uniq; eauto).
    exists (a_App C1 (Rho Irrel) a_Bullet). split; apply mpar_app; auto; apply mp_refl; constructor; auto.
  - (* PiFst *)
    destruct H0 as (C & HC1 & HC2).
    destruct (mpar_Pi _ _ _ _ _ _ HC1) as (A' & B' & ? & ? & _). subst.
    destruct (mpar_Pi _ _ _ _ _ _ HC2) as (A'' & B'' & Heq & ? & _). inversion Heq; subst.
    exists A''. auto.
  - (* PiSnd *)
    destruct H0 as (C & HC1 & HC2). destruct H2 as (e & He1 & He2).
    destruct (mpar_Pi _ _ _ _ _ _ HC1) as (A' & B' & ? & ? & L1 & HL1). subst.
    destruct (mpar_Pi _ _ _ _ _ _ HC2) as (A'' & B'' & Heq & ? & L2 & HL2). inversion Heq; subst.
    pick fresh x. exists (open_tm_wrt_tm B'' e).
    rewrite (subst_intro B1 a1 x), (subst_intro B2 a2 x), (subst_intro B'' e x); auto.
    split; eapply mpar_subst; eauto.
  - (* CPiCong *)
    destruct H0 as (_ & Ja & Jb & JA).
    destruct Ja as (Ca & ? & ?). destruct Jb as (Cb & ? & ?). destruct JA as (CA & ? & ?).
    destruct (Typing_cf _ _ _ H5) as [Hcf1 _]. destruct (Typing_cf _ _ _ H7) as [Hcf2 _]. simpl in Hcf1, Hcf2. dands.
    pick fresh c.
    assert (Hg' : Good (c ~ Co (Eq a1 b1 A1 R) ++ G) D) by (apply Good_ext_co; auto).
    destruct (H2 c ltac:(auto) Hg') as (CB & HB1 & HB2). simpl in HB1, HB2.
    rewrite cf_open_co_eq in HB1, HB2; auto.
    exists (a_CPi (Eq Ca Cb CA R) CB). split; apply mpar_cpi; auto.
  - (* CAbsCong *)
    pick fresh c.
    assert (Hg' : Good (c ~ Co phi1 ++ G) D) by (apply Good_ext_co; auto).
    destruct (H0 c ltac:(auto) Hg') as (C & HC1 & HC2). simpl in HC1, HC2.
    destruct (DefEq_rol _ _ _ _ _ _ Nom (H c ltac:(auto))) as (Ha & Hb & _).
    apply roleing_cf in Ha. apply roleing_cf in Hb. apply cf_open_co_var in Ha. apply cf_open_co_var in Hb.
    rewrite cf_open_co_eq in HC1, HC2; auto.
    exists (a_UCAbs C). split; apply mpar_ucabs; auto.
  - (* CAppCong *)
    destruct H0 as (C & ? & ?). exists (a_CApp C g_Triv). split; apply mpar_capp; auto.
  - (* CPiSnd *)
    destruct H0 as (C & HC1 & HC2).
    destruct (mpar_CPi _ _ _ _ _ _ _ _ HC1) as (c1 & c2 & C3 & C4 & ? & ? & ? & ? & ?). subst.
    destruct (mpar_CPi _ _ _ _ _ _ _ _ HC2) as (d1 & d2 & D3 & D4 & Heq & ? & ? & ? & ?). inversion Heq; subst.
    destruct (DefEq_rol _ _ _ _ _ _ R0 H) as (Hr1 & Hr2 & _).
    destruct (r_cpi_inv _ _ _ _ _ _ _ Hr1) as (_ & _ & _ & _ & Hcf1).
    destruct (r_cpi_inv _ _ _ _ _ _ _ Hr2) as (_ & _ & _ & _ & Hcf2).
    rewrite !cf_open_co_eq; auto. exists D4. auto.
  - (* Cast *)
    destruct H2 as (? & Ja & Jb & _). subst.
    apply joins_trans with (b := a). apply joins_sym; exact Ja. apply joins_trans with (b := b); auto.
  - (* IsoSnd *)
    destruct H0 as (_ & _ & _ & JA). auto.
  - exfalso; eapply SatApp_false; eauto.
  - (* LeftRel *)
    match goal with Hj : joins _ (a_App _ _ _) (a_App _ _ _) _ |- _ => destruct Hj as (C & HC1 & HC2) end.
    destruct (mpar_path_app _ _ _ _ _ _ _ _ H HC1) as (c1 & c2 & ? & ? & ? & _). subst.
    destruct (mpar_path_app _ _ _ _ _ _ _ _ H0 HC2) as (d1 & d2 & Heq & ? & ? & _). inversion Heq; subst.
    exists d1. auto.
  - (* LeftIrrel *)
    match goal with Hj : joins _ (a_App _ _ _) (a_App _ _ _) _ |- _ => destruct Hj as (C & HC1 & HC2) end.
    destruct (mpar_path_app _ _ _ _ _ _ _ _ H HC1) as (c1 & c2 & ? & ? & ? & _). subst.
    destruct (mpar_path_app _ _ _ _ _ _ _ _ H0 HC2) as (d1 & d2 & Heq & ? & ? & _). inversion Heq; subst.
    exists d1. auto.
  - (* Right *)
    match goal with Hj : joins _ (a_App _ _ _) (a_App _ _ _) _ |- _ => destruct Hj as (C & HC1 & HC2) end.
    destruct (mpar_path_app _ _ _ _ _ _ _ _ H HC1) as (c1 & c2 & ? & ? & ? & _). subst.
    destruct (mpar_path_app _ _ _ _ _ _ _ _ H0 HC2) as (d1 & d2 & Heq & ? & ? & _). inversion Heq; subst.
    exists d2. auto.
  - (* CLeft *)
    match goal with Hj : joins _ (a_CApp _ _) (a_CApp _ _) _ |- _ => destruct Hj as (C & HC1 & HC2) end.
    destruct (mpar_path_capp _ _ _ _ _ _ H HC1) as (c1 & ? & ? & _). subst.
    destruct (mpar_path_capp _ _ _ _ _ _ H0 HC2) as (d1 & Heq & ? & _). inversion Heq; subst.
    exists d1. auto.
Qed.

(* ---- R ---- *)

Lemma Typing_not_Abs : forall G rho A b T, Typing G (a_Abs rho A b) T -> False.
Proof. intros. remember (a_Abs rho A b) as t. induction H; inversion Heqt; subst; auto. Qed.
Lemma Typing_not_CAbs : forall G phi b T, Typing G (a_CAbs phi b) T -> False.
Proof. intros. remember (a_CAbs phi b) as t. induction H; inversion Heqt; subst; auto. Qed.

Lemma inv_Star_type : forall G T, Typing G a_Star T -> conv_to G a_Star T.
Proof.
  intros. remember a_Star as t. induction H; inversion Heqt; subst.
  - left; auto.
  - eapply conv_to_step; eauto.
Qed.

Lemma inv_Pi_type : forall G rho A B T, Typing G (a_Pi rho A B) T -> conv_to G a_Star T.
Proof.
  intros. remember (a_Pi rho A B) as t. induction H; inversion Heqt; subst.
  - left; auto.
  - eapply conv_to_step; eauto.
Qed.

Lemma inv_CPi_type : forall G phi B T, Typing G (a_CPi phi B) T -> conv_to G a_Star T.
Proof.
  intros. remember (a_CPi phi B) as t. induction H; inversion Heqt; subst.
  - eapply conv_to_step; eauto.
  - left; auto.
Qed.

Lemma DefEq_hd : forall G D a b A R, DefEq G D a b A R -> Good G D -> hd a <> 0 -> hd b <> 0 -> hd a = hd b.
Proof. intros. eapply joins_hd; eauto. eapply (proj1 (proj2 (proj2 (proj2 cons_mut)))); eauto. Qed.

Lemma conv_hd : forall G X T, conv_to G X T -> Good G (dom G) -> hd X <> 0 -> hd T <> 0 -> hd X = hd T.
Proof. unfold conv_to; intros. destruct H as [?|[? ?]]; subst; auto. eapply DefEq_hd; eauto. Qed.

Lemma lc_open_co_triv : forall a, lc_tm (a_UCAbs a) -> lc_tm (open_tm_wrt_co a g_Triv).
Proof.
  intros. inversion H; subst. pose proof (H1 Fix) as H2. rewrite lc_iff in *. dands. unfold open_tm_wrt_co in *. split.
  - apply (proj1 dt_open_co); simpl; auto. all: try (eapply (proj1 dt_open_co_inv); eauto).
  - apply (proj1 dc_open_co); simpl; auto. all: try (eapply (proj1 dc_open_co_inv); eauto).
Qed.

Lemma reduction_lc : forall a b R, reduction_in_one a b R -> lc_tm a /\ lc_tm b.
Proof.
  intros. induction H.
  - split; constructor; pick fresh x; eapply lc_body_forall; apply H0; auto.
  - dands; split; constructor; auto.
  - dands; split; constructor; auto; constructor.
  - dands; split; constructor; auto.
  - pose proof H as Hb. apply Beta_inv in H.
    destruct H as [(rho & v & c & ? & ? & ? & ?)|[(a' & ? & ? & ?)|[(t1 & u & ? & ? & ? & ?)|(a0 & F & Apps & b1 & b2 & ?)]]]; subst.
    + apply Value_lc in H2. split. constructor; auto.
      inversion H2; subst. eapply lc_open_var_body; eauto. Unshelve. exact Fix.
    + split. constructor; auto. constructor. apply lc_open_co_triv; auto.
    + split. repeat constructor; auto. apply lc_fixrhs; auto.
    + inversion Hb; subst.
      * top_ax. match_fix. discriminate.
      * exfalso; eapply AppsPath_false; eauto.
      * split; auto. constructor; auto. eapply Value_lc; eauto.
Qed.

Lemma reduction_subst : forall t t' R, reduction_in_one t t' R -> forall u x, lc_tm u ->
  reduction_in_one (tm_subst_tm_tm u x t) (tm_subst_tm_tm u x t') R.
Proof.
  intros t t' R H. induction H; intros; simpl.
  - apply E_AbsTerm with (L := L \u singleton x). intros.
    rewrite <- !subst_open_var; auto.
  - apply E_AppLeft; auto. apply lc_subst; auto.
  - apply E_CAppLeft; auto.
  - apply E_Pattern; auto; apply lc_subst; auto.
  - apply E_Prim. apply Beta_subst; auto.
Qed.

Lemma Good_ext_dom : forall G x A, Good G (dom G) -> x `notin` dom G -> Good (x ~ Tm A ++ G) (dom (x ~ Tm A ++ G)).
Proof.
  intros. unfold Good; intros. simpl in H1. inversion H1 as [Heq|Hb]. inversion Heq.
  assert (c1 `in` dom G) by (eapply binds_In; eauto).
  destruct (H _ _ _ _ _ Hb H3) as (C & HC1 & HC2). exists C. simpl.
  assert (uniq (x ~ Nom ++ ctx_nom G)). { constructor; eauto. pose proof (ctx_nom_dom G). fsetdec. }
  rewrite_env (x ~ Nom ++ ctx_nom G). split; apply Par_weaken_front; auto.
Qed.

Lemma fix_head_dec : forall b, (exists t1, b = a_App (a_Fam Fix) (Rho Irrel) t1) \/ ~ (exists t1, b = a_App (a_Fam Fix) (Rho Irrel) t1).
Proof.
  intros. destruct b; try (right; intros [t1 Ht]; discriminate).
  destruct b1; try (right; intros [t1 Ht]; discriminate).
  destruct (F == Fix); [subst | right; intros [t1 Ht]; inversion Ht; auto].
  destruct nu as [R|[]]; try (right; intros [t1 Ht]; discriminate).
  left; eauto.
Qed.

Lemma irrelevant_sub : forall G D a b, irrelevant G D a -> fv_tm_tm_tm b [<=] fv_tm_tm_tm a -> irrelevant G D b.
Proof. unfold irrelevant; intros. dands. split; auto. intros. apply H in H2. fsetdec. Qed.

Ltac hd_contra := match goal with
  | H : conv_to ?G ?X ?T, Hg : Good ?G (dom ?G) |- _ =>
      exfalso; pose proof (conv_hd _ _ _ H Hg ltac:(simpl; congruence) ltac:(simpl; congruence)) as Hh; simpl in Hh; congruence
  end.

Lemma progress_aux : forall G a A, Typing G a A -> irrelevant G (dom G) a -> forall R, Value R a \/ exists a', reduction_in_one a a' R.
Proof.
  intros G a A H. induction H; intros Hirr R0; pose proof Hirr as [Hfv Hgood].
  - left; constructor.
  - exfalso. apply Hfv in H0. simpl in H0. fsetdec.
  - left. assert (HT : Typing G (a_Pi rho A B) a_Star) by (eapply E_Pi; eauto).
    apply Typing_lc in HT. constructor; auto. inversion HT; auto.
  - destruct rho.
    + left. assert (HT : Typing G (a_UAbs Rel a) (a_Pi Rel A B)) by (eapply E_Abs; eauto).
      apply Typing_lc in HT. constructor; auto.
    + pick fresh x.
      assert (Hirr' : irrelevant (x ~ Tm A ++ G) (dom (x ~ Tm A ++ G)) (open_tm_wrt_tm a (a_Var_f x))).
      { split.
        - intros y B' Hb. simpl in Hb. inversion Hb as [Heq|Hb'].
          + inversion Heq; subst. specialize (H2 y ltac:(auto)). inversion H2; auto.
          + pose proof (binds_In _ _ _ _ Hb') as Hdom. apply Hfv in Hb'. simpl in Hb'.
            pose proof (fv_open_up a (a_Var_f x)). simpl in *.
            assert (y <> x) by (intro; subst; fsetdec). fsetdec.
        - apply Good_ext_dom; auto. }
      destruct (H0 x ltac:(auto) Hirr' R0) as [Hv|[a1 Hr]].
      * left. apply Value_UAbsIrrel with (L := singleton x \u fv_tm_tm_tm a). intros.
        rewrite (subst_intro a (a_Var_f x0) x); auto. apply Value_subst; auto. constructor.
      * right. exists (a_UAbs Irrel (close_tm x a1)).
        apply E_AbsTerm with (L := singleton x \u fv_tm_tm_tm a). intros.
        destruct (reduction_lc _ _ _ Hr).
        rewrite open_close_subst; auto. rewrite (subst_intro a (a_Var_f x0) x); auto.
        apply reduction_subst; auto. constructor.
  - (* App *)
    assert (Hlca : lc_tm a) by (eapply Typing_lc; eauto).
    assert (Hirrb : irrelevant G (dom G) b) by (eapply irrelevant_sub; eauto; simpl; fsetdec).
    destruct (IHTyping1 Hirrb R0) as [Hv|[b' Hr]].
    + inversion Hv; subst.
      * pose proof (inv_Star_type _ _ H). hd_contra.
      * pose proof (inv_Pi_type _ _ _ _ _ H). hd_contra.
      * pose proof (inv_CPi_type _ _ _ _ H). hd_contra.
      * exfalso; eapply Typing_not_Abs; eauto.
      * right. eexists. apply E_Prim. apply Beta_AppAbs; auto.
      * destruct (inv_UAbs _ _ _ _ H) as (A' & B' & L' & _ & _ & _ & Hc). hd_contra.
      * exfalso; eapply Typing_not_CAbs; eauto.
      * destruct (inv_UCAbs _ _ _ H) as (phi & B' & L' & _ & _ & Hc). hd_contra.
      * left. eapply Value_Path. rewrite CasePath_iff in *. dands; subst. repeat split; auto. constructor; auto.
        simpl. intros [[? _]|?]; [discriminate | contradiction].
    + right. eexists. apply E_AppLeft; eauto.
  - (* TApp *)
    destruct (RolePath_inv _ _ H1) as [Hvp [Hn|[Heq Hnf]]]; [discriminate|]. inversion Heq; subst.
    assert (Hlca : lc_tm a) by (eapply Typing_lc; eauto).
    destruct (fix_head_dec b) as [[t1 Hb]|Hnb].
    + subst. right. exists (fixrhs a). apply E_Prim. apply Beta_fix; auto.
      apply ValuePath_lc in Hvp. inversion Hvp; auto.
    + left. eapply Value_Path. rewrite CasePath_iff. repeat split; auto. constructor; auto.
      simpl. intros [[_ ?]|?]; contradiction.
  - (* IApp *)
    assert (Hirrb : irrelevant G (dom G) b) by (eapply irrelevant_sub; eauto; simpl; fsetdec).
    destruct (IHTyping1 Hirrb R0) as [Hv|[b' Hr]].
    + inversion Hv; subst.
      * pose proof (inv_Star_type _ _ H). hd_contra.
      * pose proof (inv_Pi_type _ _ _ _ _ H). hd_contra.
      * pose proof (inv_CPi_type _ _ _ _ H). hd_contra.
      * exfalso; eapply Typing_not_Abs; eauto.
      * destruct (inv_UAbs _ _ _ _ H) as (A' & B' & L' & _ & _ & _ & Hc). hd_contra.
      * right. eexists. apply E_Prim. apply Beta_AppAbs; auto. constructor.
      * exfalso; eapply Typing_not_CAbs; eauto.
      * destruct (inv_UCAbs _ _ _ H) as (phi & B' & L' & _ & _ & Hc). hd_contra.
      * left. eapply Value_Path. rewrite CasePath_iff in *. dands; subst. repeat split; auto. constructor; auto. constructor.
        simpl. intros [[? _]|?]; [discriminate | contradiction].
    + right. eexists. apply E_AppLeft; eauto. constructor.
  - eapply IHTyping1; eauto.
  - left. assert (HT : Typing G (a_CPi phi B) a_Star) by (eapply E_CPi; eauto).
    apply Typing_lc in HT. constructor; auto. inversion HT; auto.
  - left. assert (HT : Typing G (a_UCAbs a) (a_CPi phi B)) by (eapply E_CAbs; eauto).
    apply Typing_lc in HT. constructor; auto.
  - (* CApp *)
    assert (Hirrb : irrelevant G (dom G) a1) by (eapply irrelevant_sub; eauto; simpl; fsetdec).
    destruct (IHTyping Hirrb R0) as [Hv|[b' Hr]].
    + inversion Hv; subst.
      * pose proof (inv_Star_type _ _ H). hd_contra.
      * pose proof (inv_Pi_type _ _ _ _ _ H). hd_contra.
      * pose proof (inv_CPi_type _ _ _ _ H). hd_contra.
      * exfalso; eapply Typing_not_Abs; eauto.
      * destruct (inv_UAbs _ _ _ _ H) as (A' & B' & L' & _ & _ & _ & Hc). hd_contra.
      * destruct (inv_UAbs _ _ _ _ H) as (A' & B' & L' & _ & _ & _ & Hc). hd_contra.
      * exfalso; eapply Typing_not_CAbs; eauto.
      * right. eexists. apply E_Prim. apply Beta_CAppCAbs; auto.
      * left. eapply Value_Path. rewrite CasePath_iff in *. dands; subst. repeat split; auto. constructor; auto.
    + right. eexists. apply E_CAppLeft; eauto.
  - exfalso; eapply top_Cs; eauto.
  - left. top_ax. eapply Value_Path. rewrite CasePath_iff. repeat split; auto.
    econstructor 2; eauto.
  - exfalso; eapply SatApp_false; eauto.
Qed.

Theorem progress : forall G a A R, Typing G a A ->
                          irrelevant G (dom G) a ->
                          Value R a \/ exists a', reduction_in_one a a' R.
Proof. intros. eapply progress_aux; eauto. Qed.
