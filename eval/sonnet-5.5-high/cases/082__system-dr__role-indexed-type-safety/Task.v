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

(* ---- mutual induction schemes ---- *)
Scheme constraint_ind' := Induction for constraint Sort Prop
  with tm_ind' := Induction for tm Sort Prop
  with brs_ind' := Induction for brs Sort Prop
  with co_ind' := Induction for co Sort Prop.
Combined Scheme tm_mutind from constraint_ind', tm_ind', brs_ind', co_ind'.

Scheme Typing_ind' := Induction for Typing Sort Prop
  with PropWff_ind' := Induction for PropWff Sort Prop
  with Iso_ind' := Induction for Iso Sort Prop
  with DefEq_ind' := Induction for DefEq Sort Prop
  with Ctx_ind' := Induction for Ctx Sort Prop.
Combined Scheme Typing_mutind from Typing_ind', PropWff_ind', Iso_ind', DefEq_ind', Ctx_ind'.

(* ===== part A ===== *)
(* Part A: locally nameless infrastructure. *)
From Stdlib Require Import Lia.

(* ===================== definitions ===================== *)
Fixpoint A_close_c_rec (k : nat) (x : tmvar) (z : constraint) {struct z} : constraint :=
  match z with
  | Eq x0 x1 x2 x3 => Eq (close_tm_wrt_tm_rec k x x0) (close_tm_wrt_tm_rec k x x1) (close_tm_wrt_tm_rec k x x2) x3
  end
with close_tm_wrt_tm_rec (k : nat) (x : tmvar) (z : tm) {struct z} : tm :=
  match z with
  | a_Star => a_Star
  | a_Var_b m => match lt_dec m k with left _ => a_Var_b m | right _ => a_Var_b (S m) end
  | a_Var_f y => (if eq_var y x then a_Var_b k else a_Var_f y)
  | a_Abs x0 x1 x2 => a_Abs x0 (close_tm_wrt_tm_rec k x x1) (close_tm_wrt_tm_rec (S k) x x2)
  | a_UAbs x0 x1 => a_UAbs x0 (close_tm_wrt_tm_rec (S k) x x1)
  | a_App x0 x1 x2 => a_App (close_tm_wrt_tm_rec k x x0) x1 (close_tm_wrt_tm_rec k x x2)
  | a_Pi x0 x1 x2 => a_Pi x0 (close_tm_wrt_tm_rec k x x1) (close_tm_wrt_tm_rec (S k) x x2)
  | a_CAbs x0 x1 => a_CAbs (A_close_c_rec k x x0) (close_tm_wrt_tm_rec k x x1)
  | a_UCAbs x0 => a_UCAbs (close_tm_wrt_tm_rec k x x0)
  | a_CApp x0 x1 => a_CApp (close_tm_wrt_tm_rec k x x0) (A_close_g_rec k x x1)
  | a_CPi x0 x1 => a_CPi (A_close_c_rec k x x0) (close_tm_wrt_tm_rec k x x1)
  | a_Conv x0 x1 x2 => a_Conv (close_tm_wrt_tm_rec k x x0) x1 (A_close_g_rec k x x2)
  | a_Fam x0 => a_Fam x0
  | a_Bullet => a_Bullet
  | a_Pattern x0 x1 x2 x3 x4 x5 => a_Pattern x0 (close_tm_wrt_tm_rec k x x1) x2 x3 (close_tm_wrt_tm_rec k x x4) (close_tm_wrt_tm_rec k x x5)
  | a_DataCon x0 => a_DataCon x0
  | a_Case x0 x1 => a_Case (close_tm_wrt_tm_rec k x x0) (A_close_b_rec k x x1)
  | a_Sub x0 x1 => a_Sub x0 (close_tm_wrt_tm_rec k x x1)
  | a_Coerce => a_Coerce
  | a_SrcApp x0 x1 => a_SrcApp (close_tm_wrt_tm_rec k x x0) (close_tm_wrt_tm_rec k x x1)
  end
with A_close_b_rec (k : nat) (x : tmvar) (z : brs) {struct z} : brs :=
  match z with
  | br_None => br_None
  | br_One x0 x1 x2 => br_One x0 (close_tm_wrt_tm_rec k x x1) (A_close_b_rec k x x2)
  end
with A_close_g_rec (k : nat) (x : tmvar) (z : co) {struct z} : co :=
  match z with
  | g_Triv => g_Triv
  | g_Var_b m => g_Var_b m
  | g_Var_f y => g_Var_f y
  | g_Beta x0 x1 => g_Beta (close_tm_wrt_tm_rec k x x0) (close_tm_wrt_tm_rec k x x1)
  | g_Refl x0 => g_Refl (close_tm_wrt_tm_rec k x x0)
  | g_Refl2 x0 x1 x2 => g_Refl2 (close_tm_wrt_tm_rec k x x0) (close_tm_wrt_tm_rec k x x1) (A_close_g_rec k x x2)
  | g_Sym x0 => g_Sym (A_close_g_rec k x x0)
  | g_Trans x0 x1 => g_Trans (A_close_g_rec k x x0) (A_close_g_rec k x x1)
  | g_Sub x0 => g_Sub (A_close_g_rec k x x0)
  | g_PiCong x0 x1 x2 x3 => g_PiCong x0 x1 (A_close_g_rec k x x2) (A_close_g_rec (S k) x x3)
  | g_AbsCong x0 x1 x2 x3 => g_AbsCong x0 x1 (A_close_g_rec k x x2) (A_close_g_rec (S k) x x3)
  | g_AppCong x0 x1 x2 x3 => g_AppCong (A_close_g_rec k x x0) x1 x2 (A_close_g_rec k x x3)
  | g_PiFst x0 => g_PiFst (A_close_g_rec k x x0)
  | g_CPiFst x0 => g_CPiFst (A_close_g_rec k x x0)
  | g_IsoSnd x0 => g_IsoSnd (A_close_g_rec k x x0)
  | g_PiSnd x0 x1 => g_PiSnd (A_close_g_rec k x x0) (A_close_g_rec k x x1)
  | g_CPiCong x0 x1 => g_CPiCong (A_close_g_rec k x x0) (A_close_g_rec k x x1)
  | g_CAbsCong x0 x1 x2 => g_CAbsCong (A_close_g_rec k x x0) (A_close_g_rec k x x1) (A_close_g_rec k x x2)
  | g_CAppCong x0 x1 x2 => g_CAppCong (A_close_g_rec k x x0) (A_close_g_rec k x x1) (A_close_g_rec k x x2)
  | g_CPiSnd x0 x1 x2 => g_CPiSnd (A_close_g_rec k x x0) (A_close_g_rec k x x1) (A_close_g_rec k x x2)
  | g_Cast x0 x1 x2 => g_Cast (A_close_g_rec k x x0) x1 (A_close_g_rec k x x2)
  | g_EqCong x0 x1 x2 => g_EqCong (A_close_g_rec k x x0) (close_tm_wrt_tm_rec k x x1) (A_close_g_rec k x x2)
  | g_IsoConv x0 x1 x2 => g_IsoConv (A_close_c_rec k x x0) (A_close_c_rec k x x1) (A_close_g_rec k x x2)
  | g_Eta x0 => g_Eta (close_tm_wrt_tm_rec k x x0)
  | g_Left x0 x1 => g_Left (A_close_g_rec k x x0) (A_close_g_rec k x x1)
  | g_Right x0 x1 => g_Right (A_close_g_rec k x x0) (A_close_g_rec k x x1)
  end.

Definition close_tm_wrt_tm (x : tmvar) (a : tm) : tm := close_tm_wrt_tm_rec 0 x a.

Fixpoint A_dtt_c (n : nat) (z : constraint) {struct z} : Prop :=
  match z with
  | Eq x0 x1 x2 x3 => A_dtt_t n x0 /\ A_dtt_t n x1 /\ A_dtt_t n x2
  end
with A_dtt_t (n : nat) (z : tm) {struct z} : Prop :=
  match z with
  | a_Star => True
  | a_Var_b m => m < n
  | a_Var_f y => True
  | a_Abs x0 x1 x2 => A_dtt_t n x1 /\ A_dtt_t (S n) x2
  | a_UAbs x0 x1 => A_dtt_t (S n) x1
  | a_App x0 x1 x2 => A_dtt_t n x0 /\ A_dtt_t n x2
  | a_Pi x0 x1 x2 => A_dtt_t n x1 /\ A_dtt_t (S n) x2
  | a_CAbs x0 x1 => A_dtt_c n x0 /\ A_dtt_t n x1
  | a_UCAbs x0 => A_dtt_t n x0
  | a_CApp x0 x1 => A_dtt_t n x0 /\ A_dtt_g n x1
  | a_CPi x0 x1 => A_dtt_c n x0 /\ A_dtt_t n x1
  | a_Conv x0 x1 x2 => A_dtt_t n x0 /\ A_dtt_g n x2
  | a_Fam x0 => True
  | a_Bullet => True
  | a_Pattern x0 x1 x2 x3 x4 x5 => A_dtt_t n x1 /\ A_dtt_t n x4 /\ A_dtt_t n x5
  | a_DataCon x0 => True
  | a_Case x0 x1 => A_dtt_t n x0 /\ A_dtt_b n x1
  | a_Sub x0 x1 => A_dtt_t n x1
  | a_Coerce => True
  | a_SrcApp x0 x1 => A_dtt_t n x0 /\ A_dtt_t n x1
  end
with A_dtt_b (n : nat) (z : brs) {struct z} : Prop :=
  match z with
  | br_None => True
  | br_One x0 x1 x2 => A_dtt_t n x1 /\ A_dtt_b n x2
  end
with A_dtt_g (n : nat) (z : co) {struct z} : Prop :=
  match z with
  | g_Triv => True
  | g_Var_b m => True
  | g_Var_f y => True
  | g_Beta x0 x1 => A_dtt_t n x0 /\ A_dtt_t n x1
  | g_Refl x0 => A_dtt_t n x0
  | g_Refl2 x0 x1 x2 => A_dtt_t n x0 /\ A_dtt_t n x1 /\ A_dtt_g n x2
  | g_Sym x0 => A_dtt_g n x0
  | g_Trans x0 x1 => A_dtt_g n x0 /\ A_dtt_g n x1
  | g_Sub x0 => A_dtt_g n x0
  | g_PiCong x0 x1 x2 x3 => A_dtt_g n x2 /\ A_dtt_g (S n) x3
  | g_AbsCong x0 x1 x2 x3 => A_dtt_g n x2 /\ A_dtt_g (S n) x3
  | g_AppCong x0 x1 x2 x3 => A_dtt_g n x0 /\ A_dtt_g n x3
  | g_PiFst x0 => A_dtt_g n x0
  | g_CPiFst x0 => A_dtt_g n x0
  | g_IsoSnd x0 => A_dtt_g n x0
  | g_PiSnd x0 x1 => A_dtt_g n x0 /\ A_dtt_g n x1
  | g_CPiCong x0 x1 => A_dtt_g n x0 /\ A_dtt_g n x1
  | g_CAbsCong x0 x1 x2 => A_dtt_g n x0 /\ A_dtt_g n x1 /\ A_dtt_g n x2
  | g_CAppCong x0 x1 x2 => A_dtt_g n x0 /\ A_dtt_g n x1 /\ A_dtt_g n x2
  | g_CPiSnd x0 x1 x2 => A_dtt_g n x0 /\ A_dtt_g n x1 /\ A_dtt_g n x2
  | g_Cast x0 x1 x2 => A_dtt_g n x0 /\ A_dtt_g n x2
  | g_EqCong x0 x1 x2 => A_dtt_g n x0 /\ A_dtt_t n x1 /\ A_dtt_g n x2
  | g_IsoConv x0 x1 x2 => A_dtt_c n x0 /\ A_dtt_c n x1 /\ A_dtt_g n x2
  | g_Eta x0 => A_dtt_t n x0
  | g_Left x0 x1 => A_dtt_g n x0 /\ A_dtt_g n x1
  | g_Right x0 x1 => A_dtt_g n x0 /\ A_dtt_g n x1
  end.

Fixpoint A_dct_c (n : nat) (z : constraint) {struct z} : Prop :=
  match z with
  | Eq x0 x1 x2 x3 => A_dct_t n x0 /\ A_dct_t n x1 /\ A_dct_t n x2
  end
with A_dct_t (n : nat) (z : tm) {struct z} : Prop :=
  match z with
  | a_Star => True
  | a_Var_b m => True
  | a_Var_f y => True
  | a_Abs x0 x1 x2 => A_dct_t n x1 /\ A_dct_t n x2
  | a_UAbs x0 x1 => A_dct_t n x1
  | a_App x0 x1 x2 => A_dct_t n x0 /\ A_dct_t n x2
  | a_Pi x0 x1 x2 => A_dct_t n x1 /\ A_dct_t n x2
  | a_CAbs x0 x1 => A_dct_c n x0 /\ A_dct_t (S n) x1
  | a_UCAbs x0 => A_dct_t (S n) x0
  | a_CApp x0 x1 => A_dct_t n x0 /\ A_dct_g n x1
  | a_CPi x0 x1 => A_dct_c n x0 /\ A_dct_t (S n) x1
  | a_Conv x0 x1 x2 => A_dct_t n x0 /\ A_dct_g n x2
  | a_Fam x0 => True
  | a_Bullet => True
  | a_Pattern x0 x1 x2 x3 x4 x5 => A_dct_t n x1 /\ A_dct_t n x4 /\ A_dct_t n x5
  | a_DataCon x0 => True
  | a_Case x0 x1 => A_dct_t n x0 /\ A_dct_b n x1
  | a_Sub x0 x1 => A_dct_t n x1
  | a_Coerce => True
  | a_SrcApp x0 x1 => A_dct_t n x0 /\ A_dct_t n x1
  end
with A_dct_b (n : nat) (z : brs) {struct z} : Prop :=
  match z with
  | br_None => True
  | br_One x0 x1 x2 => A_dct_t n x1 /\ A_dct_b n x2
  end
with A_dct_g (n : nat) (z : co) {struct z} : Prop :=
  match z with
  | g_Triv => True
  | g_Var_b m => m < n
  | g_Var_f y => True
  | g_Beta x0 x1 => A_dct_t n x0 /\ A_dct_t n x1
  | g_Refl x0 => A_dct_t n x0
  | g_Refl2 x0 x1 x2 => A_dct_t n x0 /\ A_dct_t n x1 /\ A_dct_g n x2
  | g_Sym x0 => A_dct_g n x0
  | g_Trans x0 x1 => A_dct_g n x0 /\ A_dct_g n x1
  | g_Sub x0 => A_dct_g n x0
  | g_PiCong x0 x1 x2 x3 => A_dct_g n x2 /\ A_dct_g n x3
  | g_AbsCong x0 x1 x2 x3 => A_dct_g n x2 /\ A_dct_g n x3
  | g_AppCong x0 x1 x2 x3 => A_dct_g n x0 /\ A_dct_g n x3
  | g_PiFst x0 => A_dct_g n x0
  | g_CPiFst x0 => A_dct_g n x0
  | g_IsoSnd x0 => A_dct_g n x0
  | g_PiSnd x0 x1 => A_dct_g n x0 /\ A_dct_g n x1
  | g_CPiCong x0 x1 => A_dct_g n x0 /\ A_dct_g (S n) x1
  | g_CAbsCong x0 x1 x2 => A_dct_g n x0 /\ A_dct_g (S n) x1 /\ A_dct_g n x2
  | g_CAppCong x0 x1 x2 => A_dct_g n x0 /\ A_dct_g n x1 /\ A_dct_g n x2
  | g_CPiSnd x0 x1 x2 => A_dct_g n x0 /\ A_dct_g n x1 /\ A_dct_g n x2
  | g_Cast x0 x1 x2 => A_dct_g n x0 /\ A_dct_g n x2
  | g_EqCong x0 x1 x2 => A_dct_g n x0 /\ A_dct_t n x1 /\ A_dct_g n x2
  | g_IsoConv x0 x1 x2 => A_dct_c n x0 /\ A_dct_c n x1 /\ A_dct_g n x2
  | g_Eta x0 => A_dct_t n x0
  | g_Left x0 x1 => A_dct_g n x0 /\ A_dct_g n x1
  | g_Right x0 x1 => A_dct_g n x0 /\ A_dct_g n x1
  end.

Fixpoint A_size_c (z : constraint) {struct z} : nat :=
  match z with
  | Eq x0 x1 x2 x3 => 1 + A_size_t x0 + A_size_t x1 + A_size_t x2
  end
with A_size_t (z : tm) {struct z} : nat :=
  match z with
  | a_Star => 1
  | a_Var_b m => 1
  | a_Var_f y => 1
  | a_Abs x0 x1 x2 => 1 + A_size_t x1 + A_size_t x2
  | a_UAbs x0 x1 => 1 + A_size_t x1
  | a_App x0 x1 x2 => 1 + A_size_t x0 + A_size_t x2
  | a_Pi x0 x1 x2 => 1 + A_size_t x1 + A_size_t x2
  | a_CAbs x0 x1 => 1 + A_size_c x0 + A_size_t x1
  | a_UCAbs x0 => 1 + A_size_t x0
  | a_CApp x0 x1 => 1 + A_size_t x0 + A_size_g x1
  | a_CPi x0 x1 => 1 + A_size_c x0 + A_size_t x1
  | a_Conv x0 x1 x2 => 1 + A_size_t x0 + A_size_g x2
  | a_Fam x0 => 1
  | a_Bullet => 1
  | a_Pattern x0 x1 x2 x3 x4 x5 => 1 + A_size_t x1 + A_size_t x4 + A_size_t x5
  | a_DataCon x0 => 1
  | a_Case x0 x1 => 1 + A_size_t x0 + A_size_b x1
  | a_Sub x0 x1 => 1 + A_size_t x1
  | a_Coerce => 1
  | a_SrcApp x0 x1 => 1 + A_size_t x0 + A_size_t x1
  end
with A_size_b (z : brs) {struct z} : nat :=
  match z with
  | br_None => 1
  | br_One x0 x1 x2 => 1 + A_size_t x1 + A_size_b x2
  end
with A_size_g (z : co) {struct z} : nat :=
  match z with
  | g_Triv => 1
  | g_Var_b m => 1
  | g_Var_f y => 1
  | g_Beta x0 x1 => 1 + A_size_t x0 + A_size_t x1
  | g_Refl x0 => 1 + A_size_t x0
  | g_Refl2 x0 x1 x2 => 1 + A_size_t x0 + A_size_t x1 + A_size_g x2
  | g_Sym x0 => 1 + A_size_g x0
  | g_Trans x0 x1 => 1 + A_size_g x0 + A_size_g x1
  | g_Sub x0 => 1 + A_size_g x0
  | g_PiCong x0 x1 x2 x3 => 1 + A_size_g x2 + A_size_g x3
  | g_AbsCong x0 x1 x2 x3 => 1 + A_size_g x2 + A_size_g x3
  | g_AppCong x0 x1 x2 x3 => 1 + A_size_g x0 + A_size_g x3
  | g_PiFst x0 => 1 + A_size_g x0
  | g_CPiFst x0 => 1 + A_size_g x0
  | g_IsoSnd x0 => 1 + A_size_g x0
  | g_PiSnd x0 x1 => 1 + A_size_g x0 + A_size_g x1
  | g_CPiCong x0 x1 => 1 + A_size_g x0 + A_size_g x1
  | g_CAbsCong x0 x1 x2 => 1 + A_size_g x0 + A_size_g x1 + A_size_g x2
  | g_CAppCong x0 x1 x2 => 1 + A_size_g x0 + A_size_g x1 + A_size_g x2
  | g_CPiSnd x0 x1 x2 => 1 + A_size_g x0 + A_size_g x1 + A_size_g x2
  | g_Cast x0 x1 x2 => 1 + A_size_g x0 + A_size_g x2
  | g_EqCong x0 x1 x2 => 1 + A_size_g x0 + A_size_t x1 + A_size_g x2
  | g_IsoConv x0 x1 x2 => 1 + A_size_c x0 + A_size_c x1 + A_size_g x2
  | g_Eta x0 => 1 + A_size_t x0
  | g_Left x0 x1 => 1 + A_size_g x0 + A_size_g x1
  | g_Right x0 x1 => 1 + A_size_g x0 + A_size_g x1
  end.

Definition A_trivco_g (g : co) : Prop :=
  match g with
  | g_Triv => True
  | _ => False
  end.

Fixpoint A_trivco_c (z : constraint) {struct z} : Prop :=
  match z with
  | Eq x0 x1 x2 x3 => trivco x0 /\ trivco x1 /\ trivco x2
  end
with trivco (z : tm) {struct z} : Prop :=
  match z with
  | a_Star => True
  | a_Var_b m => True
  | a_Var_f y => True
  | a_Abs x0 x1 x2 => trivco x1 /\ trivco x2
  | a_UAbs x0 x1 => trivco x1
  | a_App x0 x1 x2 => trivco x0 /\ trivco x2
  | a_Pi x0 x1 x2 => trivco x1 /\ trivco x2
  | a_CAbs x0 x1 => A_trivco_c x0 /\ trivco x1
  | a_UCAbs x0 => trivco x0
  | a_CApp x0 x1 => trivco x0 /\ A_trivco_g x1
  | a_CPi x0 x1 => A_trivco_c x0 /\ trivco x1
  | a_Conv x0 x1 x2 => trivco x0 /\ A_trivco_g x2
  | a_Fam x0 => True
  | a_Bullet => True
  | a_Pattern x0 x1 x2 x3 x4 x5 => trivco x1 /\ trivco x4 /\ trivco x5
  | a_DataCon x0 => True
  | a_Case x0 x1 => trivco x0 /\ A_trivco_b x1
  | a_Sub x0 x1 => trivco x1
  | a_Coerce => True
  | a_SrcApp x0 x1 => trivco x0 /\ trivco x1
  end
with A_trivco_b (z : brs) {struct z} : Prop :=
  match z with
  | br_None => True
  | br_One x0 x1 x2 => trivco x1 /\ A_trivco_b x2
  end.



Section A_helpers.
(* the simpl-never settings below are local to this section *)
Local Arguments lt_eq_lt_dec : simpl never.
Local Arguments lt_dec : simpl never.

(* ===================== tactics ===================== *)
Ltac A_cases :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : False |- _ => destruct H
  | |- _ /\ _ => split
  | |- True => exact I
  end.

Ltac A_dec :=
  repeat (match goal with
  | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | |- context [lt_dec ?a ?b] => destruct (lt_dec a b)
  | H : context [lt_dec ?a ?b] |- _ => destruct (lt_dec a b)
  | |- context [if ?c then _ else _] => destruct c; try subst
  | H : context [if ?c then _ else _] |- _ => destruct c; try subst
  end; simpl in *).

Ltac A_ih := solve [ eauto | match goal with H : forall _, _ |- _ => eapply H; eauto; try lia end ].

Ltac A_spec := repeat match goal with
  | H : forall _ : nat, _ , k : nat |- _ => pose proof (H k); pose proof (H (S k)); clear H
  end.

Ltac A_open := unfold open_tm_wrt_tm, open_tm_wrt_co, open_co_wrt_tm, open_co_wrt_co in *.

(* ===================== degree lemmas ===================== *)
Lemma A_dtt_mono :
  (forall phi k j, A_dtt_c k phi -> k <= j -> A_dtt_c j phi) /\
  (forall a k j, A_dtt_t k a -> k <= j -> A_dtt_t j a) /\
  (forall br k j, A_dtt_b k br -> k <= j -> A_dtt_b j br) /\
  (forall g k j, A_dtt_g k g -> k <= j -> A_dtt_g j g).
Proof. apply tm_mutind; intros; simpl in *; A_cases; try lia; A_ih. Qed.

Lemma A_dct_mono :
  (forall phi k j, A_dct_c k phi -> k <= j -> A_dct_c j phi) /\
  (forall a k j, A_dct_t k a -> k <= j -> A_dct_t j a) /\
  (forall br k j, A_dct_b k br -> k <= j -> A_dct_b j br) /\
  (forall g k j, A_dct_g k g -> k <= j -> A_dct_g j g).
Proof. apply tm_mutind; intros; simpl in *; A_cases; try lia; A_ih. Qed.

Lemma A_dtt_open_inv :
  (forall phi k u, A_dtt_c k (open_constraint_wrt_tm_rec k u phi) -> A_dtt_c (S k) phi) /\
  (forall a k u, A_dtt_t k (open_tm_wrt_tm_rec k u a) -> A_dtt_t (S k) a) /\
  (forall br k u, A_dtt_b k (open_brs_wrt_tm_rec k u br) -> A_dtt_b (S k) br) /\
  (forall g k u, A_dtt_g k (open_co_wrt_tm_rec k u g) -> A_dtt_g (S k) g).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dct_open_tm_inv :
  (forall phi k j u, A_dct_c j (open_constraint_wrt_tm_rec k u phi) -> A_dct_c j phi) /\
  (forall a k j u, A_dct_t j (open_tm_wrt_tm_rec k u a) -> A_dct_t j a) /\
  (forall br k j u, A_dct_b j (open_brs_wrt_tm_rec k u br) -> A_dct_b j br) /\
  (forall g k j u, A_dct_g j (open_co_wrt_tm_rec k u g) -> A_dct_g j g).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dct_open_inv :
  (forall phi k g, A_dct_c k (open_constraint_wrt_co_rec k g phi) -> A_dct_c (S k) phi) /\
  (forall a k g, A_dct_t k (open_tm_wrt_co_rec k g a) -> A_dct_t (S k) a) /\
  (forall br k g, A_dct_b k (open_brs_wrt_co_rec k g br) -> A_dct_b (S k) br) /\
  (forall g0 k g, A_dct_g k (open_co_wrt_co_rec k g g0) -> A_dct_g (S k) g0).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dtt_open_co_inv :
  (forall phi k j g, A_dtt_c j (open_constraint_wrt_co_rec k g phi) -> A_dtt_c j phi) /\
  (forall a k j g, A_dtt_t j (open_tm_wrt_co_rec k g a) -> A_dtt_t j a) /\
  (forall br k j g, A_dtt_b j (open_brs_wrt_co_rec k g br) -> A_dtt_b j br) /\
  (forall g0 k j g, A_dtt_g j (open_co_wrt_co_rec k g g0) -> A_dtt_g j g0).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dtt_open :
  (forall phi k u, (forall n, A_dtt_t n u) -> A_dtt_c (S k) phi -> A_dtt_c k (open_constraint_wrt_tm_rec k u phi)) /\
  (forall a k u, (forall n, A_dtt_t n u) -> A_dtt_t (S k) a -> A_dtt_t k (open_tm_wrt_tm_rec k u a)) /\
  (forall br k u, (forall n, A_dtt_t n u) -> A_dtt_b (S k) br -> A_dtt_b k (open_brs_wrt_tm_rec k u br)) /\
  (forall g k u, (forall n, A_dtt_t n u) -> A_dtt_g (S k) g -> A_dtt_g k (open_co_wrt_tm_rec k u g)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dct_open_tm :
  (forall phi k j u, (forall n, A_dct_t n u) -> A_dct_c j phi -> A_dct_c j (open_constraint_wrt_tm_rec k u phi)) /\
  (forall a k j u, (forall n, A_dct_t n u) -> A_dct_t j a -> A_dct_t j (open_tm_wrt_tm_rec k u a)) /\
  (forall br k j u, (forall n, A_dct_t n u) -> A_dct_b j br -> A_dct_b j (open_brs_wrt_tm_rec k u br)) /\
  (forall g k j u, (forall n, A_dct_t n u) -> A_dct_g j g -> A_dct_g j (open_co_wrt_tm_rec k u g)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dct_open :
  (forall phi k g, (forall n, A_dct_g n g) -> A_dct_c (S k) phi -> A_dct_c k (open_constraint_wrt_co_rec k g phi)) /\
  (forall a k g, (forall n, A_dct_g n g) -> A_dct_t (S k) a -> A_dct_t k (open_tm_wrt_co_rec k g a)) /\
  (forall br k g, (forall n, A_dct_g n g) -> A_dct_b (S k) br -> A_dct_b k (open_brs_wrt_co_rec k g br)) /\
  (forall g0 k g, (forall n, A_dct_g n g) -> A_dct_g (S k) g0 -> A_dct_g k (open_co_wrt_co_rec k g g0)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dtt_open_co :
  (forall phi k j g, (forall n, A_dtt_g n g) -> A_dtt_c j phi -> A_dtt_c j (open_constraint_wrt_co_rec k g phi)) /\
  (forall a k j g, (forall n, A_dtt_g n g) -> A_dtt_t j a -> A_dtt_t j (open_tm_wrt_co_rec k g a)) /\
  (forall br k j g, (forall n, A_dtt_g n g) -> A_dtt_b j br -> A_dtt_b j (open_brs_wrt_co_rec k g br)) /\
  (forall g0 k j g, (forall n, A_dtt_g n g) -> A_dtt_g j g0 -> A_dtt_g j (open_co_wrt_co_rec k g g0)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_dtt_var : forall n x, A_dtt_t n (a_Var_f x).
Proof. intros; exact I. Qed.
Lemma A_dct_var : forall n x, A_dct_t n (a_Var_f x).
Proof. intros; exact I. Qed.
Lemma A_dtt_covar : forall n c, A_dtt_g n (g_Var_f c).
Proof. intros; exact I. Qed.
Lemma A_dct_covar : forall n c, A_dct_g n (g_Var_f c).
Proof. intros; exact I. Qed.
Lemma A_dtt_triv : forall n, A_dtt_g n g_Triv.
Proof. intros; exact I. Qed.
Lemma A_dct_triv : forall n, A_dct_g n g_Triv.
Proof. intros; exact I. Qed.

(* ===================== opening is identity on low degree ===================== *)
Lemma A_open_tm_deg :
  (forall phi k u, A_dtt_c k phi -> open_constraint_wrt_tm_rec k u phi = phi) /\
  (forall a k u, A_dtt_t k a -> open_tm_wrt_tm_rec k u a = a) /\
  (forall br k u, A_dtt_b k br -> open_brs_wrt_tm_rec k u br = br) /\
  (forall g k u, A_dtt_g k g -> open_co_wrt_tm_rec k u g = g).
Proof.
  apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; try reflexivity;
  f_equal; A_ih.
Qed.

Lemma A_open_co_deg :
  (forall phi k g, A_dct_c k phi -> open_constraint_wrt_co_rec k g phi = phi) /\
  (forall a k g, A_dct_t k a -> open_tm_wrt_co_rec k g a = a) /\
  (forall br k g, A_dct_b k br -> open_brs_wrt_co_rec k g br = br) /\
  (forall g0 k g, A_dct_g k g0 -> open_co_wrt_co_rec k g g0 = g0).
Proof.
  apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; try reflexivity;
  f_equal; A_ih.
Qed.

(* ===================== size ===================== *)
Lemma A_size_open_tm : forall x,
  (forall phi k, A_size_c (open_constraint_wrt_tm_rec k (a_Var_f x) phi) = A_size_c phi) /\
  (forall a k, A_size_t (open_tm_wrt_tm_rec k (a_Var_f x) a) = A_size_t a) /\
  (forall br k, A_size_b (open_brs_wrt_tm_rec k (a_Var_f x) br) = A_size_b br) /\
  (forall g k, A_size_g (open_co_wrt_tm_rec k (a_Var_f x) g) = A_size_g g).
Proof.
  intros x; apply tm_mutind; intros; simpl in *; A_dec; try reflexivity; A_spec; lia.
Qed.

Lemma A_size_open_co : forall c,
  (forall phi k, A_size_c (open_constraint_wrt_co_rec k (g_Var_f c) phi) = A_size_c phi) /\
  (forall a k, A_size_t (open_tm_wrt_co_rec k (g_Var_f c) a) = A_size_t a) /\
  (forall br k, A_size_b (open_brs_wrt_co_rec k (g_Var_f c) br) = A_size_b br) /\
  (forall g k, A_size_g (open_co_wrt_co_rec k (g_Var_f c) g) = A_size_g g).
Proof.
  intros c; apply tm_mutind; intros; simpl in *; A_dec; try reflexivity; A_spec; lia.
Qed.

(* ===================== lc <-> degree ===================== *)
Scheme A_lc_co_ind := Induction for lc_co Sort Prop
  with A_lc_brs_ind := Induction for lc_brs Sort Prop
  with A_lc_tm_ind := Induction for lc_tm Sort Prop
  with A_lc_constraint_ind := Induction for lc_constraint Sort Prop.
Combined Scheme A_lc_mutind from A_lc_co_ind, A_lc_brs_ind, A_lc_tm_ind, A_lc_constraint_ind.

Lemma A_lc_deg :
  (forall g, lc_co g -> A_dtt_g 0 g /\ A_dct_g 0 g) /\
  (forall br, lc_brs br -> A_dtt_b 0 br /\ A_dct_b 0 br) /\
  (forall a, lc_tm a -> A_dtt_t 0 a /\ A_dct_t 0 a) /\
  (forall phi, lc_constraint phi -> A_dtt_c 0 phi /\ A_dct_c 0 phi).
Proof.
  destruct (atom_fresh empty) as [x0 _].
  apply A_lc_mutind; intros; simpl in *; A_open;
  repeat match goal with H : forall _ : _, _ |- _ => specialize (H x0) end;
  pose proof A_dtt_open_inv as [? [? [? ?]]];
  pose proof A_dct_open_tm_inv as [? [? [? ?]]];
  pose proof A_dct_open_inv as [? [? [? ?]]];
  pose proof A_dtt_open_co_inv as [? [? [? ?]]];
  A_cases; eauto.
Qed.

Lemma A_deg_lc_n : forall n,
  (forall phi, A_size_c phi <= n -> A_dtt_c 0 phi -> A_dct_c 0 phi -> lc_constraint phi) /\
  (forall a, A_size_t a <= n -> A_dtt_t 0 a -> A_dct_t 0 a -> lc_tm a) /\
  (forall br, A_size_b br <= n -> A_dtt_b 0 br -> A_dct_b 0 br -> lc_brs br) /\
  (forall g, A_size_g g <= n -> A_dtt_g 0 g -> A_dct_g 0 g -> lc_co g).
Proof.
  induction n.
  - repeat split; intros z Hs; destruct z; simpl in Hs; lia.
  - destruct IHn as [IHc [IHt [IHb IHg]]].
    pose proof A_dtt_open as [? [? [? ?]]];
    pose proof A_dct_open_tm as [? [? [? ?]]];
    pose proof A_dct_open as [? [? [? ?]]];
    pose proof A_dtt_open_co as [? [? [? ?]]].
    repeat split; intros z Hs Hd1 Hd2; destruct z; simpl in *; A_cases; try lia; constructor;
    try intro; A_open;
    first [apply IHc | apply IHt | apply IHb | apply IHg];
    try (rewrite ?(proj1 (proj2 (A_size_open_tm _))), ?(proj2 (proj2 (proj2 (A_size_open_tm _)))),
                 ?(proj1 (proj2 (A_size_open_co _))), ?(proj2 (proj2 (proj2 (A_size_open_co _))));
         lia);
    eauto using A_dtt_var, A_dct_var, A_dtt_covar, A_dct_covar.
Qed.

Lemma A_deg_lc_t : forall a, A_dtt_t 0 a -> A_dct_t 0 a -> lc_tm a.
Proof. intros a; apply (proj1 (proj2 (A_deg_lc_n (A_size_t a)))); lia. Qed.

Lemma A_lc_deg_t : forall a, lc_tm a -> A_dtt_t 0 a /\ A_dct_t 0 a.
Proof. apply A_lc_deg. Qed.

Lemma A_lc_dtt_all : forall a, lc_tm a -> forall n, A_dtt_t n a.
Proof. intros a H n; destruct (A_lc_deg_t a H). eapply A_dtt_mono; eauto; lia. Qed.

Lemma A_lc_dct_all : forall a, lc_tm a -> forall n, A_dct_t n a.
Proof. intros a H n; destruct (A_lc_deg_t a H). eapply A_dct_mono; eauto; lia. Qed.

(* ===================== substitution ===================== *)
Lemma A_subst_dtt :
  (forall phi k u x, (forall n, A_dtt_t n u) -> A_dtt_c k phi -> A_dtt_c k (tm_subst_tm_constraint u x phi)) /\
  (forall a k u x, (forall n, A_dtt_t n u) -> A_dtt_t k a -> A_dtt_t k (tm_subst_tm_tm u x a)) /\
  (forall br k u x, (forall n, A_dtt_t n u) -> A_dtt_b k br -> A_dtt_b k (tm_subst_tm_brs u x br)) /\
  (forall g k u x, (forall n, A_dtt_t n u) -> A_dtt_g k g -> A_dtt_g k (tm_subst_tm_co u x g)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_subst_dct :
  (forall phi k u x, (forall n, A_dct_t n u) -> A_dct_c k phi -> A_dct_c k (tm_subst_tm_constraint u x phi)) /\
  (forall a k u x, (forall n, A_dct_t n u) -> A_dct_t k a -> A_dct_t k (tm_subst_tm_tm u x a)) /\
  (forall br k u x, (forall n, A_dct_t n u) -> A_dct_b k br -> A_dct_b k (tm_subst_tm_brs u x br)) /\
  (forall g k u x, (forall n, A_dct_t n u) -> A_dct_g k g -> A_dct_g k (tm_subst_tm_co u x g)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_subst_fresh :
  (forall phi u x, x `notin` fv_tm_tm_constraint phi -> tm_subst_tm_constraint u x phi = phi) /\
  (forall a u x, x `notin` fv_tm_tm_tm a -> tm_subst_tm_tm u x a = a) /\
  (forall br u x, x `notin` fv_tm_tm_brs br -> tm_subst_tm_brs u x br = br) /\
  (forall g u x, x `notin` fv_tm_tm_co g -> tm_subst_tm_co u x g = g).
Proof.
  apply tm_mutind; intros; simpl in *; A_dec; try reflexivity; try (exfalso; fsetdec);
  f_equal; solve [match goal with H : forall _, _ |- _ => apply H; fsetdec end].
Qed.

Lemma A_subst_open :
  (forall phi k b u x, (forall n, A_dtt_t n u) ->
     tm_subst_tm_constraint u x (open_constraint_wrt_tm_rec k b phi)
     = open_constraint_wrt_tm_rec k (tm_subst_tm_tm u x b) (tm_subst_tm_constraint u x phi)) /\
  (forall a k b u x, (forall n, A_dtt_t n u) ->
     tm_subst_tm_tm u x (open_tm_wrt_tm_rec k b a)
     = open_tm_wrt_tm_rec k (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x a)) /\
  (forall br k b u x, (forall n, A_dtt_t n u) ->
     tm_subst_tm_brs u x (open_brs_wrt_tm_rec k b br)
     = open_brs_wrt_tm_rec k (tm_subst_tm_tm u x b) (tm_subst_tm_brs u x br)) /\
  (forall g k b u x, (forall n, A_dtt_t n u) ->
     tm_subst_tm_co u x (open_co_wrt_tm_rec k b g)
     = open_co_wrt_tm_rec k (tm_subst_tm_tm u x b) (tm_subst_tm_co u x g)).
Proof.
  pose proof A_open_tm_deg as [_ [Ho _]].
  apply tm_mutind; intros; simpl in *; A_dec; try lia; try reflexivity;
  try (symmetry; apply Ho; auto; fail);
  f_equal; A_ih.
Qed.

Lemma A_subst_open_co :
  (forall phi k g u x, (forall n, A_dct_t n u) ->
     tm_subst_tm_constraint u x (open_constraint_wrt_co_rec k g phi)
     = open_constraint_wrt_co_rec k (tm_subst_tm_co u x g) (tm_subst_tm_constraint u x phi)) /\
  (forall a k g u x, (forall n, A_dct_t n u) ->
     tm_subst_tm_tm u x (open_tm_wrt_co_rec k g a)
     = open_tm_wrt_co_rec k (tm_subst_tm_co u x g) (tm_subst_tm_tm u x a)) /\
  (forall br k g u x, (forall n, A_dct_t n u) ->
     tm_subst_tm_brs u x (open_brs_wrt_co_rec k g br)
     = open_brs_wrt_co_rec k (tm_subst_tm_co u x g) (tm_subst_tm_brs u x br)) /\
  (forall g0 k g u x, (forall n, A_dct_t n u) ->
     tm_subst_tm_co u x (open_co_wrt_co_rec k g g0)
     = open_co_wrt_co_rec k (tm_subst_tm_co u x g) (tm_subst_tm_co u x g0)).
Proof.
  pose proof A_open_co_deg as [_ [Ho _]].
  apply tm_mutind; intros; simpl in *; A_dec; try lia; try reflexivity;
  try (symmetry; apply Ho; auto; fail);
  f_equal; A_ih.
Qed.

Lemma A_subst_intro :
  (forall phi k u x, x `notin` fv_tm_tm_constraint phi ->
     tm_subst_tm_constraint u x (open_constraint_wrt_tm_rec k (a_Var_f x) phi) = open_constraint_wrt_tm_rec k u phi) /\
  (forall a k u x, x `notin` fv_tm_tm_tm a ->
     tm_subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) a) = open_tm_wrt_tm_rec k u a) /\
  (forall br k u x, x `notin` fv_tm_tm_brs br ->
     tm_subst_tm_brs u x (open_brs_wrt_tm_rec k (a_Var_f x) br) = open_brs_wrt_tm_rec k u br) /\
  (forall g k u x, x `notin` fv_tm_tm_co g ->
     tm_subst_tm_co u x (open_co_wrt_tm_rec k (a_Var_f x) g) = open_co_wrt_tm_rec k u g).
Proof.
  apply tm_mutind; intros; simpl in *; A_dec; try congruence; try reflexivity; try (exfalso; fsetdec);
  f_equal; solve [match goal with H : forall _, _ |- _ => apply H; fsetdec end].
Qed.

Lemma A_subst_subst :
  (forall phi u v x y, x <> y -> y `notin` fv_tm_tm_tm u ->
     tm_subst_tm_constraint u x (tm_subst_tm_constraint v y phi)
     = tm_subst_tm_constraint (tm_subst_tm_tm u x v) y (tm_subst_tm_constraint u x phi)) /\
  (forall a u v x y, x <> y -> y `notin` fv_tm_tm_tm u ->
     tm_subst_tm_tm u x (tm_subst_tm_tm v y a)
     = tm_subst_tm_tm (tm_subst_tm_tm u x v) y (tm_subst_tm_tm u x a)) /\
  (forall br u v x y, x <> y -> y `notin` fv_tm_tm_tm u ->
     tm_subst_tm_brs u x (tm_subst_tm_brs v y br)
     = tm_subst_tm_brs (tm_subst_tm_tm u x v) y (tm_subst_tm_brs u x br)) /\
  (forall g u v x y, x <> y -> y `notin` fv_tm_tm_tm u ->
     tm_subst_tm_co u x (tm_subst_tm_co v y g)
     = tm_subst_tm_co (tm_subst_tm_tm u x v) y (tm_subst_tm_co u x g)).
Proof.
  pose proof A_subst_fresh as [_ [Hf _]].
  apply tm_mutind; intros; simpl in *; A_dec; try congruence; try reflexivity;
  try (symmetry; apply Hf; auto; fail);
  f_equal; A_ih.
Qed.

(* ===================== free variables ===================== *)
Lemma A_fv_open_upper : forall b,
  (forall phi k, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k b phi) [<=] fv_tm_tm_constraint phi `union` fv_tm_tm_tm b) /\
  (forall a k, fv_tm_tm_tm (open_tm_wrt_tm_rec k b a) [<=] fv_tm_tm_tm a `union` fv_tm_tm_tm b) /\
  (forall br k, fv_tm_tm_brs (open_brs_wrt_tm_rec k b br) [<=] fv_tm_tm_brs br `union` fv_tm_tm_tm b) /\
  (forall g k, fv_tm_tm_co (open_co_wrt_tm_rec k b g) [<=] fv_tm_tm_co g `union` fv_tm_tm_tm b).
Proof. intros b; apply tm_mutind; intros; simpl in *; A_dec; A_spec; fsetdec. Qed.

Lemma A_fv_open_lower : forall b,
  (forall phi k, fv_tm_tm_constraint phi [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k b phi)) /\
  (forall a k, fv_tm_tm_tm a [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k b a)) /\
  (forall br k, fv_tm_tm_brs br [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k b br)) /\
  (forall g k, fv_tm_tm_co g [<=] fv_tm_tm_co (open_co_wrt_tm_rec k b g)).
Proof. intros b; apply tm_mutind; intros; simpl in *; A_dec; A_spec; fsetdec. Qed.

Lemma A_fv_open_co_upper : forall g,
  (forall phi k, fv_tm_tm_constraint (open_constraint_wrt_co_rec k g phi) [<=] fv_tm_tm_constraint phi `union` fv_tm_tm_co g) /\
  (forall a k, fv_tm_tm_tm (open_tm_wrt_co_rec k g a) [<=] fv_tm_tm_tm a `union` fv_tm_tm_co g) /\
  (forall br k, fv_tm_tm_brs (open_brs_wrt_co_rec k g br) [<=] fv_tm_tm_brs br `union` fv_tm_tm_co g) /\
  (forall g0 k, fv_tm_tm_co (open_co_wrt_co_rec k g g0) [<=] fv_tm_tm_co g0 `union` fv_tm_tm_co g).
Proof. intros g; apply tm_mutind; intros; simpl in *; A_dec; A_spec; fsetdec. Qed.

Lemma A_fv_open_co_lower : forall g,
  (forall phi k, fv_tm_tm_constraint phi [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k g phi)) /\
  (forall a k, fv_tm_tm_tm a [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k g a)) /\
  (forall br k, fv_tm_tm_brs br [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k g br)) /\
  (forall g0 k, fv_tm_tm_co g0 [<=] fv_tm_tm_co (open_co_wrt_co_rec k g g0)).
Proof. intros g; apply tm_mutind; intros; simpl in *; A_dec; A_spec; fsetdec. Qed.

Lemma A_fv_subst_upper : forall u x,
  (forall phi, fv_tm_tm_constraint (tm_subst_tm_constraint u x phi) [<=] fv_tm_tm_tm u `union` remove x (fv_tm_tm_constraint phi)) /\
  (forall a, fv_tm_tm_tm (tm_subst_tm_tm u x a) [<=] fv_tm_tm_tm u `union` remove x (fv_tm_tm_tm a)) /\
  (forall br, fv_tm_tm_brs (tm_subst_tm_brs u x br) [<=] fv_tm_tm_tm u `union` remove x (fv_tm_tm_brs br)) /\
  (forall g, fv_tm_tm_co (tm_subst_tm_co u x g) [<=] fv_tm_tm_tm u `union` remove x (fv_tm_tm_co g)).
Proof. intros u x; apply tm_mutind; intros; simpl in *; A_dec; fsetdec. Qed.

(* ===================== closing ===================== *)
Lemma A_close_spec : forall u x,
  (forall phi k, open_constraint_wrt_tm_rec k u (A_close_c_rec k x phi) = tm_subst_tm_constraint u x phi) /\
  (forall a k, open_tm_wrt_tm_rec k u (close_tm_wrt_tm_rec k x a) = tm_subst_tm_tm u x a) /\
  (forall br k, open_brs_wrt_tm_rec k u (A_close_b_rec k x br) = tm_subst_tm_brs u x br) /\
  (forall g k, open_co_wrt_tm_rec k u (A_close_g_rec k x g) = tm_subst_tm_co u x g).
Proof.
  intros u x; apply tm_mutind; intros; simpl in *; A_dec; try lia; try reflexivity;
  try (f_equal; lia); f_equal; auto.
Qed.

Lemma A_close_notin : forall x,
  (forall phi k, x `notin` fv_tm_tm_constraint (A_close_c_rec k x phi)) /\
  (forall a k, x `notin` fv_tm_tm_tm (close_tm_wrt_tm_rec k x a)) /\
  (forall br k, x `notin` fv_tm_tm_brs (A_close_b_rec k x br)) /\
  (forall g k, x `notin` fv_tm_tm_co (A_close_g_rec k x g)).
Proof. intros x; apply tm_mutind; intros; simpl in *; A_dec; A_spec; fsetdec. Qed.

Lemma A_fv_close_upper : forall x,
  (forall phi k, fv_tm_tm_constraint (A_close_c_rec k x phi) [<=] fv_tm_tm_constraint phi) /\
  (forall a k, fv_tm_tm_tm (close_tm_wrt_tm_rec k x a) [<=] fv_tm_tm_tm a) /\
  (forall br k, fv_tm_tm_brs (A_close_b_rec k x br) [<=] fv_tm_tm_brs br) /\
  (forall g k, fv_tm_tm_co (A_close_g_rec k x g) [<=] fv_tm_tm_co g).
Proof. intros x; apply tm_mutind; intros; simpl in *; A_dec; A_spec; fsetdec. Qed.

(* ===================== trivco ===================== *)
Lemma A_trivco_open :
  (forall phi k u, trivco u -> A_trivco_c phi -> A_trivco_c (open_constraint_wrt_tm_rec k u phi)) /\
  (forall a k u, trivco u -> trivco a -> trivco (open_tm_wrt_tm_rec k u a)) /\
  (forall br k u, trivco u -> A_trivco_b br -> A_trivco_b (open_brs_wrt_tm_rec k u br)) /\
  (forall g k u, trivco u -> A_trivco_g g -> A_trivco_g (open_co_wrt_tm_rec k u g)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_trivco_open_inv :
  (forall phi k u, A_trivco_c (open_constraint_wrt_tm_rec k u phi) -> A_trivco_c phi) /\
  (forall a k u, trivco (open_tm_wrt_tm_rec k u a) -> trivco a) /\
  (forall br k u, A_trivco_b (open_brs_wrt_tm_rec k u br) -> A_trivco_b br) /\
  (forall g k u, A_trivco_g (open_co_wrt_tm_rec k u g) -> A_trivco_g g).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_trivco_subst :
  (forall phi u x, trivco u -> A_trivco_c phi -> A_trivco_c (tm_subst_tm_constraint u x phi)) /\
  (forall a u x, trivco u -> trivco a -> trivco (tm_subst_tm_tm u x a)) /\
  (forall br u x, trivco u -> A_trivco_b br -> A_trivco_b (tm_subst_tm_brs u x br)) /\
  (forall g u x, trivco u -> A_trivco_g g -> A_trivco_g (tm_subst_tm_co u x g)).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_trivco_open_co_inv :
  (forall phi k c, A_trivco_c (open_constraint_wrt_co_rec k (g_Var_f c) phi) -> A_trivco_c phi) /\
  (forall a k c, trivco (open_tm_wrt_co_rec k (g_Var_f c) a) -> trivco a) /\
  (forall br k c, A_trivco_b (open_brs_wrt_co_rec k (g_Var_f c) br) -> A_trivco_b br) /\
  (forall g k c, A_trivco_g (open_co_wrt_co_rec k (g_Var_f c) g) -> A_trivco_g g).
Proof. apply tm_mutind; intros; simpl in *; A_dec; A_cases; try lia; A_ih. Qed.

Lemma A_trivco_open_co_id :
  (forall phi k g, A_trivco_c phi -> open_constraint_wrt_co_rec k g phi = phi) /\
  (forall a k g, trivco a -> open_tm_wrt_co_rec k g a = a) /\
  (forall br k g, A_trivco_b br -> open_brs_wrt_co_rec k g br = br) /\
  (forall g0 k g, A_trivco_g g0 -> open_co_wrt_co_rec k g g0 = g0).
Proof.
  apply tm_mutind; intros; simpl in *; A_cases; try reflexivity; f_equal; A_ih.
Qed.

End A_helpers.

(* ======================================================================= *)
(* ===================== target lemmas (skelA.v) ========================= *)
(* ======================================================================= *)

(* --- opening a locally closed term does nothing --- *)
Lemma lc_open_tm_tm : forall a, lc_tm a -> forall k u, open_tm_wrt_tm_rec k u a = a.
Proof.
  intros a H k u. apply A_open_tm_deg. apply A_lc_dtt_all; auto.
Qed.

Lemma lc_open_tm_co : forall a, lc_tm a -> forall k g, open_tm_wrt_co_rec k g a = a.
Proof.
  intros a H k g. apply A_open_co_deg. apply A_lc_dct_all; auto.
Qed.

(* --- substitution --- *)
Lemma tm_subst_fresh : forall a u x, x `notin` fv_tm_tm_tm a -> tm_subst_tm_tm u x a = a.
Proof. intros. apply A_subst_fresh; auto. Qed.

Lemma tm_subst_lc : forall a u x, lc_tm a -> lc_tm u -> lc_tm (tm_subst_tm_tm u x a).
Proof.
  intros a u x Ha Hu. destruct (A_lc_deg_t a Ha).
  apply A_deg_lc_t.
  - apply A_subst_dtt; auto. apply A_lc_dtt_all; auto.
  - apply A_subst_dct; auto. apply A_lc_dct_all; auto.
Qed.

Lemma tm_subst_open : forall a b u x, lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_tm a b) = open_tm_wrt_tm (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b).
Proof.
  intros. unfold open_tm_wrt_tm. apply A_subst_open. apply A_lc_dtt_all; auto.
Qed.

Lemma tm_subst_open_var : forall a u x y, y <> x -> lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y)) = open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y).
Proof.
  intros. rewrite tm_subst_open; auto. simpl.
  destruct (y == x); [congruence | reflexivity].
Qed.

Lemma tm_subst_open_co : forall a g u x, lc_tm u ->
  tm_subst_tm_tm u x (open_tm_wrt_co a g) = open_tm_wrt_co (tm_subst_tm_tm u x a) (tm_subst_tm_co u x g).
Proof.
  intros. unfold open_tm_wrt_co. apply A_subst_open_co. apply A_lc_dct_all; auto.
Qed.

Lemma tm_subst_intro : forall a u x, x `notin` fv_tm_tm_tm a ->
  open_tm_wrt_tm a u = tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f x)).
Proof.
  intros. unfold open_tm_wrt_tm. symmetry. apply A_subst_intro; auto.
Qed.

Lemma tm_subst_var_same : forall u x, tm_subst_tm_tm u x (a_Var_f x) = u.
Proof. intros. simpl. destruct (x == x); congruence. Qed.

Lemma tm_subst_subst : forall a u v x y, x <> y -> y `notin` fv_tm_tm_tm u -> lc_tm u -> lc_tm v ->
  tm_subst_tm_tm u x (tm_subst_tm_tm v y a) = tm_subst_tm_tm (tm_subst_tm_tm u x v) y (tm_subst_tm_tm u x a).
Proof. intros. apply A_subst_subst; auto. Qed.

(* --- local closure --- *)
Lemma lc_tm_open : forall L a u,
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm a (a_Var_f x))) -> lc_tm u -> lc_tm (open_tm_wrt_tm a u).
Proof.
  intros L a u H Hu. destruct (atom_fresh L) as [x Hx].
  destruct (A_lc_deg_t _ (H x Hx)) as [D1 D2]. unfold open_tm_wrt_tm in *.
  apply A_deg_lc_t.
  - apply A_dtt_open; [apply A_lc_dtt_all; auto | eapply A_dtt_open_inv; eauto].
  - apply A_dct_open_tm; [apply A_lc_dct_all; auto | eapply A_dct_open_tm_inv; eauto].
Qed.

Lemma lc_tm_body_all : forall a x, lc_tm (open_tm_wrt_tm a (a_Var_f x)) -> forall y, lc_tm (open_tm_wrt_tm a (a_Var_f y)).
Proof.
  intros a x H y. destruct (A_lc_deg_t _ H) as [D1 D2]. unfold open_tm_wrt_tm in *.
  apply A_deg_lc_t.
  - apply A_dtt_open; [intro; exact I | eapply A_dtt_open_inv; eauto].
  - apply A_dct_open_tm; [intro; exact I | eapply A_dct_open_tm_inv; eauto].
Qed.

Lemma lc_tm_open_co_triv : forall L a,
  (forall c, c `notin` L -> lc_tm (open_tm_wrt_co a (g_Var_f c))) -> lc_tm (open_tm_wrt_co a g_Triv).
Proof.
  intros L a H. destruct (atom_fresh L) as [c Hc].
  destruct (A_lc_deg_t _ (H c Hc)) as [D1 D2]. unfold open_tm_wrt_co in *.
  apply A_deg_lc_t.
  - apply A_dtt_open_co; [intro; exact I | eapply A_dtt_open_co_inv; eauto].
  - apply A_dct_open; [intro; exact I | eapply A_dct_open_inv; eauto].
Qed.

Lemma lc_tm_body_co_all : forall a c, lc_tm (open_tm_wrt_co a (g_Var_f c)) -> forall d, lc_tm (open_tm_wrt_co a (g_Var_f d)).
Proof.
  intros a c H d. destruct (A_lc_deg_t _ H) as [D1 D2]. unfold open_tm_wrt_co in *.
  apply A_deg_lc_t.
  - apply A_dtt_open_co; [intro; exact I | eapply A_dtt_open_co_inv; eauto].
  - apply A_dct_open; [intro; exact I | eapply A_dct_open_inv; eauto].
Qed.

(* --- free variables --- *)
Lemma fv_open_upper : forall a b, fv_tm_tm_tm (open_tm_wrt_tm a b) [<=] fv_tm_tm_tm a `union` fv_tm_tm_tm b.
Proof. intros. apply A_fv_open_upper. Qed.

Lemma fv_open_lower : forall a b, fv_tm_tm_tm a [<=] fv_tm_tm_tm (open_tm_wrt_tm a b).
Proof. intros. apply A_fv_open_lower. Qed.

Lemma fv_open_co_upper : forall a g, fv_tm_tm_tm (open_tm_wrt_co a g) [<=] fv_tm_tm_tm a `union` fv_tm_tm_co g.
Proof. intros. apply A_fv_open_co_upper. Qed.

Lemma fv_open_co_lower : forall a g, fv_tm_tm_tm a [<=] fv_tm_tm_tm (open_tm_wrt_co a g).
Proof. intros. apply A_fv_open_co_lower. Qed.

Lemma fv_subst_upper : forall a u x, fv_tm_tm_tm (tm_subst_tm_tm u x a) [<=] fv_tm_tm_tm u `union` remove x (fv_tm_tm_tm a).
Proof. intros. apply A_fv_subst_upper. Qed.

(* --- closing --- *)
Lemma close_tm_spec : forall a x u, lc_tm a -> open_tm_wrt_tm (close_tm_wrt_tm x a) u = tm_subst_tm_tm u x a.
Proof. intros. unfold open_tm_wrt_tm, close_tm_wrt_tm. apply A_close_spec. Qed.

Lemma close_tm_notin : forall a x, x `notin` fv_tm_tm_tm (close_tm_wrt_tm x a).
Proof. intros. unfold close_tm_wrt_tm. apply A_close_notin. Qed.

Lemma fv_close_upper : forall a x, fv_tm_tm_tm (close_tm_wrt_tm x a) [<=] fv_tm_tm_tm a.
Proof. intros. unfold close_tm_wrt_tm. apply A_fv_close_upper. Qed.

(* --- trivco: all coercions are g_Triv --- *)
Lemma trivco_Star : trivco a_Star.
Proof. exact I. Qed.

Lemma trivco_open : forall a u, trivco a -> trivco u -> trivco (open_tm_wrt_tm a u).
Proof. intros. unfold open_tm_wrt_tm. apply A_trivco_open; auto. Qed.

Lemma trivco_open_inv : forall a x, trivco (open_tm_wrt_tm a (a_Var_f x)) -> trivco a.
Proof. intros. unfold open_tm_wrt_tm in *. eapply A_trivco_open_inv; eauto. Qed.

Lemma trivco_subst : forall a u x, trivco a -> trivco u -> trivco (tm_subst_tm_tm u x a).
Proof. intros. apply A_trivco_subst; auto. Qed.

Lemma trivco_open_co_var : forall a c, trivco (open_tm_wrt_co a (g_Var_f c)) ->
  trivco a /\ (forall g, open_tm_wrt_co a g = a).
Proof.
  intros a c H. unfold open_tm_wrt_co in *.
  assert (Ha : trivco a) by (eapply A_trivco_open_co_inv; eauto).
  split; auto. intros g. apply A_trivco_open_co_id; auto.
Qed.

(* structural facts, one per constructor used by roleing/Typing/Par: *)
Lemma trivco_App : forall a nu b, trivco (a_App a nu b) <-> trivco a /\ trivco b.
Proof. intros; simpl; tauto. Qed.

Lemma trivco_UAbs : forall rho a, trivco (a_UAbs rho a) <-> trivco a.
Proof. intros; simpl; tauto. Qed.

Lemma trivco_Pi : forall rho A B, trivco (a_Pi rho A B) <-> trivco A /\ trivco B.
Proof. intros; simpl; tauto. Qed.

Lemma trivco_UCAbs : forall a, trivco (a_UCAbs a) <-> trivco a.
Proof. intros; simpl; tauto. Qed.

Lemma trivco_CApp : forall a, trivco (a_CApp a g_Triv) <-> trivco a.
Proof. intros; simpl; tauto. Qed.

Lemma trivco_CPi : forall a b A R B, trivco (a_CPi (Eq a b A R) B) <-> trivco a /\ trivco b /\ trivco A /\ trivco B.
Proof. intros; simpl; tauto. Qed.

Lemma trivco_Fam : forall F, trivco (a_Fam F).
Proof. intros; exact I. Qed.

Lemma trivco_Bullet : trivco a_Bullet.
Proof. exact I. Qed.

Lemma trivco_Var : forall x, trivco (a_Var_f x).
Proof. intros; exact I. Qed.

Lemma trivco_Pattern : forall a F Apps b1 b2, trivco (a_Pattern Nom a F Apps b1 b2) <-> trivco a /\ trivco b1 /\ trivco b2.
Proof. intros; simpl; tauto. Qed.
Opaque trivco close_tm_wrt_tm.

(* ===== part B ===== *)
(* Part B: facts about the concrete signature [toplevel] (only Fix is bound).
   Everything here is REAL (Definitions) except the lemmas, which are Axioms in the skeleton. *)

Definition F0 : tm := a_Fam Fix.
Definition fixterm (c d : tm) : tm := a_App (a_App (a_Fam Fix) (Rho Irrel) c) (Role Nom) d.
Definition fixbody (d : tm) : tm :=
  a_App d (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) d).
Definition FixTyBody : tm := a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1).

Lemma binds_toplevel : forall F s, binds F s toplevel -> F = Fix /\ s = Ax FixPat FixDef FixTy Nom (Nom :: nil).
Proof.
  intros F s H. unfold binds, toplevel, one in H. simpl in H.
  destruct H as [H|[]]. inversion H; subst; auto.
Qed.

Lemma toplevel_binds : binds Fix (Ax FixPat FixDef FixTy Nom (Nom :: nil)) toplevel.
Proof.
  unfold binds, toplevel, one. simpl. left; reflexivity.
Qed.

Lemma not_AppsPath : forall R a F Apps5, ~ AppsPath R a F Apps5.
Proof.
  intros R a F Apps5 H. induction H; auto.
  - apply binds_toplevel in H. destruct H as [_ H]; discriminate.
  - apply binds_toplevel in H. destruct H as [_ H]. inversion H; subst.
    apply H0. apply NomBot.
Qed.

Lemma not_SatApp : forall F Apps5, ~ SatApp F Apps5.
Proof.
  intros F Apps5 H. inversion H; subst.
  - apply binds_toplevel in H0. destruct H0 as [_ H0]; discriminate.
  - apply binds_toplevel in H0. destruct H0 as [_ H0]. inversion H0; subst.
    apply H1. apply NomBot.
Qed.

Lemma not_RolePath_Cs : forall F A Rs, ~ binds F (Cs A Rs) toplevel.
Proof.
  intros F A Rs H. apply binds_toplevel in H. destruct H as [_ H]; discriminate.
Qed.

(* value paths / case paths *)
Lemma ValuePath_head : forall a F, ValuePath a F -> F = Fix.
Proof.
  intros a F H. induction H; auto.
  - apply binds_toplevel in H. tauto.
  - apply binds_toplevel in H. tauto.
Qed.

Lemma CasePath_inv : forall R a F, CasePath R a F -> F = Fix /\ ValuePath a Fix /\ ~ subtm_pattern_agree a FixPat.
Proof.
  intros R a F H. inversion H; subst.
  - exfalso. eapply not_RolePath_Cs; eauto.
  - exfalso. apply binds_toplevel in H1. destruct H1 as [_ H1]. inversion H1; subst.
    apply H2. apply NomBot.
  - apply binds_toplevel in H1. destruct H1 as [H1 H3]. inversion H3; subst.
    auto.
Qed.

Lemma CasePath_intro : forall R a, ValuePath a Fix -> ~ subtm_pattern_agree a FixPat -> CasePath R a Fix.
Proof.
  intros R a H1 H2. eapply CasePath_UnMatch; eauto. apply toplevel_binds.
Qed.

Lemma ValuePath_Fam : ValuePath (a_Fam Fix) Fix.
Proof.
  eapply ValuePath_Const. apply toplevel_binds.
Qed.

Lemma ValuePath_shape : forall a F, ValuePath a F ->
  a = a_Fam F \/ (exists b nu c, a = a_App b nu c /\ ValuePath b F /\ lc_tm c) \/ (exists b, a = a_CApp b g_Triv /\ ValuePath b F).
Proof.
  intros a F H. inversion H; subst; eauto 10.
Qed.

(* pattern agreement *)
Lemma tm_pattern_agree_Fix : forall a, tm_pattern_agree a FixPat <-> exists c d, a = fixterm c d /\ lc_tm c /\ lc_tm d.
Proof.
  intro a. split.
  - intro H. unfold FixPat in H. inversion H; subst.
    inversion H5; subst. match goal with Hx : tm_pattern_agree _ (a_Fam _) |- _ => inversion Hx; subst end.
    do 2 eexists. unfold fixterm. eauto.
  - intros [c [d [Ha [Hc Hd]]]]. subst. unfold fixterm, FixPat.
    apply tm_pattern_agree_AppRelR; auto.
    apply tm_pattern_agree_AppIrrel; auto.
    apply tm_pattern_agree_Const.
Qed.

Lemma tm_subpattern_nonagree_Fix : forall a, tm_subpattern_agree a FixPat -> ~ tm_pattern_agree a FixPat ->
  a = a_Fam Fix \/ exists c, lc_tm c /\ a = a_App (a_Fam Fix) (Rho Irrel) c.
Proof.
  intros a H Hn. unfold FixPat in *. inversion H; subst.
  - contradiction.
  - match goal with Hx : tm_subpattern_agree _ (a_App _ _ _) |- _ => inversion Hx; subst end.
    + match goal with Hx : tm_pattern_agree _ (a_App _ _ _) |- _ => inversion Hx; subst end.
      match goal with Hx : tm_pattern_agree _ (a_Fam _) |- _ => inversion Hx; subst end.
      right. eauto.
    + match goal with Hx : tm_subpattern_agree _ (a_Fam _) |- _ => inversion Hx; subst end.
      match goal with Hx : tm_pattern_agree _ (a_Fam _) |- _ => inversion Hx; subst end.
      left; auto.
Qed.

Lemma not_subtm_pattern_agree_Fam : ~ subtm_pattern_agree (a_Fam Fix) FixPat.
Proof.
  intro H. unfold FixPat in H. inversion H; subst. inversion H0.
Qed.

(* a path is a non-agreeing path unless it contains a fixterm in its head chain; in particular: *)
Lemma subtm_pattern_agree_Fix_inv : forall a, subtm_pattern_agree a FixPat ->
  (exists c d, a = fixterm c d /\ lc_tm c /\ lc_tm d) \/
  (exists b nu c, a = a_App b nu c /\ lc_tm c /\ subtm_pattern_agree b FixPat) \/
  (exists b, a = a_CApp b g_Triv /\ subtm_pattern_agree b FixPat).
Proof.
  intros a H. inversion H; subst.
  - left. apply tm_pattern_agree_Fix; auto.
  - right; left. do 3 eexists. split; [reflexivity|]. split; [assumption|]. unfold FixPat; assumption.
  - right; right. eexists. split; [reflexivity|]. unfold FixPat; assumption.
Qed.

(* Rename / MatchSubst *)
Lemma Rename_FixPat : forall p1 b1 D D', Rename FixPat FixDef p1 b1 D D' ->
  exists y, y `notin` D /\
    p1 = a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Role Nom) (a_Var_f y) /\
    b1 = a_App (a_Var_f y) (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) (a_Var_f y)).
Proof.
  intros p1 b1 D D' H. unfold FixPat, FixDef in H. inversion H; subst.
  inversion H8; subst. match goal with Hx : Rename (a_Fam _) _ _ _ _ _ |- _ => inversion Hx; subst end.
  exists y. split.
  - intro Hy. apply H9. apply AtomSetImpl.union_2. auto.
  - split; auto. simpl. repeat match goal with |- context [if ?c then _ else _] => destruct c; [|congruence] end. reflexivity.
Qed.

Lemma Rename_FixPat_exists : forall D, exists p1 b1 D', Rename FixPat FixDef p1 b1 D D'.
Proof.
  intro D. destruct (atom_fresh D) as [y Hy].
  exists (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Role Nom) (a_Var_f y)).
  exists (tm_subst_tm_tm (a_Var_f y) FixVar2 FixDef).
  exists (singleton y `union` AtomSetImpl.empty).
  unfold FixPat. apply Rename_AppRel.
  - apply Rename_AppIrrel. apply Rename_Base. unfold FixDef. repeat constructor.
  - intro Hin. apply Hy. apply AtomSetImpl.union_1 in Hin. destruct Hin as [Hin|Hin]; auto.
    apply AtomSetImpl.empty_1 in Hin. contradiction.
Qed.

Lemma MatchSubst_Fix : forall a p1 b1 b' D D', Rename FixPat FixDef p1 b1 D D' -> MatchSubst a p1 b1 b' ->
  exists c d, a = fixterm c d /\ lc_tm c /\ lc_tm d /\ b' = fixbody d.
Proof.
  intros a p1 b1 b' D D' HR HM.
  apply Rename_FixPat in HR. destruct HR as [y [Hy [Hp Hb]]]. subst.
  inversion HM; subst. inversion H6; subst. match goal with Hx : MatchSubst _ (a_Fam _) _ _ |- _ => inversion Hx; subst end.
  do 2 eexists. unfold fixterm, fixbody. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
  simpl. repeat match goal with |- context [if ?c then _ else _] => destruct c; [|congruence] end. reflexivity.
Qed.

Lemma MatchSubst_Fix_intro : forall c d p1 b1 D D', Rename FixPat FixDef p1 b1 D D' -> lc_tm c -> lc_tm d ->
  MatchSubst (fixterm c d) p1 b1 (fixbody d).
Proof.
  intros c d p1 b1 D D' HR Hc Hd.
  apply Rename_FixPat in HR. destruct HR as [y [Hy [Hp Hb]]]. subst.
  replace (fixbody d) with (tm_subst_tm_tm d y
    (a_App (a_Var_f y) (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) (a_Var_f y)))).
  - unfold fixterm. apply MatchSubst_AppRelR; auto. apply MatchSubst_AppIrrel; auto.
    apply MatchSubst_Const. repeat constructor.
  - simpl. repeat match goal with |- context [if ?c then _ else _] => destruct c; [|congruence] end. reflexivity.
Qed.

(* characterization of Beta *)
Lemma Beta_inv : forall a b R, Beta a b R ->
  (exists rho v u, a = a_App (a_UAbs rho v) (Rho rho) u /\ b = open_tm_wrt_tm v u /\ lc_tm u /\ Value R (a_UAbs rho v))
  \/ (exists a', a = a_CApp (a_UCAbs a') g_Triv /\ b = open_tm_wrt_co a' g_Triv /\ lc_tm (a_UCAbs a'))
  \/ (exists c d, a = fixterm c d /\ lc_tm c /\ lc_tm d /\ b = fixbody d)
  \/ (exists a0 F Apps5 b1 b2, a = a_Pattern Nom a0 F Apps5 b1 b2 /\ b = b2 /\ lc_tm b1 /\ lc_tm b2 /\ Value Nom a0).
Proof.
  intros a b R H. inversion H; subst.
  - left. eauto 10.
  - right; left. eauto.
  - right; right; left. apply binds_toplevel in H0. destruct H0 as [_ H0].
    inversion H0; subst. eapply MatchSubst_Fix; eauto.
  - exfalso. eapply not_AppsPath; eauto.
  - right; right; right. eauto 10.
Qed.

Lemma Beta_Fix_intro : forall c d R, lc_tm c -> lc_tm d -> Beta (fixterm c d) (fixbody d) R.
Proof.
  intros c d R Hc Hd.
  destruct (Rename_FixPat_exists (fv_tm_tm_tm (fixterm c d) `union` fv_tm_tm_tm FixPat)) as [p1 [b1 [D' HR]]].
  eapply Beta_Axiom.
  - apply toplevel_binds.
  - exact HR.
  - eapply MatchSubst_Fix_intro; eauto.
  - apply NomBot.
Qed.

(* FixTy *)
Lemma FixTy_eq : FixTy = a_Pi Irrel a_Star FixTyBody.
Proof.
  reflexivity.
Qed.

Lemma FixTy_lc : lc_tm FixTy.
Proof.
  unfold FixTy. apply lc_a_Pi. constructor. intro x.
  unfold open_tm_wrt_tm. simpl. apply lc_a_Pi.
  - apply lc_a_Pi. constructor. intro y. unfold open_tm_wrt_tm. simpl. constructor.
  - intro y. unfold open_tm_wrt_tm. simpl. constructor.
Qed.

Lemma FixTy_subst : forall u x, tm_subst_tm_tm u x FixTy = FixTy.
Proof.
  intros u x. reflexivity.
Qed.

Lemma FixTy_trivco : trivco FixTy.
Proof.
  unfold FixTy. apply trivco_Pi. split. apply trivco_Star.
  apply (trivco_open_inv _ Fix). unfold open_tm_wrt_tm. simpl.
  apply trivco_Pi. split. apply trivco_Pi. split; apply trivco_Var. apply trivco_Var.
Qed.

Lemma FixTyBody_open : forall t, lc_tm t -> open_tm_wrt_tm FixTyBody t = a_Pi Rel (a_Pi Rel t t) t.
Proof.
  intros t Ht. reflexivity.
Qed.

Lemma lc_fixbody : forall d, lc_tm d -> lc_tm (fixbody d).
Proof.
  intros d Hd. unfold fixbody. repeat constructor; auto.
Qed.

Lemma lc_fixterm : forall c d, lc_tm c -> lc_tm d -> lc_tm (fixterm c d).
Proof.
  intros c d Hc Hd. unfold fixterm. repeat constructor; auto.
Qed.

Lemma fv_fixbody : forall d, fv_tm_tm_tm (fixbody d) [=] fv_tm_tm_tm d.
Proof.
  intro d. unfold fixbody. simpl. fsetdec.
Qed.

Lemma trivco_fixbody : forall d, trivco d -> trivco (fixbody d).
Proof.
  intros d Hd. unfold fixbody. apply trivco_App. split; auto.
  apply trivco_App. split; auto. apply trivco_App. split. apply trivco_Fam. apply trivco_Bullet.
Qed.

Lemma subst_fixbody : forall u x d, tm_subst_tm_tm u x (fixbody d) = fixbody (tm_subst_tm_tm u x d).
Proof.
  intros u x d. reflexivity.
Qed.

Lemma subst_fixterm : forall u x c d, tm_subst_tm_tm u x (fixterm c d) = fixterm (tm_subst_tm_tm u x c) (tm_subst_tm_tm u x d).
Proof.
  intros u x c d. reflexivity.
Qed.

Lemma open_fixbody : forall u d, lc_tm d -> open_tm_wrt_tm (fixbody d) u = fixbody d.
Proof.
  intros u d Hd. unfold open_tm_wrt_tm. apply lc_open_tm_tm. apply lc_fixbody; auto.
Qed.

(* ===== part C1 ===== *)
(* Part C1: roleing and Par: basic metatheory *)

Lemma C1_SubRole_inv : forall R R', SubRole R R' -> R = Nom \/ R' = Rep.
Proof.
  intros R R' H; induction H; auto.
  - destruct R; auto.
  - destruct IHSubRole1 as [-> | ->]; auto.
    destruct IHSubRole2 as [H' | ->]; [discriminate | auto].
Qed.

Lemma C1_param_mono : forall R1 R R', SubRole R R' -> SubRole (param R1 R) (param R1 R').
Proof.
  intros R1 R R' H. destruct R1.
  - simpl. apply Refl.
  - destruct (C1_SubRole_inv _ _ H) as [-> | ->]; simpl.
    + apply NomBot.
    + destruct R; apply RepTop.
Qed.

Lemma app_role_mono : forall nu R R', SubRole R R' -> SubRole (app_role nu R) (app_role nu R').
Proof.
  intros nu R R' H. destruct nu; simpl.
  - apply C1_param_mono; auto.
  - apply Refl.
Qed.

Lemma SubRole_Rep_inv : forall R, SubRole R Rep.  (* RepTop *)
Proof. intros; apply RepTop. Qed.

(* roleing *)
Lemma roleing_lc : forall W a R, roleing W a R -> lc_tm a.
Proof.
  intros W a R H; induction H; try solve [eauto using lc_tm].
  - pick fresh x for L. apply lc_a_UAbs. intro y.
    apply (lc_tm_body_all _ x); auto.
  - pick fresh x for L. apply lc_a_Pi; auto. intro y.
    apply (lc_tm_body_all _ x); auto.
  - pick fresh c for L. apply lc_a_CPi; [constructor; auto|]. intro d.
    apply (lc_tm_body_co_all _ c); auto.
  - pick fresh c for L. apply lc_a_UCAbs. intro d.
    apply (lc_tm_body_co_all _ c); auto.
  - apply lc_a_CApp; auto. apply lc_g_Triv.
Qed.

Lemma roleing_uniq : forall W a R, roleing W a R -> uniq W.
Proof.
  intros W a R H; induction H; auto.
  - pick fresh x for L. assert (uniq (x ~ Nom ++ W)) by eauto. solve_uniq.
  - pick fresh c for L. eauto.
Qed.

Lemma roleing_mono : forall W a R R', roleing W a R -> SubRole R R' -> roleing W a R'.
Proof.
  intros W a R R' H; revert R'; induction H; intros R' HS; eauto using roleing.
  - eapply role_a_Var; eauto. eapply Trans; eauto.
  - eapply role_a_TApp; eauto. eapply IHroleing2. apply C1_param_mono; auto.
Qed.

Lemma roleing_trivco : forall W a R, roleing W a R -> trivco a.
Proof.
  intros W a R H; induction H.
  - apply trivco_Bullet.
  - apply trivco_Star.
  - apply trivco_Var.
  - pick fresh x for L. apply trivco_UAbs. eapply trivco_open_inv. eauto.
  - apply trivco_App; auto.
  - apply trivco_App; auto.
  - pick fresh x for L. apply trivco_Pi. split; auto. eapply trivco_open_inv. eauto.
  - pick fresh c for L. apply trivco_CPi. repeat split; auto.
    eapply trivco_open_co_var. eauto.
  - pick fresh c for L. apply trivco_UCAbs. eapply trivco_open_co_var. eauto.
  - apply trivco_CApp; auto.
  - apply trivco_Fam.
  - apply trivco_Fam.
  - apply trivco_Pattern; auto.
Qed.

Lemma roleing_weaken : forall W1 W2 W3 a R, roleing (W1 ++ W3) a R -> uniq (W1 ++ W2 ++ W3) -> roleing (W1 ++ W2 ++ W3) a R.
Proof.
  intros W1 W2 W3 a R H. remember (W1 ++ W3) as W. revert W1 W3 HeqW.
  induction H; intros W1' W3' HeqW Hu; subst.
  - apply role_a_Bullet; auto.
  - apply role_a_Star; auto.
  - eapply role_a_Var; eauto.
  - apply (role_a_Abs (L \u dom (W1' ++ W2 ++ W3'))). intros x Hx.
    apply (H0 x ltac:(auto) (x ~ Nom ++ W1')); auto; solve_uniq.
  - apply role_a_App; auto.
  - apply role_a_TApp; auto.
  - apply (role_a_Pi (L \u dom (W1' ++ W2 ++ W3'))); auto. intros x Hx.
    apply (H1 x ltac:(auto) (x ~ Nom ++ W1')); auto; solve_uniq.
  - apply (role_a_CPi L); auto.
  - apply (role_a_CAbs L); auto.
  - apply role_a_CApp; auto.
  - eapply role_a_Const; eauto.
  - eapply role_a_Fam; eauto.
  - apply role_a_Pattern; auto.
Qed.

Lemma C1_roleing_weaken_head : forall W x R0 a R, roleing W a R -> x `notin` dom W ->
  roleing (x ~ R0 ++ W) a R.
Proof.
  intros. apply (roleing_weaken nil (x ~ R0) W); simpl; auto.
  apply uniq_push; eauto using roleing_uniq.
Qed.

Lemma roleing_subst : forall W1 W2 x a u R, roleing (W1 ++ x ~ Nom ++ W2) a R -> roleing (W1 ++ W2) u Nom ->
  roleing (W1 ++ W2) (tm_subst_tm_tm u x a) R.
Proof.
  intros W1 W2 x a u R H. remember (W1 ++ x ~ Nom ++ W2) as W. revert W1 W2 HeqW.
  induction H; intros W1' W2' HeqW Hu; subst; simpl.
  - apply role_a_Bullet; eauto using roleing_uniq.
  - apply role_a_Star; eauto using roleing_uniq.
  - destruct (eq_var x0 x).
    + subst. eapply roleing_mono; eauto.
      assert (R = Nom) by (eapply binds_mid_eq; eauto). subst. auto.
    + eapply role_a_Var; eauto using roleing_uniq.
  - assert (lc_tm u) by eauto using roleing_lc.
    assert (uniq (W1' ++ W2')) by eauto using roleing_uniq.
    apply (role_a_Abs (L \u singleton x \u dom (W1' ++ W2'))). intros y Hy.
    rewrite <- tm_subst_open_var; auto.
    apply (H0 y ltac:(auto) (y ~ Nom ++ W1')); auto.
    simpl_env. apply C1_roleing_weaken_head; auto.
  - apply role_a_App; auto.
  - apply role_a_TApp; auto.
  - assert (lc_tm u) by eauto using roleing_lc.
    assert (uniq (W1' ++ W2')) by eauto using roleing_uniq.
    apply (role_a_Pi (L \u singleton x \u dom (W1' ++ W2'))); auto. intros y Hy.
    rewrite <- tm_subst_open_var; auto.
    apply (H1 y ltac:(auto) (y ~ Nom ++ W1')); auto.
    simpl_env. apply C1_roleing_weaken_head; auto.
  - assert (lc_tm u) by eauto using roleing_lc.
    apply (role_a_CPi L); auto. intros c Hc.
    replace (g_Var_f c) with (tm_subst_tm_co u x (g_Var_f c)) by reflexivity.
    rewrite <- tm_subst_open_co; auto.
  - assert (lc_tm u) by eauto using roleing_lc.
    apply (role_a_CAbs L); auto. intros c Hc.
    replace (g_Var_f c) with (tm_subst_tm_co u x (g_Var_f c)) by reflexivity.
    rewrite <- tm_subst_open_co; auto.
  - apply role_a_CApp; auto.
  - eapply role_a_Const; eauto using roleing_uniq.
  - eapply role_a_Fam; eauto using roleing_uniq.
  - apply role_a_Pattern; auto.
Qed.

Lemma roleing_open : forall L W a u R,
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) R) -> roleing W u Nom ->
  roleing W (open_tm_wrt_tm a u) R.
Proof.
  intros L W a u R H Hu.
  pick fresh x for (L \u fv_tm_tm_tm a).
  rewrite (tm_subst_intro a u x); auto.
  apply (roleing_subst nil W x); simpl; auto. apply (H x). auto.
Qed.

Lemma roleing_fixhead : forall W R, uniq W -> roleing W (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) R.
Proof.
  intros. apply role_a_App.
  - eapply role_a_Fam; eauto. apply toplevel_binds.
  - apply role_a_Bullet; auto.
Qed.

Lemma roleing_fixbody : forall W d R, roleing W d Nom -> roleing W (fixbody d) R.
Proof.
  intros. unfold fixbody. apply role_a_App.
  - eapply roleing_mono; eauto. apply NomBot.
  - apply role_a_App; auto. apply roleing_fixhead. eauto using roleing_uniq.
Qed.

Lemma roleing_fixterm_inv : forall W c d R, roleing W (fixterm c d) R ->
  roleing W (a_App (a_Fam Fix) (Rho Irrel) c) R /\ roleing W d Nom.
Proof.
  intros. unfold fixterm in H. inversion H; subst. split; auto.
Qed.

(* Par *)
Lemma C1_AxiomBase_False : forall F b A R1 Rs, binds F (Ax (a_Fam F) b A R1 Rs) toplevel -> False.
Proof.
  intros. apply binds_toplevel in H. destruct H as [_ H]. inversion H.
Qed.

Lemma C1_Rename_MatchSubst : forall F p b A R1 Rs p' b' D D' a a2,
  binds F (Ax p b A R1 Rs) toplevel -> Rename p b p' b' D D' -> MatchSubst a p' b' a2 ->
  exists c d, a = fixterm c d /\ lc_tm c /\ lc_tm d /\ a2 = fixbody d.
Proof.
  intros. apply binds_toplevel in H. destruct H as [-> H]. inversion H; subst.
  eapply MatchSubst_Fix; eauto.
Qed.

Lemma Par_roleing : forall W a b R, Par W a b R -> roleing W a R /\ roleing W b R.
Proof.
  intros W a b R H; induction H.
  - auto.
  - destruct IHPar1 as [Ha Ha']. destruct IHPar2 as [Hb Hb'].
    split. apply role_a_App; auto.
    inversion Ha'; subst. eapply roleing_open; eauto.
  - destruct IHPar1, IHPar2. destruct nu; simpl in *.
    + split; apply role_a_TApp; auto.
    + split; apply role_a_App; auto.
  - destruct IHPar as [Ha Ha']. split. apply role_a_CApp; auto.
    inversion Ha' as [| | | | | | | | L0 W0 b0 R0 HL | | | | ]; subst. pick fresh c for L0.
    assert (Hr := HL c Fr). assert (Hr2 := Hr). apply roleing_trivco in Hr.
    destruct (trivco_open_co_var _ _ Hr) as [_ Heq].
    rewrite Heq. rewrite Heq in Hr2. exact Hr2.
  - destruct IHPar. split; apply role_a_CApp; auto.
  - split; apply (role_a_Abs L); intros; apply H0; auto.
  - destruct IHPar. split; apply (role_a_Pi L); auto; intros; apply H1; auto.
  - split; apply (role_a_CAbs L); intros; apply H0; auto.
  - destruct IHPar1, IHPar2, IHPar3. split; apply (role_a_CPi L); auto; intros; apply H3; auto.
  - exfalso. eapply C1_AxiomBase_False; eauto.
  - destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ H H3 H4) as (c & d & Heq & Hc & Hd & ->).
    unfold fixterm in Heq. inversion Heq; subst.
    destruct IHPar1, IHPar2. simpl in *. split.
    + apply role_a_TApp; auto.
    + apply roleing_fixbody; auto.
  - destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ H H2 H3) as (c & d & Heq & _).
    unfold fixterm in Heq. discriminate.
  - destruct IHPar1, IHPar2, IHPar3. split; apply role_a_Pattern; auto.
  - exfalso. eapply not_AppsPath; eauto.
  - destruct IHPar1, IHPar2, IHPar3. split; auto. apply role_a_Pattern; auto.
Qed.

Lemma Par_uniq : forall W a b R, Par W a b R -> uniq W.
Proof. intros. apply Par_roleing in H. destruct H. eauto using roleing_uniq. Qed.

Lemma Par_lc : forall W a b R, Par W a b R -> lc_tm a /\ lc_tm b.
Proof. intros. apply Par_roleing in H. destruct H. eauto using roleing_lc. Qed.

Lemma Par_trivco : forall W a b R, Par W a b R -> trivco a /\ trivco b.
Proof. intros. apply Par_roleing in H. destruct H. eauto using roleing_trivco. Qed.

Lemma C1_Par_Fix_intro : forall W c0 c' a1 a1' R, lc_tm c0 -> lc_tm c' ->
  Par W (a_App (a_Fam Fix) (Rho Irrel) c0) (a_App (a_Fam Fix) (Rho Irrel) c') R ->
  Par W a1 a1' Nom -> Par W (fixterm c0 a1) (fixbody a1') R.
Proof.
  intros W c0 c' a1 a1' R Hc0 Hc' H1 H2.
  destruct (Rename_FixPat_exists (dom W \u fv_tm_tm_tm FixPat)) as (p1 & b1 & D' & HR).
  assert (lc_tm a1') by (apply Par_lc in H2; tauto).
  unfold fixterm.
  eapply (Par_AxiomApp W (a_App (a_Fam Fix) (Rho Irrel) c0) (Role Nom) a1 (fixbody a1') R Fix
            FixPat FixDef FixTy Nom (Nom :: nil) (a_App (a_Fam Fix) (Rho Irrel) c') a1' p1 b1 D').
  - apply toplevel_binds.
  - split.
    + unfold FixPat. apply tm_subpattern_agree_AppRelR. apply tm_subpattern_agree_Base.
      apply tm_pattern_agree_AppIrrel; auto. apply tm_pattern_agree_Const.
    + intro Hp. apply tm_pattern_agree_Fix in Hp. destruct Hp as (c & d & Heq & _).
      unfold fixterm in Heq. discriminate.
  - auto.
  - simpl. auto.
  - auto.
  - apply (MatchSubst_Fix_intro c' a1' p1 b1 _ _ HR); auto.
  - apply NomBot.
Qed.

Lemma C1_Par_Fam_inv : forall W F b R, Par W (a_Fam F) b R -> b = a_Fam F.
Proof.
  intros. inversion H; subst; auto.
  exfalso. eapply C1_AxiomBase_False; eauto.
Qed.

Lemma C1_AxiomApp_inv : forall W F p b A R1 Rs a a' nu a1' p' b' D D' a2 R,
  binds F (Ax p b A R1 Rs) toplevel ->
  tm_subpattern_agree a p /\ ~ tm_pattern_agree a p ->
  Par W a a' R ->
  Rename p b p' b' D D' ->
  MatchSubst (a_App a' nu a1') p' b' a2 ->
  nu = Role Nom /\ (exists c0, lc_tm c0 /\ a = a_App (a_Fam Fix) (Rho Irrel) c0) /\
  (exists c', lc_tm c' /\ a' = a_App (a_Fam Fix) (Rho Irrel) c') /\ a2 = fixbody a1'.
Proof.
  intros until R. intros Hb [Hs Hn] HP HR HM.
  destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ Hb HR HM) as (c & d & Heq & Hc & Hd & ->).
  unfold fixterm in Heq. inversion Heq; subst.
  apply binds_toplevel in Hb. destruct Hb as [-> Hb]. inversion Hb; subst.
  repeat split; eauto.
  destruct (tm_subpattern_nonagree_Fix _ Hs Hn) as [-> | H]; auto.
  apply C1_Par_Fam_inv in HP. discriminate.
Qed.

Ltac C1_axapp_inv H HB HS HP HR HM :=
  destruct (C1_AxiomApp_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB HS HP HR HM)
    as (-> & (c0 & Hc0 & ->) & (c' & Hc' & ->) & ->).

Lemma Par_weaken : forall W1 W2 W3 a b R, Par (W1 ++ W3) a b R -> uniq (W1 ++ W2 ++ W3) -> Par (W1 ++ W2 ++ W3) a b R.
Proof.
  intros W1 W2 W3 a b R H. remember (W1 ++ W3) as W. revert W1 W3 HeqW.
  induction H; intros W1' W3' HeqW Hu; subst.
  - apply Par_Refl. apply roleing_weaken; auto.
  - eapply Par_Beta; eauto.
  - eapply Par_App; eauto.
  - eapply Par_CBeta; eauto.
  - eapply Par_CApp; eauto.
  - apply (Par_Abs (L \u dom (W1' ++ W2 ++ W3'))). intros x Hx.
    apply (H0 x ltac:(auto) (x ~ Nom ++ W1')); auto; solve_uniq.
  - apply (Par_Pi (L \u dom (W1' ++ W2 ++ W3'))); auto. intros x Hx.
    apply (H1 x ltac:(auto) (x ~ Nom ++ W1')); auto; solve_uniq.
  - apply (Par_CAbs L); auto.
  - apply (Par_CPi L); auto.
  - exfalso. eapply C1_AxiomBase_False; eauto.
  - C1_axapp_inv H H H0 H1 H3 H4.
    change (Par (W1' ++ W2 ++ W3') (fixterm c0 a1) (fixbody a1') R).
    eapply C1_Par_Fix_intro; eauto.
  - exfalso. destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ H H2 H3) as (c & d & Heq & _).
    unfold fixterm in Heq. discriminate.
  - apply Par_Pattern; auto.
  - exfalso. eapply not_AppsPath; eauto.
  - eapply Par_PatternFalse; eauto.
Qed.

Lemma C1_Par_weaken_head : forall W x a b R, Par W a b R -> x `notin` dom W ->
  Par (x ~ Nom ++ W) a b R.
Proof.
  intros. apply (Par_weaken nil (x ~ Nom) W); simpl; auto.
  apply uniq_push; eauto using Par_uniq.
Qed.

Lemma Par_mono : forall W a b R R', Par W a b R -> SubRole R R' -> Par W a b R'.
Proof.
  intros W a b R R' H. revert R'.
  induction H; intros R' HS.
  - apply Par_Refl. eapply roleing_mono; eauto.
  - eapply Par_Beta; eauto.
  - eapply Par_App; eauto. apply IHPar2. apply app_role_mono; auto.
  - eapply Par_CBeta; eauto.
  - eapply Par_CApp; eauto.
  - apply (Par_Abs L); auto.
  - apply (Par_Pi L); auto.
  - apply (Par_CAbs L); auto.
  - apply (Par_CPi L); auto.
  - exfalso. eapply C1_AxiomBase_False; eauto.
  - C1_axapp_inv H H H0 H1 H3 H4.
    change (Par W (fixterm c0 a1) (fixbody a1') R').
    eapply C1_Par_Fix_intro; eauto.
  - exfalso. destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ H H2 H3) as (c & d & Heq & _).
    unfold fixterm in Heq. discriminate.
  - apply Par_Pattern; auto.
  - exfalso. eapply not_AppsPath; eauto.
  - eapply Par_PatternFalse; eauto.
Qed.

(* substitution and values *)
Lemma C1_tm_pattern_agree_subst : forall u x a F, ValuePath a F -> forall p,
  tm_pattern_agree (tm_subst_tm_tm u x a) p -> tm_pattern_agree a p.
Proof.
  intros u x a F H; induction H; intros q Hp; simpl in Hp; auto.
  - inversion Hp; subst; constructor; auto.
  - inversion Hp; subst; constructor; auto.
Qed.

Lemma C1_subtm_pattern_agree_subst : forall u x a F, ValuePath a F -> forall p,
  subtm_pattern_agree (tm_subst_tm_tm u x a) p -> subtm_pattern_agree a p.
Proof.
  intros u x a F H; induction H; intros q Hp; simpl in Hp; auto.
  - inversion Hp; subst. apply subtm_pattern_agree_Base.
    eapply (C1_tm_pattern_agree_subst u x); eauto using ValuePath.
    apply subtm_pattern_agree_App; auto.
  - inversion Hp; subst. apply subtm_pattern_agree_Base.
    eapply (C1_tm_pattern_agree_subst u x); eauto using ValuePath.
    apply subtm_pattern_agree_CAppp; auto.
Qed.

Lemma C1_ValuePath_subst : forall u x a F, lc_tm u -> ValuePath a F -> ValuePath (tm_subst_tm_tm u x a) F.
Proof.
  intros u x a F Hu H; induction H; simpl; eauto using ValuePath.
  apply ValuePath_App; auto. apply tm_subst_lc; auto.
Qed.

Lemma C1_Value_subst : forall u x R a, lc_tm u -> Value R a -> Value R (tm_subst_tm_tm u x a).
Proof.
  intros u x R a Hu H; induction H.
  - simpl. constructor.
  - pose proof (tm_subst_lc _ u x H Hu). pose proof (tm_subst_lc _ u x H0 Hu).
    simpl in *. constructor; auto.
  - pose proof (tm_subst_lc _ u x H0 Hu). simpl in *. inversion H1; subst. constructor; auto.
  - pose proof (tm_subst_lc _ u x H Hu). pose proof (tm_subst_lc _ u x H0 Hu).
    simpl in *. constructor; auto.
  - pose proof (tm_subst_lc _ u x H Hu). simpl in *. constructor; auto.
  - simpl. apply (Value_UAbsIrrel (L \u singleton x)). intros y Hy.
    rewrite <- tm_subst_open_var; auto.
  - pose proof (tm_subst_lc _ u x H0 Hu). simpl in *. inversion H1; subst. constructor; auto.
  - pose proof (tm_subst_lc _ u x H Hu). simpl in *. constructor; auto.
  - destruct (CasePath_inv _ _ _ H) as (-> & HV & Hn).
    apply (Value_Path _ _ Fix). apply CasePath_intro.
    + apply C1_ValuePath_subst; auto.
    + intro Hs. apply Hn. eapply C1_subtm_pattern_agree_subst; eauto.
Qed.

Lemma C1_subst_open_co_var : forall u x B c, lc_tm u ->
  open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f c) = tm_subst_tm_tm u x (open_tm_wrt_co B (g_Var_f c)).
Proof. intros. rewrite tm_subst_open_co; auto. Qed.

Lemma C1_subst_open_var : forall u x B y, y <> x -> lc_tm u ->
  open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y) = tm_subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. rewrite tm_subst_open_var; auto. Qed.

Lemma C1_roleing_Par_subst : forall W1 W2 x a u u' R, roleing (W1 ++ x ~ Nom ++ W2) a R ->
  Par (W1 ++ W2) u u' Nom ->
  Par (W1 ++ W2) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u' x a) R.
Proof.
  intros W1 W2 x a u u' R H. remember (W1 ++ x ~ Nom ++ W2) as W. revert W1 W2 HeqW.
  induction H; intros W1' W2' HeqW Hu; subst; simpl;
    assert (uniq (W1' ++ W2')) by eauto using Par_uniq;
    destruct (Par_lc _ _ _ _ Hu) as [Hlu Hlu'].
  - apply Par_Refl. apply role_a_Bullet; auto.
  - apply Par_Refl. apply role_a_Star; auto.
  - destruct (eq_var x0 x).
    + eapply Par_mono; eauto. apply NomBot.
    + apply Par_Refl. eapply role_a_Var; eauto.
  - apply (Par_Abs (L \u singleton x \u dom (W1' ++ W2'))). intros y Hy.
    rewrite !C1_subst_open_var; auto.
    apply (H0 y ltac:(auto) (y ~ Nom ++ W1') W2' eq_refl).
    apply C1_Par_weaken_head; auto.
  - apply Par_App; simpl; auto.
  - apply Par_App; simpl; auto.
  - apply (Par_Pi (L \u singleton x \u dom (W1' ++ W2'))); auto. intros y Hy.
    rewrite !C1_subst_open_var; auto.
    apply (H1 y ltac:(auto) (y ~ Nom ++ W1') W2' eq_refl).
    apply C1_Par_weaken_head; auto.
  - apply (Par_CPi L); auto. intros c Hc.
    rewrite !C1_subst_open_co_var; auto.
  - apply (Par_CAbs L); auto. intros c Hc.
    rewrite !C1_subst_open_co_var; auto.
  - apply Par_CApp; auto.
  - exfalso. eapply not_RolePath_Cs; eauto.
  - apply Par_Refl. eapply role_a_Fam; eauto.
  - apply Par_Pattern; auto.
Qed.

Lemma Par_subst : forall W1 W2 x a a' u u' R, Par (W1 ++ x ~ Nom ++ W2) a a' R -> Par (W1 ++ W2) u u' Nom ->
  Par (W1 ++ W2) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u' x a') R.
Proof.
  intros W1 W2 x a a' u u' R H. remember (W1 ++ x ~ Nom ++ W2) as W. revert W1 W2 HeqW.
  induction H; intros W1' W2' HeqW Hu; subst;
    assert (uniq (W1' ++ W2')) by eauto using Par_uniq;
    destruct (Par_lc _ _ _ _ Hu) as [Hlu Hlu'].
  - apply C1_roleing_Par_subst; auto.
  - specialize (IHPar1 W1' W2' eq_refl Hu). specialize (IHPar2 W1' W2' eq_refl Hu).
    simpl in *. rewrite tm_subst_open; auto. eapply Par_Beta; eauto.
  - simpl. apply Par_App; auto.
  - specialize (IHPar W1' W2' eq_refl Hu). simpl in *.
    rewrite tm_subst_open_co; auto. simpl. apply Par_CBeta; auto.
  - simpl. apply Par_CApp; auto.
  - simpl. apply (Par_Abs (L \u singleton x \u dom (W1' ++ W2'))). intros y Hy.
    rewrite !C1_subst_open_var; auto.
    apply (H0 y ltac:(auto) (y ~ Nom ++ W1') W2' eq_refl).
    apply C1_Par_weaken_head; auto.
  - simpl. apply (Par_Pi (L \u singleton x \u dom (W1' ++ W2'))); auto. intros y Hy.
    rewrite !C1_subst_open_var; auto.
    apply (H1 y ltac:(auto) (y ~ Nom ++ W1') W2' eq_refl).
    apply C1_Par_weaken_head; auto.
  - simpl. apply (Par_CAbs L); auto. intros c Hc.
    rewrite !C1_subst_open_co_var; auto.
  - simpl. apply (Par_CPi L); auto. intros c Hc.
    rewrite !C1_subst_open_co_var; auto.
  - exfalso. eapply C1_AxiomBase_False; eauto.
  - C1_axapp_inv H H H0 H1 H3 H4.
    specialize (IHPar1 W1' W2' eq_refl Hu). specialize (IHPar2 W1' W2' eq_refl Hu).
    simpl in IHPar1, IHPar2.
    rewrite subst_fixbody.
    replace (tm_subst_tm_tm u x (a_App (a_App (a_Fam Fix) (Rho Irrel) c0) (Role Nom) a1))
      with (fixterm (tm_subst_tm_tm u x c0) (tm_subst_tm_tm u x a1)) by reflexivity.
    apply C1_Par_Fix_intro with (c' := tm_subst_tm_tm u' x c'); auto using tm_subst_lc.
  - exfalso. destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ H H2 H3) as (c & d & Heq & _).
    unfold fixterm in Heq. discriminate.
  - simpl. apply Par_Pattern; auto.
  - exfalso. eapply not_AppsPath; eauto.
  - simpl. eapply Par_PatternFalse; eauto.
    + apply C1_Value_subst; auto.
    + apply not_AppsPath.
Qed.

Lemma Par_open : forall L W a a' u u' R,
  (forall x, x `notin` L -> Par (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R) ->
  Par W u u' Nom -> Par W (open_tm_wrt_tm a u) (open_tm_wrt_tm a' u') R.
Proof.
  intros L W a a' u u' R H Hu.
  pick fresh x for (L \u fv_tm_tm_tm a \u fv_tm_tm_tm a').
  rewrite (tm_subst_intro a u x), (tm_subst_intro a' u' x); auto.
  apply (Par_subst nil W x); simpl; auto. apply (H x). auto.
Qed.

Lemma Par_open_co_triv : forall L W a a' R,
  (forall c, c `notin` L -> Par W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R) ->
  Par W (open_tm_wrt_co a g_Triv) (open_tm_wrt_co a' g_Triv) R.
Proof.
  intros L W a a' R H.
  pick fresh c for L.
  assert (Hc := H c Fr). destruct (Par_trivco _ _ _ _ Hc) as [T1 T2].
  destruct (trivco_open_co_var _ _ T1) as [_ E1].
  destruct (trivco_open_co_var _ _ T2) as [_ E2].
  rewrite E1, E2. rewrite E1, E2 in Hc. exact Hc.
Qed.

(* the single axiom reduction, as a derived rule and an inversion *)
Lemma Par_Fix_intro : forall W c0 c' a1 a1' R, lc_tm c0 -> lc_tm c' ->
  Par W (a_App (a_Fam Fix) (Rho Irrel) c0) (a_App (a_Fam Fix) (Rho Irrel) c') R ->
  Par W a1 a1' Nom -> Par W (fixterm c0 a1) (fixbody a1') R.
Proof. exact C1_Par_Fix_intro. Qed.

Lemma C1_Par_FixHead_inv : forall W c b R, Par W (a_App (a_Fam Fix) (Rho Irrel) c) b R ->
  exists c', b = a_App (a_Fam Fix) (Rho Irrel) c'.
Proof.
  intros. inversion H; subst.
  - eauto.
  - match goal with Hp : Par _ (a_Fam Fix) (a_UAbs _ _) _ |- _ =>
      apply C1_Par_Fam_inv in Hp; discriminate end.
  - match goal with Hp : Par _ (a_Fam Fix) _ _ |- _ =>
      apply C1_Par_Fam_inv in Hp; subst end. eauto.
  - match goal with
    | Hb : binds _ _ toplevel, HR : Rename _ _ _ _ _ _, HM : MatchSubst _ _ _ _ |- _ =>
      destruct (C1_Rename_MatchSubst _ _ _ _ _ _ _ _ _ _ _ _ Hb HR HM) as (c1 & d1 & Heq & _)
    end.
    unfold fixterm in Heq. inversion Heq.
Qed.

Lemma Par_fixterm_inv : forall W c d b R, Par W (fixterm c d) b R ->
  exists c' d', Par W (a_App (a_Fam Fix) (Rho Irrel) c) (a_App (a_Fam Fix) (Rho Irrel) c') R /\ Par W d d' Nom /\
    (b = fixterm c' d' \/ b = fixbody d').
Proof.
  intros W c d b R H. unfold fixterm in H. inversion H; subst.
  - match goal with Hr : roleing _ _ _ |- _ =>
      change (roleing W (fixterm c d) R) in Hr; apply roleing_fixterm_inv in Hr; destruct Hr end.
    exists c, d. repeat split; try (apply Par_Refl; auto). left; reflexivity.
  - match goal with Hp : Par _ (a_App (a_Fam Fix) (Rho Irrel) c) ?a' R |- _ =>
      destruct (C1_Par_FixHead_inv _ _ _ _ Hp) as [c' ->] end.
    simpl in *. eauto 6.
  - destruct (C1_AxiomApp_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H3 H4 H5 H8 H11)
      as (_ & _ & (c' & Hc' & ->) & ->).
    simpl in H6. exists c', a1'. auto.
Qed.


(* ===== part C2 ===== *)

(* ------------------------------------------------------------------ *)
(* basic inversion lemmas                                              *)
(* ------------------------------------------------------------------ *)

Lemma C2_binds_Ax : forall F p b A R1 Rs,
  binds F (Ax p b A R1 Rs) toplevel -> F = Fix /\ p = FixPat /\ b = FixDef.
Proof.
  intros F p b A R1 Rs H. apply binds_toplevel in H. destruct H as [H1 H2].
  inversion H2; subst. auto.
Qed.

Lemma C2_Par_Fam : forall W F X R, Par W (a_Fam F) X R -> X = a_Fam F.
Proof.
  intros W F X R H. inversion H; subst; auto.
  match goal with H : binds _ _ _ |- _ =>
    apply C2_binds_Ax in H; destruct H as [_ [H _]]; unfold FixPat in H; discriminate end.
Qed.

Lemma C2_AxiomApp_inv : forall W a a' nu a1' a2 R F p b A R1 Rs p' b' D D',
  binds F (Ax p b A R1 Rs) toplevel ->
  tm_subpattern_agree a p /\ ~ tm_pattern_agree a p ->
  Par W a a' R ->
  Rename p b p' b' D D' ->
  MatchSubst (a_App a' nu a1') p' b' a2 ->
  nu = Role Nom /\ a2 = fixbody a1' /\
  exists c0 c', a = a_App (a_Fam Fix) (Rho Irrel) c0 /\ a' = a_App (a_Fam Fix) (Rho Irrel) c' /\
    lc_tm c0 /\ lc_tm c'.
Proof.
  intros W a a' nu a1' a2 R F p b A R1 Rs p' b' D D' Hb [Hs Hn] HP HR HM.
  apply C2_binds_Ax in Hb. destruct Hb as [? [? ?]]; subst.
  destruct (MatchSubst_Fix _ _ _ _ _ _ HR HM) as [c [d [E [Hc [Hd E2]]]]].
  unfold fixterm in E. inversion E; subst.
  split; auto. split; auto.
  destruct (tm_subpattern_nonagree_Fix _ Hs Hn) as [E1 | [c0 [Hc0 E1]]]; subst.
  - apply C2_Par_Fam in HP. discriminate.
  - exists c0, c. auto.
Qed.

Lemma C2_AxiomCApp_False : forall a' a2 F p b A R1 Rs p' b' D D',
  binds F (Ax p b A R1 Rs) toplevel ->
  Rename p b p' b' D D' ->
  MatchSubst (a_CApp a' g_Triv) p' b' a2 -> False.
Proof.
  intros a' a2 F p b A R1 Rs p' b' D D' Hb HR HM.
  apply C2_binds_Ax in Hb. destruct Hb as [? [? ?]]; subst.
  destruct (MatchSubst_Fix _ _ _ _ _ _ HR HM) as [c [d [E _]]].
  unfold fixterm in E. discriminate.
Qed.

Lemma C2_AxiomBase_False : forall F b A R1 Rs,
  binds F (Ax (a_Fam F) b A R1 Rs) toplevel -> False.
Proof.
  intros F b A R1 Rs H. apply C2_binds_Ax in H. destruct H as [_ [H _]].
  unfold FixPat in H. discriminate.
Qed.

Ltac C2_kill :=
  match goal with
  | H : binds ?F (Ax (a_Fam ?F) _ _ _ _) toplevel |- _ =>
      exfalso; eapply C2_AxiomBase_False; exact H
  | Hb : binds _ (Ax _ _ _ _ _) toplevel, HR : Rename _ _ _ _ _ _,
    HM : MatchSubst (a_CApp _ g_Triv) _ _ _ |- _ =>
      exfalso; eapply C2_AxiomCApp_False; [exact Hb | exact HR | exact HM]
  | H : AppsPath _ _ _ _ |- _ => exfalso; eapply not_AppsPath; exact H
  end.

Ltac C2_axapp :=
  match goal with
  | Hb : binds _ (Ax _ _ _ _ _) toplevel, Hs : tm_subpattern_agree ?a _ /\ _,
    HR : Rename _ _ _ _ _ _, HM : MatchSubst (a_App ?a' _ _) _ _ _, HP : Par _ ?a ?a' _ |- _ =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      let c0 := fresh "c0" in let c1 := fresh "c1" in
      let E3 := fresh "E" in let E4 := fresh "E" in
      let L1 := fresh "Hlc" in let L2 := fresh "Hlc" in
      destruct (C2_AxiomApp_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Hs HP HR HM)
        as [E1 [E2 [c0 [c1 [E3 [E4 [L1 L2]]]]]]]; clear Hb Hs HR HM
  end.

Lemma C2_Par_FixHead : forall W c X R,
  Par W (a_App (a_Fam Fix) (Rho Irrel) c) X R ->
  exists c', X = a_App (a_Fam Fix) (Rho Irrel) c' /\ lc_tm c'.
Proof.
  intros W c X R H.
  destruct (Par_lc _ _ _ _ H) as [_ HX].
  inversion H; subst.
  - inversion HX; subst. eauto.
  - match goal with H : Par _ (a_Fam _) _ _ |- _ => apply C2_Par_Fam in H end. discriminate.
  - match goal with H : Par _ (a_Fam _) _ _ |- _ => apply C2_Par_Fam in H end.
    subst. inversion HX; subst. eauto.
  - C2_axapp. discriminate.
Qed.

Lemma C2_Par_UAbs_inv : forall W rho a X R,
  Par W (a_UAbs rho a) X R ->
  exists a', X = a_UAbs rho a' /\ exists L, forall x, x `notin` L ->
    Par (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R.
Proof.
  intros W rho a X R H. inversion H; subst.
  - exists a. split; auto.
    match goal with H : roleing _ _ _ |- _ => inversion H; subst end.
    exists L. intros x Hx. apply Par_Refl. auto.
  - exists a'. split; auto. exists L. auto.
Qed.

Lemma C2_Par_UCAbs_inv : forall W a X R,
  Par W (a_UCAbs a) X R ->
  exists a', X = a_UCAbs a' /\ exists L, forall c, c `notin` L ->
    Par W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R.
Proof.
  intros W a X R H. inversion H; subst.
  - exists a. split; auto.
    match goal with H : roleing _ _ _ |- _ => inversion H; subst end.
    exists L. intros x Hx. apply Par_Refl. auto.
  - exists a'. split; auto. exists L. auto.
Qed.

Lemma C2_Par_fixbody : forall W d d' R, Par W d d' Nom -> Par W (fixbody d) (fixbody d') R.
Proof.
  intros W d d' R H. unfold fixbody.
  apply Par_App.
  - eapply Par_mono; eauto. constructor.
  - simpl. apply Par_App.
    + apply Par_Refl. apply roleing_fixhead. eapply Par_uniq; eauto.
    + simpl. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Par preserves non-agreeing value paths, and values                  *)
(* ------------------------------------------------------------------ *)

Lemma C2_Par_path : forall W a a' R, Par W a a' R ->
  ValuePath a Fix -> ~ subtm_pattern_agree a FixPat ->
  ValuePath a' Fix /\ ~ subtm_pattern_agree a' FixPat /\ (a' = a_Fam Fix -> a = a_Fam Fix) /\
  (forall c', a' = a_App (a_Fam Fix) (Rho Irrel) c' -> exists c, a = a_App (a_Fam Fix) (Rho Irrel) c).
Proof.
  induction 1; intros HV Hn; try solve [inversion HV]; try C2_kill.
  - (* Refl *) split; auto. split; auto. split; auto. eauto.
  - (* Beta *)
    inversion HV; subst.
    assert (~ subtm_pattern_agree a FixPat).
    { intro Hs. apply Hn. apply subtm_pattern_agree_App; auto. }
    destruct IHPar1 as [HV' _]; auto. inversion HV'.
  - (* App *)
    inversion HV; subst.
    assert (Hn0 : ~ subtm_pattern_agree a FixPat).
    { intro Hs. apply Hn. apply subtm_pattern_agree_App; auto. }
    destruct IHPar1 as [HV1 [Hn1 [Hf1 Hh1]]]; auto.
    destruct (Par_lc _ _ _ _ H) as [Hla Hla'].
    destruct (Par_lc _ _ _ _ H0) as [Hlb Hlb'].
    split; [ | split; [ | split]].
    + apply ValuePath_App; auto.
    + intro Hs. apply subtm_pattern_agree_Fix_inv in Hs.
      destruct Hs as [[c [d [E [Hc Hd]]]] | [[b0 [nu0 [c [E [Hc Hs]]]]] | [b0 [E Hs]]]].
      * unfold fixterm in E. inversion E; subst.
        destruct (Hh1 c eq_refl) as [c0 E0]; subst.
        apply Hn. apply subtm_pattern_agree_Base. apply tm_pattern_agree_Fix.
        exists c0, b. inversion Hla; subst. unfold fixterm. auto.
      * inversion E; subst. auto.
      * discriminate.
    + intro E; discriminate.
    + intros c' E. inversion E; subst.
      rewrite (Hf1 eq_refl). eauto.
  - (* CBeta *)
    inversion HV; subst.
    assert (~ subtm_pattern_agree a FixPat).
    { intro Hs. apply Hn. apply subtm_pattern_agree_CAppp; auto. }
    destruct IHPar as [HV' _]; auto. inversion HV'.
  - (* CApp *)
    inversion HV; subst.
    assert (Hn0 : ~ subtm_pattern_agree a FixPat).
    { intro Hs. apply Hn. apply subtm_pattern_agree_CAppp; auto. }
    destruct IHPar as [HV1 [Hn1 _]]; auto.
    split; [ | split; [ | split]].
    + apply ValuePath_CApp; auto.
    + intro Hs. apply subtm_pattern_agree_Fix_inv in Hs.
      destruct Hs as [[c [d [E [Hc Hd]]]] | [[b0 [nu0 [c [E [Hc Hs]]]]] | [b0 [E Hs]]]].
      * unfold fixterm in E. discriminate.
      * discriminate.
      * inversion E; subst. auto.
    + intro E; discriminate.
    + intros c' E; discriminate.
  - (* AxiomApp *)
    C2_axapp. subst.
    destruct (Par_lc _ _ _ _ H2) as [Hl1 _].
    exfalso. apply Hn. apply subtm_pattern_agree_Base. apply tm_pattern_agree_Fix.
    exists c0, a1. unfold fixterm. auto.
Qed.

Lemma C2_Value_Path_case : forall W a a' R R0 F, Par W a a' R -> CasePath R0 a F -> Value R0 a'.
Proof.
  intros W a a' R R0 F H HC.
  apply CasePath_inv in HC. destruct HC as [_ [HV Hn]].
  destruct (C2_Par_path _ _ _ _ H HV Hn) as [HV' [Hn' _]].
  eapply Value_Path. apply CasePath_intro; eauto.
Qed.

Lemma C2_Par_Value_aux : forall W a a' R, Par W a a' R -> Par W a a' R ->
  forall R0, Value R0 a -> Value R0 a'.
Proof.
  induction 1; intros Hp Rv HV;
    inversion HV; subst; try solve [eapply C2_Value_Path_case; eauto]; auto.
  - apply Value_UAbsRel. apply (Par_lc _ _ _ _ Hp).
  - apply (Value_UAbsIrrel (L \u L0)). intros x Hx. eapply H0; eauto.
  - destruct (Par_lc _ _ _ _ Hp) as [_ Hl]. inversion Hl; subst. apply Value_Pi; auto.
  - apply Value_UCAbs. apply (Par_lc _ _ _ _ Hp).
  - destruct (Par_lc _ _ _ _ Hp) as [_ Hl]. inversion Hl; subst. apply Value_CPi; auto.
Qed.

Lemma C2_Par_Value : forall W a a' R R0, Par W a a' R -> Value R0 a -> Value R0 a'.
Proof. intros. eapply C2_Par_Value_aux; eauto. Qed.

(* ------------------------------------------------------------------ *)
(* renaming a bound variable in a Par derivation                       *)
(* ------------------------------------------------------------------ *)

Lemma C2_Par_rename : forall x y W a b R,
  Par (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) b R ->
  x `notin` fv_tm_tm_tm a -> y `notin` dom W -> y <> x ->
  Par (y ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x b) (a_Var_f y)) R.
Proof.
  intros x y W a b R H Hx Hy Hyx.
  assert (Hu : uniq (x ~ Nom ++ W)) by (eapply Par_uniq; eauto).
  assert (Hlb : lc_tm b) by (apply (Par_lc _ _ _ _ H)).
  assert (H1 : Par (x ~ Nom ++ y ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) b R).
  { apply (Par_weaken (x ~ Nom) (y ~ Nom) W); auto; try solve_uniq.
  }
  assert (H2 : Par (nil ++ y ~ Nom ++ W) (a_Var_f y) (a_Var_f y) Nom).
  { simpl. apply Par_Refl. eapply role_a_Var with (R := Nom).
    - inversion Hu; subst. solve_uniq.
    - auto.
    - constructor. }
  pose proof (Par_subst nil (y ~ Nom ++ W) x _ _ _ _ R H1 H2) as H3.
  simpl in H3.
  rewrite <- tm_subst_intro in H3; auto.
  rewrite close_tm_spec; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* joining binder bodies                                               *)
(* ------------------------------------------------------------------ *)

Lemma C2_body_join : forall L W a1 a2 R,
  (forall x, x `notin` L -> exists b, Par (x ~ Nom ++ W) (open_tm_wrt_tm a1 (a_Var_f x)) b R /\
                                   Par (x ~ Nom ++ W) (open_tm_wrt_tm a2 (a_Var_f x)) b R) ->
  exists B L', forall y, y `notin` L' ->
    Par (y ~ Nom ++ W) (open_tm_wrt_tm a1 (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y)) R /\
    Par (y ~ Nom ++ W) (open_tm_wrt_tm a2 (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y)) R.
Proof.
  intros L W a1 a2 R H.
  destruct (atom_fresh (L \u fv_tm_tm_tm a1 \u fv_tm_tm_tm a2)) as [x Hx].
  destruct (H x) as [b [H1 H2]]; [auto | ].
  exists (close_tm_wrt_tm x b), (dom W \u singleton x).
  intros y Hy. split; apply C2_Par_rename; auto.
Qed.

Lemma C2_cobody_join : forall L W a1 a2 R,
  (forall c, c `notin` L -> exists b, Par W (open_tm_wrt_co a1 (g_Var_f c)) b R /\
                                   Par W (open_tm_wrt_co a2 (g_Var_f c)) b R) ->
  exists B L', forall c, c `notin` L' ->
    Par W (open_tm_wrt_co a1 (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) R /\
    Par W (open_tm_wrt_co a2 (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) R.
Proof.
  intros L W a1 a2 R H.
  destruct (atom_fresh L) as [c Hc].
  destruct (H c Hc) as [b [H1 H2]].
  destruct (trivco_open_co_var _ _ (proj1 (Par_trivco _ _ _ _ H1))) as [_ E1].
  destruct (trivco_open_co_var _ _ (proj1 (Par_trivco _ _ _ _ H2))) as [_ E2].
  assert (Hb : lc_tm b) by (apply (Par_lc _ _ _ _ H1)).
  rewrite E1 in H1. rewrite E2 in H2.
  exists b, empty. intros c' _.
  rewrite E1, E2. unfold open_tm_wrt_co. rewrite lc_open_tm_co; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* the diamond property                                                *)
(* ------------------------------------------------------------------ *)

Ltac C2_refl1 :=
  match goal with H2 : Par ?W ?a ?a2 ?R |- exists b, Par ?W ?a b ?R /\ Par ?W ?a2 b ?R =>
    exists a2; split; [exact H2 | apply Par_Refl; exact (proj2 (Par_roleing _ _ _ _ H2))] end.

Ltac C2_refl2 :=
  match goal with Hp : Par ?W ?a ?a1 ?R |- exists b, Par ?W ?a1 b ?R /\ Par ?W ?a b ?R =>
    exists a1; split; [apply Par_Refl; exact (proj2 (Par_roleing _ _ _ _ Hp)) | exact Hp] end.

Lemma C2_diamond : forall W a a1 R, Par W a a1 R -> Par W a a1 R ->
  forall a2, Par W a a2 R -> exists b, Par W a1 b R /\ Par W a2 b R.
Proof.
  induction 1; intros Hp t2 Hq; try solve [C2_refl1]; try C2_kill;
    inversion Hq; subst; try C2_kill; try solve [C2_refl2].
  - (* Beta / Beta *)
    destruct (IHPar1 H _ H7) as [X [HX1 HX2]].
    destruct (C2_Par_UAbs_inv _ _ _ _ _ HX1) as [a3 [E [L1 HL1]]]; subst.
    destruct (C2_Par_UAbs_inv _ _ _ _ _ HX2) as [a4 [E [L2 HL2]]].
    injection E; intros; subst a4.
    destruct (IHPar2 H0 _ H8) as [Y [HY1 HY2]].
    exists (open_tm_wrt_tm a3 Y); split; eapply Par_open; eauto.
  - (* Beta / App *)
    destruct (IHPar1 H _ H7) as [X [HX1 HX2]].
    destruct (C2_Par_UAbs_inv _ _ _ _ _ HX1) as [a3 [E [L1 HL1]]]; subst.
    destruct (IHPar2 H0 _ H8) as [Y [HY1 HY2]].
    exists (open_tm_wrt_tm a3 Y); split; [eapply Par_open; eauto | eapply Par_Beta; eauto].
  - (* Beta / AxiomApp *)
    C2_axapp. discriminate.
  - (* App / Beta *)
    destruct (IHPar1 H _ H7) as [X [HX1 HX2]].
    destruct (C2_Par_UAbs_inv _ _ _ _ _ HX2) as [a3 [E [L1 HL1]]]; subst.
    destruct (IHPar2 H0 _ H8) as [Y [HY1 HY2]].
    simpl in *.
    exists (open_tm_wrt_tm a3 Y); split; [eapply Par_Beta; eauto | eapply Par_open; eauto].
  - (* App / App *)
    destruct (IHPar1 H _ H7) as [X [HX1 HX2]].
    destruct (IHPar2 H0 _ H8) as [Y [HY1 HY2]].
    exists (a_App X nu Y); split; apply Par_App; auto.
  - (* App / AxiomApp *)
    C2_axapp. subst.
    destruct (IHPar1 H _ H6) as [X [HX1 HX2]].
    destruct (IHPar2 H0 _ H7) as [Y [HY1 HY2]].
    destruct (C2_Par_FixHead _ _ _ _ H) as [c2 [E Hc2]]; subst.
    destruct (C2_Par_FixHead _ _ _ _ HX1) as [c3 [E Hc3]]; subst.
    simpl in *.
    exists (fixbody Y). split.
    + change (Par W (fixterm c2 b') (fixbody Y) R). eapply Par_Fix_intro; eauto.
    + apply C2_Par_fixbody; auto.
  - (* CBeta / CBeta *)
    destruct (IHPar H _ H2) as [X [HX1 HX2]].
    destruct (C2_Par_UCAbs_inv _ _ _ _ HX1) as [a3 [E [L1 HL1]]]; subst.
    destruct (C2_Par_UCAbs_inv _ _ _ _ HX2) as [a4 [E [L2 HL2]]].
    injection E; intros; subst a4.
    exists (open_tm_wrt_co a3 g_Triv); split; eapply Par_open_co_triv; eauto.
  - (* CBeta / CApp *)
    destruct (IHPar H _ H2) as [X [HX1 HX2]].
    destruct (C2_Par_UCAbs_inv _ _ _ _ HX1) as [a3 [E [L1 HL1]]]; subst.
    exists (open_tm_wrt_co a3 g_Triv); split; [eapply Par_open_co_triv; eauto | eapply Par_CBeta; eauto].
  - (* CApp / CBeta *)
    destruct (IHPar H _ H2) as [X [HX1 HX2]].
    destruct (C2_Par_UCAbs_inv _ _ _ _ HX2) as [a3 [E [L1 HL1]]]; subst.
    exists (open_tm_wrt_co a3 g_Triv); split; [eapply Par_CBeta; eauto | eapply Par_open_co_triv; eauto].
  - (* CApp / CApp *)
    destruct (IHPar H _ H2) as [X [HX1 HX2]].
    exists (a_CApp X g_Triv); split; apply Par_CApp; auto.
  - (* Abs / Abs *)
    destruct (C2_body_join (L \u L0) W a' a'0 R) as [B [L' HB]].
    { intros x Hx. apply (H0 x); auto. }
    exists (a_UAbs rho B); split; apply (Par_Abs L'); intros x Hx; apply HB; auto.
  - (* Pi / Pi *)
    destruct (IHPar H _ H8) as [X [HX1 HX2]].
    destruct (C2_body_join (L \u L0) W B' B'0 R) as [B1 [L' HB]].
    { intros x Hx. apply (H1 x); auto. }
    exists (a_Pi rho X B1); split; apply (Par_Pi L'); auto; intros x Hx; apply HB; auto.
  - (* CAbs / CAbs *)
    destruct (C2_cobody_join (L \u L0) W a' a'0 R) as [B [L' HB]].
    { intros c Hc. apply (H0 c); auto. }
    exists (a_UCAbs B); split; apply (Par_CAbs L'); intros c Hc; apply HB; auto.
  - (* CPi / CPi *)
    destruct (IHPar1 H _ H12) as [X1 [HX1 HX1']].
    destruct (IHPar2 H0 _ H13) as [X2 [HX2 HX2']].
    destruct (IHPar3 H1 _ H14) as [X3 [HX3 HX3']].
    destruct (C2_cobody_join (L \u L0) W B' B'0 R) as [B1 [L' HB]].
    { intros c Hc. apply (H3 c); auto. }
    exists (a_CPi (Eq X2 X3 X1 R1) B1); split; apply (Par_CPi L'); auto; intros c Hc; apply HB; auto.
  - (* AxiomApp / Beta *)
    C2_axapp. discriminate.
  - (* AxiomApp / App *)
    C2_axapp. subst.
    destruct (IHPar1 H1 _ H12) as [X [HX1 HX2]].
    destruct (IHPar2 H2 _ H13) as [Y [HY1 HY2]].
    destruct (C2_Par_FixHead _ _ _ _ H12) as [c2 [E Hc2]]; subst.
    destruct (C2_Par_FixHead _ _ _ _ HX2) as [c3 [E Hc3]]; subst.
    simpl in *.
    exists (fixbody Y). split.
    + apply C2_Par_fixbody; auto.
    + change (Par W (fixterm c2 b'0) (fixbody Y) R). eapply Par_Fix_intro; eauto.
  - (* AxiomApp / AxiomApp *)
    destruct (C2_AxiomApp_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 H3 H4)
      as [E1 [E2 _]].
    destruct (C2_AxiomApp_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H9 H10 H11 H14 H17)
      as [_ [E3 _]].
    subst. simpl in *.
    destruct (IHPar2 H2 _ H12) as [Y [HY1 HY2]].
    exists (fixbody Y). split; apply C2_Par_fixbody; auto.
  - (* Pattern / Pattern *)
    destruct (IHPar1 H _ H10) as [X [HX1 HX2]].
    destruct (IHPar2 H0 _ H11) as [Y1 [HY1 HY1']].
    destruct (IHPar3 H1 _ H12) as [Y2 [HY2 HY2']].
    exists (a_Pattern Nom X F Apps5 Y1 Y2); split; apply Par_Pattern; auto.
  - (* Pattern / PatternFalse *)
    destruct (IHPar1 H _ H8) as [X [HX1 HX2]].
    destruct (IHPar2 H0 _ H11) as [Y1 [HY1 HY1']].
    destruct (IHPar3 H1 _ H12) as [Y2 [HY2 HY2']].
    exists Y2; split; auto.
    apply (Par_PatternFalse W a' F Apps5 b1' b2' Y2 R0 X Y1); auto.
    + exact (C2_Par_Value W a'0 X Nom Nom HX2 H13).
    + apply not_AppsPath.
  - (* PatternFalse / Pattern *)
    destruct (IHPar1 H _ H12) as [X [HX1 HX2]].
    destruct (IHPar2 H0 _ H13) as [Y1 [HY1 HY1']].
    destruct (IHPar3 H1 _ H14) as [Y2 [HY2 HY2']].
    exists Y2; split; auto.
    apply (Par_PatternFalse W a'0 F Apps5 b1'0 b2'0 Y2 R0 X Y1); auto.
    + exact (C2_Par_Value W a' X Nom Nom HX1 H2).
    + apply not_AppsPath.
  - (* PatternFalse / PatternFalse *)
    destruct (IHPar3 H1 _ H14) as [Y2 [HY2 HY2']].
    exists Y2; split; auto.
Qed.

Theorem confluence : forall W a a1 R,
  Par W a a1 R ->
  forall a2, Par W a a2 R -> exists b, Par W a1 b R /\ Par W a2 b R.
Proof.
  intros W a a1 R H. exact (C2_diamond W a a1 R H H).
Qed.


(* ===== part C3 ===== *)
From Stdlib Require Import Lia.

Ltac C3_inj_case :=
  intros;
  match goal with
  | E1 : ?f ?k (?V ?x) ?a = ?f ?k (?V ?x) ?b, E2 : ?f ?k (?V ?y) ?a = ?f ?k (?V ?y) ?b, Hn : ?x <> ?y |- _ =>
      destruct b; simpl in E1, E2;
      repeat match goal with H : context [lt_eq_lt_dec ?n ?m] |- _ => destruct (lt_eq_lt_dec n m) as [[?|?]|?] end;
      try discriminate;
      inversion E1; inversion E2; subst; f_equal; eauto; try lia; try congruence
  end.

Lemma C3_open_tm_inj_mut :
  (forall phi1 k x y phi2, x <> y ->
     open_constraint_wrt_tm_rec k (a_Var_f x) phi1 = open_constraint_wrt_tm_rec k (a_Var_f x) phi2 ->
     open_constraint_wrt_tm_rec k (a_Var_f y) phi1 = open_constraint_wrt_tm_rec k (a_Var_f y) phi2 -> phi1 = phi2) /\
  (forall a1 k x y a2, x <> y ->
     open_tm_wrt_tm_rec k (a_Var_f x) a1 = open_tm_wrt_tm_rec k (a_Var_f x) a2 ->
     open_tm_wrt_tm_rec k (a_Var_f y) a1 = open_tm_wrt_tm_rec k (a_Var_f y) a2 -> a1 = a2) /\
  (forall b1 k x y b2, x <> y ->
     open_brs_wrt_tm_rec k (a_Var_f x) b1 = open_brs_wrt_tm_rec k (a_Var_f x) b2 ->
     open_brs_wrt_tm_rec k (a_Var_f y) b1 = open_brs_wrt_tm_rec k (a_Var_f y) b2 -> b1 = b2) /\
  (forall g1 k x y g2, x <> y ->
     open_co_wrt_tm_rec k (a_Var_f x) g1 = open_co_wrt_tm_rec k (a_Var_f x) g2 ->
     open_co_wrt_tm_rec k (a_Var_f y) g1 = open_co_wrt_tm_rec k (a_Var_f y) g2 -> g1 = g2).
Proof.
  apply tm_mutind; C3_inj_case.
Qed.

Lemma C3_open_co_inj_mut :
  (forall phi1 k x y phi2, x <> y ->
     open_constraint_wrt_co_rec k (g_Var_f x) phi1 = open_constraint_wrt_co_rec k (g_Var_f x) phi2 ->
     open_constraint_wrt_co_rec k (g_Var_f y) phi1 = open_constraint_wrt_co_rec k (g_Var_f y) phi2 -> phi1 = phi2) /\
  (forall a1 k x y a2, x <> y ->
     open_tm_wrt_co_rec k (g_Var_f x) a1 = open_tm_wrt_co_rec k (g_Var_f x) a2 ->
     open_tm_wrt_co_rec k (g_Var_f y) a1 = open_tm_wrt_co_rec k (g_Var_f y) a2 -> a1 = a2) /\
  (forall b1 k x y b2, x <> y ->
     open_brs_wrt_co_rec k (g_Var_f x) b1 = open_brs_wrt_co_rec k (g_Var_f x) b2 ->
     open_brs_wrt_co_rec k (g_Var_f y) b1 = open_brs_wrt_co_rec k (g_Var_f y) b2 -> b1 = b2) /\
  (forall g1 k x y g2, x <> y ->
     open_co_wrt_co_rec k (g_Var_f x) g1 = open_co_wrt_co_rec k (g_Var_f x) g2 ->
     open_co_wrt_co_rec k (g_Var_f y) g1 = open_co_wrt_co_rec k (g_Var_f y) g2 -> g1 = g2).
Proof.
  apply tm_mutind; C3_inj_case.
Qed.

Local Hint Resolve lc_a_Var_f lc_g_Triv : core.

(* ---------- MultiPar basics ---------- *)
Lemma MultiPar_trans : forall W a b c R, MultiPar W a b R -> MultiPar W b c R -> MultiPar W a c R.
Proof. intros W a b c R H; induction H; intros; eauto using MP_Step. Qed.

Lemma MultiPar_lc : forall W a b R, MultiPar W a b R -> lc_tm a /\ lc_tm b.
Proof.
  intros W a b R H; induction H.
  - auto.
  - destruct (Par_lc _ _ _ _ H). intuition.
Qed.

Lemma MultiPar_Par : forall W a b R, Par W a b R -> MultiPar W a b R.
Proof.
  intros. eapply MP_Step; eauto. apply MP_Refl. apply (Par_lc _ _ _ _ H).
Qed.

Lemma C3_strip : forall W a c R, MultiPar W a c R -> forall b, Par W a b R ->
  exists d, MultiPar W b d R /\ MultiPar W c d R.
Proof.
  intros W a c R H; induction H; intros b0 Hb.
  - exists b0. split. apply MP_Refl. apply (Par_lc _ _ _ _ Hb). apply MultiPar_Par; auto.
  - destruct (confluence _ _ _ _ Hb _ H) as [e [He1 He2]].
    destruct (IHMultiPar _ He2) as [d [Hd1 Hd2]].
    exists d. split; auto. eapply MP_Step; eauto.
Qed.

Lemma MultiPar_confluence : forall W a b c R, MultiPar W a b R -> MultiPar W a c R ->
  exists d, MultiPar W b d R /\ MultiPar W c d R.
Proof.
  intros W a b c R H; revert c; induction H; intros c0 Hc.
  - exists c0. split; auto. apply MP_Refl. apply (MultiPar_lc _ _ _ _ Hc).
  - destruct (C3_strip _ _ _ _ Hc _ H) as [e [He1 He2]].
    destruct (IHMultiPar _ He1) as [d [Hd1 Hd2]].
    exists d. split; auto. eapply MultiPar_trans; eauto.
Qed.

Lemma MultiPar_weaken : forall W1 W2 W3 a b R, MultiPar (W1 ++ W3) a b R -> uniq (W1 ++ W2 ++ W3) -> MultiPar (W1 ++ W2 ++ W3) a b R.
Proof.
  intros W1 W2 W3 a b R H. remember (W1 ++ W3) as W. revert HeqW.
  induction H; intros; subst.
  - apply MP_Refl; auto.
  - eapply MP_Step. apply Par_weaken; eauto. auto.
Qed.

Lemma MultiPar_mono : forall W a b R R', MultiPar W a b R -> SubRole R R' -> MultiPar W a b R'.
Proof.
  intros W a b R R' H; induction H; intros.
  - apply MP_Refl; auto.
  - eapply MP_Step. eapply Par_mono; eauto. auto.
Qed.

Lemma C3_MP_roleing : forall W a b R, MultiPar W a b R -> roleing W a R -> roleing W b R.
Proof.
  intros W a b R H; induction H; intros; auto.
  apply IHMultiPar. apply (Par_roleing _ _ _ _ H).
Qed.

Lemma C3_MP_triv : forall W a b R, MultiPar W a b R -> a = b \/ (trivco a /\ trivco b).
Proof.
  intros W a b R H; induction H; auto.
  destruct (Par_trivco _ _ _ _ H) as [T1 T2]. right. destruct IHMultiPar as [E|[]]; subst; auto.
Qed.

(* generic lifting of MultiPar through a context *)
Lemma C3_MP_lift : forall (f : tm -> tm) W1 R1 W2 R2,
  (forall s s', Par W1 s s' R1 -> Par W2 (f s) (f s') R2) ->
  (forall s, lc_tm s -> lc_tm (f s)) ->
  forall s t, MultiPar W1 s t R1 -> MultiPar W2 (f s) (f t) R2.
Proof.
  intros f W1 R1 W2 R2 HP Hlc s t H; induction H.
  - apply MP_Refl; auto.
  - eapply MP_Step; eauto.
Qed.

(* ---------- joins basics ---------- *)
Lemma joins_refl : forall W a R, lc_tm a -> joins W a a R.
Proof. intros. eapply join; apply MP_Refl; auto. Qed.

Lemma joins_sym : forall W a b R, joins W a b R -> joins W b a R.
Proof. intros. inversion H; subst. eapply join; eauto. Qed.

Lemma joins_trans : forall W a b c R, joins W a b R -> joins W b c R -> joins W a c R.
Proof.
  intros. destruct H as [W a b R d1 Ha Hb]. destruct H0 as [W b c R d2 Hb' Hc].
  destruct (MultiPar_confluence _ _ _ _ _ Hb Hb') as [d [Hd1 Hd2]].
  eapply join; eapply MultiPar_trans; eauto.
Qed.

Lemma joins_Par : forall W a b R, Par W a b R -> joins W a b R.
Proof.
  intros. eapply join. apply MultiPar_Par; eauto. apply MP_Refl. apply (Par_lc _ _ _ _ H).
Qed.

Lemma joins_Par_Par : forall W a b c R, Par W a c R -> Par W b c R -> joins W a b R.
Proof. intros. eapply join; apply MultiPar_Par; eauto. Qed.

Lemma joins_mono : forall W a b R R', joins W a b R -> SubRole R R' -> joins W a b R'.
Proof. intros. inversion H; subst. eapply join; eapply MultiPar_mono; eauto. Qed.

Lemma joins_weaken : forall W1 W2 W3 a b R, joins (W1 ++ W3) a b R -> uniq (W1 ++ W2 ++ W3) -> joins (W1 ++ W2 ++ W3) a b R.
Proof. intros. inversion H; subst. eapply join; eapply MultiPar_weaken; eauto. Qed.

Lemma joins_lc : forall W a b R, joins W a b R -> lc_tm a /\ lc_tm b.
Proof.
  intros. inversion H; subst. split. apply (MultiPar_lc _ _ _ _ H0). apply (MultiPar_lc _ _ _ _ H1).
Qed.

Lemma C3_joins_inv : forall W a b R, joins W a b R -> exists c, MultiPar W a c R /\ MultiPar W b c R.
Proof. intros. inversion H; subst; eauto. Qed.

(* ---------- closing / opening ---------- *)
Lemma C3_close_open : forall a x, x `notin` fv_tm_tm_tm a -> lc_tm (open_tm_wrt_tm a (a_Var_f x)) ->
  close_tm_wrt_tm x (open_tm_wrt_tm a (a_Var_f x)) = a.
Proof.
  intros a x Hx Hlc.
  destruct (atom_fresh ({{x}} \u fv_tm_tm_tm a)) as [y1 Hy1].
  destruct (atom_fresh ({{x}} \u {{y1}} \u fv_tm_tm_tm a)) as [y2 Hy2].
  assert (E : forall y, open_tm_wrt_tm (close_tm_wrt_tm x (open_tm_wrt_tm a (a_Var_f x))) (a_Var_f y)
                        = open_tm_wrt_tm a (a_Var_f y)).
  { intros y. rewrite close_tm_spec; auto. rewrite <- tm_subst_intro; auto. }
  apply (proj1 (proj2 C3_open_tm_inj_mut)) with (k := 0) (x := y1) (y := y2).
  - fsetdec.
  - apply (E y1).
  - apply (E y2).
Qed.

Lemma C3_lc_close : forall x t y, lc_tm t -> lc_tm (open_tm_wrt_tm (close_tm_wrt_tm x t) (a_Var_f y)).
Proof. intros. rewrite close_tm_spec; auto. apply tm_subst_lc; auto. Qed.

Lemma C3_Par_close : forall W x t t' R y, Par (x ~ Nom ++ W) t t' R -> y <> x -> y `notin` dom W ->
  Par (y ~ Nom ++ W) (open_tm_wrt_tm (close_tm_wrt_tm x t) (a_Var_f y))
                     (open_tm_wrt_tm (close_tm_wrt_tm x t') (a_Var_f y)) R.
Proof.
  intros W x t t' R y H Hyx Hy.
  destruct (Par_lc _ _ _ _ H) as [Lt Lt'].
  pose proof (Par_uniq _ _ _ _ H) as U.
  rewrite !close_tm_spec; auto.
  assert (P : Par (y ~ Nom ++ x ~ Nom ++ W) t t' R).
  { pose proof (Par_weaken nil (y ~ Nom) (x ~ Nom ++ W) t t' R) as P. simpl_env in P. apply P; auto. }
  apply (Par_subst (y ~ Nom) W x); auto.
  apply Par_Refl. eapply role_a_Var; auto. solve_uniq. apply Refl.
Qed.

Lemma C3_lc_open_co : forall a g, lc_tm a -> open_tm_wrt_co a g = a.
Proof. intros. unfold open_tm_wrt_co. apply lc_open_tm_co; auto. Qed.

(* ---------- congruences ---------- *)
Lemma C3_MP_App_l : forall W a c b nu R, MultiPar W a c R -> roleing W b (app_role nu R) ->
  MultiPar W (a_App a nu b) (a_App c nu b) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_App s nu b) W R W R); auto.
  - intros. apply Par_App; auto. apply Par_Refl; auto.
  - intros. apply lc_a_App; auto. eapply roleing_lc; eauto.
Qed.

Lemma C3_MP_App_r : forall W b d c nu R, MultiPar W b d (app_role nu R) -> roleing W c R ->
  MultiPar W (a_App c nu b) (a_App c nu d) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_App c nu s) W (app_role nu R) W R); auto.
  - intros. apply Par_App; auto. apply Par_Refl; auto.
  - intros. apply lc_a_App; auto. eapply roleing_lc; eauto.
Qed.

Lemma joins_App : forall W a a' b b' nu R, roleing W a R -> roleing W a' R -> roleing W b (app_role nu R) -> roleing W b' (app_role nu R) ->
  joins W a a' R -> joins W b b' (app_role nu R) ->
  joins W (a_App a nu b) (a_App a' nu b') R.
Proof.
  intros W a a' b b' nu R Ra Ra' Rb Rb' Ja Jb.
  destruct (C3_joins_inv _ _ _ _ Ja) as [c [Hc Hc']].
  destruct (C3_joins_inv _ _ _ _ Jb) as [d [Hd Hd']].
  apply join with (b := a_App c nu d).
  - eapply MultiPar_trans. apply C3_MP_App_l; eauto. apply C3_MP_App_r; auto. eapply C3_MP_roleing; eauto.
  - eapply MultiPar_trans. apply C3_MP_App_l; eauto. apply C3_MP_App_r; auto. eapply C3_MP_roleing; eauto.
Qed.

Lemma C3_MP_CApp : forall W a c R, MultiPar W a c R -> MultiPar W (a_CApp a g_Triv) (a_CApp c g_Triv) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_CApp s g_Triv) W R W R); auto.
  - intros. apply Par_CApp; auto.
  - intros. apply lc_a_CApp; auto.
Qed.

Lemma joins_CApp : forall W a a' R, joins W a a' R -> joins W (a_CApp a g_Triv) (a_CApp a' g_Triv) R.
Proof.
  intros. destruct (C3_joins_inv _ _ _ _ H) as [c [Hc Hc']].
  apply join with (b := a_CApp c g_Triv); apply C3_MP_CApp; auto.
Qed.

Lemma C3_MP_UAbs_close : forall W x t d rho R, MultiPar (x ~ Nom ++ W) t d R ->
  MultiPar W (a_UAbs rho (close_tm_wrt_tm x t)) (a_UAbs rho (close_tm_wrt_tm x d)) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_UAbs rho (close_tm_wrt_tm x s)) (x ~ Nom ++ W) R W R); auto.
  - intros. apply (Par_Abs ({{x}} \u dom W)). intros y Hy. apply C3_Par_close; auto.
  - intros. apply lc_a_UAbs. intros. apply C3_lc_close; auto.
Qed.

Lemma joins_UAbs : forall L W rho a a' R,
  (forall x, x `notin` L -> joins (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R) ->
  joins W (a_UAbs rho a) (a_UAbs rho a') R.
Proof.
  intros L W rho a a' R H.
  destruct (atom_fresh (L \u fv_tm_tm_tm a \u fv_tm_tm_tm a')) as [x Hx].
  destruct (C3_joins_inv _ _ _ _ (H x ltac:(fsetdec))) as [d [H1 H2]].
  assert (E1 : close_tm_wrt_tm x (open_tm_wrt_tm a (a_Var_f x)) = a).
  { apply C3_close_open. fsetdec. apply (MultiPar_lc _ _ _ _ H1). }
  assert (E2 : close_tm_wrt_tm x (open_tm_wrt_tm a' (a_Var_f x)) = a').
  { apply C3_close_open. fsetdec. apply (MultiPar_lc _ _ _ _ H2). }
  rewrite <- E1. rewrite <- E2.
  apply join with (b := a_UAbs rho (close_tm_wrt_tm x d)); apply C3_MP_UAbs_close; auto.
Qed.

Lemma C3_body_lc : forall L W B R, (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) R) ->
  forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros. destruct (atom_fresh L) as [x0 Hx0].
  apply lc_tm_body_all with x0. eapply roleing_lc; eauto.
Qed.

Lemma C3_MP_Pi_l : forall L W rho A C B R, MultiPar W A C R ->
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) R) ->
  MultiPar W (a_Pi rho A B) (a_Pi rho C B) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_Pi rho s B) W R W R); auto.
  - intros. apply (Par_Pi L); auto. intros. apply Par_Refl; auto.
  - intros. apply lc_a_Pi; auto. eapply C3_body_lc; eauto.
Qed.

Lemma C3_MP_Pi_r : forall W x rho C t d R, MultiPar (x ~ Nom ++ W) t d R -> roleing W C R ->
  MultiPar W (a_Pi rho C (close_tm_wrt_tm x t)) (a_Pi rho C (close_tm_wrt_tm x d)) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_Pi rho C (close_tm_wrt_tm x s)) (x ~ Nom ++ W) R W R); auto.
  - intros. apply (Par_Pi ({{x}} \u dom W)). apply Par_Refl; auto. intros y Hy. apply C3_Par_close; auto.
  - intros. apply lc_a_Pi. eapply roleing_lc; eauto. intros. apply C3_lc_close; auto.
Qed.

Lemma joins_Pi : forall L W rho A A' B B' R, roleing W A R -> roleing W A' R ->
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) R) ->
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm B' (a_Var_f x)) R) -> joins W A A' R ->
  (forall x, x `notin` L -> joins (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R) ->
  joins W (a_Pi rho A B) (a_Pi rho A' B') R.
Proof.
  intros L W rho A A' B B' R RA RA' RB RB' JA JB.
  destruct (C3_joins_inv _ _ _ _ JA) as [C [HC HC']].
  destruct (atom_fresh (L \u fv_tm_tm_tm B \u fv_tm_tm_tm B')) as [x Hx].
  destruct (C3_joins_inv _ _ _ _ (JB x ltac:(fsetdec))) as [d [H1 H2]].
  assert (E1 : close_tm_wrt_tm x (open_tm_wrt_tm B (a_Var_f x)) = B).
  { apply C3_close_open. fsetdec. apply (MultiPar_lc _ _ _ _ H1). }
  assert (E2 : close_tm_wrt_tm x (open_tm_wrt_tm B' (a_Var_f x)) = B').
  { apply C3_close_open. fsetdec. apply (MultiPar_lc _ _ _ _ H2). }
  apply join with (b := a_Pi rho C (close_tm_wrt_tm x d)).
  - eapply MultiPar_trans. eapply C3_MP_Pi_l; eauto.
    rewrite <- E1 at 1. apply C3_MP_Pi_r; auto. eapply C3_MP_roleing; eauto.
  - eapply MultiPar_trans. eapply C3_MP_Pi_l; eauto.
    rewrite <- E2 at 1. apply C3_MP_Pi_r; auto. eapply C3_MP_roleing; eauto.
Qed.

Lemma C3_MP_UCAbs : forall W a c R, MultiPar W a c R -> MultiPar W (a_UCAbs a) (a_UCAbs c) R.
Proof.
  intros. apply (C3_MP_lift (fun s => a_UCAbs s) W R W R); auto.
  - intros. apply (Par_CAbs empty). intros.
    destruct (Par_lc _ _ _ _ H0). rewrite !C3_lc_open_co; auto.
  - intros. apply lc_a_UCAbs. intros. rewrite C3_lc_open_co; auto.
Qed.

Lemma C3_co_case : forall W a a' c R,
  joins W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R ->
  open_tm_wrt_co a (g_Var_f c) = open_tm_wrt_co a' (g_Var_f c) \/
  ((forall g, open_tm_wrt_co a g = a) /\ (forall g, open_tm_wrt_co a' g = a') /\ joins W a a' R).
Proof.
  intros W a a' c R J.
  destruct (C3_joins_inv _ _ _ _ J) as [d [H1 H2]].
  assert (T : open_tm_wrt_co a (g_Var_f c) = open_tm_wrt_co a' (g_Var_f c) \/
              (trivco (open_tm_wrt_co a (g_Var_f c)) /\ trivco (open_tm_wrt_co a' (g_Var_f c)))).
  { destruct (C3_MP_triv _ _ _ _ H1) as [E1|[T1 T1']];
    destruct (C3_MP_triv _ _ _ _ H2) as [E2|[T2 T2']].
    - left; congruence.
    - right; split; auto. rewrite E1; auto.
    - right; split; auto. rewrite E2; auto.
    - right; auto. }
  destruct T as [E|[T1 T2]]; [left; auto|right].
  destruct (trivco_open_co_var _ _ T1) as [_ Ea].
  destruct (trivco_open_co_var _ _ T2) as [_ Ea'].
  split; auto. split; auto.
  assert (Ha : open_tm_wrt_co a (g_Var_f c) = a) by apply Ea.
  assert (Ha' : open_tm_wrt_co a' (g_Var_f c) = a') by apply Ea'.
  rewrite Ha, Ha' in J. auto.
Qed.

Lemma C3_open_co_eq : forall a a' c1 c2, c1 <> c2 ->
  open_tm_wrt_co a (g_Var_f c1) = open_tm_wrt_co a' (g_Var_f c1) ->
  open_tm_wrt_co a (g_Var_f c2) = open_tm_wrt_co a' (g_Var_f c2) -> a = a'.
Proof.
  intros. apply (proj1 (proj2 C3_open_co_inj_mut)) with (k := 0) (x := c1) (y := c2); auto.
Qed.

Lemma C3_co_cases : forall L (P : Prop) W a a' R,
  (forall c, c `notin` L -> joins W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R) ->
  (a = a' -> (forall c, lc_tm (open_tm_wrt_co a (g_Var_f c))) -> P) ->
  ((forall g, open_tm_wrt_co a g = a) -> (forall g, open_tm_wrt_co a' g = a') -> joins W a a' R -> P) -> P.
Proof.
  intros L P W a a' R H K1 K2.
  destruct (atom_fresh L) as [c1 Hc1].
  destruct (atom_fresh (L \u {{c1}})) as [c2 Hc2].
  destruct (C3_co_case _ _ _ _ _ (H c1 Hc1)) as [E1|[Ea [Ea' J]]]; [|auto].
  destruct (C3_co_case _ _ _ _ _ (H c2 ltac:(fsetdec))) as [E2|[Ea [Ea' J]]]; [|auto].
  apply K1; [apply (C3_open_co_eq a a' c1 c2); auto; intro; subst; fsetdec | ].
  intros. apply lc_tm_body_co_all with c1. apply (joins_lc _ _ _ _ (H c1 Hc1)).
Qed.

Lemma joins_UCAbs : forall L W a a' R,
  (forall c, c `notin` L -> joins W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R) ->
  joins W (a_UCAbs a) (a_UCAbs a') R.
Proof.
  intros L W a a' R H. apply (C3_co_cases L _ W a a' R H).
  - intros E Hlc. subst. apply joins_refl. apply lc_a_UCAbs; auto.
  - intros Ea Ea' J. destruct (C3_joins_inv _ _ _ _ J) as [d [H1 H2]].
    apply join with (b := a_UCAbs d); apply C3_MP_UCAbs; auto.
Qed.

Lemma joins_open_co_triv : forall L W a a' R,
  (forall c, c `notin` L -> joins W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R) ->
  joins W (open_tm_wrt_co a g_Triv) (open_tm_wrt_co a' g_Triv) R.
Proof.
  intros L W a a' R H. apply (C3_co_cases L _ W a a' R H).
  - intros E Hlc. subst. apply joins_refl. apply (lc_tm_open_co_triv empty); auto.
  - intros Ea Ea' J. rewrite Ea, Ea'. auto.
Qed.

Lemma C3_lc_CPi : forall a b A R1 B, lc_tm a -> lc_tm b -> lc_tm A -> lc_tm B -> lc_tm (a_CPi (Eq a b A R1) B).
Proof.
  intros. apply lc_a_CPi. apply lc_Eq; auto. intros. rewrite C3_lc_open_co; auto.
Qed.

Lemma C3_Par_CPi_lc : forall W a a2 b b2 A A2 R1 B B2 R,
  Par W a a2 R1 -> Par W b b2 R1 -> Par W A A2 Rep -> Par W B B2 R ->
  Par W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a2 b2 A2 R1) B2) R.
Proof.
  intros. apply (Par_CPi empty); auto. intros.
  destruct (Par_lc _ _ _ _ H2). rewrite !C3_lc_open_co; auto.
Qed.

Lemma C3_MP_CPi : forall W a ca b cb A cA R1 B dB R,
  MultiPar W a ca R1 -> MultiPar W b cb R1 -> MultiPar W A cA Rep -> MultiPar W B dB R ->
  roleing W a R1 -> roleing W b R1 -> roleing W A Rep -> roleing W B R ->
  MultiPar W (a_CPi (Eq a b A R1) B) (a_CPi (Eq ca cb cA R1) dB) R.
Proof.
  intros W a ca b cb A cA R1 B dB R Ma Mb MA MB Ra Rb RA RB.
  assert (Rca : roleing W ca R1) by (eapply C3_MP_roleing; eauto).
  assert (Rcb : roleing W cb R1) by (eapply C3_MP_roleing; eauto).
  assert (RcA : roleing W cA Rep) by (eapply C3_MP_roleing; eauto).
  pose proof (roleing_lc _ _ _ Rb). pose proof (roleing_lc _ _ _ RA). pose proof (roleing_lc _ _ _ RB).
  pose proof (roleing_lc _ _ _ Rca). pose proof (roleing_lc _ _ _ Rcb). pose proof (roleing_lc _ _ _ RcA).
  eapply MultiPar_trans.
  { apply (C3_MP_lift (fun s => a_CPi (Eq s b A R1) B) W R1 W R); eauto.
    - intros. apply C3_Par_CPi_lc; auto; apply Par_Refl; auto.
    - intros. apply C3_lc_CPi; auto. }
  eapply MultiPar_trans.
  { apply (C3_MP_lift (fun s => a_CPi (Eq ca s A R1) B) W R1 W R); eauto.
    - intros. apply C3_Par_CPi_lc; auto; apply Par_Refl; auto.
    - intros. apply C3_lc_CPi; auto. }
  eapply MultiPar_trans.
  { apply (C3_MP_lift (fun s => a_CPi (Eq ca cb s R1) B) W Rep W R); eauto.
    - intros. apply C3_Par_CPi_lc; auto; apply Par_Refl; auto.
    - intros. apply C3_lc_CPi; auto. }
  { apply (C3_MP_lift (fun s => a_CPi (Eq ca cb cA R1) s) W R W R); eauto.
    - intros. apply C3_Par_CPi_lc; auto; apply Par_Refl; auto.
    - intros. apply C3_lc_CPi; auto. }
Qed.

Lemma joins_CPi : forall L W a a' b b' A A' R1 B B' R,
  roleing W a R1 -> roleing W a' R1 -> roleing W b R1 -> roleing W b' R1 -> roleing W A Rep -> roleing W A' Rep ->
  (forall c, c `notin` L -> roleing W (open_tm_wrt_co B (g_Var_f c)) R) ->
  (forall c, c `notin` L -> roleing W (open_tm_wrt_co B' (g_Var_f c)) R) ->
  joins W a a' R1 -> joins W b b' R1 -> joins W A A' Rep ->
  (forall c, c `notin` L -> joins W (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B' (g_Var_f c)) R) ->
  joins W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a' b' A' R1) B') R.
Proof.
  intros L W a a' b b' A A' R1 B B' R Ra Ra' Rb Rb' RA RA' RB RB' Ja Jb JA JB.
  destruct (atom_fresh L) as [c0 Hc0].
  destruct (trivco_open_co_var _ _ (roleing_trivco _ _ _ (RB c0 Hc0))) as [_ EB].
  destruct (trivco_open_co_var _ _ (roleing_trivco _ _ _ (RB' c0 Hc0))) as [_ EB'].
  assert (RB0 : roleing W B R) by (rewrite <- (EB (g_Var_f c0)); auto).
  assert (RB0' : roleing W B' R) by (rewrite <- (EB' (g_Var_f c0)); auto).
  assert (JB0 : joins W B B' R) by (pose proof (JB c0 Hc0) as J; rewrite EB, EB' in J; auto).
  destruct (C3_joins_inv _ _ _ _ Ja) as [ca [Ma Ma']].
  destruct (C3_joins_inv _ _ _ _ Jb) as [cb [Mb Mb']].
  destruct (C3_joins_inv _ _ _ _ JA) as [cA [MA MA']].
  destruct (C3_joins_inv _ _ _ _ JB0) as [dB [MB MB']].
  apply join with (b := a_CPi (Eq ca cb cA R1) dB); apply C3_MP_CPi; auto.
Qed.

Lemma C3_MP_subst1 : forall W x t d u R, MultiPar (x ~ Nom ++ W) t d R -> roleing W u Nom ->
  MultiPar W (tm_subst_tm_tm u x t) (tm_subst_tm_tm u x d) R.
Proof.
  intros. apply (C3_MP_lift (fun s => tm_subst_tm_tm u x s) (x ~ Nom ++ W) R W R); auto.
  - intros. apply (Par_subst nil W x); auto. apply Par_Refl; auto.
  - intros. apply tm_subst_lc; auto. eapply roleing_lc; eauto.
Qed.

Lemma C3_MP_subst2 : forall W x d u v R, MultiPar W u v Nom -> roleing (x ~ Nom ++ W) d R ->
  MultiPar W (tm_subst_tm_tm u x d) (tm_subst_tm_tm v x d) R.
Proof.
  intros. apply (C3_MP_lift (fun s => tm_subst_tm_tm s x d) W Nom W R); auto.
  - intros. apply (Par_subst nil W x); auto. apply Par_Refl; auto.
  - intros. apply tm_subst_lc; auto. eapply roleing_lc; eauto.
Qed.

Lemma joins_open : forall L W a a' u u' R,
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) R) ->
  (forall x, x `notin` L -> roleing (x ~ Nom ++ W) (open_tm_wrt_tm a' (a_Var_f x)) R) ->
  roleing W u Nom -> roleing W u' Nom ->
  (forall x, x `notin` L -> joins (x ~ Nom ++ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R) ->
  joins W u u' Nom -> joins W (open_tm_wrt_tm a u) (open_tm_wrt_tm a' u') R.
Proof.
  intros L W a a' u u' R Ra Ra' Ru Ru' J Ju.
  destruct (atom_fresh (L \u fv_tm_tm_tm a \u fv_tm_tm_tm a')) as [x Hx].
  destruct (C3_joins_inv _ _ _ _ (J x ltac:(fsetdec))) as [d [H1 H2]].
  destruct (C3_joins_inv _ _ _ _ Ju) as [v [Hu Hu']].
  rewrite (tm_subst_intro a u x) by fsetdec.
  rewrite (tm_subst_intro a' u' x) by fsetdec.
  apply join with (b := tm_subst_tm_tm v x d).
  - eapply MultiPar_trans. apply C3_MP_subst1; eauto. apply C3_MP_subst2; auto.
    eapply C3_MP_roleing; eauto; apply Ra; fsetdec.
  - eapply MultiPar_trans. apply C3_MP_subst1; eauto. apply C3_MP_subst2; auto.
    eapply C3_MP_roleing; eauto; apply Ra'; fsetdec.
Qed.

(* ---------- inversions ---------- *)
Lemma C3_Par_Pi_inv : forall W rho A B t R, Par W (a_Pi rho A B) t R ->
  exists A2 B2 L, t = a_Pi rho A2 B2 /\ Par W A A2 R /\
    (forall x, x `notin` L -> Par (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) R).
Proof.
  intros. inversion H; subst.
  - match goal with Hr : roleing _ _ _ |- _ => inversion Hr; subst end.
    exists A, B, L. split; auto. split. apply Par_Refl; auto. intros. apply Par_Refl; auto.
  - exists A', B', L. auto.
Qed.

Lemma C3_MP_Pi_inv : forall W s t R, MultiPar W s t R -> forall rho A B, s = a_Pi rho A B ->
  exists A2 B2, t = a_Pi rho A2 B2 /\ MultiPar W A A2 R /\
    exists L, forall x, x `notin` L -> MultiPar (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) R.
Proof.
  induction 1; intros rho A0 B0 E; subst.
  - inversion H; subst. exists A0, B0. split; auto. split. apply MP_Refl; auto.
    exists empty. intros. apply MP_Refl; auto.
  - destruct (C3_Par_Pi_inv _ _ _ _ _ _ H) as [A1 [B1 [L1 [E1 [HA HB]]]]]. subst.
    destruct (IHMultiPar _ _ _ eq_refl) as [A2 [B2 [E2 [HA2 [L2 HB2]]]]].
    exists A2, B2. split; auto. split. eapply MP_Step; eauto.
    exists (L1 \u L2). intros. eapply MP_Step; [apply HB | apply HB2]; fsetdec.
Qed.

Lemma C3_Par_CPi_inv : forall W a b A R1 B t R, Par W (a_CPi (Eq a b A R1) B) t R ->
  exists a2 b2 A2 B2 L, t = a_CPi (Eq a2 b2 A2 R1) B2 /\ Par W a a2 R1 /\ Par W b b2 R1 /\ Par W A A2 Rep /\
    (forall c, c `notin` L -> Par W (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B2 (g_Var_f c)) R).
Proof.
  intros. inversion H; subst.
  - match goal with Hr : roleing _ _ _ |- _ => inversion Hr; subst end.
    exists a, b, A, B, L. repeat split; try apply Par_Refl; auto. intros. apply Par_Refl; auto.
  - exists a', b', A', B', L. auto.
Qed.

Lemma C3_MP_CPi_inv : forall W s t R, MultiPar W s t R -> forall a b A R1 B, s = a_CPi (Eq a b A R1) B ->
  exists a2 b2 A2 B2, t = a_CPi (Eq a2 b2 A2 R1) B2 /\ MultiPar W a a2 R1 /\ MultiPar W b b2 R1 /\
    MultiPar W A A2 Rep /\
    exists L, forall c, c `notin` L -> MultiPar W (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B2 (g_Var_f c)) R.
Proof.
  induction 1; intros a0 b0 A0 R1 B0 E; subst.
  - inversion H; subst. match goal with Hc : lc_constraint _ |- _ => inversion Hc; subst end.
    exists a0, b0, A0, B0. repeat split; try apply MP_Refl; auto.
    exists empty. intros. apply MP_Refl; auto.
  - destruct (C3_Par_CPi_inv _ _ _ _ _ _ _ _ H) as [a1 [b1 [A1 [B1 [L1 [E1 [Ha [Hb [HA HB]]]]]]]]]. subst.
    destruct (IHMultiPar _ _ _ _ _ eq_refl) as [a2 [b2 [A2 [B2 [E2 [Ha2 [Hb2 [HA2 [L2 HB2]]]]]]]]].
    exists a2, b2, A2, B2. split; auto. split. eapply MP_Step; eauto. split. eapply MP_Step; eauto.
    split. eapply MP_Step; eauto.
    exists (L1 \u L2). intros. eapply MP_Step; [apply HB | apply HB2]; fsetdec.
Qed.

Lemma C3_MP_Star : forall W s t R, MultiPar W s t R -> s = a_Star -> t = a_Star.
Proof.
  induction 1; intros; subst; auto.
  apply IHMultiPar. inversion H; subst; auto.
Qed.

Lemma C3_MP_UAbs : forall W s t R, MultiPar W s t R -> forall rho a, s = a_UAbs rho a -> exists a2, t = a_UAbs rho a2.
Proof.
  induction 1; intros rho a0 E; subst; eauto.
  inversion H; subst; eauto.
Qed.

Lemma joins_Pi_inv : forall W rho rho' A A' B B' R, joins W (a_Pi rho A B) (a_Pi rho' A' B') R ->
  rho = rho' /\ joins W A A' R /\
  exists L, forall x, x `notin` L -> joins (x ~ Nom ++ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R.
Proof.
  intros. destruct (C3_joins_inv _ _ _ _ H) as [d [H1 H2]].
  destruct (C3_MP_Pi_inv _ _ _ _ H1 _ _ _ eq_refl) as [A2 [B2 [E2 [HA2 [L2 HB2]]]]].
  destruct (C3_MP_Pi_inv _ _ _ _ H2 _ _ _ eq_refl) as [A3 [B3 [E3 [HA3 [L3 HB3]]]]].
  subst d. inversion E3; subst.
  split; auto. split. eapply join; eauto.
  exists (L2 \u L3). intros. eapply join; [apply HB2 | apply HB3]; fsetdec.
Qed.

Lemma joins_CPi_inv : forall W a a' b b' A A' R1 R1' B B' R,
  joins W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a' b' A' R1') B') R ->
  R1 = R1' /\ joins W a a' R1 /\ joins W b b' R1 /\ joins W A A' Rep /\
  exists L, forall c, c `notin` L -> joins W (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B' (g_Var_f c)) R.
Proof.
  intros. destruct (C3_joins_inv _ _ _ _ H) as [d [H1 H2]].
  destruct (C3_MP_CPi_inv _ _ _ _ H1 _ _ _ _ _ eq_refl) as [a2 [b2 [A2 [B2 [E2 [Ha2 [Hb2 [HA2 [L2 HB2]]]]]]]]].
  destruct (C3_MP_CPi_inv _ _ _ _ H2 _ _ _ _ _ eq_refl) as [a3 [b3 [A3 [B3 [E3 [Ha3 [Hb3 [HA3 [L3 HB3]]]]]]]]].
  subst d. inversion E3; subst.
  split; auto. split. eapply join; eauto. split. eapply join; eauto. split. eapply join; eauto.
  exists (L2 \u L3). intros. eapply join; [apply HB2 | apply HB3]; fsetdec.
Qed.

Lemma joins_Star_Pi : forall W rho A B R, ~ joins W a_Star (a_Pi rho A B) R.
Proof.
  intros W rho A B R J. destruct (C3_joins_inv _ _ _ _ J) as [d [H1 H2]].
  pose proof (C3_MP_Star _ _ _ _ H1 eq_refl). subst.
  destruct (C3_MP_Pi_inv _ _ _ _ H2 _ _ _ eq_refl) as [? [? [E _]]]. discriminate.
Qed.

Lemma joins_Star_CPi : forall W phi B R, ~ joins W a_Star (a_CPi phi B) R.
Proof.
  intros W phi B R J. destruct phi as [a b A R1]. destruct (C3_joins_inv _ _ _ _ J) as [d [H1 H2]].
  pose proof (C3_MP_Star _ _ _ _ H1 eq_refl). subst.
  destruct (C3_MP_CPi_inv _ _ _ _ H2 _ _ _ _ _ eq_refl) as [? [? [? [? [E _]]]]]. discriminate.
Qed.

Lemma joins_Pi_CPi : forall W rho A B phi B' R, ~ joins W (a_Pi rho A B) (a_CPi phi B') R.
Proof.
  intros W rho A B phi B' R J. destruct phi as [a b A0 R1]. destruct (C3_joins_inv _ _ _ _ J) as [d [H1 H2]].
  destruct (C3_MP_Pi_inv _ _ _ _ H1 _ _ _ eq_refl) as [? [? [E1 _]]].
  destruct (C3_MP_CPi_inv _ _ _ _ H2 _ _ _ _ _ eq_refl) as [? [? [? [? [E2 _]]]]]. subst. discriminate.
Qed.

Lemma joins_UAbs_Pi : forall W rho a rho' A B R, ~ joins W (a_UAbs rho a) (a_Pi rho' A B) R.
Proof.
  intros W rho a rho' A B R J. destruct (C3_joins_inv _ _ _ _ J) as [d [H1 H2]].
  destruct (C3_MP_UAbs _ _ _ _ H1 _ _ eq_refl) as [? E1].
  destruct (C3_MP_Pi_inv _ _ _ _ H2 _ _ _ eq_refl) as [? [? [E2 _]]]. subst. discriminate.
Qed.

(* ---------- case paths ---------- *)
Lemma C3_Fam_Par : forall W t R, Par W (a_Fam Fix) t R -> t = a_Fam Fix.
Proof.
  intros. inversion H; subst; auto.
  match goal with Hb : binds _ _ toplevel |- _ => apply binds_toplevel in Hb; destruct Hb as [_ Hb]; unfold FixPat in Hb; inversion Hb end.
Qed.

Lemma C3_fixterm_agree : forall c d, lc_tm c -> lc_tm d -> subtm_pattern_agree (fixterm c d) FixPat.
Proof.
  intros. apply subtm_pattern_agree_Base. apply tm_pattern_agree_Fix. eauto.
Qed.

Lemma C3_VP_Par : forall s F, ValuePath s F -> ~ subtm_pattern_agree s FixPat -> forall W t R, Par W s t R ->
  ValuePath t F /\ ~ subtm_pattern_agree t FixPat /\
  (forall c, t = a_App (a_Fam Fix) (Rho Irrel) c -> exists c0, s = a_App (a_Fam Fix) (Rho Irrel) c0) /\
  ((s = a_Fam Fix /\ t = a_Fam Fix) \/
   (exists a nu b a2 b2, s = a_App a nu b /\ t = a_App a2 nu b2 /\ Par W a a2 R /\ Par W b b2 (app_role nu R)) \/
   (exists a a2, s = a_CApp a g_Triv /\ t = a_CApp a2 g_Triv /\ Par W a a2 R)).
Proof.
  induction 1; intros Hns W t R HP.
  - apply binds_toplevel in H. destruct H. discriminate.
  - destruct (binds_toplevel _ _ H) as [EF _]. subst F.
    apply C3_Fam_Par in HP. subst t. split. eapply ValuePath_Const; eauto.
    split. exact Hns. split. intros; discriminate. left; auto.
  - rename H into Hlcb, H0 into Hva.
    assert (Hna : ~ subtm_pattern_agree a FixPat).
    { intro. apply Hns. apply subtm_pattern_agree_App; auto. }
    specialize (IHValuePath Hna).
    inversion HP; subst.
    + (* Refl *)
      match goal with Hr : roleing _ _ _ |- _ => rename Hr into HR end.
      assert (Par W a a R /\ Par W b' b' (app_role nu R)) as [P1 P2].
      { inversion HR; subst; simpl; split; apply Par_Refl; auto. }
      split. apply ValuePath_App; auto. split. auto. split.
      intros c E. injection E; intros; subst; eauto.
      right; left. do 5 eexists; eauto.
    + (* Beta *)
      match goal with Hp : Par W a (a_UAbs _ _) R |- _ =>
        destruct (IHValuePath _ _ _ Hp) as [Hv _]; inversion Hv end.
    + (* App *)
      match goal with Ha : Par W a ?a2 R, Hb : Par W b' ?b2 _ |- _ =>
        rename Ha into Pa; rename Hb into Pb; rename a2 into a2'; rename b2 into b2' end.
      destruct (IHValuePath _ _ _ Pa) as [Va2 [Na2 [Q2a Sa]]].
      split. apply ValuePath_App; auto. apply (Par_lc _ _ _ _ Pb).
      split.
      { intro Hag. apply subtm_pattern_agree_Fix_inv in Hag.
        destruct Hag as [[c [d [Ef [Lc Ld]]]] | [[b0 [nu0 [c0 [E [Lc Hs]]]]] | [b0 [E Hs]]]].
        - unfold fixterm in Ef. injection Ef; intros; subst.
          destruct (Q2a c eq_refl) as [c0 Ec0]. subst a.
          apply Hns. inversion Hva; subst. apply (C3_fixterm_agree c0 b'); auto.
        - injection E; intros; subst. contradiction.
        - discriminate. }
      split.
      { intros c E. injection E; intros; subst.
        destruct Sa as [[Ea Ea2]|[[? [? [? [? [? [? [? ?]]]]]]]|[? [? [? [? ?]]]]]]; subst;
          try discriminate; eauto. }
      right; left. do 5 eexists; eauto.
    + (* AxiomApp *)
      exfalso.
      match goal with Hb : binds _ (Ax _ _ _ _ _) toplevel |- _ =>
        apply binds_toplevel in Hb; destruct Hb as [_ Hb]; inversion Hb; subst end.
      match goal with Hr : Rename _ _ _ _ _ _, Hm : MatchSubst _ _ _ _ |- _ =>
        destruct (MatchSubst_Fix _ _ _ _ _ _ Hr Hm) as [c [d [Ef _]]] end.
      unfold fixterm in Ef. injection Ef; intros; subst.
      match goal with Ha : Par W a (a_App (a_Fam Fix) (Rho Irrel) c) R |- _ =>
        destruct (IHValuePath _ _ _ Ha) as [_ [_ [Q2a _]]] end.
      destruct (Q2a c eq_refl) as [c0 Ec0]. subst a.
      apply Hns. inversion Hva; subst. apply (C3_fixterm_agree c0 b'); auto.
  - rename H into Hva.
    assert (Hna : ~ subtm_pattern_agree a FixPat).
    { intro. apply Hns. apply subtm_pattern_agree_CAppp; auto. }
    specialize (IHValuePath Hna).
    inversion HP; subst.
    + match goal with Hr : roleing _ _ _ |- _ => rename Hr into HR end.
      assert (P1 : Par W a a R) by (inversion HR; subst; apply Par_Refl; auto).
      split. apply ValuePath_CApp; auto. split. auto. split.
      intros c E; discriminate.
      right; right. do 2 eexists; eauto.
    + match goal with Hp : Par W a (a_UCAbs _) R |- _ =>
        destruct (IHValuePath _ _ _ Hp) as [Hv _]; inversion Hv end.
    + match goal with Ha : Par W a ?a2 R |- _ => rename Ha into Pa end.
      destruct (IHValuePath _ _ _ Pa) as [Va2 [Na2 [Q2a Sa]]].
      split. apply ValuePath_CApp; auto.
      split.
      { intro Hag. apply subtm_pattern_agree_Fix_inv in Hag.
        destruct Hag as [[c [d [Ef [Lc Ld]]]] | [[b0 [nu0 [c0 [E [Lc Hs]]]]] | [b0 [E Hs]]]].
        - unfold fixterm in Ef. discriminate.
        - discriminate.
        - injection E; intros; subst. contradiction. }
      split. intros c E; discriminate.
      right; right. do 2 eexists; eauto.
    + exfalso.
      match goal with Hb : binds _ (Ax _ _ _ _ _) toplevel |- _ =>
        apply binds_toplevel in Hb; destruct Hb as [_ Hb]; inversion Hb; subst end.
      match goal with Hr : Rename _ _ _ _ _ _, Hm : MatchSubst _ _ _ _ |- _ =>
        destruct (MatchSubst_Fix _ _ _ _ _ _ Hr Hm) as [c [d [Ef _]]] end.
      unfold fixterm in Ef. discriminate.
Qed.

Lemma C3_VP_MP : forall W s t R, MultiPar W s t R -> forall F, ValuePath s F -> ~ subtm_pattern_agree s FixPat ->
  (forall a nu b, s = a_App a nu b -> exists a2 b2, t = a_App a2 nu b2 /\ MultiPar W a a2 R /\ MultiPar W b b2 (app_role nu R)) /\
  (forall a, s = a_CApp a g_Triv -> exists a2, t = a_CApp a2 g_Triv /\ MultiPar W a a2 R).
Proof.
  induction 1; intros F Hv Hn.
  - split; intros; subst; inversion H; subst; eexists; try eexists; repeat split; apply MP_Refl; auto.
  - destruct (C3_VP_Par _ _ Hv Hn _ _ _ H) as [Vb [Nb [_ S]]].
    destruct (IHMultiPar _ Vb Nb) as [IA IC]. split.
    + intros a0 nu b0 E. subst.
      destruct S as [[E _]|[[a1 [nu1 [b1 [a2 [b2 [E1 [E2 [P1 P2]]]]]]]]|[a1 [a2 [E1 _]]]]]; try discriminate.
      injection E1; intros; subst.
      destruct (IA _ _ _ eq_refl) as [a3 [b3 [E3 [M1 M2]]]].
      exists a3, b3. split; auto. split; eapply MP_Step; eauto.
    + intros a0 E. subst.
      destruct S as [[E _]|[[a1 [nu1 [b1 [a2 [b2 [E1 _]]]]]]|[a1 [a2 [E1 [E2 P1]]]]]]; try discriminate.
      injection E1; intros; subst.
      destruct (IC _ eq_refl) as [a3 [E3 M1]].
      exists a3. split; auto. eapply MP_Step; eauto.
Qed.

Lemma joins_CasePath_App_inv : forall W R0 F a nu b a' b' R,
  CasePath R0 (a_App a nu b) F -> CasePath R0 (a_App a' nu b') F ->
  joins W (a_App a nu b) (a_App a' nu b') R -> joins W a a' R /\ joins W b b' (app_role nu R).
Proof.
  intros W R0 F a nu b a' b' R C1 C2 J.
  apply CasePath_inv in C1. destruct C1 as [_ [V1 N1]].
  apply CasePath_inv in C2. destruct C2 as [_ [V2 N2]].
  destruct (C3_joins_inv _ _ _ _ J) as [d [M1 M2]].
  destruct (proj1 (C3_VP_MP _ _ _ _ M1 _ V1 N1) _ _ _ eq_refl) as [a2 [b2 [E1 [Ma Mb]]]].
  destruct (proj1 (C3_VP_MP _ _ _ _ M2 _ V2 N2) _ _ _ eq_refl) as [a3 [b3 [E2 [Ma' Mb']]]].
  subst d. injection E2; intros; subst.
  split; eapply join; eauto.
Qed.

Lemma joins_CasePath_CApp_inv : forall W R0 F a a' R,
  CasePath R0 (a_CApp a g_Triv) F -> CasePath R0 (a_CApp a' g_Triv) F ->
  joins W (a_CApp a g_Triv) (a_CApp a' g_Triv) R -> joins W a a' R.
Proof.
  intros W R0 F a a' R C1 C2 J.
  apply CasePath_inv in C1. destruct C1 as [_ [V1 N1]].
  apply CasePath_inv in C2. destruct C2 as [_ [V2 N2]].
  destruct (C3_joins_inv _ _ _ _ J) as [d [M1 M2]].
  destruct (proj2 (C3_VP_MP _ _ _ _ M1 _ V1 N1) _ eq_refl) as [a2 [E1 Ma]].
  destruct (proj2 (C3_VP_MP _ _ _ _ M2 _ V2 N2) _ eq_refl) as [a3 [E2 Ma']].
  subst d. injection E2; intros; subst.
  eapply join; eauto.
Qed.

(* ===== part D1 ===== *)

Definition subst_sort (u : tm) (x : tmvar) (s : sort) : sort :=
  match s with
  | Tm A => Tm (tm_subst_tm_tm u x A)
  | Co (Eq a b A R) => Co (Eq (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R)
  end.
Definition subst_ctx (u : tm) (x : tmvar) (G : context) : context :=
  List.map (fun p => (fst p, subst_sort u x (snd p))) G.

(* contexts *)
Lemma Ctx_uniq : forall G, Ctx G -> uniq G.
Proof. induction 1; auto. Qed.

Lemma D1_Ctx_mut :
  (forall G a A, Typing G a A -> Ctx G) /\
  (forall G phi, PropWff G phi -> Ctx G) /\
  (forall G D p1 p2, Iso G D p1 p2 -> Ctx G) /\
  (forall G D a b A R, DefEq G D a b A R -> Ctx G) /\
  (forall G, Ctx G -> True).
Proof. apply Typing_mutind; intros; auto. Qed.

Lemma Typing_Ctx : forall G a A, Typing G a A -> Ctx G.
Proof. apply D1_Ctx_mut. Qed.
Lemma DefEq_Ctx : forall G D a b A R, DefEq G D a b A R -> Ctx G.
Proof. apply D1_Ctx_mut. Qed.
Lemma Iso_Ctx : forall G D phi1 phi2, Iso G D phi1 phi2 -> Ctx G.
Proof. apply D1_Ctx_mut. Qed.
Lemma PropWff_Ctx : forall G phi, PropWff G phi -> Ctx G.
Proof. apply D1_Ctx_mut. Qed.
Lemma Ctx_ConsTm_inv : forall G x A, Ctx (x ~ Tm A ++ G) -> Ctx G /\ Typing G A a_Star /\ x `notin` dom G.
Proof. intros. inversion H; subst; auto. Qed.
Lemma Ctx_ConsCo_inv : forall G c phi, Ctx (c ~ Co phi ++ G) -> Ctx G /\ PropWff G phi /\ c `notin` dom G.
Proof. intros. inversion H; subst; auto. Qed.

(* the only things Typing can say about roleing / syntax *)
Lemma ctx_nom_app : forall G1 G2, ctx_nom (G1 ++ G2) = ctx_nom G1 ++ ctx_nom G2.
Proof. induction G1 as [|[y s] G1 IH]; intros; simpl; auto. destruct s; simpl; rewrite IH; auto. Qed.
Lemma ctx_nom_Tm : forall x A G, ctx_nom (x ~ Tm A ++ G) = x ~ Nom ++ ctx_nom G.
Proof. reflexivity. Qed.
Lemma ctx_nom_Co : forall c phi G, ctx_nom (c ~ Co phi ++ G) = ctx_nom G.
Proof. reflexivity. Qed.
Lemma ctx_nom_binds : forall G x A, binds x (Tm A) G -> binds x Nom (ctx_nom G).
Proof.
  induction G as [|[y s] G IH]; intros x A H; simpl in *; [inversion H|].
  destruct H as [H|H].
  - inversion H; subst. simpl. auto.
  - destruct s; simpl; eauto.
Qed.
Lemma D1_ctx_nom_dom : forall G, dom (ctx_nom G) [<=] dom G.
Proof.
  induction G as [|[y s] G IH]; simpl; [fsetdec|]. destruct s; simpl; fsetdec.
Qed.
Lemma ctx_nom_uniq : forall G, uniq G -> uniq (ctx_nom G).
Proof.
  induction 1; simpl; auto. destruct a; simpl; auto.
  constructor; auto. pose proof (D1_ctx_nom_dom E). fsetdec.
Qed.


Lemma D1_roleing_mut :
  (forall G a A, Typing G a A -> forall R, roleing (ctx_nom G) a R) /\
  (forall G phi, PropWff G phi -> forall R, match phi with Eq a b A _ =>
        roleing (ctx_nom G) a R /\ roleing (ctx_nom G) b R /\ roleing (ctx_nom G) A R end) /\
  (forall G D p1 p2, Iso G D p1 p2 -> True) /\
  (forall G D a b A R, DefEq G D a b A R -> True) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; auto.
  - constructor. apply ctx_nom_uniq, Ctx_uniq; auto.
  - eapply role_a_Var; eauto using ctx_nom_binds, ctx_nom_uniq, Ctx_uniq. constructor.
  - apply role_a_Pi with (L := L); auto. intros x Hx. apply (H x Hx).
  - apply role_a_Abs with (L := L); auto. intros x Hx. apply (H x Hx).
  - constructor; auto.
  - constructor; auto.
  - constructor; auto. constructor. apply ctx_nom_uniq, Ctx_uniq. eapply Typing_Ctx; eauto.
  - destruct phi as [a b A R0]. destruct (H0 R0) as [? [? ?]]. destruct (H0 Rep) as [? [? ?]].
    apply role_a_CPi with (L := L); auto. intros c Hc. apply (H c Hc).
  - apply role_a_CAbs with (L := L); auto. intros c Hc. apply (H c Hc).
  - constructor; auto.
  - eapply role_a_Const; eauto using ctx_nom_uniq, Ctx_uniq.
  - eapply role_a_Fam; eauto using ctx_nom_uniq, Ctx_uniq.
  - constructor; auto.
Qed.

Lemma Typing_roleing : forall G a A, Typing G a A -> forall R, roleing (ctx_nom G) a R.
Proof. apply D1_roleing_mut. Qed.
Lemma Typing_lc : forall G a A, Typing G a A -> lc_tm a.
Proof. intros. eapply roleing_lc. eapply Typing_roleing with (R := Nom); eauto. Qed.
Lemma Typing_trivco : forall G a A, Typing G a A -> trivco a.
Proof. intros. eapply roleing_trivco. eapply Typing_roleing with (R := Nom); eauto. Qed.
Lemma Typing_not_Bullet : forall G A, ~ Typing G a_Bullet A.
Proof. intros G A H. remember a_Bullet as t. induction H; try discriminate; auto. Qed.
Lemma Typing_not_Pattern : forall G R a F Apps5 b1 b2 A, ~ Typing G (a_Pattern R a F Apps5 b1 b2) A.
Proof.
  intros G R a F Apps5 b1 b2 A H. remember (a_Pattern R a F Apps5 b1 b2) as t.
  induction H; try discriminate; auto. eapply not_SatApp; eauto.
Qed.

(* D-monotonicity and adjustment *)
Definition D1_cond (G : context) (D D' : available_props) :=
  forall c, c `in` D -> (exists phi, binds c (Co phi) G) -> c `in` D'.

Lemma D1_cond_Tm : forall G D D' x A, D1_cond G D D' -> D1_cond (x ~ Tm A ++ G) D D'.
Proof.
  unfold D1_cond. intros. destruct H1 as [phi Hb]. apply H; auto.
  apply binds_cons_1 in Hb. destruct Hb as [[? Heq]|Hb]; [discriminate|eauto].
Qed.
Lemma D1_cond_Co : forall G D D' c phi, c `notin` D -> D1_cond G D D' -> D1_cond (c ~ Co phi ++ G) D D'.
Proof.
  unfold D1_cond. intros. destruct H2 as [phi' Hb]. apply H0; auto.
  apply binds_cons_1 in Hb. destruct Hb as [[? Heq]|Hb]; [subst; fsetdec|eauto].
Qed.
Lemma D1_cond_refl : forall G D, D1_cond G D D.
Proof. unfold D1_cond; auto. Qed.

Local Hint Resolve D1_cond_Tm : core.
Ltac spec_cond := repeat match goal with IH : forall D2, D1_cond ?G ?D D2 -> _, Hc : D1_cond ?G ?D ?D3 |- _ => specialize (IH D3 Hc) end.

Lemma D1_adjust_mut :
  (forall G a A, Typing G a A -> True) /\
  (forall G phi, PropWff G phi -> True) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall D', D1_cond G D D' -> Iso G D' p1 p2) /\
  (forall G D a b A R, DefEq G D a b A R -> forall D', D1_cond G D D' -> DefEq G D' a b A R) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; auto.
  (* Iso *)
  - spec_cond; eapply E_PropCong; try eassumption; eauto.
  - spec_cond; eapply E_IsoConv; try eassumption; eauto.
  - spec_cond; eapply E_CPiFst; try eassumption; eauto.
  (* DefEq *)
  - spec_cond; eapply E_Assn; try eassumption; eauto.
  - spec_cond; eapply E_Refl; try eassumption; eauto.
  - spec_cond; eapply E_Sym; try eassumption; eauto.
  - spec_cond; eapply E_Trans; try eassumption; eauto.
  - spec_cond; eapply E_Sub; try eassumption; eauto.
  - spec_cond; eapply E_Beta; try eassumption; eauto.
  - spec_cond; eapply E_PiCong; try eassumption; eauto.
  - spec_cond; eapply E_AbsCong; try eassumption; eauto.
  - spec_cond; eapply E_AppCong; try eassumption; eauto.
  - spec_cond; eapply E_TAppCong; try eassumption; eauto.
  - spec_cond; eapply E_IAppCong; try eassumption; eauto.
  - spec_cond; eapply E_PiFst; try eassumption; eauto.
  - spec_cond; eapply E_PiSnd; try eassumption; eauto.
  - eapply E_CPiCong with (L := L \u D); eauto. intros c Hc.
    match goal with H : forall c, c `notin` L -> forall D', _ -> _ |- _ => apply H end.
    fsetdec. apply D1_cond_Co; auto.
  - eapply E_CAbsCong with (L := L \u D); eauto. intros c Hc.
    match goal with H : forall c, c `notin` L -> forall D', _ -> _ |- _ => apply H end.
    fsetdec. apply D1_cond_Co; auto.
  - spec_cond; eapply E_CAppCong; try eassumption; eauto.
  - spec_cond; eapply E_CPiSnd; try eassumption; eauto.
  - spec_cond; eapply E_Cast; try eassumption; eauto.
  - spec_cond; eapply E_EqConv; try eassumption; eauto.
  - spec_cond; eapply E_IsoSnd; try eassumption; eauto.
  - spec_cond; eapply E_PatCong; try eassumption; eauto.
  - spec_cond; eapply E_LeftRel; try eassumption; eauto.
  - spec_cond; eapply E_LeftIrrel with (b := b) (b' := b'); eassumption.
  - spec_cond; eapply E_Right; try eassumption; eauto.
  - spec_cond; eapply E_CLeft; try eassumption; eauto.
Qed.

Lemma DefEq_D_adjust : forall G D D' a b A R, DefEq G D a b A R ->
  (forall c, c `in` D -> (exists phi, binds c (Co phi) G) -> c `in` D') -> DefEq G D' a b A R.
Proof. intros. eapply D1_adjust_mut; eauto. Qed.
Lemma DefEq_D_mono : forall G D D' a b A R, DefEq G D a b A R -> D [<=] D' -> DefEq G D' a b A R.
Proof. intros. eapply DefEq_D_adjust; eauto. Qed.
Lemma D1_Iso_D_adjust : forall G D D' p1 p2, Iso G D p1 p2 -> D1_cond G D D' -> Iso G D' p1 p2.
Proof. intros. eapply D1_adjust_mut; eauto. Qed.
Lemma D1_DefEq_dom : forall G' D a b A R, DefEq G' D a b A R -> DefEq G' (dom G') a b A R.
Proof. intros. eapply DefEq_D_adjust; eauto. intros c _ [phi Hb]. eapply binds_In; eauto. Qed.

(* weakening *)
Local Hint Resolve D1_DefEq_dom : core.

Ltac wk_spec := repeat match goal with
 | IH : forall G1' G2' G3', ?G1 ++ ?G3 = G1' ++ G3' -> Ctx (G1' ++ G2' ++ G3') -> _,
   Hc : Ctx (?G1 ++ ?G2 ++ ?G3) |- _ => specialize (IH G1 G2 G3 eq_refl Hc) end.

Ltac wk_body :=
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  match goal with
  | IH : forall y, y `notin` ?L -> forall G1' G2' G3', _ |- context [ (x ~ ?T) ++ ?G1 ++ ?G2 ++ ?G3 ] =>
      apply (IH x ltac:(fsetdec) (x ~ T ++ G1) G2 G3 eq_refl);
      simpl_env; constructor; eauto; simpl_env in *; fsetdec
  end.

Ltac rho_tac := match goal with H : forall x, x `notin` ?L -> RhoCheck _ _ _ |- RhoCheck _ ?x _ => apply H; fsetdec end.

Lemma D1_weaken_mut :
  (forall G a A, Typing G a A -> forall G1 G2 G3, G = G1 ++ G3 -> Ctx (G1 ++ G2 ++ G3) -> Typing (G1 ++ G2 ++ G3) a A) /\
  (forall G phi, PropWff G phi -> forall G1 G2 G3, G = G1 ++ G3 -> Ctx (G1 ++ G2 ++ G3) -> PropWff (G1 ++ G2 ++ G3) phi) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall G1 G2 G3, G = G1 ++ G3 -> Ctx (G1 ++ G2 ++ G3) -> Iso (G1 ++ G2 ++ G3) D p1 p2) /\
  (forall G D a b A R, DefEq G D a b A R -> forall G1 G2 G3, G = G1 ++ G3 -> Ctx (G1 ++ G2 ++ G3) -> DefEq (G1 ++ G2 ++ G3) D a b A R) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; subst; wk_spec; auto.
  - (* E_Star *) apply E_Star; auto.
  - (* E_Var *) apply E_Var; auto.
  - (* E_Pi *) match goal with |- Typing ?G _ _ => eapply (E_Pi (L \u dom G)) end; eauto. wk_body.
  - (* E_Abs *) match goal with |- Typing ?G _ _ => eapply (E_Abs (L \u dom G)) end; eauto. all: try wk_body; try (intros; rho_tac).
  - eapply E_App; eauto.
  - eapply E_TApp; eauto.
  - eapply E_IApp; eauto.
  - eapply E_Conv; eauto.
  - (* E_CPi *) match goal with |- Typing ?G _ _ => eapply (E_CPi (L \u dom G)) end; eauto. wk_body.
  - (* E_CAbs *) match goal with |- Typing ?G _ _ => eapply (E_CAbs (L \u dom G)) end; eauto. wk_body.
  - eapply E_CApp; eauto.
  - eapply E_Const; eauto.
  - eapply E_Fam; eauto.
  - exfalso; eapply not_SatApp; eauto.
  - eapply E_Wff; eauto.
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  - eapply E_Assn; eauto; apply binds_weaken; auto.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto.
  - match goal with |- DefEq ?G _ _ _ _ _ => eapply (E_PiCong (L \u dom G)) end; eauto. wk_body.
  - match goal with |- DefEq ?G _ _ _ _ _ => eapply (E_AbsCong (L \u dom G)) end; eauto. all: try wk_body; try (intros; rho_tac).
  - eapply E_AppCong; eauto.
  - eapply E_TAppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - match goal with |- DefEq ?G _ _ _ _ _ => eapply (E_CPiCong (L \u dom G)) end; eauto. wk_body.
  - match goal with |- DefEq ?G _ _ _ _ _ => eapply (E_CAbsCong (L \u dom G)) end; eauto. wk_body.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
  - exfalso; eapply not_SatApp; eauto.
  - eapply E_LeftRel; eauto.
  - eapply E_LeftIrrel with (b := b) (b' := b'); eauto.
  - eapply E_Right; eauto.
  - eapply E_CLeft; eauto.
Qed.

Lemma Typing_weaken : forall G1 G2 G3 a A, Typing (G1 ++ G3) a A -> Ctx (G1 ++ G2 ++ G3) -> Typing (G1 ++ G2 ++ G3) a A.
Proof. intros. eapply D1_weaken_mut; eauto. Qed.
Lemma DefEq_weaken : forall G1 G2 G3 D a b A R, DefEq (G1 ++ G3) D a b A R -> Ctx (G1 ++ G2 ++ G3) -> DefEq (G1 ++ G2 ++ G3) D a b A R.
Proof. intros. eapply D1_weaken_mut; eauto. Qed.
Lemma Iso_weaken : forall G1 G2 G3 D phi1 phi2, Iso (G1 ++ G3) D phi1 phi2 -> Ctx (G1 ++ G2 ++ G3) -> Iso (G1 ++ G2 ++ G3) D phi1 phi2.
Proof. intros. eapply D1_weaken_mut; eauto. Qed.
Lemma PropWff_weaken : forall G1 G2 G3 phi, PropWff (G1 ++ G3) phi -> Ctx (G1 ++ G2 ++ G3) -> PropWff (G1 ++ G2 ++ G3) phi.
Proof. intros. eapply D1_weaken_mut; eauto. Qed.

Lemma D1_Typing_weaken_front : forall G2 G3 a A, Typing G3 a A -> Ctx (G2 ++ G3) -> Typing (G2 ++ G3) a A.
Proof. intros. apply (Typing_weaken nil G2 G3); auto. Qed.
Lemma D1_DefEq_weaken_front : forall G2 G3 D a b A R, DefEq G3 D a b A R -> Ctx (G2 ++ G3) -> DefEq (G2 ++ G3) D a b A R.
Proof. intros. apply (DefEq_weaken nil G2 G3); auto. Qed.
Lemma D1_PropWff_weaken_front : forall G2 G3 phi, PropWff G3 phi -> Ctx (G2 ++ G3) -> PropWff (G2 ++ G3) phi.
Proof. intros. apply (PropWff_weaken nil G2 G3); auto. Qed.

Lemma Ctx_binds_Tm : forall G x A, Ctx G -> binds x (Tm A) G -> Typing G A a_Star.
Proof.
  induction 1; intros Hb; [inversion Hb|..];
  apply binds_cons_1 in Hb; destruct Hb as [[? Heq]|Hb]; try discriminate;
  apply (D1_Typing_weaken_front (_ ~ _)); try (constructor; auto); auto.
  inversion Heq; subst; auto.
Qed.
Lemma Ctx_binds_Co : forall G c phi, Ctx G -> binds c (Co phi) G -> PropWff G phi.
Proof.
  induction 1; intros Hb; [inversion Hb|..];
  apply binds_cons_1 in Hb; destruct Hb as [[? Heq]|Hb]; try discriminate;
  apply (D1_PropWff_weaken_front (_ ~ _)); try (constructor; auto); auto.
  inversion Heq; subst; auto.
Qed.

(* ---------- helpers for substitution ---------- *)
Ltac destr_if := match goal with |- context [if ?d then _ else _] => destruct d end.

Lemma D1_roleing_fv : forall W a R, roleing W a R -> fv_tm_tm_tm a [<=] dom W.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_In in H0. fsetdec.
  - pick fresh y for (L \u fv_tm_tm_tm a). pose proof (H0 y ltac:(fsetdec)).
    pose proof (fv_open_lower a (a_Var_f y)). simpl in *. fsetdec.
  - pick fresh y for (L \u fv_tm_tm_tm B). pose proof (H1 y ltac:(fsetdec)).
    pose proof (fv_open_lower B (a_Var_f y)). simpl in *. fsetdec.
  - pick fresh y for L. pose proof (H3 y ltac:(fsetdec)).
    pose proof (fv_open_co_lower B (g_Var_f y)). simpl in *. fsetdec.
  - pick fresh y for L. pose proof (H0 y ltac:(fsetdec)).
    pose proof (fv_open_co_lower b (g_Var_f y)). simpl in *. fsetdec.
Qed.

Lemma D1_Typing_fv : forall G a A, Typing G a A -> fv_tm_tm_tm a [<=] dom G.
Proof.
  intros. pose proof (D1_roleing_fv _ _ _ (Typing_roleing _ _ _ H Nom)).
  pose proof (D1_ctx_nom_dom G). fsetdec.
Qed.

Lemma D1_Ctx_app_inv : forall G1 G2, Ctx (G1 ++ G2) -> Ctx G2.
Proof.
  induction G1 as [|[y s] G1 IH]; simpl; intros; auto.
  apply IH. inversion H; auto.
Qed.

Lemma D1_Ctx_mid : forall G1 x A G2, Ctx (G1 ++ x ~ Tm A ++ G2) ->
  Ctx G2 /\ Typing G2 A a_Star /\ x `notin` dom G2 /\ uniq (G1 ++ x ~ Tm A ++ G2).
Proof.
  intros. pose proof (D1_Ctx_app_inv _ _ H). apply Ctx_ConsTm_inv in H0.
  destruct H0 as [? [? ?]]. repeat split; auto. apply Ctx_uniq; auto.
Qed.

Lemma D1_subst_fresh_Typing : forall G a B u x, Typing G a B -> x `notin` dom G -> tm_subst_tm_tm u x a = a.
Proof. intros. apply tm_subst_fresh. pose proof (D1_Typing_fv _ _ _ H). fsetdec. Qed.

Lemma D1_dom_subst_ctx : forall u x G, dom (subst_ctx u x G) = dom G.
Proof. induction G as [|[y s] G IH]; simpl; auto. rewrite IH. auto. Qed.

Lemma D1_subst_ctx_app : forall u x G1 G2, subst_ctx u x (G1 ++ G2) = subst_ctx u x G1 ++ subst_ctx u x G2.
Proof. induction G1 as [|[y s] G1 IH]; intros; simpl; auto. rewrite IH. auto. Qed.

Lemma D1_binds_subst_ctx_Tm : forall u x G y B, binds y (Tm B) G -> binds y (Tm (tm_subst_tm_tm u x B)) (subst_ctx u x G).
Proof.
  induction G as [|[z s] G IH]; intros y B Hb; [inversion Hb|].
  apply binds_cons_1 in Hb. destruct Hb as [[? ?]|Hb]; subst; simpl.
  - left; auto.
  - right. apply IH; auto.
Qed.

Lemma D1_binds_subst_ctx_Co : forall u x G c a b B R, binds c (Co (Eq a b B R)) G ->
  binds c (Co (Eq (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x B) R)) (subst_ctx u x G).
Proof.
  induction G as [|[z s] G IH]; intros c a b B R Hb; [inversion Hb|].
  apply binds_cons_1 in Hb. destruct Hb as [[? ?]|Hb]; subst; simpl.
  - left; auto.
  - right. apply IH; auto.
Qed.

Lemma D1_RolePath_subst : forall b Rs u x, RolePath b Rs -> lc_tm u -> RolePath (tm_subst_tm_tm u x b) Rs.
Proof.
  induction 1; intros; simpl.
  - eapply RolePath_AbsConst; eauto.
  - eapply RolePath_Const; eauto.
  - apply RolePath_TApp; auto. apply tm_subst_lc; auto.
  - apply RolePath_App; auto. apply tm_subst_lc; auto.
  - apply RolePath_IApp; auto.
  - apply RolePath_CApp; auto.
Qed.

Lemma D1_ValuePath_subst : forall a F u x, ValuePath a F -> lc_tm u -> ValuePath (tm_subst_tm_tm u x a) F.
Proof.
  induction 1; intros; simpl.
  - eapply ValuePath_AbsConst; eauto.
  - eapply ValuePath_Const; eauto.
  - apply ValuePath_App; auto. apply tm_subst_lc; auto.
  - apply ValuePath_CApp; auto.
Qed.

Lemma D1_subtm_subst_back : forall a F u x, ValuePath a F ->
  subtm_pattern_agree (tm_subst_tm_tm u x a) FixPat -> subtm_pattern_agree a FixPat.
Proof.
  induction 1 as [F A Rs Hb|F p a0 A R1 Rs Hb| a0 nu b' F Hlc HV IH| a0 F HV IH]; simpl; intros H; auto.
  - inversion H; subst.
    + match goal with H1 : tm_pattern_agree _ _ |- _ => apply tm_pattern_agree_Fix in H1; destruct H1 as [c [d [Heq [Hc Hd]]]] end.
      unfold fixterm in Heq. inversion Heq; subst.
      inversion HV; subst; simpl in *; try discriminate.
      match goal with H1 : a_App _ _ _ = a_App _ _ _ |- _ => inversion H1; subst end.
      match goal with H1 : ValuePath ?a1 _, H2 : tm_subst_tm_tm u x ?a1 = a_Fam Fix |- _ =>
        inversion H1; subst; simpl in *; try discriminate; inversion H2; subst end.
      all: apply subtm_pattern_agree_Base; apply tm_pattern_agree_Fix; eexists; eexists; unfold fixterm; repeat split; eauto.
    + apply subtm_pattern_agree_App; auto.
  - inversion H; subst.
    + match goal with H1 : tm_pattern_agree _ _ |- _ => apply tm_pattern_agree_Fix in H1; destruct H1 as [c [d [Heq [Hc Hd]]]] end.
      unfold fixterm in Heq. discriminate.
    + apply subtm_pattern_agree_CAppp; auto.
Qed.

Lemma D1_CasePath_subst : forall R a F u x, CasePath R a F -> lc_tm u -> CasePath R (tm_subst_tm_tm u x a) F.
Proof.
  intros. apply CasePath_inv in H. destruct H as [? [? ?]]. subst.
  apply CasePath_intro. apply D1_ValuePath_subst; auto.
  intro. apply H2. eapply D1_subtm_subst_back; eauto.
Qed.

Lemma D1_lc_constraint_subst : forall phi u x, lc_constraint phi -> lc_tm u -> lc_constraint (tm_subst_tm_constraint u x phi).
Proof. intros. destruct phi. inversion H; subst. simpl. constructor; apply tm_subst_lc; auto. Qed.

Lemma D1_Value_subst : forall R a u x, Value R a -> lc_tm u -> Value R (tm_subst_tm_tm u x a).
Proof.
  induction 1; intros Hu; simpl.
  - constructor.
  - constructor. apply tm_subst_lc; auto. exact (tm_subst_lc _ u x H0 Hu).
  - constructor. apply D1_lc_constraint_subst; auto. exact (tm_subst_lc _ u x H0 Hu).
  - constructor. apply tm_subst_lc; auto. exact (tm_subst_lc _ u x H0 Hu).
  - constructor. exact (tm_subst_lc _ u x H Hu).
  - apply Value_UAbsIrrel with (L := L \u {{x}}). intros y Hy.
    rewrite <- tm_subst_open_var; auto.
  - constructor. apply D1_lc_constraint_subst; auto. exact (tm_subst_lc _ u x H0 Hu).
  - constructor. exact (tm_subst_lc _ u x H Hu).
  - eapply Value_Path. apply D1_CasePath_subst; eauto.
Qed.

Lemma D1_Beta_subst : forall a b R u x, Beta a b R -> lc_tm u -> Beta (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) R.
Proof.
  intros a b R u x H Hu. apply Beta_inv in H.
  destruct H as [[rho [v [u0 [? [? [? ?]]]]]] | [[a' [? [? ?]]] | [[c [d [? [? [? ?]]]]] | [a0 [F [Apps5 [b1 [b2 [? [? [? [? ?]]]]]]]]]]]]; subst.
  - rewrite tm_subst_open; auto. simpl. apply Beta_AppAbs. apply tm_subst_lc; auto.
    exact (D1_Value_subst _ _ u x H2 Hu).
  - rewrite tm_subst_open_co; auto. simpl. apply Beta_CAppCAbs. exact (tm_subst_lc _ u x H1 Hu).
  - rewrite subst_fixterm, subst_fixbody. apply Beta_Fix_intro; apply tm_subst_lc; auto.
  - simpl. apply Beta_PatternFalse; try apply tm_subst_lc; auto.
    apply D1_Value_subst; auto. apply not_AppsPath.
Qed.

Lemma D1_RhoCheck_subst : forall rho y a u x, RhoCheck rho y a -> y `notin` fv_tm_tm_tm u -> RhoCheck rho y (tm_subst_tm_tm u x a).
Proof.
  intros. inversion H; subst; constructor; auto.
  pose proof (fv_subst_upper a u x). fsetdec.
Qed.

(* ---------- term substitution ---------- *)
Ltac sb_spec := repeat match goal with
 | IH : forall G1', ?G1 ++ ?x ~ ?T ++ ?G2 = G1' ++ ?x ~ ?T ++ ?G2 -> _ |- _ => specialize (IH G1 eq_refl) end.

Ltac sb_cbn := cbn [tm_subst_tm_tm tm_subst_tm_constraint tm_subst_tm_co] in *.

Ltac sb_body u x :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with
  | IH : forall z, z `notin` ?L -> forall G1', (z ~ ?T0) ++ ?G1 ++ _ = G1' ++ _ -> _ |- _ =>
      let HH := fresh "HH" in
      pose proof (IH y ltac:(fsetdec) (y ~ T0 ++ G1) eq_refl) as HH;
      repeat rewrite tm_subst_open_var in HH by (auto; fsetdec);
      repeat rewrite tm_subst_open_co in HH by auto;
      cbn [tm_subst_tm_co tm_subst_tm_tm] in HH;
      exact HH
  end.

Ltac sb_rho u x := intros;
  match goal with H : forall z, z `notin` ?L -> RhoCheck _ _ _ |- RhoCheck _ ?y _ =>
    rewrite <- tm_subst_open_var by (auto; fsetdec);
    apply D1_RhoCheck_subst; [apply H; fsetdec | fsetdec] end.

Lemma D1_subst_mut : forall x A u G2, Typing G2 u A ->
  (forall G a B, Typing G a B -> forall G1, G = G1 ++ x ~ Tm A ++ G2 ->
     Typing (subst_ctx u x G1 ++ G2) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x B)) /\
  (forall G phi, PropWff G phi -> forall G1, G = G1 ++ x ~ Tm A ++ G2 ->
     PropWff (subst_ctx u x G1 ++ G2) (tm_subst_tm_constraint u x phi)) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall G1, G = G1 ++ x ~ Tm A ++ G2 ->
     Iso (subst_ctx u x G1 ++ G2) D (tm_subst_tm_constraint u x p1) (tm_subst_tm_constraint u x p2)) /\
  (forall G D a b B R, DefEq G D a b B R -> forall G1, G = G1 ++ x ~ Tm A ++ G2 ->
     DefEq (subst_ctx u x G1 ++ G2) D (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x B) R) /\
  (forall G, Ctx G -> forall G1, G = G1 ++ x ~ Tm A ++ G2 -> Ctx (subst_ctx u x G1 ++ G2)).
Proof.
  intros x A u G2 Hu. assert (Hlc : lc_tm u) by (eapply Typing_lc; eauto).
  apply Typing_mutind; intros; subst; sb_spec.
  - (* E_Star *) apply E_Star; auto.
  - (* E_Var *)
    match goal with Hb : binds ?y (Tm ?B) (?G1 ++ x ~ Tm A ++ G2), Hc : Ctx (?G1 ++ _) |- _ =>
      destruct (D1_Ctx_mid _ _ _ _ Hc) as [HG2 [HA [Hx Huniq]]];
      destruct (eq_var y x) as [Heq|Hneq] end.
    + subst x0. assert (Tm A0 = Tm A) as HT by (eapply binds_mid_eq; eauto). inversion HT; subst A0.
      rewrite tm_subst_var_same. rewrite (D1_subst_fresh_Typing _ _ _ u x HA Hx).
      apply D1_Typing_weaken_front; auto.
    + apply binds_remove_mid in b; auto. cbn. destr_if; [contradiction|].
      apply binds_app_1 in b. destruct b as [Hb|Hb].
      * apply E_Var; auto using binds_app_l, D1_binds_subst_ctx_Tm.
      * rewrite (D1_subst_fresh_Typing _ _ _ u x (Ctx_binds_Tm _ _ _ HG2 Hb) Hx).
        apply E_Var; auto using binds_app_r.
  - (* E_Pi *) sb_cbn. eapply (E_Pi (L \u {{x}})); eauto. sb_body u x.
  - (* E_Abs *) sb_cbn. eapply (E_Abs (L \u {{x}} \u fv_tm_tm_tm u)); eauto. sb_body u x. sb_rho u x.
  - (* E_App *) rewrite tm_subst_open; auto. sb_cbn. eapply E_App; eauto.
  - (* E_TApp *) rewrite tm_subst_open; auto. sb_cbn. eapply E_TApp; eauto. apply D1_RolePath_subst; eauto.
  - (* E_IApp *) rewrite tm_subst_open; auto. sb_cbn. eapply E_IApp; eauto.
  - (* E_Conv *) eapply E_Conv; eauto.
  - (* E_CPi *) destruct phi. sb_cbn. eapply (E_CPi (L \u {{x}})); eauto. sb_body u x.
  - (* E_CAbs *) destruct phi. sb_cbn. eapply (E_CAbs (L \u {{x}})); eauto. sb_body u x.
  - (* E_CApp *) rewrite tm_subst_open_co; auto. sb_cbn. eapply E_CApp; eauto.
  - (* E_Const *) exfalso; eapply not_RolePath_Cs; eauto.
  - (* E_Fam *)
    match goal with Hb : binds _ (Ax _ _ _ _ _) toplevel |- _ =>
      destruct (binds_toplevel _ _ Hb) as [? Heq]; inversion Heq; subst end.
    rewrite FixTy_subst. sb_cbn. eapply E_Fam; eauto.
  - (* E_Case *) exfalso; eapply not_SatApp; eauto.
  - (* E_Wff *) sb_cbn. apply E_Wff; auto.
  - sb_cbn. eapply E_PropCong; eauto.
  - sb_cbn. eapply E_IsoConv; eauto.
  - sb_cbn. eapply E_CPiFst; eauto.
  - (* E_Assn *)
    match goal with Hc : Ctx (?G1 ++ x ~ Tm A ++ G2) |- _ =>
      destruct (D1_Ctx_mid _ _ _ _ Hc) as [HG2 [HA [Hx Huniq]]] end.
    apply binds_app_1 in b0. destruct b0 as [Hb|Hb].
    + eapply E_Assn; eauto using binds_app_l, D1_binds_subst_ctx_Co.
    + apply binds_app_1 in Hb. destruct Hb as [Hb|Hb].
      * apply binds_one_iff in Hb. destruct Hb as [_ Hb]. discriminate.
      * pose proof (Ctx_binds_Co _ _ _ HG2 Hb) as Hw. inversion Hw; subst.
        repeat match goal with H1 : Typing G2 ?t _ |- context [tm_subst_tm_tm u x ?t] =>
          rewrite (D1_subst_fresh_Typing _ _ _ u x H1 Hx) end.
        eapply E_Assn; eauto using binds_app_r.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto. apply D1_Beta_subst; auto.
  - (* E_PiCong *) sb_cbn. eapply (E_PiCong (L \u {{x}})); eauto. sb_body u x.
  - (* E_AbsCong *) sb_cbn. eapply (E_AbsCong (L \u {{x}} \u fv_tm_tm_tm u)); eauto. sb_body u x. sb_rho u x. sb_rho u x.
  - rewrite tm_subst_open; auto. sb_cbn. eapply E_AppCong; eauto.
  - repeat rewrite tm_subst_open in * by auto. sb_cbn. eapply E_TAppCong; eauto; apply D1_RolePath_subst; eauto.
  - rewrite tm_subst_open; auto. sb_cbn. eapply E_IAppCong; eauto.
  - sb_cbn. eapply E_PiFst; eauto.
  - rewrite !tm_subst_open; auto. sb_cbn. eapply E_PiSnd; eauto.
  - (* E_CPiCong *) sb_cbn. eapply (E_CPiCong (L \u {{x}})); eauto. sb_body u x.
  - (* E_CAbsCong *) destruct phi1. sb_cbn. eapply (E_CAbsCong (L \u {{x}})); eauto. sb_body u x.
  - rewrite tm_subst_open_co; auto. sb_cbn. eapply E_CAppCong; eauto.
  - rewrite !tm_subst_open_co; auto. sb_cbn. eapply E_CPiSnd; eauto.
  - sb_cbn. eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - sb_cbn. eapply E_IsoSnd; eauto.
  - exfalso; eapply not_SatApp; eauto.
  - (* E_LeftRel *) repeat rewrite tm_subst_open in * by auto.
    match goal with H1 : CasePath _ _ _, H2 : CasePath _ _ _ |- _ =>
      pose proof (D1_CasePath_subst _ _ _ u x H1 Hlc); pose proof (D1_CasePath_subst _ _ _ u x H2 Hlc); clear H1 H2 end.
    sb_cbn. eapply E_LeftRel with (b := tm_subst_tm_tm u x b) (b' := tm_subst_tm_tm u x b'); eauto.
  - (* E_LeftIrrel *) repeat rewrite tm_subst_open in * by auto.
    match goal with H1 : CasePath _ _ _, H2 : CasePath _ _ _ |- _ =>
      pose proof (D1_CasePath_subst _ _ _ u x H1 Hlc); pose proof (D1_CasePath_subst _ _ _ u x H2 Hlc); clear H1 H2 end.
    sb_cbn. eapply E_LeftIrrel with (b := tm_subst_tm_tm u x b) (b' := tm_subst_tm_tm u x b'); eauto.
  - (* E_Right *) repeat rewrite tm_subst_open in * by auto.
    match goal with H1 : CasePath _ _ _, H2 : CasePath _ _ _ |- _ =>
      pose proof (D1_CasePath_subst _ _ _ u x H1 Hlc); pose proof (D1_CasePath_subst _ _ _ u x H2 Hlc); clear H1 H2 end.
    sb_cbn. eapply E_Right with (a := tm_subst_tm_tm u x a) (a' := tm_subst_tm_tm u x a'); eauto.
  - (* E_CLeft *) repeat rewrite tm_subst_open_co in * by auto.
    match goal with H1 : CasePath _ _ _, H2 : CasePath _ _ _ |- _ =>
      pose proof (D1_CasePath_subst _ _ _ u x H1 Hlc); pose proof (D1_CasePath_subst _ _ _ u x H2 Hlc); clear H1 H2 end.
    sb_cbn. eapply E_CLeft; eauto.
  - (* E_Empty *) destruct G1; discriminate.
  - (* E_ConsTm *)
    destruct G1 as [|[z s] G1'].
    + simpl in *. inversion H1; subst. auto.
    + simpl in *. inversion H1; subst. simpl.
      apply E_ConsTm.
      * apply (H G1' eq_refl).
      * apply (H0 G1' eq_refl).
      * rewrite dom_app, D1_dom_subst_ctx. simpl_env in *. fsetdec.
  - (* E_ConsCo *)
    destruct G1 as [|[z s] G1'].
    + simpl in *. inversion H1.
    + simpl in *. inversion H1; subst. destruct phi. simpl.
      apply E_ConsCo.
      * apply (H G1' eq_refl).
      * apply (H0 G1' eq_refl).
      * rewrite dom_app, D1_dom_subst_ctx. simpl_env in *. fsetdec.
Qed.

Lemma Typing_subst : forall G1 G2 x A u a B, Typing (G1 ++ x ~ Tm A ++ G2) a B -> Typing G2 u A ->
  Typing (subst_ctx u x G1 ++ G2) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x B).
Proof. intros. eapply (proj1 (D1_subst_mut x A u G2 H0)); eauto. Qed.
Lemma DefEq_subst : forall G1 G2 x A u D a b B R, DefEq (G1 ++ x ~ Tm A ++ G2) D a b B R -> Typing G2 u A ->
  DefEq (subst_ctx u x G1 ++ G2) D (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x B) R.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 (D1_subst_mut x A u G2 H0))))); eauto. Qed.
Lemma Typing_open_subst : forall G x A u a B, Typing (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) ->
  Typing G u A -> x `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm B ->
  Typing G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u).
Proof.
  intros. rewrite (tm_subst_intro a u x), (tm_subst_intro B u x) by auto.
  exact (Typing_subst nil G x A u _ _ H H0).
Qed.
Lemma DefEq_open_subst : forall G x A u D a b B R, DefEq (x ~ Tm A ++ G) D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) R ->
  Typing G u A -> x `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm b -> x `notin` fv_tm_tm_tm B ->
  DefEq G D (open_tm_wrt_tm a u) (open_tm_wrt_tm b u) (open_tm_wrt_tm B u) R.
Proof.
  intros. rewrite (tm_subst_intro a u x), (tm_subst_intro b u x), (tm_subst_intro B u x) by auto.
  exact (DefEq_subst nil G x A u D _ _ _ R H H0).
Qed.

(* ---------- coercion substitution ---------- *)
Ltac cs_body :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with
  | IH : forall z, z `notin` ?L -> forall G1', (z ~ ?T0) ++ ?G1 ++ _ = G1' ++ _ -> _ |- _ =>
      exact (IH y Hy (y ~ T0 ++ G1) eq_refl)
  end.

Lemma D1_cosubst_mut : forall c p q T R G2, DefEq G2 (dom G2) p q T R ->
  (forall G a A, Typing G a A -> forall G1, G = G1 ++ c ~ Co (Eq p q T R) ++ G2 -> Typing (G1 ++ G2) a A) /\
  (forall G phi, PropWff G phi -> forall G1, G = G1 ++ c ~ Co (Eq p q T R) ++ G2 -> PropWff (G1 ++ G2) phi) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall G1, G = G1 ++ c ~ Co (Eq p q T R) ++ G2 -> Iso (G1 ++ G2) (D \u dom G2) p1 p2) /\
  (forall G D a b A R', DefEq G D a b A R' -> forall G1, G = G1 ++ c ~ Co (Eq p q T R) ++ G2 -> DefEq (G1 ++ G2) (D \u dom G2) a b A R') /\
  (forall G, Ctx G -> forall G1, G = G1 ++ c ~ Co (Eq p q T R) ++ G2 -> Ctx (G1 ++ G2)).
Proof.
  intros c p q T R G2 Hpq.
  apply Typing_mutind; intros; subst; sb_spec.
  - apply E_Star; auto.
  - (* E_Var *) apply E_Var; auto.
    match goal with Hb : binds _ _ _ |- _ => apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
      [ apply binds_app_l; auto
      | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
        [ apply binds_one_iff in Hb; destruct Hb as [_ Hb]; discriminate
        | apply binds_app_r; auto ] ] end.
  - eapply (E_Pi L); eauto. cs_body.
  - eapply (E_Abs L); eauto. cs_body.
  - eapply E_App; eauto.
  - eapply E_TApp; eauto.
  - eapply E_IApp; eauto.
  - eapply E_Conv; eauto.
  - eapply (E_CPi L); eauto. cs_body.
  - eapply (E_CAbs L); eauto. cs_body.
  - eapply E_CApp; eauto.
  - eapply E_Const; eauto.
  - eapply E_Fam; eauto.
  - exfalso; eapply not_SatApp; eauto.
  - apply E_Wff; auto.
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  - (* E_Assn *)
    match goal with Hb : binds _ _ _ |- _ => rename Hb into Hb0 end. apply binds_app_1 in Hb0; destruct Hb0 as [Hb|Hb].
    + eapply E_Assn; eauto using binds_app_l.
    + apply binds_app_1 in Hb. destruct Hb as [Hb|Hb].
      * apply binds_one_iff in Hb. destruct Hb as [_ Hb]. inversion Hb; subst.
        eapply DefEq_D_mono. apply D1_DefEq_weaken_front; eauto. fsetdec.
      * eapply E_Assn; eauto using binds_app_r.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Sub; eauto.
  - eapply E_Beta; eauto.
  - eapply (E_PiCong L); eauto. cs_body.
  - eapply (E_AbsCong L); eauto. cs_body.
  - eapply E_AppCong; eauto.
  - eapply E_TAppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - eapply (E_CPiCong L); eauto. cs_body.
  - eapply (E_CAbsCong L); eauto. cs_body.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
  - exfalso; eapply not_SatApp; eauto.
  - eapply E_LeftRel with (b := b) (b' := b'); eauto.
  - eapply E_LeftIrrel with (b := b) (b' := b'); eauto.
  - eapply E_Right with (a := a) (a' := a'); eauto.
  - eapply E_CLeft; eauto.
  - (* E_Empty *) destruct G1; discriminate.
  - (* E_ConsTm *)
    destruct G1 as [|[z s] G1'].
    + simpl in *. inversion H1.
    + simpl in *. inversion H1; subst.
      apply E_ConsTm.
      * apply (H G1' eq_refl).
      * apply (H0 G1' eq_refl).
      * simpl_env in *. fsetdec.
  - (* E_ConsCo *)
    destruct G1 as [|[z s] G1'].
    + simpl in *. inversion H1; subst. auto.
    + simpl in *. inversion H1; subst.
      apply E_ConsCo.
      * apply (H G1' eq_refl).
      * apply (H0 G1' eq_refl).
      * simpl_env in *. fsetdec.
Qed.

Lemma Typing_cosubst : forall G1 G2 c p q T R a A, Typing (G1 ++ c ~ Co (Eq p q T R) ++ G2) a A ->
  DefEq G2 (dom G2) p q T R -> Typing (G1 ++ G2) a A.
Proof. intros. eapply (proj1 (D1_cosubst_mut c p q T R G2 H0)); eauto. Qed.
Lemma DefEq_cosubst : forall G1 G2 c p q T R D a b A R', DefEq (G1 ++ c ~ Co (Eq p q T R) ++ G2) D a b A R' ->
  DefEq G2 (dom G2) p q T R -> DefEq (G1 ++ G2) (D `union` dom G2) a b A R'.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 (D1_cosubst_mut c p q T R G2 H0))))); eauto. Qed.

(* ---------- a weak form of regularity, used for the opened cosubstitution ---------- *)
Lemma D1_inv_Pi : forall G X Ty, Typing G X Ty -> forall rho A B, X = a_Pi rho A B ->
  exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof.
  induction 1; intros rho0 A0 B0 Heq; try discriminate.
  - inversion Heq; subst. exists L. auto.
  - eapply IHTyping1; eauto.
Qed.

Lemma D1_inv_CPi : forall G X Ty, Typing G X Ty -> forall phi B, X = a_CPi phi B ->
  exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  induction 1; intros phi0 B0 Heq; try discriminate.
  - eapply IHTyping1; eauto.
  - inversion Heq; subst. exists L. auto.
Qed.
Lemma D1_open_subst_star : forall G x A u B,
  Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star -> Typing G u A -> x `notin` fv_tm_tm_tm B ->
  Typing G (open_tm_wrt_tm B u) a_Star.
Proof.
  intros. exact (Typing_open_subst G x A u B a_Star H H0 H1 ltac:(simpl; fsetdec)).
Qed.

Lemma D1_Typing_regular_weak : forall G a A, Typing G a A -> A = a_Star \/ Typing G A a_Star.
Proof.
  induction 1; try (left; reflexivity).
  - right. eapply Ctx_binds_Tm; eauto.
  - right. apply (E_Pi L); auto. intros x Hx. destruct (H0 x Hx) as [Heq|Ht]; auto.
    rewrite Heq. apply E_Star. eapply Typing_Ctx; eauto.
  - right. destruct IHTyping1 as [Heq|Ht]; [discriminate|].
    destruct (D1_inv_Pi _ _ _ Ht Rel A B eq_refl) as [L HL].
    pick fresh x for (L \u fv_tm_tm_tm B). eapply D1_open_subst_star; eauto.
  - right. destruct IHTyping1 as [Heq|Ht]; [discriminate|].
    destruct (D1_inv_Pi _ _ _ Ht Rel A B eq_refl) as [L HL].
    pick fresh x for (L \u fv_tm_tm_tm B). eapply D1_open_subst_star; eauto.
  - right. destruct IHTyping1 as [Heq|Ht]; [discriminate|].
    destruct (D1_inv_Pi _ _ _ Ht Irrel A B eq_refl) as [L HL].
    pick fresh x for (L \u fv_tm_tm_tm B). eapply D1_open_subst_star; eauto.
  - right. auto.
  - right. apply (E_CPi L); auto. intros c Hc. destruct (H0 c Hc) as [Heq|Ht]; auto.
    rewrite Heq. apply E_Star. eapply Typing_Ctx; eauto.
  - right. destruct IHTyping as [Heq|Ht]; [discriminate|].
    destruct (D1_inv_CPi _ _ _ Ht _ B1 eq_refl) as [L HL].
    pick fresh c for L. pose proof (Typing_cosubst nil G c a b A R _ _ (HL c Fr) H0) as Hc.
    simpl in Hc. destruct (trivco_open_co_var _ _ (Typing_trivco _ _ _ Hc)) as [_ Heq].
    rewrite Heq. rewrite Heq in Hc. auto.
  - exfalso; eapply not_RolePath_Cs; eauto.
  - right. pose proof (D1_Typing_weaken_front G nil A a_Star H1) as Hw.
    rewrite app_nil_r in Hw. auto.
  - exfalso; eapply not_SatApp; eauto.
Qed.

Lemma Typing_open_cosubst : forall G c p q T R a A, Typing (c ~ Co (Eq p q T R) ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co A (g_Var_f c)) ->
  DefEq G (dom G) p q T R -> Typing G (open_tm_wrt_co a g_Triv) (open_tm_wrt_co A g_Triv).
Proof.
  intros. pose proof (Typing_cosubst nil G c p q T R _ _ H H0) as H1. simpl in H1.
  destruct (trivco_open_co_var _ _ (Typing_trivco _ _ _ H1)) as [_ Ha].
  rewrite Ha. rewrite Ha in H1.
  destruct (D1_Typing_regular_weak _ _ _ H1) as [Heq|Ht].
  - destruct A; unfold open_tm_wrt_co in Heq; simpl in Heq; try discriminate.
    unfold open_tm_wrt_co in *; simpl in *. auto.
  - destruct (trivco_open_co_var _ _ (Typing_trivco _ _ _ Ht)) as [_ HA].
    rewrite HA. rewrite HA in H1. auto.
Qed.

(* ===== part D2 ===== *)
(* Part D2: regularity and inversion lemmas *)

(* ---------- helpers ---------- *)

Lemma D2_inv_Pi : forall G rho A B T, Typing G (a_Pi rho A B) T ->
  DefEq G (dom G) a_Star T a_Star Rep /\ Typing G A a_Star /\
  exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof.
  intros G rho A B T H. remember (a_Pi rho A B) as P eqn:EP.
  induction H; inversion EP; subst.
  - split; [|split; [assumption|]].
    + apply E_Refl. apply E_Star. eapply Typing_Ctx; eassumption.
    + exists L. assumption.
  - destruct (IHTyping1 eq_refl) as [h1 [h2 h3]].
    split; [|split; assumption].
    eapply E_Trans; eassumption.
Qed.

Lemma D2_inv_CPi : forall G phi B T, Typing G (a_CPi phi B) T ->
  DefEq G (dom G) a_Star T a_Star Rep /\ PropWff G phi /\
  exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  intros G phi B T H. remember (a_CPi phi B) as P eqn:EP.
  induction H; inversion EP; subst.
  - destruct (IHTyping1 eq_refl) as [h1 [h2 h3]].
    split; [|split; assumption].
    eapply E_Trans; eassumption.
  - split; [|split; [assumption|]].
    + apply E_Refl. apply E_Star. eapply PropWff_Ctx; eassumption.
    + exists L. assumption.
Qed.

Lemma D2_open_Star : forall G rho A B T a, Typing G (a_Pi rho A B) T -> Typing G a A ->
  Typing G (open_tm_wrt_tm B a) a_Star.
Proof.
  intros G rho A B T a H Ha.
  destruct (D2_inv_Pi _ _ _ _ _ H) as [_ [_ [L HL]]].
  pick fresh x for (L `union` fv_tm_tm_tm B).
  assert (Hx : x `notin` L) by fsetdec.
  assert (Hx2 : x `notin` fv_tm_tm_tm B) by fsetdec.
  pose proof (Typing_open_subst G x A a B a_Star (HL x Hx) Ha Hx2) as K.
  simpl in K. apply K. simpl. fsetdec.
Qed.

Lemma D2_open_co_Star : forall G a b A R B T, Typing G (a_CPi (Eq a b A R) B) T ->
  DefEq G (dom G) a b A R -> Typing G (open_tm_wrt_co B g_Triv) a_Star.
Proof.
  intros G a b A R B T H Hd.
  destruct (D2_inv_CPi _ _ _ _ H) as [_ [_ [L HL]]].
  pick fresh c for L.
  pose proof (Typing_open_cosubst G c a b A R B a_Star (HL c Fr) Hd) as K.
  exact K.
Qed.

Lemma D2_adjust : forall G D a b A R, DefEq G D a b A R -> DefEq G (dom G) a b A R.
Proof.
  intros. eapply DefEq_D_adjust; [eassumption|].
  intros c _ [phi Hb]. eapply binds_In; eassumption.
Qed.

Lemma D2_weaken_nil : forall G A, Typing nil A a_Star -> Ctx G -> Typing G A a_Star.
Proof.
  intros G A H HC.
  pose proof (Typing_weaken nil G nil A a_Star) as K. simpl in K.
  rewrite app_nil_r in K. apply K; auto.
Qed.

Ltac D2_ctx := match goal with
  | H : Typing ?G _ _ |- Ctx ?G => eapply Typing_Ctx; exact H
  | H : PropWff ?G _ |- Ctx ?G => eapply PropWff_Ctx; exact H
  | H : DefEq ?G _ _ _ _ _ |- Ctx ?G => eapply DefEq_Ctx; exact H
  | H : Iso ?G _ _ _ |- Ctx ?G => eapply Iso_Ctx; exact H
  | H : Ctx ?G |- Ctx ?G => exact H
  end.

Lemma D2_regular_mut :
  (forall G a A (H : Typing G a A), Typing G A a_Star) /\
  (forall G phi (H : PropWff G phi), True) /\
  (forall G D p1 p2 (H : Iso G D p1 p2), PropWff G p1 /\ PropWff G p2) /\
  (forall G D a b A R (H : DefEq G D a b A R), Typing G a A /\ Typing G b A /\ Typing G A a_Star) /\
  (forall G (H : Ctx G), True).
Proof.
  apply (Typing_mutind
    (fun G a A _ => Typing G A a_Star)
    (fun G phi _ => True)
    (fun G D p1 p2 _ => PropWff G p1 /\ PropWff G p2)
    (fun G D a b A R _ => Typing G a A /\ Typing G b A /\ Typing G A a_Star)
    (fun G _ => True)); intros; simpl in *.
  (* E_Star *)
  - apply E_Star; auto.
  (* E_Var *)
  - eapply Ctx_binds_Tm; eauto.
  (* E_Pi *)
  - apply E_Star; D2_ctx.
  (* E_Abs *)
  - eapply (E_Pi L); eauto.
  (* E_App *)
  - eapply D2_open_Star; eauto.
  (* E_TApp *)
  - eapply D2_open_Star; eauto.
  (* E_IApp *)
  - eapply D2_open_Star; eauto.
  (* E_Conv *)
  - assumption.
  (* E_CPi *)
  - apply E_Star; D2_ctx.
  (* E_CAbs *)
  - eapply (E_CPi L); eauto.
  (* E_CApp *)
  - eapply D2_open_co_Star; eauto.
  (* E_Const *)
  - exfalso. apply binds_toplevel in b. destruct b as [_ Hb]. discriminate.
  (* E_Fam *)
  - apply D2_weaken_nil; auto.
  (* E_Case *)
  - exfalso. eapply not_SatApp; eauto.
  (* E_Wff *)
  - exact I.
  (* E_PropCong *)
  - destruct H as [h1 [h2 h3]]. destruct H0 as [k1 [k2 k3]].
    split; apply E_Wff; auto.
  (* E_IsoConv *)
  - auto.
  (* E_CPiFst *)
  - destruct H as [h1 [h2 h3]].
    split; [apply (proj1 (proj2 (D2_inv_CPi _ _ _ _ h1))) | apply (proj1 (proj2 (D2_inv_CPi _ _ _ _ h2)))].
  (* E_Assn *)
  - pose proof (Ctx_binds_Co _ _ _ c0 b0) as K. inversion K; subst; auto.
  (* E_Refl *)
  - auto.
  (* E_Sym *)
  - destruct H as [h1 [h2 h3]]; auto.
  (* E_Trans *)
  - destruct H as [h1 [h2 h3]]; destruct H0 as [k1 [k2 k3]]; auto.
  (* E_Sub *)
  - auto.
  (* E_Beta *)
  - auto.
  (* E_PiCong *)
  - split; [assumption | split; [assumption | apply E_Star; D2_ctx]].
  (* E_AbsCong *)
  - split; [| split].
    + eapply (E_Abs L); auto. intros x Hx. destruct (H x Hx) as [h1 [h2 h3]]; exact h1.
    + eapply (E_Abs L); auto. intros x Hx. destruct (H x Hx) as [h1 [h2 h3]]; exact h2.
    + eapply (E_Pi L); auto. intros x Hx. destruct (H x Hx) as [h1 [h2 h3]]; exact h3.
  (* E_AppCong *)
  - destruct H as [h1 [h2 h3]]. destruct H0 as [k1 [k2 k3]].
    split; [eapply E_App; eauto | split].
    + eapply E_Conv.
      * eapply E_App; eauto.
      * eapply E_PiSnd; [apply E_Refl; exact h3 | apply E_Sym; eapply D2_adjust; eassumption].
      * eapply D2_open_Star; eauto.
    + eapply D2_open_Star; eauto.
  (* E_TAppCong *)
  - destruct H as [h1 [h2 h3]]. destruct H0 as [k1 [k2 k3]].
    split; [eapply E_TApp; eauto | split; [assumption | eapply D2_open_Star; eauto]].
  (* E_IAppCong *)
  - destruct H as [h1 [h2 h3]].
    split; [eapply E_IApp; eauto | split; [eapply E_IApp; eauto | eapply D2_open_Star; eauto]].
  (* E_PiFst *)
  - destruct H as [h1 [h2 h3]].
    split; [apply (proj1 (proj2 (D2_inv_Pi _ _ _ _ _ h1))) |
      split; [apply (proj1 (proj2 (D2_inv_Pi _ _ _ _ _ h2))) | exact h3]].
  (* E_PiSnd *)
  - destruct H as [h1 [h2 h3]]. destruct H0 as [k1 [k2 k3]].
    split; [eapply D2_open_Star; eauto | split; [| exact h3]].
    eapply D2_open_Star; [exact h2 |].
    eapply E_Conv; [exact k2 | |].
    + eapply E_Sub; [eapply D2_adjust; eapply E_PiFst; eassumption | apply RepTop].
    + apply (proj1 (proj2 (D2_inv_Pi _ _ _ _ _ h2))).
  (* E_CPiCong *)
  - split; [assumption | split; [assumption | apply E_Star; D2_ctx]].
  (* E_CAbsCong *)
  - split; [| split].
    + eapply (E_CAbs L); auto. intros c Hc. destruct (H c Hc) as [h1 [h2 h3]]; exact h1.
    + eapply (E_CAbs L); auto. intros c Hc. destruct (H c Hc) as [h1 [h2 h3]]; exact h2.
    + eapply (E_CPi L); auto. intros c Hc. destruct (H c Hc) as [h1 [h2 h3]]; exact h3.
  (* E_CAppCong *)
  - destruct H as [h1 [h2 h3]].
    split; [eapply E_CApp; eauto | split; [eapply E_CApp; eauto | eapply D2_open_co_Star; eauto]].
  (* E_CPiSnd *)
  - destruct H as [h1 [h2 h3]].
    split; [eapply D2_open_co_Star; [exact h1 | eassumption] |
      split; [eapply D2_open_co_Star; [exact h2 | eassumption] | exact h3]].
  (* E_Cast *)
  - destruct H0 as [_ K]. inversion K; subst; auto.
  (* E_EqConv *)
  - destruct H as [h1 [h2 h3]].
    split; [eapply E_Conv; eauto | split; [eapply E_Conv; eauto | assumption]].
  (* E_IsoSnd *)
  - destruct H as [K1 K2]. inversion K1; subst. inversion K2; subst.
    split; [assumption | split; [assumption | apply E_Star; D2_ctx]].
  (* E_PatCong *)
  - exfalso. eapply not_SatApp; eauto.
  (* E_LeftRel *)
  - repeat split; assumption.
  (* E_LeftIrrel *)
  - repeat split; assumption.
  (* E_Right *)
  - split; [assumption | split; [assumption |]].
    match goal with h : Typing _ (a_Pi _ _ _) _ |- _ =>
      apply (proj1 (proj2 (D2_inv_Pi _ _ _ _ _ h))) end.
  (* E_CLeft *)
  - repeat split; assumption.
  (* Ctx *)
  - exact I.
  - exact I.
  - exact I.
Qed.

(* ---------- regularity ---------- *)

Lemma Iso_regular : forall G D phi1 phi2, Iso G D phi1 phi2 -> PropWff G phi1 /\ PropWff G phi2.
Proof. pose proof D2_regular_mut as M. intros. destruct M as [M1 [M2 [M3 [M4 M5]]]]. eauto. Qed.

Lemma PropWff_inv : forall G a b A R, PropWff G (Eq a b A R) -> Typing G a A /\ Typing G b A /\ Typing G A a_Star.
Proof. intros G a b A R H. inversion H; subst. auto. Qed.

Lemma Typing_regular : forall G a A, Typing G a A -> Typing G A a_Star.
Proof. pose proof D2_regular_mut as M. intros. destruct M as [M1 [M2 [M3 [M4 M5]]]]. eauto. Qed.

Lemma DefEq_regular : forall G D a b A R, DefEq G D a b A R -> Typing G a A /\ Typing G b A /\ Typing G A a_Star.
Proof. pose proof D2_regular_mut as M. intros. destruct M as [M1 [M2 [M3 [M4 M5]]]]. eauto. Qed.

Lemma Typing_conv : forall G a A B, Typing G a A -> DefEq G (dom G) A B a_Star Rep -> Typing G a B.
Proof.
  intros G a A B H Hd. eapply E_Conv; [exact H | exact Hd |].
  apply (DefEq_regular _ _ _ _ _ _ Hd).
Qed.

Lemma DefEq_conv : forall G D a b A B R, DefEq G D a b A R -> DefEq G (dom G) A B a_Star Rep -> DefEq G D a b B R.
Proof.
  intros G D a b A B R H Hd. eapply E_EqConv; [exact H | exact Hd |].
  apply (DefEq_regular _ _ _ _ _ _ Hd).
Qed.

Lemma Typing_lc_type : forall G a A, Typing G a A -> lc_tm A.
Proof. intros. eapply Typing_lc. eapply Typing_regular. eassumption. Qed.

Lemma DefEq_lc : forall G D a b A R, DefEq G D a b A R -> lc_tm a /\ lc_tm b /\ lc_tm A.
Proof.
  intros G D a b A R H. destruct (DefEq_regular _ _ _ _ _ _ H) as [h1 [h2 h3]].
  split; [eapply Typing_lc; exact h1 | split; [eapply Typing_lc; exact h2 | eapply Typing_lc; exact h3]].
Qed.

(* DefEq at Star/Rep is an equivalence usable for conversion *)
Lemma DefEq_Rep_trans : forall G a b c, DefEq G (dom G) a b a_Star Rep -> DefEq G (dom G) b c a_Star Rep -> DefEq G (dom G) a c a_Star Rep.
Proof. intros. eapply E_Trans; eassumption. Qed.

(* inversions *)
Lemma inv_Star : forall G T, Typing G a_Star T -> DefEq G (dom G) a_Star T a_Star Rep.
Proof.
  intros G T H. remember a_Star as s eqn:Es.
  induction H; inversion Es; subst.
  - apply E_Refl. apply E_Star. assumption.
  - eapply E_Trans; [apply IHTyping1; reflexivity | assumption].
Qed.

Lemma inv_Var : forall G x T, Typing G (a_Var_f x) T -> exists A, binds x (Tm A) G /\ DefEq G (dom G) A T a_Star Rep.
Proof.
  intros G x T H. remember (a_Var_f x) as s eqn:Es.
  induction H; inversion Es; subst.
  - exists A. split; [assumption |]. apply E_Refl. eapply Ctx_binds_Tm; eassumption.
  - destruct (IHTyping1 eq_refl) as [A0 [h1 h2]].
    exists A0. split; [assumption | eapply E_Trans; eassumption].
Qed.

Lemma inv_Pi : forall G rho A B T, Typing G (a_Pi rho A B) T ->
  DefEq G (dom G) a_Star T a_Star Rep /\ Typing G A a_Star /\
  exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof. exact D2_inv_Pi. Qed.

Lemma inv_UAbs : forall G rho a T, Typing G (a_UAbs rho a) T ->
  exists A B L, DefEq G (dom G) (a_Pi rho A B) T a_Star Rep /\ Typing G A a_Star /\
    (forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    (forall x, x `notin` L -> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))).
Proof.
  intros G rho a T H. remember (a_UAbs rho a) as s eqn:Es.
  induction H; inversion Es; subst.
  - exists A, B, L. split; [| split; [assumption | split; assumption]].
    apply E_Refl. eapply Typing_regular. eapply (E_Abs L); eassumption.
  - destruct (IHTyping1 eq_refl) as [A0 [B0 [L [h1 [h2 [h3 h4]]]]]].
    exists A0, B0, L. split; [eapply E_Trans; eassumption | split; [assumption | split; assumption]].
Qed.

Lemma inv_App_Rel : forall G b a T, Typing G (a_App b (Rho Rel) a) T ->
  exists A B, Typing G b (a_Pi Rel A B) /\ Typing G a A /\ DefEq G (dom G) (open_tm_wrt_tm B a) T a_Star Rep.
Proof.
  intros G b a T H. remember (a_App b (Rho Rel) a) as s eqn:Es.
  induction H; inversion Es; subst.
  - exists A, B. split; [assumption | split; [assumption |]].
    apply E_Refl. eapply D2_open_Star; [eapply Typing_regular; eassumption | eassumption].
  - destruct (IHTyping1 eq_refl) as [A0 [B0 [h1 [h2 h3]]]].
    exists A0, B0. split; [assumption | split; [assumption | eapply E_Trans; eassumption]].
Qed.

Lemma inv_App_Role : forall G b R a T, Typing G (a_App b (Role R) a) T ->
  exists A B Rs, Typing G b (a_Pi Rel A B) /\ Typing G a A /\ RolePath b (R :: Rs) /\
    DefEq G (dom G) (open_tm_wrt_tm B a) T a_Star Rep.
Proof.
  intros G b R a T H. remember (a_App b (Role R) a) as s eqn:Es.
  induction H; inversion Es; subst.
  - exists A, B, Rs. split; [assumption | split; [assumption | split; [assumption |]]].
    apply E_Refl. eapply D2_open_Star; [eapply Typing_regular; eassumption | eassumption].
  - destruct (IHTyping1 eq_refl) as [A0 [B0 [Rs [h1 [h2 [h3 h4]]]]]].
    exists A0, B0, Rs. split; [assumption | split; [assumption | split; [assumption | eapply E_Trans; eassumption]]].
Qed.

Lemma inv_App_Irrel : forall G b c T, Typing G (a_App b (Rho Irrel) c) T ->
  c = a_Bullet /\ exists A B a, Typing G b (a_Pi Irrel A B) /\ Typing G a A /\ DefEq G (dom G) (open_tm_wrt_tm B a) T a_Star Rep.
Proof.
  intros G b c T H. remember (a_App b (Rho Irrel) c) as s eqn:Es.
  induction H; inversion Es; subst.
  - split; [reflexivity |]. exists A, B, a. split; [assumption | split; [assumption |]].
    apply E_Refl. eapply D2_open_Star; [eapply Typing_regular; eassumption | eassumption].
  - destruct (IHTyping1 eq_refl) as [Hc [A0 [B0 [a0 [h1 [h2 h3]]]]]].
    split; [assumption |].
    exists A0, B0, a0. split; [assumption | split; [assumption | eapply E_Trans; eassumption]].
Qed.

Lemma inv_CPi : forall G phi B T, Typing G (a_CPi phi B) T ->
  DefEq G (dom G) a_Star T a_Star Rep /\ PropWff G phi /\
  exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof. exact D2_inv_CPi. Qed.

Lemma inv_UCAbs : forall G a T, Typing G (a_UCAbs a) T ->
  exists phi B L, DefEq G (dom G) (a_CPi phi B) T a_Star Rep /\ PropWff G phi /\
    forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)).
Proof.
  intros G a T H. remember (a_UCAbs a) as s eqn:Es.
  induction H; inversion Es; subst.
  - destruct (IHTyping1 eq_refl) as [phi0 [B0 [L [h1 [h2 h3]]]]].
    exists phi0, B0, L. split; [eapply E_Trans; eassumption | split; assumption].
  - exists phi, B, L. split; [| split; assumption].
    apply E_Refl. eapply Typing_regular. eapply (E_CAbs L); eassumption.
Qed.

Lemma inv_CApp : forall G a1 g T, Typing G (a_CApp a1 g) T ->
  g = g_Triv /\ exists a b A R B1, Typing G a1 (a_CPi (Eq a b A R) B1) /\ DefEq G (dom G) a b A R /\
    DefEq G (dom G) (open_tm_wrt_co B1 g_Triv) T a_Star Rep.
Proof.
  intros G a1 g T H. remember (a_CApp a1 g) as s eqn:Es.
  induction H; inversion Es; subst.
  - destruct (IHTyping1 eq_refl) as [Hg [a0 [b0 [A0 [R0 [B0 [h1 [h2 h3]]]]]]]].
    split; [assumption |].
    exists a0, b0, A0, R0, B0. split; [assumption | split; [assumption | eapply E_Trans; eassumption]].
  - split; [reflexivity |]. exists a, b, A, R, B1. split; [assumption | split; [assumption |]].
    apply E_Refl. eapply D2_open_co_Star; [eapply Typing_regular; eassumption | eassumption].
Qed.

Lemma inv_Fam : forall G F T, Typing G (a_Fam F) T -> F = Fix /\ DefEq G (dom G) FixTy T a_Star Rep /\ Ctx G.
Proof.
  intros G F T H. remember (a_Fam F) as s eqn:Es.
  induction H; inversion Es; subst.
  - destruct (IHTyping1 eq_refl) as [h1 [h2 h3]].
    split; [assumption | split; [eapply E_Trans; eassumption | assumption]].
  - exfalso. match goal with Hb : binds _ (Cs _ _) toplevel |- _ =>
      apply binds_toplevel in Hb; destruct Hb as [_ Hb]; discriminate end.
  - match goal with Hb : binds _ (Ax _ _ _ _ _) toplevel |- _ =>
      apply binds_toplevel in Hb; destruct Hb as [HF Hb]; inversion Hb; subst end.
    split; [reflexivity | split; [| assumption]].
    apply E_Refl. apply D2_weaken_nil; assumption.
Qed.

(* ===== part E1 ===== *)
(* Part E1: lemmas about reduction_in_one / Beta needed for preservation *)

Lemma E1_Beta_fv : forall a b R, Beta a b R -> fv_tm_tm_tm b [<=] fv_tm_tm_tm a.
Proof.
  intros a b R H. apply Beta_inv in H.
  destruct H as [[rho [v [u [-> [-> _]]]]] | [[a' [-> [-> _]]] | [[c [d [-> [_ [_ ->]]]]] | [a0 [F [Apps5 [b1 [b2 [-> [-> _]]]]]]]]]].
  - pose proof (fv_open_upper v u). simpl. fsetdec.
  - pose proof (fv_open_co_upper a' g_Triv). simpl in *. fsetdec.
  - pose proof (fv_fixbody d). unfold fixterm. simpl. fsetdec.
  - simpl. fsetdec.
Qed.

Lemma reduction_fv : forall a a' R, reduction_in_one a a' R -> fv_tm_tm_tm a' [<=] fv_tm_tm_tm a.
Proof.
  intros a a' R H. induction H; simpl.
  - intros y Hy.
    destruct (atom_fresh (L \u singleton y)) as [x Hx].
    assert (HL : x `notin` L) by fsetdec.
    pose proof (fv_open_lower a' (a_Var_f x)).
    pose proof (H0 x HL).
    pose proof (fv_open_upper a (a_Var_f x)). simpl in *.
    assert (y <> x) by (intro; subst; fsetdec).
    fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - eapply E1_Beta_fv; eauto.
Qed.

Lemma E1_Fam_no_step : forall F b' R, ~ reduction_in_one (a_Fam F) b' R.
Proof.
  intros F b' R H. inversion H; subst.
  apply Beta_inv in H0.
  destruct H0 as [[rho [v [u [Heq _]]]] | [[a' [Heq _]] | [[c [d [Heq _]]] | [a0 [F' [Apps5 [b1 [b2 [Heq _]]]]]]]]];
    unfold fixterm in *; discriminate.
Qed.

Ltac E1_beta_shape :=
  match goal with Hb : Beta _ _ _ |- _ =>
    apply Beta_inv in Hb;
    destruct Hb as [[?rho [?v [?u [?Heq _]]]] | [[?a' [?Heq _]] | [[?c [?d [?Heq _]]] | [?a0 [?F' [?Apps5 [?b1 [?b2 [?Heq _]]]]]]]]];
    unfold fixterm in *; try discriminate
  end.

Ltac E1_left_IH IH :=
  match goal with Hs : reduction_in_one _ _ _ |- _ => apply IH in Hs; first [discriminate | exact Hs] end.

Lemma E1_RolePath_no_step : forall b Rs, RolePath b Rs -> forall b' R, reduction_in_one b b' R -> Rs = nil.
Proof.
  intros b Rs H. induction H; intros b' R Hr.
  - exfalso. eapply E1_Fam_no_step; eauto.
  - exfalso. eapply E1_Fam_no_step; eauto.
  - inversion Hr; subst.
    + E1_left_IH IHRolePath.
    + E1_beta_shape.
      inversion Heq; subst.
      match goal with Hp : RolePath (a_App _ _ _) _ |- _ => inversion Hp; subst end.
      match goal with Hp : RolePath (a_Fam _) _ |- _ => inversion Hp; subst end.
      * exfalso. eapply not_RolePath_Cs; eauto.
      * match goal with Hb : binds _ _ toplevel |- _ => apply binds_toplevel in Hb; destruct Hb as [_ Hs] end.
        inversion Hs; subst. reflexivity.
  - inversion Hr; subst.
    + E1_left_IH IHRolePath.
    + E1_beta_shape. inversion Heq; subst. inversion H0.
  - inversion Hr; subst.
    + E1_left_IH IHRolePath.
    + E1_beta_shape. inversion Heq; subst. inversion H.
  - inversion Hr; subst.
    + E1_left_IH IHRolePath.
    + E1_beta_shape. inversion Heq; subst. inversion H.
Qed.

Lemma RolePath_no_step : forall b R1 Rs, RolePath b (R1 :: Rs) -> forall b' R, ~ reduction_in_one b b' R.
Proof.
  intros b R1 Rs H b' R Hr. pose proof (E1_RolePath_no_step _ _ H _ _ Hr). discriminate.
Qed.

Lemma DefEq_Pi_inj : forall G D rho A1 B1 A2 B2 R,
  DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star R ->
  DefEq G D A1 A2 a_Star R /\ (forall a1 a2, DefEq G D a1 a2 A1 Nom -> DefEq G D (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star R).
Proof.
  intros. split.
  - eapply E_PiFst; eauto.
  - intros. eapply E_PiSnd; eauto.
Qed.

Lemma E1_open_irrel : forall v x u1 u2, x `notin` fv_tm_tm_tm v ->
  x `notin` fv_tm_tm_tm (open_tm_wrt_tm v (a_Var_f x)) ->
  open_tm_wrt_tm v u1 = open_tm_wrt_tm v u2.
Proof.
  intros v x u1 u2 H1 H2.
  rewrite (tm_subst_intro v u1 x H1). rewrite (tm_subst_intro v u2 x H1).
  rewrite !tm_subst_fresh; auto.
Qed.

Lemma E1_conv : forall G a A B, Typing G a A -> DefEq G (dom G) B A a_Star Rep -> Typing G a B.
Proof. intros. eapply Typing_conv; eauto. apply E_Sym. auto. Qed.

(* typing of the three kinds of Beta redex *)
Lemma Beta_typing : forall a b R, Beta a b R -> forall G A, Typing G a A -> Typing G b A.
Proof.
  intros a b R H G T HT. apply Beta_inv in H.
  destruct H as [[rho [v [u [-> [-> [Hlcu _]]]]]] | [[a' [-> [-> _]]] | [[c [d [-> [Hlcc [Hlcd ->]]]]] | [a0 [F [Apps5 [b1 [b2 [-> [-> _]]]]]]]]]].
  - destruct rho.
    + apply inv_App_Rel in HT. destruct HT as [A [B [Hb [Hu HBT]]]].
      apply inv_UAbs in Hb. destruct Hb as [A' [B' [L [HPi [HA' [Hbody _]]]]]].
      apply DefEq_Pi_inj in HPi. destruct HPi as [HAA HBB].
      assert (Hu' : Typing G u A') by (eapply E1_conv; eauto).
      destruct (atom_fresh (L \u fv_tm_tm_tm v \u fv_tm_tm_tm B')) as [x Hx].
      assert (Ht : Typing G (open_tm_wrt_tm v u) (open_tm_wrt_tm B' u)).
      { eapply Typing_open_subst; eauto. }
      eapply Typing_conv; [exact Ht|].
      eapply DefEq_Rep_trans; [|exact HBT].
      apply HBB. apply E_Refl. auto.
    + apply inv_App_Irrel in HT. destruct HT as [Hbul [A [B [a [Hb [Ha HBT]]]]]]. subst u.
      apply inv_UAbs in Hb. destruct Hb as [A' [B' [L [HPi [HA' [Hbody Hrho]]]]]].
      apply DefEq_Pi_inj in HPi. destruct HPi as [HAA HBB].
      assert (Ha' : Typing G a A') by (eapply E1_conv; eauto).
      destruct (atom_fresh (L \u fv_tm_tm_tm v \u fv_tm_tm_tm B')) as [x Hx].
      assert (Ht : Typing G (open_tm_wrt_tm v a) (open_tm_wrt_tm B' a)).
      { eapply Typing_open_subst; eauto. }
      assert (Hx2 : x `notin` fv_tm_tm_tm (open_tm_wrt_tm v (a_Var_f x))).
      { assert (HR : RhoCheck Irrel x (open_tm_wrt_tm v (a_Var_f x))) by (apply Hrho; fsetdec).
        inversion HR; subst; auto. }
      rewrite (E1_open_irrel v x a_Bullet a); [| fsetdec | exact Hx2].
      eapply Typing_conv; [exact Ht|].
      eapply DefEq_Rep_trans; [|exact HBT].
      apply HBB. apply E_Refl. auto.
  - apply inv_CApp in HT. destruct HT as [_ [p [q [A0 [R0 [B1 [Hb [Hpq HBT]]]]]]]].
    apply inv_UCAbs in Hb. destruct Hb as [phi [B [L [HCPi [Hphi Hbody]]]]].
    destruct phi as [p' q' A' R'].
    assert (HIso : Iso G (dom G) (Eq p q A0 R0) (Eq p' q' A' R')).
    { eapply E_CPiFst. apply E_Sym. exact HCPi. }
    assert (Hpq' : DefEq G (dom G) p' q' A' R') by (eapply E_Cast; [exact Hpq | exact HIso]).
    destruct (atom_fresh L) as [c Hc].
    assert (Ht : Typing G (open_tm_wrt_co a' g_Triv) (open_tm_wrt_co B g_Triv)).
    { eapply Typing_open_cosubst; eauto. }
    eapply Typing_conv; [exact Ht|].
    eapply DefEq_Rep_trans; [|exact HBT].
    eapply E_CPiSnd; eauto.
  - unfold fixterm in HT.
    apply inv_App_Role in HT. destruct HT as [A [B [Rs [Hb0 [Hd [_ HBT]]]]]].
    apply inv_App_Irrel in Hb0. destruct Hb0 as [-> [A0 [B0 [t [HF [Ht HB0]]]]]].
    pose proof HF as HF'.
    apply inv_Fam in HF'. destruct HF' as [_ [HFix _]].
    rewrite FixTy_eq in HFix.
    apply DefEq_Pi_inj in HFix. destruct HFix as [HSA0 HFB].
    assert (Ht' : Typing G t a_Star) by (eapply E1_conv; [exact Ht | exact HSA0]).
    assert (Hlct : lc_tm t) by (eapply Typing_lc; eauto).
    assert (HFt : DefEq G (dom G) (a_Pi Rel (a_Pi Rel t t) t) (open_tm_wrt_tm B0 t) a_Star Rep).
    { rewrite <- (FixTyBody_open t Hlct). apply HFB. apply E_Refl. auto. }
    assert (HE1 : DefEq G (dom G) (a_Pi Rel (a_Pi Rel t t) t) (a_Pi Rel A B) a_Star Rep).
    { eapply DefEq_Rep_trans; [exact HFt|exact HB0]. }
    pose proof HE1 as HE2. apply DefEq_Pi_inj in HE2. destruct HE2 as [HAt HBt].
    assert (Hopen : forall u, open_tm_wrt_tm t u = t).
    { intros. unfold open_tm_wrt_tm. apply lc_open_tm_tm; auto. }
    assert (Hd' : Typing G d (a_Pi Rel t t)) by (eapply E1_conv; eauto).
    assert (Hhead : Typing G (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (a_Pi Rel (a_Pi Rel t t) t)).
    { eapply E1_conv; [eapply E_IApp; eauto|]. exact HFt. }
    assert (Hinner : Typing G (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) d) t).
    { rewrite <- (Hopen d). eapply E_App; eauto. }
    assert (Hfb : Typing G (fixbody d) t).
    { unfold fixbody. rewrite <- (Hopen (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) d)).
      eapply E_App; eauto. }
    eapply Typing_conv; [exact Hfb|].
    eapply DefEq_Rep_trans; [|exact HBT].
    rewrite <- (Hopen d) at 1. apply HBt. apply E_Refl. auto.
  - exfalso. eapply Typing_not_Pattern; eauto.
Qed.

(* ===== part E2 ===== *)
(* Part E2: preservation theorem *)

Theorem reduction_preservation : forall a a' R, reduction_in_one a a' R -> forall G A D,
      Typing G a A -> Typing G a' A /\ DefEq G D a a' A R.
Proof.
  intros a a' R H.
  induction H; intros G T D HT.
  - (* E_AbsTerm *)
    destruct (inv_UAbs _ _ _ _ HT) as [A0 [B0 [L' [HE [HA0 [Hb Hrho]]]]]].
    assert (Hx : forall x, x `notin` (L \u L') ->
              Typing (x ~ Tm A0 ++ G) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))
              /\ DefEq (x ~ Tm A0 ++ G) D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))
                   (open_tm_wrt_tm B0 (a_Var_f x)) R).
    { intros x Hx. apply H0; auto. }
    assert (Hrho' : forall x, x `notin` (L \u L') -> RhoCheck Irrel x (open_tm_wrt_tm a' (a_Var_f x))).
    { intros x Hx0. constructor.
      assert (Hr : RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))) by (apply Hrho; auto).
      inversion Hr as [|? ? Hnin]; subst.
      intro Hin. apply Hnin. apply (reduction_fv _ _ _ (H x ltac:(auto))). exact Hin. }
    split.
    + apply Typing_conv with (A := a_Pi Irrel A0 B0); auto.
      apply E_Abs with (L := L \u L'); auto.
      intros x Hx'. apply (proj1 (Hx x Hx')).
    + apply DefEq_conv with (A := a_Pi Irrel A0 B0); auto.
      apply E_AbsCong with (L := L \u L'); auto.
      intros x Hx'. apply (proj2 (Hx x Hx')).
  - (* E_AppLeft *)
    destruct nu as [R1 | [|]].
    + destruct (inv_App_Role _ _ _ _ _ HT) as [A0 [B0 [Rs [_ [_ [HRP _]]]]]].
      exfalso. eapply RolePath_no_step; eauto.
    + destruct (inv_App_Rel _ _ _ _ HT) as [A0 [B0 [Ha [Hb HE]]]].
      destruct (IHreduction_in_one _ _ D Ha) as [Ha' HD].
      split.
      * apply Typing_conv with (A := open_tm_wrt_tm B0 b); auto.
        apply E_App with (A := A0); auto.
      * apply DefEq_conv with (A := open_tm_wrt_tm B0 b); auto.
        apply E_AppCong with (A := A0); auto.
        apply E_Refl; auto.
    + destruct (inv_App_Irrel _ _ _ _ HT) as [Hbul [A0 [B0 [a0 [Ha [Ha0 HE]]]]]].
      subst b.
      destruct (IHreduction_in_one _ _ D Ha) as [Ha' HD].
      split.
      * apply Typing_conv with (A := open_tm_wrt_tm B0 a0); auto.
        apply E_IApp with (A := A0); auto.
      * apply DefEq_conv with (A := open_tm_wrt_tm B0 a0); auto.
        apply E_IAppCong with (A := A0); auto.
  - (* E_CAppLeft *)
    destruct (inv_CApp _ _ _ _ HT) as [_ [a0 [b0 [A0 [R0 [B1 [Ha [Hab HE]]]]]]]].
    destruct (IHreduction_in_one _ _ D Ha) as [Ha' HD].
    split.
    + apply Typing_conv with (A := open_tm_wrt_co B1 g_Triv); auto.
      eapply E_CApp; eauto.
    + apply DefEq_conv with (A := open_tm_wrt_co B1 g_Triv); auto.
      eapply E_CAppCong; eauto.
  - (* E_Pattern *)
    exfalso. eapply Typing_not_Pattern; eauto.
  - (* E_Prim *)
    assert (Hb : Typing G b T) by (eapply Beta_typing; eauto).
    split; auto.
    apply E_Beta; auto.
Qed.

(* ===== part F ===== *)
(* Part F: consistency of DefEq under Good contexts *)

Lemma F_dom_ctx_nom : forall G x, x `notin` dom G -> x `notin` dom (ctx_nom G).
Proof.
  induction G as [|[y s] G IH]; intros x H; simpl in *.
  - auto.
  - destruct s; simpl; auto.
Qed.

Lemma Good_Tm : forall G D x A, Good G D -> x `notin` dom G -> Good (x ~ Tm A ++ G) D.
Proof.
  intros G D x A HG Hx c1 A0 B1 T1 R Hb Hin.
  rewrite ctx_nom_Tm.
  apply binds_cons_1 in Hb. destruct Hb as [[_ Heq] | Hb]; [discriminate|].
  destruct (HG c1 A0 B1 T1 R Hb Hin) as [C [H1 H2]].
  assert (Hu : uniq (x ~ Nom ++ ctx_nom G)).
  { apply uniq_push; [eapply Par_uniq; eauto | apply F_dom_ctx_nom; auto]. }
  exists C; split.
  - apply (Par_weaken nil (x ~ Nom) (ctx_nom G)); simpl; auto.
  - apply (Par_weaken nil (x ~ Nom) (ctx_nom G)); simpl; auto.
Qed.

Lemma Good_Co : forall G D c phi, Good G D -> c `notin` D -> Good (c ~ Co phi ++ G) D.
Proof.
  intros G D c phi HG Hc c1 A0 B1 T1 R Hb Hin.
  rewrite ctx_nom_Co.
  apply binds_cons_1 in Hb. destruct Hb as [[Heq _] | Hb].
  - subst. contradiction.
  - eapply HG; eauto.
Qed.

Lemma F_DefEq_roleing : forall G D a b A R, DefEq G D a b A R ->
  forall R', roleing (ctx_nom G) a R' /\ roleing (ctx_nom G) b R'.
Proof.
  intros G D a b A R H R'. destruct (DefEq_regular _ _ _ _ _ _ H) as [H1 [H2 _]].
  split; eapply Typing_roleing; eauto.
Qed.

Lemma F_Beta_Par : forall G a1 a2 B R, Typing G a1 B -> Beta a1 a2 R -> Par (ctx_nom G) a1 a2 R.
Proof.
  intros G a1 a2 B R HT HB.
  pose proof (Typing_roleing _ _ _ HT R) as Hr.
  destruct (Beta_inv _ _ _ HB) as [H|[H|[H|H]]].
  - destruct H as [rho [v [u [-> [-> [Hu _]]]]]].
    inversion Hr; subst.
    apply Par_Beta; apply Par_Refl; auto.
  - destruct H as [a' [-> [-> _]]].
    inversion Hr; subst.
    apply Par_CBeta; apply Par_Refl; auto.
  - destruct H as [c [d [-> [Hc [Hd ->]]]]].
    destruct (roleing_fixterm_inv _ _ _ _ Hr) as [H1 H2].
    apply (Par_Fix_intro _ c c d d); auto; apply Par_Refl; auto.
  - destruct H as [a0 [F [Apps5 [b1 [b2 [-> _]]]]]].
    exfalso; eapply Typing_not_Pattern; eauto.
Qed.

Definition F_iso_motive (G : context) (D : available_props) (phi1 phi2 : constraint) : Prop :=
  Good G D ->
  match phi1, phi2 with
  | Eq a b A R, Eq a' b' A' R' =>
    R = R' /\ joins (ctx_nom G) a a' R /\ joins (ctx_nom G) b b' R /\ joins (ctx_nom G) A A' Rep
  end.

Lemma F_consist_mut :
  (forall G a A (H : Typing G a A), True) /\
  (forall G phi (H : PropWff G phi), True) /\
  (forall G D phi1 phi2 (H : Iso G D phi1 phi2), F_iso_motive G D phi1 phi2) /\
  (forall G D a b A R (H : DefEq G D a b A R), Good G D -> joins (ctx_nom G) a b R) /\
  (forall G (H : Ctx G), True).
Proof.
  apply (Typing_mutind
           (fun G a A _ => True)
           (fun G phi _ => True)
           (fun G D phi1 phi2 _ => F_iso_motive G D phi1 phi2)
           (fun G D a b A R _ => Good G D -> joins (ctx_nom G) a b R)
           (fun G _ => True));
  unfold F_iso_motive; try solve [intros; exact I].
  (* E_PropCong *)
  - intros G D A1 B1 A R A2 B2 d IH1 d0 IH2 HG.
    destruct (DefEq_regular _ _ _ _ _ _ d) as [_ [_ HA]].
    repeat split; auto. apply joins_refl. eapply Typing_lc; eauto.
  (* E_IsoConv *)
  - intros G D A1 A2 A R B R0 d IH p _ p0 _ HG.
    destruct (PropWff_inv _ _ _ _ _ p) as [Ha1 [Ha2 _]].
    repeat split.
    + apply joins_refl. eapply Typing_lc; eauto.
    + apply joins_refl. eapply Typing_lc; eauto.
    + eapply joins_mono; [apply IH; auto | apply RepTop].
  (* E_CPiFst *)
  - intros G D a1 a2 A R1 b1 b2 B R2 B1 B2 R' d IH HG.
    destruct (joins_CPi_inv _ _ _ _ _ _ _ _ _ _ _ _ (IH HG)) as [? [? [? [? _]]]].
    auto.
  (* E_Assn *)
  - intros G D a b A R c _ _ Hb Hin HG.
    destruct (HG _ _ _ _ _ Hb Hin) as [C [H1 H2]].
    eapply joins_Par_Par; eauto.
  (* E_Refl *)
  - intros G D a A R HT _ _. apply joins_refl. eapply Typing_lc; eauto.
  (* E_Sym *)
  - intros G D a b A R d IH HG. apply joins_sym; auto.
  (* E_Trans *)
  - intros G D a b A R a1 d IH1 d0 IH2 HG. eapply joins_trans; eauto.
  (* E_Sub *)
  - intros G D a b A R2 R1 d IH s HG. eapply joins_mono; eauto.
  (* E_Beta *)
  - intros G D a1 a2 B R HT _ _ _ HB HG. apply joins_Par. eapply F_Beta_Par; eauto.
  (* E_PiCong *)
  - intros L G D rho A1 B1 A2 B2 R' d IH d0 IH0 HA1 _ HP1 _ HP2 _ HG.
    destruct (inv_Pi _ _ _ _ _ HP1) as [_ [HTA1 [L1 HB1]]].
    destruct (inv_Pi _ _ _ _ _ HP2) as [_ [HTA2 [L2 HB2]]].
    apply (joins_Pi (L \u L1 \u L2 \u dom G)).
    + eapply Typing_roleing; eauto.
    + eapply Typing_roleing; eauto.
    + intros x Hx. rewrite <- (ctx_nom_Tm x A1 G). eapply Typing_roleing. apply HB1. auto.
    + intros x Hx. rewrite <- (ctx_nom_Tm x A2 G). eapply Typing_roleing. apply HB2. auto.
    + apply IH; auto.
    + intros x Hx. rewrite <- (ctx_nom_Tm x A1 G). apply IH0; auto. apply Good_Tm; auto.
  (* E_AbsCong *)
  - intros L G D rho b1 b2 A1 B R' d IH _ _ _ _ HG.
    apply (joins_UAbs (L \u dom G)). intros x Hx.
    rewrite <- (ctx_nom_Tm x A1 G). apply IH; auto. apply Good_Tm; auto.
  (* E_AppCong *)
  - intros G D a1 a2 b1 b2 B R' A d IH d0 IH0 HG.
    destruct (F_DefEq_roleing _ _ _ _ _ _ d R') as [r1 r2].
    destruct (F_DefEq_roleing _ _ _ _ _ _ d0 Nom) as [r3 r4].
    apply joins_App; simpl; auto.
  (* E_TAppCong *)
  - intros G D a1 R a2 b1 b2 B R' A Rs d IH d0 IH0 _ _ _ _ HG.
    destruct (F_DefEq_roleing _ _ _ _ _ _ d R') as [r1 r2].
    destruct (F_DefEq_roleing _ _ _ _ _ _ d0 (param R R')) as [r3 r4].
    apply joins_App; [exact r1 | exact r2 | exact r3 | exact r4 | apply IH; auto | exact (IH0 HG)].
  (* E_IAppCong *)
  - intros G D a1 b1 B a R A d IH _ _ HG.
    destruct (F_DefEq_roleing _ _ _ _ _ _ d R) as [r1 r2].
    assert (Hu : uniq (ctx_nom G)) by (apply ctx_nom_uniq; apply Ctx_uniq; eapply DefEq_Ctx; eauto).
    apply joins_App; auto.
    + apply role_a_Bullet; auto.
    + apply role_a_Bullet; auto.
    + apply joins_refl. constructor.
  (* E_PiFst *)
  - intros G D A1 A2 R' rho B1 B2 d IH HG.
    destruct (joins_Pi_inv _ _ _ _ _ _ _ _ (IH HG)) as [_ [H _]]; auto.
  (* E_PiSnd *)
  - intros G D B1 a1 B2 a2 R rho A1 A2 d IH d0 IH0 HG.
    destruct (joins_Pi_inv _ _ _ _ _ _ _ _ (IH HG)) as [_ [_ [L HL]]].
    destruct (DefEq_regular _ _ _ _ _ _ d) as [HP1 [HP2 _]].
    destruct (inv_Pi _ _ _ _ _ HP1) as [_ [_ [L1 HB1]]].
    destruct (inv_Pi _ _ _ _ _ HP2) as [_ [_ [L2 HB2]]].
    destruct (DefEq_regular _ _ _ _ _ _ d0) as [Ha1 [Ha2 _]].
    apply (joins_open (L \u L1 \u L2)).
    + intros x Hx. rewrite <- (ctx_nom_Tm x A1 G). eapply Typing_roleing. apply HB1. auto.
    + intros x Hx. rewrite <- (ctx_nom_Tm x A2 G). eapply Typing_roleing. apply HB2. auto.
    + eapply Typing_roleing; eauto.
    + eapply Typing_roleing; eauto.
    + intros x Hx. apply HL. auto.
    + apply IH0; auto.
  (* E_CPiCong *)
  - intros L G D a1 b1 A1 R A a2 b2 A2 B R' iso IHi d IH p _ HT1 _ HT2 _ HG.
    destruct (IHi HG) as [_ [Ja [Jb JA]]].
    destruct (inv_CPi _ _ _ _ HT1) as [_ [Hp1 [L1 HB1]]].
    destruct (inv_CPi _ _ _ _ HT2) as [_ [Hp2 [L2 HB2]]].
    destruct (PropWff_inv _ _ _ _ _ Hp1) as [Ta1 [Tb1 TA1]].
    destruct (PropWff_inv _ _ _ _ _ Hp2) as [Ta2 [Tb2 TA2]].
    apply (joins_CPi (L \u L1 \u L2 \u D)); try (eapply Typing_roleing; eauto; fail); auto.
    + intros c Hc. rewrite <- (ctx_nom_Co c (Eq a1 b1 A1 R) G). eapply Typing_roleing. apply HB1. auto.
    + intros c Hc. rewrite <- (ctx_nom_Co c (Eq a2 b2 A2 R) G). eapply Typing_roleing. apply HB2. auto.
    + intros c Hc. rewrite <- (ctx_nom_Co c (Eq a1 b1 A1 R) G). apply IH; auto. apply Good_Co; auto.
  (* E_CAbsCong *)
  - intros L G D a b phi1 B R d IH _ _ HG.
    apply (joins_UCAbs (L \u D)). intros c Hc.
    rewrite <- (ctx_nom_Co c phi1 G). apply IH; auto. apply Good_Co; auto.
  (* E_CAppCong *)
  - intros G D a1 b1 B R' a b A R d IH _ _ HG. apply joins_CApp; auto.
  (* E_CPiSnd *)
  - intros G D B1 B2 R0 a1 a2 A R a1' a2' A' R' d IH _ _ _ _ HG.
    destruct (joins_CPi_inv _ _ _ _ _ _ _ _ _ _ _ _ (IH HG)) as [_ [_ [_ [_ [L HL]]]]].
    eapply joins_open_co_triv; eauto.
  (* E_Cast *)
  - intros G D a' b' A' R' a b A R d IH iso IHi HG.
    destruct (IHi HG) as [<- [J1 [J2 _]]].
    eapply joins_trans; [apply joins_sym; exact J1|].
    eapply joins_trans; [apply IH; exact HG| exact J2].
  (* E_EqConv *)
  - intros G D a b B R A d IH _ _ _ _ HG. auto.
  (* E_IsoSnd *)
  - intros G D A A' a b R1 a' b' iso IHi HG.
    destruct (IHi HG) as [_ [_ [_ J]]]; auto.
  (* E_PatCong *)
  - intros. exfalso.
    match goal with H : SatApp _ _ |- _ => exact (not_SatApp _ _ H) end.
  (* E_LeftRel *)
  - intros G D a a' A B R' R1 b F b' C1 C2 _ _ _ _ _ _ _ _ d IH _ _ HG.
    destruct (joins_CasePath_App_inv _ _ _ _ _ _ _ _ _ C1 C2 (IH HG)) as [J _]; exact J.
  (* E_LeftIrrel *)
  - intros G D a a' A B R' F b b' C1 C2 _ _ _ _ _ _ _ _ d IH _ _ HG.
    destruct (joins_CasePath_App_inv _ _ _ _ _ _ _ _ _ C1 C2 (IH HG)) as [J _]; exact J.
  (* E_Right *)
  - intros G D b b' A R1 R2 a F a' B C1 C2 _ _ _ _ _ _ _ _ d IH _ _ HG.
    destruct (joins_CasePath_App_inv _ _ _ _ _ _ _ _ _ C1 C2 (IH HG)) as [_ J]; exact J.
  (* E_CLeft *)
  - intros G D a a' a1 a2 A R1 B R' F C1 C2 _ _ _ _ _ _ d IH HG.
    exact (joins_CasePath_CApp_inv _ _ _ _ _ _ C1 C2 (IH HG)).
Qed.

Lemma Iso_consist : forall G D a b A R a' b' A' R', Iso G D (Eq a b A R) (Eq a' b' A' R') -> Good G D ->
  R = R' /\ joins (ctx_nom G) a a' R /\ joins (ctx_nom G) b b' R /\ joins (ctx_nom G) A A' Rep.
Proof.
  intros G D a b A R a' b' A' R' H HG.
  exact (proj1 (proj2 (proj2 F_consist_mut)) _ _ _ _ H HG).
Qed.

Lemma DefEq_consist : forall G D a b A R, DefEq G D a b A R -> Good G D -> joins (ctx_nom G) a b R.
Proof.
  intros G D a b A R H HG.
  exact (proj1 (proj2 (proj2 (proj2 F_consist_mut))) _ _ _ _ _ _ H HG).
Qed.

(* ===== part G1 ===== *)
(* Part G1: Value and reduction_in_one lemmas for progress *)

(* ---------------- helpers ---------------- *)

Lemma G1_ValuePath_lc : forall a F, ValuePath a F -> lc_tm a.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto; try constructor.
Qed.

Lemma G1_subst_same_mut : forall x,
  (forall phi, tm_subst_tm_constraint (a_Var_f x) x phi = phi) /\
  (forall a, tm_subst_tm_tm (a_Var_f x) x a = a) /\
  (forall b, tm_subst_tm_brs (a_Var_f x) x b = b) /\
  (forall g, tm_subst_tm_co (a_Var_f x) x g = g).
Proof.
  intro x. apply tm_mutind; intros; simpl; try congruence.
  destruct (eq_var x0 x); subst; auto.
Qed.

Lemma G1_subst_same : forall a x, tm_subst_tm_tm (a_Var_f x) x a = a.
Proof. intros a x. apply (G1_subst_same_mut x). Qed.

Lemma G1_ValuePath_subst : forall a F u x, ValuePath a F -> lc_tm u ->
  ValuePath (tm_subst_tm_tm u x a) F.
Proof.
  induction 1; intros; simpl.
  - eapply ValuePath_AbsConst; eauto.
  - eapply ValuePath_Const; eauto.
  - constructor; auto. apply tm_subst_lc; auto.
  - constructor; auto.
Qed.

Lemma G1_subst_Fam : forall b F u x, ValuePath b F -> tm_subst_tm_tm u x b = a_Fam Fix -> b = a_Fam Fix.
Proof. intros b F u x H; destruct H; simpl; intros; congruence. Qed.

Lemma G1_subst_fixhead : forall a F u x c0, ValuePath a F ->
  tm_subst_tm_tm u x a = a_App (a_Fam Fix) (Rho Irrel) c0 ->
  exists c', a = a_App (a_Fam Fix) (Rho Irrel) c' /\ lc_tm c'.
Proof.
  intros a F u x c0 H; destruct H; simpl; intros Heq; try discriminate.
  inversion Heq; subst.
  match goal with H : tm_subst_tm_tm _ _ ?a = a_Fam Fix |- _ =>
    rewrite (G1_subst_Fam _ _ _ _ ltac:(eassumption) H) end.
  eauto.
Qed.

Lemma G1_subtm_subst : forall a F u x, ValuePath a F -> lc_tm u ->
  subtm_pattern_agree (tm_subst_tm_tm u x a) FixPat -> subtm_pattern_agree a FixPat.
Proof.
  induction 1; intros Hu Hs; simpl in Hs.
  - exact Hs.
  - exact Hs.
  - apply subtm_pattern_agree_Fix_inv in Hs as
      [ [c0 [d [Heq [Hc Hd]]]] | [ [b0 [nu0 [c1 [Heq [Hc Hsb]]]]] | [b0 [Heq _]] ] ].
    + unfold fixterm in Heq. inversion Heq; subst.
      match goal with H2 : tm_subst_tm_tm _ _ a = _ |- _ =>
        destruct (G1_subst_fixhead _ _ _ _ _ H0 H2) as [c' [-> Hc']] end.
      apply subtm_pattern_agree_Base. apply tm_pattern_agree_Fix.
      exists c', b'. unfold fixterm. auto.
    + inversion Heq; subst. apply subtm_pattern_agree_App; auto.
    + discriminate.
  - apply subtm_pattern_agree_Fix_inv in Hs as
      [ [c0 [d [Heq _]]] | [ [b0 [nu0 [c1 [Heq _]]]] | [b0 [Heq Hsb]] ] ].
    + unfold fixterm in Heq. discriminate.
    + discriminate.
    + inversion Heq; subst. apply subtm_pattern_agree_CAppp; auto.
Qed.

Lemma G1_Value_notsubtm : forall R b F, Value R b -> ValuePath b F -> ~ subtm_pattern_agree b FixPat.
Proof.
  intros R b F Hv Hp. inversion Hv; subst; try solve [inversion Hp].
  match goal with H : CasePath _ _ _ |- _ => apply CasePath_inv in H; tauto end.
Qed.

Lemma G1_fixterm_dec : forall t, (exists c d, t = fixterm c d) \/ ~ (exists c d, t = fixterm c d).
Proof.
  intro t. unfold fixterm.
  destruct t; try (right; intros [? [? ?]]; discriminate).
  match goal with |- (exists _ _, a_App ?t1 ?nu ?t2 = _) \/ _ =>
    destruct nu as [[ | ] | [ | ]]; try (right; intros [? [? ?]]; discriminate);
    destruct t1; try (right; intros [? [? ?]]; discriminate) end.
  match goal with |- (exists _ _, a_App (a_App ?t1 ?nu ?t3) _ ?t2 = _) \/ _ =>
    destruct nu as [[ | ] | [ | ]]; try (right; intros [? [? ?]]; discriminate);
    destruct t1; try (right; intros [? [? ?]]; discriminate) end.
  match goal with |- (exists _ _, a_App (a_App (a_Fam ?F) _ ?t3) _ ?t2 = _) \/ _ =>
    destruct (eq_var F Fix); [subst; left; eauto | right; intros [? [? ?]]; congruence] end.
Qed.

(* ---------------- main lemmas ---------------- *)

Lemma Value_lc : forall R a, Value R a -> lc_tm a.
Proof.
  induction 1; try solve [auto | constructor].
  - apply lc_a_UAbs. pick fresh x for L. intro y.
    apply (lc_tm_body_all a x (H0 x Fr)).
  - apply CasePath_inv in H as [_ [Hp _]]. eapply G1_ValuePath_lc; eauto.
Qed.

Lemma reduction_lc : forall a a' R, reduction_in_one a a' R -> lc_tm a /\ lc_tm a'.
Proof.
  induction 1.
  - pick fresh x for L. destruct (H0 x Fr) as [h1 h2].
    split; apply lc_a_UAbs; intro y; eapply lc_tm_body_all; eauto.
  - destruct IHreduction_in_one. split; constructor; auto.
  - destruct IHreduction_in_one. split; constructor; auto; constructor.
  - destruct IHreduction_in_one. split; constructor; auto.
  - apply Beta_inv in H as
      [ [rho [v [u [-> [-> [Hu Hv]]]]]] | [ [a0 [-> [-> Hl]]] |
        [ [c [d [-> [Hc [Hd ->]]]]] | [a0 [F [Apps5 [b1 [b2 [-> [-> [H1 [H2 H3]]]]]]]]] ] ] ].
    + pose proof (Value_lc _ _ Hv) as Hl. split.
      * constructor; auto.
      * inversion Hl; subst. apply lc_tm_open with (L := empty); auto.
    + split.
      * constructor; auto; try constructor.
      * inversion Hl; subst. apply lc_tm_open_co_triv with (L := empty); auto.
    + split; [apply lc_fixterm | apply lc_fixbody]; auto.
    + split; auto. constructor; auto. eapply Value_lc; eauto.
Qed.

Lemma Value_subst_var : forall R a x y, Value R a -> Value R (tm_subst_tm_tm (a_Var_f y) x a).
Proof.
  intros R a x y H. assert (Hy : lc_tm (a_Var_f y)) by constructor.
  induction H; simpl.
  - constructor.
  - pose proof (tm_subst_lc _ (a_Var_f y) x H0 Hy) as h. simpl in h.
    constructor; auto. apply tm_subst_lc; auto.
  - pose proof (tm_subst_lc _ (a_Var_f y) x H0 Hy) as h. simpl in h.
    inversion h; subst. constructor; auto.
  - pose proof (tm_subst_lc _ (a_Var_f y) x H0 Hy) as h. simpl in h.
    constructor; auto. apply tm_subst_lc; auto.
  - pose proof (tm_subst_lc _ (a_Var_f y) x H Hy) as h. simpl in h.
    constructor; auto.
  - apply Value_UAbsIrrel with (L := L \u {{x}}). intros z Hz.
    assert (z <> x) by (intro; subst; fsetdec).
    rewrite <- tm_subst_open_var; auto.
  - pose proof (tm_subst_lc _ (a_Var_f y) x H0 Hy) as h. simpl in h.
    inversion h; subst. constructor; auto.
  - pose proof (tm_subst_lc _ (a_Var_f y) x H Hy) as h. simpl in h.
    constructor; auto.
  - apply CasePath_inv in H as [-> [Hp Hn]].
    apply Value_Path with (F := Fix). apply CasePath_intro.
    + apply G1_ValuePath_subst; auto.
    + intro Hs. apply Hn. eapply G1_subtm_subst; eauto.
Qed.

Lemma Value_rename : forall R a x0 x, x0 `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm a ->
  Value R (open_tm_wrt_tm a (a_Var_f x0)) -> Value R (open_tm_wrt_tm a (a_Var_f x)).
Proof.
  intros R a x0 x H0 H1 Hv.
  rewrite (tm_subst_intro a (a_Var_f x) x0 H0).
  apply Value_subst_var; auto.
Qed.

Lemma reduction_subst_var : forall a a' R x y, reduction_in_one a a' R ->
  reduction_in_one (tm_subst_tm_tm (a_Var_f y) x a) (tm_subst_tm_tm (a_Var_f y) x a') R.
Proof.
  intros a a' R x y H. assert (Hy : lc_tm (a_Var_f y)) by constructor.
  induction H; simpl.
  - apply E_AbsTerm with (L := L \u {{x}}). intros z Hz.
    assert (z <> x) by (intro; subst; fsetdec).
    specialize (H0 z ltac:(fsetdec)).
    rewrite !tm_subst_open_var in H0; auto.
  - apply E_AppLeft; auto. apply tm_subst_lc; auto.
  - apply E_CAppLeft; auto.
  - apply E_Pattern; auto using tm_subst_lc.
  - apply Beta_inv in H as
      [ [rho [v [u [-> [-> [Hu Hv]]]]]] | [ [a0 [-> [-> Hl]]] |
        [ [c [d [-> [Hc [Hd ->]]]]] | [a0 [F [Apps5 [b1 [b2 [-> [-> [H1 [H2 H3]]]]]]]]] ] ] ].
    + simpl. rewrite tm_subst_open; auto. apply E_Prim. apply Beta_AppAbs.
      * apply tm_subst_lc; auto.
      * apply (Value_subst_var _ _ x y) in Hv. simpl in Hv. exact Hv.
    + simpl. rewrite tm_subst_open_co; auto. apply E_Prim. apply Beta_CAppCAbs.
      apply (tm_subst_lc _ (a_Var_f y) x) in Hl; auto.
    + rewrite subst_fixterm, subst_fixbody. apply E_Prim.
      apply Beta_Fix_intro; apply tm_subst_lc; auto.
    + simpl. apply E_Prim. apply Beta_PatternFalse; auto using tm_subst_lc.
      * apply Value_subst_var; auto.
      * apply not_AppsPath.
Qed.

Lemma reduction_rename_body : forall a b R x0, reduction_in_one (open_tm_wrt_tm a (a_Var_f x0)) b R ->
  x0 `notin` fv_tm_tm_tm a ->
  exists a', b = open_tm_wrt_tm a' (a_Var_f x0) /\ x0 `notin` fv_tm_tm_tm a' /\
    (forall x, x `notin` fv_tm_tm_tm a `union` fv_tm_tm_tm a' -> reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R).
Proof.
  intros a b R x0 Hr Hx0.
  destruct (reduction_lc _ _ _ Hr) as [_ Hb].
  exists (close_tm_wrt_tm x0 b).
  assert (Heq : open_tm_wrt_tm (close_tm_wrt_tm x0 b) (a_Var_f x0) = b).
  { rewrite close_tm_spec; auto. apply G1_subst_same. }
  split; [symmetry; exact Heq |]. split; [apply close_tm_notin |].
  intros x Hx.
  rewrite (tm_subst_intro a (a_Var_f x) x0 Hx0).
  rewrite (tm_subst_intro (close_tm_wrt_tm x0 b) (a_Var_f x) x0 (close_tm_notin b x0)).
  rewrite Heq. apply reduction_subst_var. exact Hr.
Qed.

Lemma Value_Fam : forall R, Value R (a_Fam Fix).
Proof.
  intro R. apply Value_Path with (F := Fix).
  apply CasePath_intro; [apply ValuePath_Fam | apply not_subtm_pattern_agree_Fam].
Qed.

Lemma Value_App_path : forall R b nu c, Value R b -> ValuePath b Fix -> lc_tm c -> Value R (a_App b nu c) \/ exists a', reduction_in_one (a_App b nu c) a' R.
Proof.
  intros R b nu c Hv Hp Hc.
  pose proof (G1_Value_notsubtm _ _ _ Hv Hp) as Hn.
  destruct (G1_fixterm_dec (a_App b nu c)) as [[c0 [d Heq]] | Hnf].
  - right. exists (fixbody d). rewrite Heq. apply E_Prim. apply Beta_Fix_intro.
    + unfold fixterm in Heq. inversion Heq; subst. inversion Hp; subst; auto.
    + unfold fixterm in Heq. inversion Heq; subst. auto.
  - left. apply Value_Path with (F := Fix). apply CasePath_intro.
    + constructor; auto.
    + intro Hs.
      apply subtm_pattern_agree_Fix_inv in Hs as
        [ [c0 [d [Heq _]]] | [ [b0 [nu0 [c1 [Heq [_ Hsb]]]]] | [b0 [Heq _]] ] ].
      * apply Hnf; eauto.
      * inversion Heq; subst; auto.
      * discriminate.
Qed.

Lemma Value_CApp_path : forall R b, Value R b -> ValuePath b Fix -> Value R (a_CApp b g_Triv) \/ exists a', reduction_in_one (a_CApp b g_Triv) a' R.
Proof.
  intros R b Hv Hp.
  pose proof (G1_Value_notsubtm _ _ _ Hv Hp) as Hn.
  left. apply Value_Path with (F := Fix). apply CasePath_intro.
  - constructor; auto.
  - intro Hs.
    apply subtm_pattern_agree_Fix_inv in Hs as
      [ [c0 [d [Heq _]]] | [ [b0 [nu0 [c1 [Heq _]]]] | [b0 [Heq Hsb]] ] ].
    + unfold fixterm in Heq; discriminate.
    + discriminate.
    + inversion Heq; subst; auto.
Qed.

Lemma G1_ValuePath_progress : forall a F, ValuePath a F -> forall R,
  Value R a \/ exists a', reduction_in_one a a' R.
Proof.
  induction 1; intro R.
  - exfalso. eapply not_RolePath_Cs; eauto.
  - apply binds_toplevel in H as [-> _]. left. apply Value_Fam.
  - pose proof (ValuePath_head _ _ H0); subst F.
    destruct (IHValuePath R) as [Hv | [a' Hr]].
    + apply Value_App_path; auto.
    + right. exists (a_App a' nu b'). apply E_AppLeft; auto.
  - pose proof (ValuePath_head _ _ H); subst F.
    destruct (IHValuePath R) as [Hv | [a' Hr]].
    + apply Value_CApp_path; auto.
    + right. exists (a_CApp a' g_Triv). apply E_CAppLeft; auto.
Qed.

Lemma ValuePath_progress : forall a R, ValuePath a Fix -> Value R a \/ exists a', reduction_in_one a a' R.
Proof. intros a R H. eapply G1_ValuePath_progress; eauto. Qed.

Lemma Value_shape : forall R a, Value R a ->
  a = a_Star \/ (exists rho A B, a = a_Pi rho A B) \/ (exists phi B, a = a_CPi phi B) \/
  (exists A b, a = a_Abs Rel A b) \/ (exists rho b, a = a_UAbs rho b) \/ (exists phi b, a = a_CAbs phi b) \/
  (exists b, a = a_UCAbs b) \/ ValuePath a Fix.
Proof.
  intros R a H. destruct H.
  - left; auto.
  - right; left; eauto.
  - right; right; left; eauto.
  - do 3 right; left; eauto.
  - do 4 right; left; eauto.
  - do 4 right; left; eauto.
  - do 5 right; left; eauto.
  - do 6 right; left; eauto.
  - do 7 right. apply CasePath_inv in H; tauto.
Qed.

(* ===== part G2 ===== *)
(* Part G2: progress *)

Lemma G2_no_Abs : forall G rho A b T, ~ Typing G (a_Abs rho A b) T.
Proof.
  intros G rho A b T H. remember (a_Abs rho A b) as t.
  induction H; try discriminate; eauto.
Qed.

Lemma G2_no_CAbs : forall G phi b T, ~ Typing G (a_CAbs phi b) T.
Proof.
  intros G phi b T H. remember (a_CAbs phi b) as t.
  induction H; try discriminate; eauto.
Qed.

Lemma G2_Good_Tm : forall G x A, Good G (dom G) -> x `notin` dom G ->
  Good (x ~ Tm A ++ G) (dom (x ~ Tm A ++ G)).
Proof.
  intros G x A HG Hx.
  pose proof (Good_Tm G (dom G) x A HG Hx) as HG'.
  intros c1 A0 B1 T1 R Hb Hin.
  eapply HG'; eauto.
  simpl in Hb. apply binds_cons_1 in Hb. destruct Hb as [[_ Heq] | Hb].
  - discriminate.
  - eapply binds_In; eauto.
Qed.

Lemma G2_irr_App : forall G D b nu a, irrelevant G D (a_App b nu a) -> irrelevant G D b.
Proof.
  intros G D b nu a [Hv HG]. split; auto.
  intros x A Hb Hin. apply (Hv x A Hb). simpl. fsetdec.
Qed.

Lemma G2_irr_CApp : forall G D b g, irrelevant G D (a_CApp b g) -> irrelevant G D b.
Proof.
  intros G D b g [Hv HG]. split; auto.
  intros x A Hb Hin. apply (Hv x A Hb). simpl. fsetdec.
Qed.

Lemma G2_RolePath_shape : forall b Rs, RolePath b Rs ->
  b = a_Star \/ (exists rho A B, b = a_Pi rho A B) \/ (exists phi B, b = a_CPi phi B) \/
  (exists A c, b = a_Abs Rel A c) \/ (exists rho c, b = a_UAbs rho c) \/ (exists phi c, b = a_CAbs phi c) \/
  (exists c, b = a_UCAbs c) -> False.
Proof.
  intros b Rs H Hs. inversion H; subst;
  repeat match goal with
         | [ H : _ \/ _ |- _ ] => destruct H
         | [ H : exists _, _ |- _ ] => destruct H
         end; discriminate.
Qed.

(* if the head b of an application is a value typed at a Pi type, it is a
   path or an abstraction with the right relevance *)
Lemma G2_Pi_value : forall G R b rho A B, Typing G b (a_Pi rho A B) -> Good G (dom G) -> Value R b ->
  ValuePath b Fix \/ exists v, b = a_UAbs rho v.
Proof.
  intros G R b rho A B Hty HG Hv.
  destruct (Value_shape _ _ Hv) as
    [-> | [[rho' [A' [B' ->]]] | [[phi [B' ->]] | [[A' [c ->]] | [[rho' [c ->]] | [[phi [c ->]] | [[c ->] | Hp]]]]]]].
  - apply inv_Star in Hty. apply DefEq_consist in Hty; auto.
    exfalso. eapply joins_Star_Pi; eauto.
  - apply inv_Pi in Hty. destruct Hty as [Hd _]. apply DefEq_consist in Hd; auto.
    exfalso. eapply joins_Star_Pi; eauto.
  - apply inv_CPi in Hty. destruct Hty as [Hd _]. apply DefEq_consist in Hd; auto.
    exfalso. eapply joins_Star_Pi; eauto.
  - exfalso. eapply G2_no_Abs; eauto.
  - apply inv_UAbs in Hty. destruct Hty as [A1 [B1 [L [Hd _]]]].
    apply DefEq_consist in Hd; auto. apply joins_Pi_inv in Hd. destruct Hd as [-> _].
    right. eauto.
  - exfalso. eapply G2_no_CAbs; eauto.
  - apply inv_UCAbs in Hty. destruct Hty as [phi [B1 [L [Hd _]]]].
    apply DefEq_consist in Hd; auto. exfalso. eapply joins_Pi_CPi. apply joins_sym; eauto.
  - left; auto.
Qed.

Lemma G2_CPi_value : forall G R b phi B, Typing G b (a_CPi phi B) -> Good G (dom G) -> Value R b ->
  ValuePath b Fix \/ exists v, b = a_UCAbs v.
Proof.
  intros G R b phi0 B Hty HG Hv.
  destruct (Value_shape _ _ Hv) as
    [-> | [[rho' [A' [B' ->]]] | [[phi [B' ->]] | [[A' [c ->]] | [[rho' [c ->]] | [[phi [c ->]] | [[c ->] | Hp]]]]]]].
  - apply inv_Star in Hty. apply DefEq_consist in Hty; auto.
    exfalso. eapply joins_Star_CPi; eauto.
  - apply inv_Pi in Hty. destruct Hty as [Hd _]. apply DefEq_consist in Hd; auto.
    exfalso. eapply joins_Star_CPi; eauto.
  - apply inv_CPi in Hty. destruct Hty as [Hd _]. apply DefEq_consist in Hd; auto.
    exfalso. eapply joins_Star_CPi; eauto.
  - exfalso. eapply G2_no_Abs; eauto.
  - apply inv_UAbs in Hty. destruct Hty as [A1 [B1 [L [Hd _]]]].
    apply DefEq_consist in Hd; auto. exfalso. eapply joins_Pi_CPi; eauto.
  - exfalso. eapply G2_no_CAbs; eauto.
  - right. eauto.
  - left; auto.
Qed.

Theorem progress : forall G a A R, Typing G a A ->
                          irrelevant G (dom G) a ->
                          Value R a \/ exists a', reduction_in_one a a' R.
Proof.
  intros G a A R H. revert R. induction H; intros R0 Hirr.
  - (* Star *) left. constructor.
  - (* Var *) exfalso. destruct Hirr as [Hv _]. apply (Hv x A H0). simpl. fsetdec.
  - (* Pi *) left.
    assert (lc_tm (a_Pi rho A B)) by (eapply Typing_lc; eapply E_Pi; eauto).
    constructor; auto. eapply Typing_lc; eauto.
  - (* Abs *) destruct rho.
    + left. constructor. eapply Typing_lc. eapply E_Abs; eauto.
    + destruct Hirr as [Hv HG].
      pick fresh x0 for (L \u fv_tm_tm_tm a \u dom G).
      assert (Hc := Typing_Ctx _ _ _ (H x0 ltac:(fsetdec))).
      apply Ctx_ConsTm_inv in Hc. destruct Hc as [_ [_ Hxd]].
      assert (Hrc := H2 x0 ltac:(fsetdec)). inversion Hrc; subst.
      assert (Hirr' : irrelevant (x0 ~ Tm A ++ G) (dom (x0 ~ Tm A ++ G)) (open_tm_wrt_tm a (a_Var_f x0))).
      { split.
        - intros y Ay Hb. destruct (y == x0).
          + subst; auto.
          + simpl in Hb. apply binds_cons_1 in Hb. destruct Hb as [[? _] | Hb]; [contradiction|].
            intro Hin. apply fv_open_upper in Hin. simpl in Hin.
            apply (Hv y Ay Hb). simpl. fsetdec.
        - apply G2_Good_Tm; auto. }
      destruct (H0 x0 ltac:(fsetdec) R0 Hirr') as [Hval | [b Hstep]].
      * left. apply (Value_UAbsIrrel (fv_tm_tm_tm a)). intros x Hx.
        eapply Value_rename with (x0 := x0); eauto.
      * right. destruct (reduction_rename_body _ _ _ _ Hstep ltac:(fsetdec)) as [a' [Heq [Hfr Hall]]].
        exists (a_UAbs Irrel a'). apply (E_AbsTerm (fv_tm_tm_tm a \u fv_tm_tm_tm a')).
        intros. apply Hall; auto.
  - (* App *)
    assert (HG : Good G (dom G)) by (destruct Hirr; auto).
    assert (Hla : lc_tm a) by (eapply Typing_lc; eauto).
    destruct (IHTyping1 R0 (G2_irr_App _ _ _ _ _ Hirr)) as [Hval | [b' Hstep]].
    + destruct (G2_Pi_value _ _ _ _ _ _ H HG Hval) as [Hp | [v ->]].
      * apply Value_App_path; auto.
      * right. eexists. apply E_Prim. apply Beta_AppAbs; auto.
    + right. eexists. apply E_AppLeft; eauto.
  - (* TApp *)
    assert (HG : Good G (dom G)) by (destruct Hirr; auto).
    assert (Hla : lc_tm a) by (eapply Typing_lc; eauto).
    destruct (IHTyping1 R0 (G2_irr_App _ _ _ _ _ Hirr)) as [Hval | [b' Hstep]].
    + destruct (G2_Pi_value _ _ _ _ _ _ H HG Hval) as [Hp | [v ->]].
      * apply Value_App_path; auto.
      * exfalso. eapply G2_RolePath_shape; eauto 10.
    + right. eexists. apply E_AppLeft; eauto.
  - (* IApp *)
    assert (HG : Good G (dom G)) by (destruct Hirr; auto).
    destruct (IHTyping1 R0 (G2_irr_App _ _ _ _ _ Hirr)) as [Hval | [b' Hstep]].
    + destruct (G2_Pi_value _ _ _ _ _ _ H HG Hval) as [Hp | [v ->]].
      * apply Value_App_path; auto. apply lc_a_Bullet.
      * right. eexists. apply E_Prim. apply Beta_AppAbs; auto. apply lc_a_Bullet.
    + right. eexists. apply E_AppLeft; eauto. apply lc_a_Bullet.
  - (* Conv *) eauto.
  - (* CPi *) left.
    assert (Hl : lc_tm (a_CPi phi B)) by (eapply Typing_lc; eapply E_CPi; eauto).
    constructor; auto. inversion Hl; auto.
  - (* CAbs *) left. constructor. eapply Typing_lc. eapply E_CAbs; eauto.
  - (* CApp *)
    assert (HG : Good G (dom G)) by (destruct Hirr; auto).
    destruct (IHTyping R0 (G2_irr_CApp _ _ _ _ Hirr)) as [Hval | [b' Hstep]].
    + destruct (G2_CPi_value _ _ _ _ _ H HG Hval) as [Hp | [v ->]].
      * apply Value_CApp_path; auto.
      * right. eexists. apply E_Prim. apply Beta_CAppCAbs. eapply Typing_lc; eauto.
    + right. eexists. apply E_CAppLeft; eauto.
  - (* Const *) exfalso. eapply not_RolePath_Cs; eauto.
  - (* Fam *) left. apply binds_toplevel in H0. destruct H0 as [-> _]. apply Value_Fam.
  - (* Case *) exfalso. eapply not_SatApp; eauto.
Qed.
