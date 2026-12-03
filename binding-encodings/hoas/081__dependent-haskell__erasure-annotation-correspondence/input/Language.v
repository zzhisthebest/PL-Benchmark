Require Export Metalib.Metatheory.
(** syntax *)
Definition tmvar := var. (*r variables *)
Definition covar := var. (*r coercion variables *)
Definition datacon := atom.
Definition const := atom.
Definition tyfam := atom.
Inductive relflag : Set :=  (*r relevance flag *)
 | Rel : relflag
 | Irrel : relflag.

From Stdlib Require Import Lia.

Inductive shape_tm (tm brs co constraint tm_scope co_scope : Set) : Set :=
| shape_a_Star : shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Var_b : nat -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Var_f : tmvar -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Abs : relflag -> tm -> tm_scope -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_UAbs : relflag -> tm_scope -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_App : tm -> relflag -> tm -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Fam : tyfam -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Const : const -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Pi : relflag -> tm -> tm_scope -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Conv : tm -> co -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_CPi : constraint -> tm -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_CAbs : constraint -> tm -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_UCAbs : tm -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_CApp : tm -> co -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Bullet : shape_tm tm brs co constraint tm_scope co_scope
| shape_a_DataCon : datacon -> shape_tm tm brs co constraint tm_scope co_scope
| shape_a_Case : tm -> brs -> shape_tm tm brs co constraint tm_scope co_scope
.
Arguments shape_a_Star {tm brs co constraint tm_scope co_scope}.
Arguments shape_a_Var_b {tm brs co constraint tm_scope co_scope} _.
Arguments shape_a_Var_f {tm brs co constraint tm_scope co_scope} _.
Arguments shape_a_Abs {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_a_UAbs {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_a_App {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_a_Fam {tm brs co constraint tm_scope co_scope} _.
Arguments shape_a_Const {tm brs co constraint tm_scope co_scope} _.
Arguments shape_a_Pi {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_a_Conv {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_a_CPi {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_a_CAbs {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_a_UCAbs {tm brs co constraint tm_scope co_scope} _.
Arguments shape_a_CApp {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_a_Bullet {tm brs co constraint tm_scope co_scope}.
Arguments shape_a_DataCon {tm brs co constraint tm_scope co_scope} _.
Arguments shape_a_Case {tm brs co constraint tm_scope co_scope} _ _.
Inductive shape_brs (tm brs co constraint tm_scope co_scope : Set) : Set :=
| shape_br_None : shape_brs tm brs co constraint tm_scope co_scope
| shape_br_One : datacon -> tm -> brs -> shape_brs tm brs co constraint tm_scope co_scope
.
Arguments shape_br_None {tm brs co constraint tm_scope co_scope}.
Arguments shape_br_One {tm brs co constraint tm_scope co_scope} _ _ _.
Inductive shape_co (tm brs co constraint tm_scope co_scope : Set) : Set :=
| shape_g_Triv : shape_co tm brs co constraint tm_scope co_scope
| shape_g_Var_b : nat -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Var_f : covar -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Beta : tm -> tm -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Refl : tm -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Refl2 : tm -> tm -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Sym : co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Trans : co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_PiCong : relflag -> co -> co_scope -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_AbsCong : relflag -> co -> co_scope -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_AppCong : co -> relflag -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_PiFst : co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_CPiFst : co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_IsoSnd : co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_PiSnd : co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_CPiCong : co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_CAbsCong : co -> co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_CAppCong : co -> co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_CPiSnd : co -> co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Cast : co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_EqCong : co -> tm -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_IsoConv : constraint -> constraint -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Eta : tm -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Left : co -> co -> shape_co tm brs co constraint tm_scope co_scope
| shape_g_Right : co -> co -> shape_co tm brs co constraint tm_scope co_scope
.
Arguments shape_g_Triv {tm brs co constraint tm_scope co_scope}.
Arguments shape_g_Var_b {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_Var_f {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_Beta {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_g_Refl {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_Refl2 {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_Sym {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_Trans {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_g_PiCong {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_AbsCong {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_AppCong {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_PiFst {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_CPiFst {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_IsoSnd {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_PiSnd {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_g_CPiCong {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_g_CAbsCong {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_CAppCong {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_CPiSnd {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_Cast {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_g_EqCong {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_IsoConv {tm brs co constraint tm_scope co_scope} _ _ _.
Arguments shape_g_Eta {tm brs co constraint tm_scope co_scope} _.
Arguments shape_g_Left {tm brs co constraint tm_scope co_scope} _ _.
Arguments shape_g_Right {tm brs co constraint tm_scope co_scope} _ _.
Inductive shape_constraint (tm brs co constraint tm_scope co_scope : Set) : Set :=
| shape_Eq : tm -> tm -> tm -> shape_constraint tm brs co constraint tm_scope co_scope
.
Arguments shape_Eq {tm brs co constraint tm_scope co_scope} _ _ _.


Module Type BindingInterface.
Parameter tm brs co constraint tm_scope co_scope : Set.

Parameter scope_tm : tm -> tm_scope.
Parameter inspect_tm : tm_scope -> tm.
Parameter bind_tm : ((nat -> nat -> tm) -> (nat -> tm) -> tm) -> tm_scope.
Parameter run_tm : tm_scope -> (nat -> nat -> tm) -> (nat -> tm) -> tm.
Parameter apply_tm : tm_scope -> tm -> tm.
Parameter scope_co : co -> co_scope.
Parameter inspect_co : co_scope -> co.
Parameter bind_co : ((nat -> nat -> tm) -> (nat -> tm) -> co) -> co_scope.
Parameter run_co : co_scope -> (nat -> nat -> tm) -> (nat -> tm) -> co.
Parameter apply_co : co_scope -> tm -> co.

Parameter a_Star : tm.
Parameter a_Var_b : nat -> tm.
Parameter a_Var_f : tmvar -> tm.
Parameter mk_a_Abs : relflag -> tm -> tm_scope -> tm.
Parameter mk_a_UAbs : relflag -> tm_scope -> tm.
Parameter a_App : tm -> relflag -> tm -> tm.
Parameter a_Fam : tyfam -> tm.
Parameter a_Const : const -> tm.
Parameter mk_a_Pi : relflag -> tm -> tm_scope -> tm.
Parameter a_Conv : tm -> co -> tm.
Parameter a_CPi : constraint -> tm -> tm.
Parameter a_CAbs : constraint -> tm -> tm.
Parameter a_UCAbs : tm -> tm.
Parameter a_CApp : tm -> co -> tm.
Parameter a_Bullet : tm.
Parameter a_DataCon : datacon -> tm.
Parameter a_Case : tm -> brs -> tm.
Parameter view_tm : tm -> shape_tm tm brs co constraint tm_scope co_scope.
Parameter make_tm : shape_tm tm brs co constraint tm_scope co_scope -> tm.
Parameter view_a_Star : view_tm (a_Star ) = shape_a_Star .
Parameter view_a_Var_b : forall x0, view_tm (a_Var_b x0) = shape_a_Var_b x0.
Parameter view_a_Var_f : forall x0, view_tm (a_Var_f x0) = shape_a_Var_f x0.
Parameter view_a_Abs : forall x0 x1 x2, view_tm (mk_a_Abs x0 x1 x2) = shape_a_Abs x0 x1 x2.
Parameter view_a_UAbs : forall x0 x1, view_tm (mk_a_UAbs x0 x1) = shape_a_UAbs x0 x1.
Parameter view_a_App : forall x0 x1 x2, view_tm (a_App x0 x1 x2) = shape_a_App x0 x1 x2.
Parameter view_a_Fam : forall x0, view_tm (a_Fam x0) = shape_a_Fam x0.
Parameter view_a_Const : forall x0, view_tm (a_Const x0) = shape_a_Const x0.
Parameter view_a_Pi : forall x0 x1 x2, view_tm (mk_a_Pi x0 x1 x2) = shape_a_Pi x0 x1 x2.
Parameter view_a_Conv : forall x0 x1, view_tm (a_Conv x0 x1) = shape_a_Conv x0 x1.
Parameter view_a_CPi : forall x0 x1, view_tm (a_CPi x0 x1) = shape_a_CPi x0 x1.
Parameter view_a_CAbs : forall x0 x1, view_tm (a_CAbs x0 x1) = shape_a_CAbs x0 x1.
Parameter view_a_UCAbs : forall x0, view_tm (a_UCAbs x0) = shape_a_UCAbs x0.
Parameter view_a_CApp : forall x0 x1, view_tm (a_CApp x0 x1) = shape_a_CApp x0 x1.
Parameter view_a_Bullet : view_tm (a_Bullet ) = shape_a_Bullet .
Parameter view_a_DataCon : forall x0, view_tm (a_DataCon x0) = shape_a_DataCon x0.
Parameter view_a_Case : forall x0 x1, view_tm (a_Case x0 x1) = shape_a_Case x0 x1.
Parameter make_view_tm : forall x, make_tm (view_tm x) = x.
Parameter br_None : brs.
Parameter br_One : datacon -> tm -> brs -> brs.
Parameter view_brs : brs -> shape_brs tm brs co constraint tm_scope co_scope.
Parameter make_brs : shape_brs tm brs co constraint tm_scope co_scope -> brs.
Parameter view_br_None : view_brs (br_None ) = shape_br_None .
Parameter view_br_One : forall x0 x1 x2, view_brs (br_One x0 x1 x2) = shape_br_One x0 x1 x2.
Parameter make_view_brs : forall x, make_brs (view_brs x) = x.
Parameter g_Triv : co.
Parameter g_Var_b : nat -> co.
Parameter g_Var_f : covar -> co.
Parameter g_Beta : tm -> tm -> co.
Parameter g_Refl : tm -> co.
Parameter g_Refl2 : tm -> tm -> co -> co.
Parameter g_Sym : co -> co.
Parameter g_Trans : co -> co -> co.
Parameter mk_g_PiCong : relflag -> co -> co_scope -> co.
Parameter mk_g_AbsCong : relflag -> co -> co_scope -> co.
Parameter g_AppCong : co -> relflag -> co -> co.
Parameter g_PiFst : co -> co.
Parameter g_CPiFst : co -> co.
Parameter g_IsoSnd : co -> co.
Parameter g_PiSnd : co -> co -> co.
Parameter g_CPiCong : co -> co -> co.
Parameter g_CAbsCong : co -> co -> co -> co.
Parameter g_CAppCong : co -> co -> co -> co.
Parameter g_CPiSnd : co -> co -> co -> co.
Parameter g_Cast : co -> co -> co.
Parameter g_EqCong : co -> tm -> co -> co.
Parameter g_IsoConv : constraint -> constraint -> co -> co.
Parameter g_Eta : tm -> co.
Parameter g_Left : co -> co -> co.
Parameter g_Right : co -> co -> co.
Parameter view_co : co -> shape_co tm brs co constraint tm_scope co_scope.
Parameter make_co : shape_co tm brs co constraint tm_scope co_scope -> co.
Parameter view_g_Triv : view_co (g_Triv ) = shape_g_Triv .
Parameter view_g_Var_b : forall x0, view_co (g_Var_b x0) = shape_g_Var_b x0.
Parameter view_g_Var_f : forall x0, view_co (g_Var_f x0) = shape_g_Var_f x0.
Parameter view_g_Beta : forall x0 x1, view_co (g_Beta x0 x1) = shape_g_Beta x0 x1.
Parameter view_g_Refl : forall x0, view_co (g_Refl x0) = shape_g_Refl x0.
Parameter view_g_Refl2 : forall x0 x1 x2, view_co (g_Refl2 x0 x1 x2) = shape_g_Refl2 x0 x1 x2.
Parameter view_g_Sym : forall x0, view_co (g_Sym x0) = shape_g_Sym x0.
Parameter view_g_Trans : forall x0 x1, view_co (g_Trans x0 x1) = shape_g_Trans x0 x1.
Parameter view_g_PiCong : forall x0 x1 x2, view_co (mk_g_PiCong x0 x1 x2) = shape_g_PiCong x0 x1 x2.
Parameter view_g_AbsCong : forall x0 x1 x2, view_co (mk_g_AbsCong x0 x1 x2) = shape_g_AbsCong x0 x1 x2.
Parameter view_g_AppCong : forall x0 x1 x2, view_co (g_AppCong x0 x1 x2) = shape_g_AppCong x0 x1 x2.
Parameter view_g_PiFst : forall x0, view_co (g_PiFst x0) = shape_g_PiFst x0.
Parameter view_g_CPiFst : forall x0, view_co (g_CPiFst x0) = shape_g_CPiFst x0.
Parameter view_g_IsoSnd : forall x0, view_co (g_IsoSnd x0) = shape_g_IsoSnd x0.
Parameter view_g_PiSnd : forall x0 x1, view_co (g_PiSnd x0 x1) = shape_g_PiSnd x0 x1.
Parameter view_g_CPiCong : forall x0 x1, view_co (g_CPiCong x0 x1) = shape_g_CPiCong x0 x1.
Parameter view_g_CAbsCong : forall x0 x1 x2, view_co (g_CAbsCong x0 x1 x2) = shape_g_CAbsCong x0 x1 x2.
Parameter view_g_CAppCong : forall x0 x1 x2, view_co (g_CAppCong x0 x1 x2) = shape_g_CAppCong x0 x1 x2.
Parameter view_g_CPiSnd : forall x0 x1 x2, view_co (g_CPiSnd x0 x1 x2) = shape_g_CPiSnd x0 x1 x2.
Parameter view_g_Cast : forall x0 x1, view_co (g_Cast x0 x1) = shape_g_Cast x0 x1.
Parameter view_g_EqCong : forall x0 x1 x2, view_co (g_EqCong x0 x1 x2) = shape_g_EqCong x0 x1 x2.
Parameter view_g_IsoConv : forall x0 x1 x2, view_co (g_IsoConv x0 x1 x2) = shape_g_IsoConv x0 x1 x2.
Parameter view_g_Eta : forall x0, view_co (g_Eta x0) = shape_g_Eta x0.
Parameter view_g_Left : forall x0 x1, view_co (g_Left x0 x1) = shape_g_Left x0 x1.
Parameter view_g_Right : forall x0 x1, view_co (g_Right x0 x1) = shape_g_Right x0 x1.
Parameter make_view_co : forall x, make_co (view_co x) = x.
Parameter Eq : tm -> tm -> tm -> constraint.
Parameter view_constraint : constraint -> shape_constraint tm brs co constraint tm_scope co_scope.
Parameter make_constraint : shape_constraint tm brs co constraint tm_scope co_scope -> constraint.
Parameter view_Eq : forall x0 x1 x2, view_constraint (Eq x0 x1 x2) = shape_Eq x0 x1 x2.
Parameter make_view_constraint : forall x, make_constraint (view_constraint x) = x.
Parameter open_tm_wrt_tm : tm -> tm -> tm.
Parameter open_co_wrt_tm : co -> tm -> co.
Parameter open_tm_wrt_co : tm -> co -> tm.
Parameter open_co_wrt_co : co -> co -> co.
Parameter fv_tm_tm_tm : tm -> vars.
Parameter fv_tm_tm_co : co -> vars.
Parameter fv_tm_tm_brs : brs -> vars.
Parameter fv_tm_tm_constraint : constraint -> vars.
Parameter erase_tm : tm -> tm.
Parameter erase_brs : brs -> brs.
Parameter erase_constraint : constraint -> constraint.

Parameter inspect_scope_tm : forall x, inspect_tm (scope_tm x) = x.
Parameter scope_inspect_tm : forall x, scope_tm (inspect_tm x) = x.
Parameter bind_run_tm : forall x, bind_tm (run_tm x) = x.
Parameter bind_quote_tm : forall f, inspect_tm (bind_tm f) = f (fun d i => a_Var_b (S d + i)) a_Var_b.
Parameter open_apply_tm : forall x u, open_tm_wrt_tm x u = apply_tm (scope_tm x) u.
Parameter inspect_scope_co : forall x, inspect_co (scope_co x) = x.
Parameter scope_inspect_co : forall x, scope_co (inspect_co x) = x.
Parameter bind_run_co : forall x, bind_co (run_co x) = x.
Parameter bind_quote_co : forall f, inspect_co (bind_co f) = f (fun d i => a_Var_b (S d + i)) a_Var_b.
Parameter open_apply_co : forall x u, open_co_wrt_tm x u = apply_co (scope_co x) u.

Parameter map_tm : nat -> (nat -> nat -> tm) -> tm -> tm.
Parameter map_brs : nat -> (nat -> nat -> tm) -> brs -> brs.
Parameter map_co : nat -> (nat -> nat -> tm) -> co -> co.
Parameter map_constraint : nat -> (nat -> nat -> tm) -> constraint -> constraint.
Parameter open_tm_wrt_co_rec : nat -> co -> tm -> tm.
Parameter open_brs_wrt_co_rec : nat -> co -> brs -> brs.
Parameter open_co_wrt_co_rec : nat -> co -> co -> co.
Parameter open_constraint_wrt_co_rec : nat -> co -> constraint -> constraint.
Definition slots (outside:nat -> nat -> tm) (formal:nat -> tm) d i :=
 match lt_eq_lt_dec i d with
 | inleft (left _) => a_Var_b i
 | inleft (right _) => formal d
 | inright _ => outside d (i - S d)
 end.
Parameter run_tm_map : forall b outside formal, run_tm b outside formal = map_tm 0 (slots outside formal) (inspect_tm b).
Parameter apply_tm_run : forall b u, apply_tm b u = run_tm b (fun d i => a_Var_b (d+i)) (fun _ => u).
Parameter open_tm_as_rec : forall b u, open_tm_wrt_co b u = open_tm_wrt_co_rec 0 u b.
Parameter run_co_map : forall b outside formal, run_co b outside formal = map_co 0 (slots outside formal) (inspect_co b).
Parameter apply_co_run : forall b u, apply_co b u = run_co b (fun d i => a_Var_b (d+i)) (fun _ => u).
Parameter open_co_as_rec : forall b u, open_co_wrt_co b u = open_co_wrt_co_rec 0 u b.
Parameter open_brs_wrt_co_rec_br_None : forall k u, open_brs_wrt_co_rec k u (br_None ) = br_None.
Parameter open_brs_wrt_co_rec_br_One : forall k u K a brs5, open_brs_wrt_co_rec k u (br_One K a brs5) = br_One K (open_tm_wrt_co_rec k u a) (open_brs_wrt_co_rec k u brs5).
Parameter open_tm_wrt_co_rec_a_Star : forall k u, open_tm_wrt_co_rec k u (a_Star ) = a_Star.
Parameter open_tm_wrt_co_rec_a_Var_b : forall k u nat, open_tm_wrt_co_rec k u (a_Var_b nat) = a_Var_b nat.
Parameter open_tm_wrt_co_rec_a_Var_f : forall k u x, open_tm_wrt_co_rec k u (a_Var_f x) = a_Var_f x.
Parameter open_tm_wrt_co_rec_a_Abs : forall k u rho A b, open_tm_wrt_co_rec k u (mk_a_Abs rho A b) = mk_a_Abs rho (open_tm_wrt_co_rec k u A) (scope_tm (open_tm_wrt_co_rec k u (inspect_tm b))).
Parameter open_tm_wrt_co_rec_a_UAbs : forall k u rho b, open_tm_wrt_co_rec k u (mk_a_UAbs rho b) = mk_a_UAbs rho (scope_tm (open_tm_wrt_co_rec k u (inspect_tm b))).
Parameter open_tm_wrt_co_rec_a_App : forall k u a rho b, open_tm_wrt_co_rec k u (a_App a rho b) = a_App (open_tm_wrt_co_rec k u a) rho (open_tm_wrt_co_rec k u b).
Parameter open_tm_wrt_co_rec_a_Fam : forall k u F, open_tm_wrt_co_rec k u (a_Fam F) = a_Fam F.
Parameter open_tm_wrt_co_rec_a_Const : forall k u T, open_tm_wrt_co_rec k u (a_Const T) = a_Const T.
Parameter open_tm_wrt_co_rec_a_Pi : forall k u rho A B, open_tm_wrt_co_rec k u (mk_a_Pi rho A B) = mk_a_Pi rho (open_tm_wrt_co_rec k u A) (scope_tm (open_tm_wrt_co_rec k u (inspect_tm B))).
Parameter open_tm_wrt_co_rec_a_Conv : forall k u a g, open_tm_wrt_co_rec k u (a_Conv a g) = a_Conv (open_tm_wrt_co_rec k u a) (open_co_wrt_co_rec k u g).
Parameter open_tm_wrt_co_rec_a_CPi : forall k u phi B, open_tm_wrt_co_rec k u (a_CPi phi B) = a_CPi (open_constraint_wrt_co_rec k u phi) (open_tm_wrt_co_rec (S k) u B).
Parameter open_tm_wrt_co_rec_a_CAbs : forall k u phi b, open_tm_wrt_co_rec k u (a_CAbs phi b) = a_CAbs (open_constraint_wrt_co_rec k u phi) (open_tm_wrt_co_rec (S k) u b).
Parameter open_tm_wrt_co_rec_a_UCAbs : forall k u b, open_tm_wrt_co_rec k u (a_UCAbs b) = a_UCAbs (open_tm_wrt_co_rec (S k) u b).
Parameter open_tm_wrt_co_rec_a_CApp : forall k u a g, open_tm_wrt_co_rec k u (a_CApp a g) = a_CApp (open_tm_wrt_co_rec k u a) (open_co_wrt_co_rec k u g).
Parameter open_tm_wrt_co_rec_a_Bullet : forall k u, open_tm_wrt_co_rec k u (a_Bullet ) = a_Bullet.
Parameter open_tm_wrt_co_rec_a_DataCon : forall k u K, open_tm_wrt_co_rec k u (a_DataCon K) = a_DataCon K.
Parameter open_tm_wrt_co_rec_a_Case : forall k u a brs5, open_tm_wrt_co_rec k u (a_Case a brs5) = a_Case (open_tm_wrt_co_rec k u a) (open_brs_wrt_co_rec k u brs5).
Parameter open_constraint_wrt_co_rec_Eq : forall k u a b A, open_constraint_wrt_co_rec k u (Eq a b A) = Eq (open_tm_wrt_co_rec k u a) (open_tm_wrt_co_rec k u b) (open_tm_wrt_co_rec k u A).
Parameter open_co_wrt_co_rec_g_Triv : forall k u, open_co_wrt_co_rec k u (g_Triv ) = g_Triv.
Parameter open_co_wrt_co_rec_g_Var_b : forall k u nat, open_co_wrt_co_rec k u (g_Var_b nat) = match lt_eq_lt_dec nat k with | inleft (left _) => g_Var_b nat | inleft (right _) => u | inright _ => g_Var_b (nat - 1) end.
Parameter open_co_wrt_co_rec_g_Var_f : forall k u c, open_co_wrt_co_rec k u (g_Var_f c) = g_Var_f c.
Parameter open_co_wrt_co_rec_g_Beta : forall k u a b, open_co_wrt_co_rec k u (g_Beta a b) = g_Beta (open_tm_wrt_co_rec k u a) (open_tm_wrt_co_rec k u b).
Parameter open_co_wrt_co_rec_g_Refl : forall k u a, open_co_wrt_co_rec k u (g_Refl a) = g_Refl (open_tm_wrt_co_rec k u a).
Parameter open_co_wrt_co_rec_g_Refl2 : forall k u a b g, open_co_wrt_co_rec k u (g_Refl2 a b g) = g_Refl2 (open_tm_wrt_co_rec k u a) (open_tm_wrt_co_rec k u b) (open_co_wrt_co_rec k u g).
Parameter open_co_wrt_co_rec_g_Sym : forall k u g, open_co_wrt_co_rec k u (g_Sym g) = g_Sym (open_co_wrt_co_rec k u g).
Parameter open_co_wrt_co_rec_g_Trans : forall k u g1 g2, open_co_wrt_co_rec k u (g_Trans g1 g2) = g_Trans (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_PiCong : forall k u rho g1 g2, open_co_wrt_co_rec k u (mk_g_PiCong rho g1 g2) = mk_g_PiCong rho (open_co_wrt_co_rec k u g1) (scope_co (open_co_wrt_co_rec k u (inspect_co g2))).
Parameter open_co_wrt_co_rec_g_AbsCong : forall k u rho g1 g2, open_co_wrt_co_rec k u (mk_g_AbsCong rho g1 g2) = mk_g_AbsCong rho (open_co_wrt_co_rec k u g1) (scope_co (open_co_wrt_co_rec k u (inspect_co g2))).
Parameter open_co_wrt_co_rec_g_AppCong : forall k u g1 rho g2, open_co_wrt_co_rec k u (g_AppCong g1 rho g2) = g_AppCong (open_co_wrt_co_rec k u g1) rho (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_PiFst : forall k u g, open_co_wrt_co_rec k u (g_PiFst g) = g_PiFst (open_co_wrt_co_rec k u g).
Parameter open_co_wrt_co_rec_g_CPiFst : forall k u g, open_co_wrt_co_rec k u (g_CPiFst g) = g_CPiFst (open_co_wrt_co_rec k u g).
Parameter open_co_wrt_co_rec_g_IsoSnd : forall k u g, open_co_wrt_co_rec k u (g_IsoSnd g) = g_IsoSnd (open_co_wrt_co_rec k u g).
Parameter open_co_wrt_co_rec_g_PiSnd : forall k u g1 g2, open_co_wrt_co_rec k u (g_PiSnd g1 g2) = g_PiSnd (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_CPiCong : forall k u g1 g3, open_co_wrt_co_rec k u (g_CPiCong g1 g3) = g_CPiCong (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec (S k) u g3).
Parameter open_co_wrt_co_rec_g_CAbsCong : forall k u g1 g3 g4, open_co_wrt_co_rec k u (g_CAbsCong g1 g3 g4) = g_CAbsCong (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec (S k) u g3) (open_co_wrt_co_rec k u g4).
Parameter open_co_wrt_co_rec_g_CAppCong : forall k u g g1 g2, open_co_wrt_co_rec k u (g_CAppCong g g1 g2) = g_CAppCong (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_CPiSnd : forall k u g g1 g2, open_co_wrt_co_rec k u (g_CPiSnd g g1 g2) = g_CPiSnd (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_Cast : forall k u g1 g2, open_co_wrt_co_rec k u (g_Cast g1 g2) = g_Cast (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_EqCong : forall k u g1 A g2, open_co_wrt_co_rec k u (g_EqCong g1 A g2) = g_EqCong (open_co_wrt_co_rec k u g1) (open_tm_wrt_co_rec k u A) (open_co_wrt_co_rec k u g2).
Parameter open_co_wrt_co_rec_g_IsoConv : forall k u phi1 phi2 g, open_co_wrt_co_rec k u (g_IsoConv phi1 phi2 g) = g_IsoConv (open_constraint_wrt_co_rec k u phi1) (open_constraint_wrt_co_rec k u phi2) (open_co_wrt_co_rec k u g).
Parameter open_co_wrt_co_rec_g_Eta : forall k u a, open_co_wrt_co_rec k u (g_Eta a) = g_Eta (open_tm_wrt_co_rec k u a).
Parameter open_co_wrt_co_rec_g_Left : forall k u g g', open_co_wrt_co_rec k u (g_Left g g') = g_Left (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g').
Parameter open_co_wrt_co_rec_g_Right : forall k u g g', open_co_wrt_co_rec k u (g_Right g g') = g_Right (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g').
Parameter fv_tm_tm_co_g_Triv : fv_tm_tm_co (g_Triv ) = {}.
Parameter fv_tm_tm_co_g_Var_b : forall nat, fv_tm_tm_co (g_Var_b nat) = {}.
Parameter fv_tm_tm_co_g_Var_f : forall c, fv_tm_tm_co (g_Var_f c) = {}.
Parameter fv_tm_tm_co_g_Beta : forall a b, fv_tm_tm_co (g_Beta a b) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b).
Parameter fv_tm_tm_co_g_Refl : forall a, fv_tm_tm_co (g_Refl a) = (fv_tm_tm_tm a).
Parameter fv_tm_tm_co_g_Refl2 : forall a b g, fv_tm_tm_co (g_Refl2 a b g) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b) \u (fv_tm_tm_co g).
Parameter fv_tm_tm_co_g_Sym : forall g, fv_tm_tm_co (g_Sym g) = (fv_tm_tm_co g).
Parameter fv_tm_tm_co_g_Trans : forall g1 g2, fv_tm_tm_co (g_Trans g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_PiCong : forall rho g1 g2, fv_tm_tm_co (mk_g_PiCong rho g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co (inspect_co g2)).
Parameter fv_tm_tm_co_g_AbsCong : forall rho g1 g2, fv_tm_tm_co (mk_g_AbsCong rho g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co (inspect_co g2)).
Parameter fv_tm_tm_co_g_AppCong : forall g1 rho g2, fv_tm_tm_co (g_AppCong g1 rho g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_PiFst : forall g, fv_tm_tm_co (g_PiFst g) = (fv_tm_tm_co g).
Parameter fv_tm_tm_co_g_CPiFst : forall g, fv_tm_tm_co (g_CPiFst g) = (fv_tm_tm_co g).
Parameter fv_tm_tm_co_g_IsoSnd : forall g, fv_tm_tm_co (g_IsoSnd g) = (fv_tm_tm_co g).
Parameter fv_tm_tm_co_g_PiSnd : forall g1 g2, fv_tm_tm_co (g_PiSnd g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_CPiCong : forall g1 g3, fv_tm_tm_co (g_CPiCong g1 g3) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g3).
Parameter fv_tm_tm_co_g_CAbsCong : forall g1 g3 g4, fv_tm_tm_co (g_CAbsCong g1 g3 g4) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g3) \u (fv_tm_tm_co g4).
Parameter fv_tm_tm_co_g_CAppCong : forall g g1 g2, fv_tm_tm_co (g_CAppCong g g1 g2) = (fv_tm_tm_co g) \u (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_CPiSnd : forall g g1 g2, fv_tm_tm_co (g_CPiSnd g g1 g2) = (fv_tm_tm_co g) \u (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_Cast : forall g1 g2, fv_tm_tm_co (g_Cast g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_EqCong : forall g1 A g2, fv_tm_tm_co (g_EqCong g1 A g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_tm A) \u (fv_tm_tm_co g2).
Parameter fv_tm_tm_co_g_IsoConv : forall phi1 phi2 g, fv_tm_tm_co (g_IsoConv phi1 phi2 g) = (fv_tm_tm_constraint phi1) \u (fv_tm_tm_constraint phi2) \u (fv_tm_tm_co g).
Parameter fv_tm_tm_co_g_Eta : forall a, fv_tm_tm_co (g_Eta a) = (fv_tm_tm_tm a).
Parameter fv_tm_tm_co_g_Left : forall g g', fv_tm_tm_co (g_Left g g') = (fv_tm_tm_co g) \u (fv_tm_tm_co g').
Parameter fv_tm_tm_co_g_Right : forall g g', fv_tm_tm_co (g_Right g g') = (fv_tm_tm_co g) \u (fv_tm_tm_co g').
Parameter fv_tm_tm_brs_br_None : fv_tm_tm_brs (br_None ) = {}.
Parameter fv_tm_tm_brs_br_One : forall K a brs5, fv_tm_tm_brs (br_One K a brs5) = (fv_tm_tm_tm a) \u (fv_tm_tm_brs brs5).
Parameter fv_tm_tm_tm_a_Star : fv_tm_tm_tm (a_Star ) = {}.
Parameter fv_tm_tm_tm_a_Var_b : forall nat, fv_tm_tm_tm (a_Var_b nat) = {}.
Parameter fv_tm_tm_tm_a_Var_f : forall x, fv_tm_tm_tm (a_Var_f x) = {{x}}.
Parameter fv_tm_tm_tm_a_Abs : forall rho A b, fv_tm_tm_tm (mk_a_Abs rho A b) = (fv_tm_tm_tm A) \u (fv_tm_tm_tm (inspect_tm b)).
Parameter fv_tm_tm_tm_a_UAbs : forall rho b, fv_tm_tm_tm (mk_a_UAbs rho b) = (fv_tm_tm_tm (inspect_tm b)).
Parameter fv_tm_tm_tm_a_App : forall a rho b, fv_tm_tm_tm (a_App a rho b) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b).
Parameter fv_tm_tm_tm_a_Fam : forall F, fv_tm_tm_tm (a_Fam F) = {}.
Parameter fv_tm_tm_tm_a_Const : forall T, fv_tm_tm_tm (a_Const T) = {}.
Parameter fv_tm_tm_tm_a_Pi : forall rho A B, fv_tm_tm_tm (mk_a_Pi rho A B) = (fv_tm_tm_tm A) \u (fv_tm_tm_tm (inspect_tm B)).
Parameter fv_tm_tm_tm_a_Conv : forall a g, fv_tm_tm_tm (a_Conv a g) = (fv_tm_tm_tm a) \u (fv_tm_tm_co g).
Parameter fv_tm_tm_tm_a_CPi : forall phi B, fv_tm_tm_tm (a_CPi phi B) = (fv_tm_tm_constraint phi) \u (fv_tm_tm_tm B).
Parameter fv_tm_tm_tm_a_CAbs : forall phi b, fv_tm_tm_tm (a_CAbs phi b) = (fv_tm_tm_constraint phi) \u (fv_tm_tm_tm b).
Parameter fv_tm_tm_tm_a_UCAbs : forall b, fv_tm_tm_tm (a_UCAbs b) = (fv_tm_tm_tm b).
Parameter fv_tm_tm_tm_a_CApp : forall a g, fv_tm_tm_tm (a_CApp a g) = (fv_tm_tm_tm a) \u (fv_tm_tm_co g).
Parameter fv_tm_tm_tm_a_Bullet : fv_tm_tm_tm (a_Bullet ) = {}.
Parameter fv_tm_tm_tm_a_DataCon : forall K, fv_tm_tm_tm (a_DataCon K) = {}.
Parameter fv_tm_tm_tm_a_Case : forall a brs5, fv_tm_tm_tm (a_Case a brs5) = (fv_tm_tm_tm a) \u (fv_tm_tm_brs brs5).
Parameter fv_tm_tm_constraint_Eq : forall a b A, fv_tm_tm_constraint (Eq a b A) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b) \u (fv_tm_tm_tm A).
Parameter erase_tm_a_Star : erase_tm (a_Star ) = a_Star.
Parameter erase_tm_a_Var_b : forall n, erase_tm (a_Var_b n) = a_Var_b n.
Parameter erase_tm_a_Var_f : forall x, erase_tm (a_Var_f x) = a_Var_f x.
Parameter erase_tm_a_Abs : forall rho A b, erase_tm (mk_a_Abs rho A b) = mk_a_UAbs rho (scope_tm (erase_tm (inspect_tm b))).
Parameter erase_tm_a_UAbs : forall rho b, erase_tm (mk_a_UAbs rho b) = mk_a_UAbs rho (scope_tm (erase_tm (inspect_tm b))).
Parameter erase_tm_a_App_Rel : forall a b, erase_tm (a_App a Rel b) = a_App (erase_tm a) Rel (erase_tm b).
Parameter erase_tm_a_App_Irrel : forall a b, erase_tm (a_App a Irrel b) = a_App (erase_tm a) Irrel a_Bullet.
Parameter erase_tm_a_Const : forall T, erase_tm (a_Const T) = a_Const T.
Parameter erase_tm_a_Fam : forall F, erase_tm (a_Fam F) = a_Fam F.
Parameter erase_tm_a_Pi : forall rho A B, erase_tm (mk_a_Pi rho A B) = mk_a_Pi rho (erase_tm A) (scope_tm (erase_tm (inspect_tm B))).
Parameter erase_tm_a_Conv : forall a x1, erase_tm (a_Conv a x1) = erase_tm a.
Parameter erase_tm_a_CPi : forall phi B, erase_tm (a_CPi phi B) = a_CPi (erase_constraint phi) (erase_tm B).
Parameter erase_tm_a_CAbs : forall phi b, erase_tm (a_CAbs phi b) = a_UCAbs (erase_tm b).
Parameter erase_tm_a_UCAbs : forall b, erase_tm (a_UCAbs b) = a_UCAbs (erase_tm b).
Parameter erase_tm_a_CApp : forall a g, erase_tm (a_CApp a g) = a_CApp (erase_tm a) g_Triv.
Parameter erase_tm_a_DataCon : forall K, erase_tm (a_DataCon K) = a_Star.
Parameter erase_tm_a_Case : forall a brs, erase_tm (a_Case a brs) = a_Star.
Parameter erase_tm_a_Bullet : erase_tm (a_Bullet ) = a_Bullet.
Parameter erase_brs_br_None : erase_brs (br_None ) = br_None.
Parameter erase_brs_br_One : forall k a y, erase_brs (br_One k a y) = br_One k (erase_tm a) (erase_brs y).
Parameter erase_constraint_Eq : forall A B A1, erase_constraint (Eq A B A1) = Eq (erase_tm A) (erase_tm B) (erase_tm A1).
Parameter map_brs_br_None : forall k f, map_brs k f (br_None ) = br_None.
Parameter map_brs_br_One : forall k f K a brs5, map_brs k f (br_One K a brs5) = br_One K (map_tm k f a) (map_brs k f brs5).
Parameter map_tm_a_Star : forall k f, map_tm k f (a_Star ) = a_Star.
Parameter map_tm_a_Var_b : forall k f i, map_tm k f (a_Var_b i) = f k i.
Parameter map_tm_a_Var_f : forall k f x, map_tm k f (a_Var_f x) = a_Var_f x.
Parameter map_tm_a_Abs : forall k f rho A b, map_tm k f (mk_a_Abs rho A b) = mk_a_Abs rho (map_tm k f A) (scope_tm (map_tm (S k) f (inspect_tm b))).
Parameter map_tm_a_UAbs : forall k f rho b, map_tm k f (mk_a_UAbs rho b) = mk_a_UAbs rho (scope_tm (map_tm (S k) f (inspect_tm b))).
Parameter map_tm_a_App : forall k f a rho b, map_tm k f (a_App a rho b) = a_App (map_tm k f a) rho (map_tm k f b).
Parameter map_tm_a_Fam : forall k f F, map_tm k f (a_Fam F) = a_Fam F.
Parameter map_tm_a_Const : forall k f T, map_tm k f (a_Const T) = a_Const T.
Parameter map_tm_a_Pi : forall k f rho A B, map_tm k f (mk_a_Pi rho A B) = mk_a_Pi rho (map_tm k f A) (scope_tm (map_tm (S k) f (inspect_tm B))).
Parameter map_tm_a_Conv : forall k f a g, map_tm k f (a_Conv a g) = a_Conv (map_tm k f a) (map_co k f g).
Parameter map_tm_a_CPi : forall k f phi B, map_tm k f (a_CPi phi B) = a_CPi (map_constraint k f phi) (map_tm k f B).
Parameter map_tm_a_CAbs : forall k f phi b, map_tm k f (a_CAbs phi b) = a_CAbs (map_constraint k f phi) (map_tm k f b).
Parameter map_tm_a_UCAbs : forall k f b, map_tm k f (a_UCAbs b) = a_UCAbs (map_tm k f b).
Parameter map_tm_a_CApp : forall k f a g, map_tm k f (a_CApp a g) = a_CApp (map_tm k f a) (map_co k f g).
Parameter map_tm_a_Bullet : forall k f, map_tm k f (a_Bullet ) = a_Bullet.
Parameter map_tm_a_DataCon : forall k f K, map_tm k f (a_DataCon K) = a_DataCon K.
Parameter map_tm_a_Case : forall k f a brs5, map_tm k f (a_Case a brs5) = a_Case (map_tm k f a) (map_brs k f brs5).
Parameter map_constraint_Eq : forall k f a b A, map_constraint k f (Eq a b A) = Eq (map_tm k f a) (map_tm k f b) (map_tm k f A).
Parameter map_co_g_Triv : forall k f, map_co k f (g_Triv ) = g_Triv.
Parameter map_co_g_Var_b : forall k f nat, map_co k f (g_Var_b nat) = g_Var_b nat.
Parameter map_co_g_Var_f : forall k f c, map_co k f (g_Var_f c) = g_Var_f c.
Parameter map_co_g_Beta : forall k f a b, map_co k f (g_Beta a b) = g_Beta (map_tm k f a) (map_tm k f b).
Parameter map_co_g_Refl : forall k f a, map_co k f (g_Refl a) = g_Refl (map_tm k f a).
Parameter map_co_g_Refl2 : forall k f a b g, map_co k f (g_Refl2 a b g) = g_Refl2 (map_tm k f a) (map_tm k f b) (map_co k f g).
Parameter map_co_g_Sym : forall k f g, map_co k f (g_Sym g) = g_Sym (map_co k f g).
Parameter map_co_g_Trans : forall k f g1 g2, map_co k f (g_Trans g1 g2) = g_Trans (map_co k f g1) (map_co k f g2).
Parameter map_co_g_PiCong : forall k f rho g1 g2, map_co k f (mk_g_PiCong rho g1 g2) = mk_g_PiCong rho (map_co k f g1) (scope_co (map_co (S k) f (inspect_co g2))).
Parameter map_co_g_AbsCong : forall k f rho g1 g2, map_co k f (mk_g_AbsCong rho g1 g2) = mk_g_AbsCong rho (map_co k f g1) (scope_co (map_co (S k) f (inspect_co g2))).
Parameter map_co_g_AppCong : forall k f g1 rho g2, map_co k f (g_AppCong g1 rho g2) = g_AppCong (map_co k f g1) rho (map_co k f g2).
Parameter map_co_g_PiFst : forall k f g, map_co k f (g_PiFst g) = g_PiFst (map_co k f g).
Parameter map_co_g_CPiFst : forall k f g, map_co k f (g_CPiFst g) = g_CPiFst (map_co k f g).
Parameter map_co_g_IsoSnd : forall k f g, map_co k f (g_IsoSnd g) = g_IsoSnd (map_co k f g).
Parameter map_co_g_PiSnd : forall k f g1 g2, map_co k f (g_PiSnd g1 g2) = g_PiSnd (map_co k f g1) (map_co k f g2).
Parameter map_co_g_CPiCong : forall k f g1 g3, map_co k f (g_CPiCong g1 g3) = g_CPiCong (map_co k f g1) (map_co k f g3).
Parameter map_co_g_CAbsCong : forall k f g1 g3 g4, map_co k f (g_CAbsCong g1 g3 g4) = g_CAbsCong (map_co k f g1) (map_co k f g3) (map_co k f g4).
Parameter map_co_g_CAppCong : forall k f g g1 g2, map_co k f (g_CAppCong g g1 g2) = g_CAppCong (map_co k f g) (map_co k f g1) (map_co k f g2).
Parameter map_co_g_CPiSnd : forall k f g g1 g2, map_co k f (g_CPiSnd g g1 g2) = g_CPiSnd (map_co k f g) (map_co k f g1) (map_co k f g2).
Parameter map_co_g_Cast : forall k f g1 g2, map_co k f (g_Cast g1 g2) = g_Cast (map_co k f g1) (map_co k f g2).
Parameter map_co_g_EqCong : forall k f g1 A g2, map_co k f (g_EqCong g1 A g2) = g_EqCong (map_co k f g1) (map_tm k f A) (map_co k f g2).
Parameter map_co_g_IsoConv : forall k f phi1 phi2 g, map_co k f (g_IsoConv phi1 phi2 g) = g_IsoConv (map_constraint k f phi1) (map_constraint k f phi2) (map_co k f g).
Parameter map_co_g_Eta : forall k f a, map_co k f (g_Eta a) = g_Eta (map_tm k f a).
Parameter map_co_g_Left : forall k f g g', map_co k f (g_Left g g') = g_Left (map_co k f g) (map_co k f g').
Parameter map_co_g_Right : forall k f g g', map_co k f (g_Right g g') = g_Right (map_co k f g) (map_co k f g').
Parameter bind_as_scope_tm : forall f, bind_tm f = scope_tm (f (fun d i => a_Var_b (S d + i)) a_Var_b).
Parameter bind_as_scope_co : forall f, bind_co f = scope_co (f (fun d i => a_Var_b (S d + i)) a_Var_b).
Parameter syntax_ind : forall (P0 : tm -> Prop) (P1 : brs -> Prop) (P2 : co -> Prop) (P3 : constraint -> Prop),
  (P0 (a_Star)) ->
  (forall (x0:nat), P0 (a_Var_b x0)) ->
  (forall (x0:tmvar), P0 (a_Var_f x0)) ->
  (forall (x0:relflag), forall (x1:tm), P0 x1 -> forall (x2:tm_scope), P0 (inspect_tm x2) -> P0 (mk_a_Abs x0 x1 x2)) ->
  (forall (x0:relflag), forall (x1:tm_scope), P0 (inspect_tm x1) -> P0 (mk_a_UAbs x0 x1)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:relflag), forall (x2:tm), P0 x2 -> P0 (a_App x0 x1 x2)) ->
  (forall (x0:tyfam), P0 (a_Fam x0)) ->
  (forall (x0:const), P0 (a_Const x0)) ->
  (forall (x0:relflag), forall (x1:tm), P0 x1 -> forall (x2:tm_scope), P0 (inspect_tm x2) -> P0 (mk_a_Pi x0 x1 x2)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:co), P2 x1 -> P0 (a_Conv x0 x1)) ->
  (forall (x0:constraint), P3 x0 -> forall (x1:tm), P0 x1 -> P0 (a_CPi x0 x1)) ->
  (forall (x0:constraint), P3 x0 -> forall (x1:tm), P0 x1 -> P0 (a_CAbs x0 x1)) ->
  (forall (x0:tm), P0 x0 -> P0 (a_UCAbs x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:co), P2 x1 -> P0 (a_CApp x0 x1)) ->
  (P0 (a_Bullet)) ->
  (forall (x0:datacon), P0 (a_DataCon x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:brs), P1 x1 -> P0 (a_Case x0 x1)) ->
  (P1 (br_None)) ->
  (forall (x0:datacon), forall (x1:tm), P0 x1 -> forall (x2:brs), P1 x2 -> P1 (br_One x0 x1 x2)) ->
  (P2 (g_Triv)) ->
  (forall (x0:nat), P2 (g_Var_b x0)) ->
  (forall (x0:covar), P2 (g_Var_f x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:tm), P0 x1 -> P2 (g_Beta x0 x1)) ->
  (forall (x0:tm), P0 x0 -> P2 (g_Refl x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:tm), P0 x1 -> forall (x2:co), P2 x2 -> P2 (g_Refl2 x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> P2 (g_Sym x0)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Trans x0 x1)) ->
  (forall (x0:relflag), forall (x1:co), P2 x1 -> forall (x2:co_scope), P2 (inspect_co x2) -> P2 (mk_g_PiCong x0 x1 x2)) ->
  (forall (x0:relflag), forall (x1:co), P2 x1 -> forall (x2:co_scope), P2 (inspect_co x2) -> P2 (mk_g_AbsCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:relflag), forall (x2:co), P2 x2 -> P2 (g_AppCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> P2 (g_PiFst x0)) ->
  (forall (x0:co), P2 x0 -> P2 (g_CPiFst x0)) ->
  (forall (x0:co), P2 x0 -> P2 (g_IsoSnd x0)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_PiSnd x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_CPiCong x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> forall (x2:co), P2 x2 -> P2 (g_CAbsCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> forall (x2:co), P2 x2 -> P2 (g_CAppCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> forall (x2:co), P2 x2 -> P2 (g_CPiSnd x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Cast x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:tm), P0 x1 -> forall (x2:co), P2 x2 -> P2 (g_EqCong x0 x1 x2)) ->
  (forall (x0:constraint), P3 x0 -> forall (x1:constraint), P3 x1 -> forall (x2:co), P2 x2 -> P2 (g_IsoConv x0 x1 x2)) ->
  (forall (x0:tm), P0 x0 -> P2 (g_Eta x0)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Left x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Right x0 x1)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:tm), P0 x1 -> forall (x2:tm), P0 x2 -> P3 (Eq x0 x1 x2)) ->
  (forall x, P0 x) /\ (forall x, P1 x) /\ (forall x, P2 x) /\ (forall x, P3 x).
Definition valid_tm_body f := exists b, forall outer formal, f outer formal = run_tm b outer formal.
Parameter run_bind_tm : forall f, valid_tm_body f ->
  forall outer formal, run_tm (bind_tm f) outer formal = f outer formal.
Definition valid_co_body f := exists b, forall outer formal, f outer formal = run_co b outer formal.
Parameter run_bind_co : forall f, valid_co_body f ->
  forall outer formal, run_co (bind_co f) outer formal = f outer formal.
End BindingInterface.

Module Export Binding : BindingInterface.
Module R.
Inductive tm : Set :=  (*r types and kinds *)
 | a_Star : tm
 | a_Var_b (_:nat)
 | a_Var_f (x:tmvar)
 | a_Abs (rho:relflag) (A:tm) (b:tm)
 | a_UAbs (rho:relflag) (b:tm)
 | a_App (a:tm) (rho:relflag) (b:tm)
 | a_Fam (F:tyfam)
 | a_Const (T:const)
 | a_Pi (rho:relflag) (A:tm) (B:tm)
 | a_Conv (a:tm) (g:co)
 | a_CPi (phi:constraint) (B:tm)
 | a_CAbs (phi:constraint) (b:tm)
 | a_UCAbs (b:tm)
 | a_CApp (a:tm) (g:co)
 | a_Bullet : tm
 | a_DataCon (K:datacon)
 | a_Case (a:tm) (brs5:brs)
with brs : Set :=  (*r case branches *)
 | br_None : brs
 | br_One (K:datacon) (a:tm) (brs5:brs)
with co : Set :=  (*r explicit coercions *)
 | g_Triv : co
 | g_Var_b (_:nat)
 | g_Var_f (c:covar)
 | g_Beta (a:tm) (b:tm)
 | g_Refl (a:tm)
 | g_Refl2 (a:tm) (b:tm) (g:co)
 | g_Sym (g:co)
 | g_Trans (g1:co) (g2:co)
 | g_PiCong (rho:relflag) (g1:co) (g2:co)
 | g_AbsCong (rho:relflag) (g1:co) (g2:co)
 | g_AppCong (g1:co) (rho:relflag) (g2:co)
 | g_PiFst (g:co)
 | g_CPiFst (g:co)
 | g_IsoSnd (g:co)
 | g_PiSnd (g1:co) (g2:co)
 | g_CPiCong (g1:co) (g3:co)
 | g_CAbsCong (g1:co) (g3:co) (g4:co)
 | g_CAppCong (g:co) (g1:co) (g2:co)
 | g_CPiSnd (g:co) (g1:co) (g2:co)
 | g_Cast (g1:co) (g2:co)
 | g_EqCong (g1:co) (A:tm) (g2:co)
 | g_IsoConv (phi1:constraint) (phi2:constraint) (g:co)
 | g_Eta (a:tm)
 | g_Left (g:co) (g':co)
 | g_Right (g:co) (g':co)
with constraint : Set :=  (*r props *)
 | Eq (a:tm) (b:tm) (A:tm).


Fixpoint open_brs_wrt_tm_rec (k:nat) (a5:tm) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5)
end
with open_tm_wrt_tm_rec (k:nat) (a5:tm) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_Star => a_Star
  | (a_Var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => a_Var_b nat
        | inleft (right _) => a5
        | inright _ => a_Var_b (nat - 1)
      end
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (S k) a5 b)
  | (a_UAbs rho b) => a_UAbs rho (open_tm_wrt_tm_rec (S k) a5 b)
  | (a_App a rho b) => a_App (open_tm_wrt_tm_rec k a5 a) rho (open_tm_wrt_tm_rec k a5 b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (S k) a5 B)
  | (a_Conv a g) => a_Conv (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g)
  | (a_CPi phi B) => a_CPi (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 B)
  | (a_CAbs phi b) => a_CAbs (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 b)
  | (a_UCAbs b) => a_UCAbs (open_tm_wrt_tm_rec k a5 b)
  | (a_CApp a g) => a_CApp (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5)
end
with open_constraint_wrt_tm_rec (k:nat) (a5:tm) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_tm_wrt_tm_rec k a5 A)
end
with open_co_wrt_tm_rec (k:nat) (a5:tm) (g_5:co) {struct g_5}: co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => g_Var_b nat
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b)
  | (g_Refl a) => g_Refl (open_tm_wrt_tm_rec k a5 a)
  | (g_Refl2 a b g) => g_Refl2 (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_co_wrt_tm_rec k a5 g)
  | (g_Sym g) => g_Sym (open_co_wrt_tm_rec k a5 g)
  | (g_Trans g1 g2) => g_Trans (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (S k) a5 g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (S k) a5 g2)
  | (g_AppCong g1 rho g2) => g_AppCong (open_co_wrt_tm_rec k a5 g1) rho (open_co_wrt_tm_rec k a5 g2)
  | (g_PiFst g) => g_PiFst (open_co_wrt_tm_rec k a5 g)
  | (g_CPiFst g) => g_CPiFst (open_co_wrt_tm_rec k a5 g)
  | (g_IsoSnd g) => g_IsoSnd (open_co_wrt_tm_rec k a5 g)
  | (g_PiSnd g1 g2) => g_PiSnd (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_CPiCong g1 g3) => g_CPiCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3) (open_co_wrt_tm_rec k a5 g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_Cast g1 g2) => g_Cast (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_EqCong g1 A g2) => g_EqCong (open_co_wrt_tm_rec k a5 g1) (open_tm_wrt_tm_rec k a5 A) (open_co_wrt_tm_rec k a5 g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (open_constraint_wrt_tm_rec k a5 phi1) (open_constraint_wrt_tm_rec k a5 phi2) (open_co_wrt_tm_rec k a5 g)
  | (g_Eta a) => g_Eta (open_tm_wrt_tm_rec k a5 a)
  | (g_Left g g') => g_Left (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g')
  | (g_Right g g') => g_Right (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g')
end.

Fixpoint open_brs_wrt_co_rec (k:nat) (g5:co) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5)
end
with open_tm_wrt_co_rec (k:nat) (g5:co) (a5:tm) {struct a5}: tm :=
  match a5 with
  | a_Star => a_Star
  | (a_Var_b nat) => a_Var_b nat
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 b)
  | (a_UAbs rho b) => a_UAbs rho (open_tm_wrt_co_rec k g5 b)
  | (a_App a rho b) => a_App (open_tm_wrt_co_rec k g5 a) rho (open_tm_wrt_co_rec k g5 b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 B)
  | (a_Conv a g) => a_Conv (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g)
  | (a_CPi phi B) => a_CPi (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (S k) g5 B)
  | (a_CAbs phi b) => a_CAbs (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (S k) g5 b)
  | (a_UCAbs b) => a_UCAbs (open_tm_wrt_co_rec (S k) g5 b)
  | (a_CApp a g) => a_CApp (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5)
end
with open_constraint_wrt_co_rec (k:nat) (g5:co) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (open_tm_wrt_co_rec k g5 a) (open_tm_wrt_co_rec k g5 b) (open_tm_wrt_co_rec k g5 A)
end
with open_co_wrt_co_rec (k:nat) (g_5:co) (g__6:co) {struct g__6}: co :=
  match g__6 with
  | g_Triv => g_Triv
  | (g_Var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => g_Var_b nat
        | inleft (right _) => g_5
        | inright _ => g_Var_b (nat - 1)
      end
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b)
  | (g_Refl a) => g_Refl (open_tm_wrt_co_rec k g_5 a)
  | (g_Refl2 a b g) => g_Refl2 (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b) (open_co_wrt_co_rec k g_5 g)
  | (g_Sym g) => g_Sym (open_co_wrt_co_rec k g_5 g)
  | (g_Trans g1 g2) => g_Trans (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_AppCong g1 rho g2) => g_AppCong (open_co_wrt_co_rec k g_5 g1) rho (open_co_wrt_co_rec k g_5 g2)
  | (g_PiFst g) => g_PiFst (open_co_wrt_co_rec k g_5 g)
  | (g_CPiFst g) => g_CPiFst (open_co_wrt_co_rec k g_5 g)
  | (g_IsoSnd g) => g_IsoSnd (open_co_wrt_co_rec k g_5 g)
  | (g_PiSnd g1 g2) => g_PiSnd (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_CPiCong g1 g3) => g_CPiCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (S k) g_5 g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (S k) g_5 g3) (open_co_wrt_co_rec k g_5 g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_Cast g1 g2) => g_Cast (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_EqCong g1 A g2) => g_EqCong (open_co_wrt_co_rec k g_5 g1) (open_tm_wrt_co_rec k g_5 A) (open_co_wrt_co_rec k g_5 g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (open_constraint_wrt_co_rec k g_5 phi1) (open_constraint_wrt_co_rec k g_5 phi2) (open_co_wrt_co_rec k g_5 g)
  | (g_Eta a) => g_Eta (open_tm_wrt_co_rec k g_5 a)
  | (g_Left g g') => g_Left (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g')
  | (g_Right g g') => g_Right (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g')
end.

Definition open_tm_wrt_co g5 a5 := open_tm_wrt_co_rec 0 a5 g5.

Definition open_co_wrt_tm a5 g_5 := open_co_wrt_tm_rec 0 g_5 a5.

Definition open_tm_wrt_tm a5 a_6 := open_tm_wrt_tm_rec 0 a_6 a5.

Definition open_co_wrt_co g_5 g__6 := open_co_wrt_co_rec 0 g__6 g_5.


Fixpoint fv_tm_tm_co (g_5:co) : vars :=
  match g_5 with
  | g_Triv => {}
  | (g_Var_b nat) => {}
  | (g_Var_f c) => {}
  | (g_Beta a b) => (fv_tm_tm_tm a) \u (fv_tm_tm_tm b)
  | (g_Refl a) => (fv_tm_tm_tm a)
  | (g_Refl2 a b g) => (fv_tm_tm_tm a) \u (fv_tm_tm_tm b) \u (fv_tm_tm_co g)
  | (g_Sym g) => (fv_tm_tm_co g)
  | (g_Trans g1 g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_PiCong rho g1 g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_AbsCong rho g1 g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_AppCong g1 rho g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_PiFst g) => (fv_tm_tm_co g)
  | (g_CPiFst g) => (fv_tm_tm_co g)
  | (g_IsoSnd g) => (fv_tm_tm_co g)
  | (g_PiSnd g1 g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_CPiCong g1 g3) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g3)
  | (g_CAbsCong g1 g3 g4) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g3) \u (fv_tm_tm_co g4)
  | (g_CAppCong g g1 g2) => (fv_tm_tm_co g) \u (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_CPiSnd g g1 g2) => (fv_tm_tm_co g) \u (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_Cast g1 g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_co g2)
  | (g_EqCong g1 A g2) => (fv_tm_tm_co g1) \u (fv_tm_tm_tm A) \u (fv_tm_tm_co g2)
  | (g_IsoConv phi1 phi2 g) => (fv_tm_tm_constraint phi1) \u (fv_tm_tm_constraint phi2) \u (fv_tm_tm_co g)
  | (g_Eta a) => (fv_tm_tm_tm a)
  | (g_Left g g') => (fv_tm_tm_co g) \u (fv_tm_tm_co g')
  | (g_Right g g') => (fv_tm_tm_co g) \u (fv_tm_tm_co g')
end
with fv_tm_tm_brs (brs_6:brs) : vars :=
  match brs_6 with
  | br_None => {}
  | (br_One K a brs5) => (fv_tm_tm_tm a) \u (fv_tm_tm_brs brs5)
end
with fv_tm_tm_tm (a5:tm) : vars :=
  match a5 with
  | a_Star => {}
  | (a_Var_b nat) => {}
  | (a_Var_f x) => {{x}}
  | (a_Abs rho A b) => (fv_tm_tm_tm A) \u (fv_tm_tm_tm b)
  | (a_UAbs rho b) => (fv_tm_tm_tm b)
  | (a_App a rho b) => (fv_tm_tm_tm a) \u (fv_tm_tm_tm b)
  | (a_Fam F) => {}
  | (a_Const T) => {}
  | (a_Pi rho A B) => (fv_tm_tm_tm A) \u (fv_tm_tm_tm B)
  | (a_Conv a g) => (fv_tm_tm_tm a) \u (fv_tm_tm_co g)
  | (a_CPi phi B) => (fv_tm_tm_constraint phi) \u (fv_tm_tm_tm B)
  | (a_CAbs phi b) => (fv_tm_tm_constraint phi) \u (fv_tm_tm_tm b)
  | (a_UCAbs b) => (fv_tm_tm_tm b)
  | (a_CApp a g) => (fv_tm_tm_tm a) \u (fv_tm_tm_co g)
  | a_Bullet => {}
  | (a_DataCon K) => {}
  | (a_Case a brs5) => (fv_tm_tm_tm a) \u (fv_tm_tm_brs brs5)
end
with fv_tm_tm_constraint (phi5:constraint) : vars :=
  match phi5 with
  | (Eq a b A) => (fv_tm_tm_tm a) \u (fv_tm_tm_tm b) \u (fv_tm_tm_tm A)
end.

Fixpoint erase_tm (a : tm) : tm :=
   match a with
   | a_Star    => a_Star
   | a_Var_b n => a_Var_b n
   | a_Var_f x => a_Var_f x
   | a_Abs rho A b => a_UAbs rho (erase_tm b)
   | a_UAbs rho b => a_UAbs rho (erase_tm b)
   | a_App a Rel b => a_App (erase_tm a) Rel (erase_tm b)
   | a_App a Irrel b => a_App (erase_tm a) Irrel a_Bullet
   | a_Const T => a_Const T
   | a_Fam F => a_Fam F
   | a_Pi rho A B => a_Pi rho (erase_tm A) (erase_tm B)
   | a_Conv a _ => erase_tm a
   | a_CPi phi B => a_CPi (erase_constraint phi) (erase_tm B)
   | a_CAbs phi b => a_UCAbs (erase_tm b)
   | a_UCAbs b => a_UCAbs (erase_tm b)
   | a_CApp a g => a_CApp (erase_tm a) g_Triv
   | a_DataCon K => a_Star  (* a_DataCon K *)
   | a_Case a brs => a_Star (* a_Case (erase_tm a) (erase_brs brs) *)
   | a_Bullet => a_Bullet
   end
with erase_brs (x : brs) : brs :=
   match x with
   | br_None => br_None
   | br_One k a y => br_One k (erase_tm a) (erase_brs y)
   end
with erase_constraint (phi : constraint) : constraint :=
   match phi with
   | Eq A B A1 => Eq (erase_tm A) (erase_tm B) (erase_tm A1)
   end.


Fixpoint map_brs (k:nat) (f:nat -> nat -> tm) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (map_tm k f a) (map_brs k f brs5)
end
with map_tm (k:nat) (f:nat -> nat -> tm) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_Star => a_Star
  | a_Var_b i => f k i
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (map_tm k f A) (map_tm (S k) f b)
  | (a_UAbs rho b) => a_UAbs rho (map_tm (S k) f b)
  | (a_App a rho b) => a_App (map_tm k f a) rho (map_tm k f b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (map_tm k f A) (map_tm (S k) f B)
  | (a_Conv a g) => a_Conv (map_tm k f a) (map_co k f g)
  | (a_CPi phi B) => a_CPi (map_constraint k f phi) (map_tm k f B)
  | (a_CAbs phi b) => a_CAbs (map_constraint k f phi) (map_tm k f b)
  | (a_UCAbs b) => a_UCAbs (map_tm k f b)
  | (a_CApp a g) => a_CApp (map_tm k f a) (map_co k f g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (map_tm k f a) (map_brs k f brs5)
end
with map_constraint (k:nat) (f:nat -> nat -> tm) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (map_tm k f a) (map_tm k f b) (map_tm k f A)
end
with map_co (k:nat) (f:nat -> nat -> tm) (g_5:co) {struct g_5}: co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => g_Var_b nat
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (map_tm k f a) (map_tm k f b)
  | (g_Refl a) => g_Refl (map_tm k f a)
  | (g_Refl2 a b g) => g_Refl2 (map_tm k f a) (map_tm k f b) (map_co k f g)
  | (g_Sym g) => g_Sym (map_co k f g)
  | (g_Trans g1 g2) => g_Trans (map_co k f g1) (map_co k f g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (map_co k f g1) (map_co (S k) f g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (map_co k f g1) (map_co (S k) f g2)
  | (g_AppCong g1 rho g2) => g_AppCong (map_co k f g1) rho (map_co k f g2)
  | (g_PiFst g) => g_PiFst (map_co k f g)
  | (g_CPiFst g) => g_CPiFst (map_co k f g)
  | (g_IsoSnd g) => g_IsoSnd (map_co k f g)
  | (g_PiSnd g1 g2) => g_PiSnd (map_co k f g1) (map_co k f g2)
  | (g_CPiCong g1 g3) => g_CPiCong (map_co k f g1) (map_co k f g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (map_co k f g1) (map_co k f g3) (map_co k f g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (map_co k f g) (map_co k f g1) (map_co k f g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (map_co k f g) (map_co k f g1) (map_co k f g2)
  | (g_Cast g1 g2) => g_Cast (map_co k f g1) (map_co k f g2)
  | (g_EqCong g1 A g2) => g_EqCong (map_co k f g1) (map_tm k f A) (map_co k f g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (map_constraint k f phi1) (map_constraint k f phi2) (map_co k f g)
  | (g_Eta a) => g_Eta (map_tm k f a)
  | (g_Left g g') => g_Left (map_co k f g) (map_co k f g')
  | (g_Right g g') => g_Right (map_co k f g) (map_co k f g')
end.


(* Contextual HOAS: callbacks know the distance to the binder they refer
   to. This keeps the original opening behaviour on raw, open arguments.
   Coercion variables use the independent original index space. *)
Definition slots (outside:nat -> nat -> tm) (formal:nat -> tm) d i :=
 match lt_eq_lt_dec i d with
 | inleft (left _) => a_Var_b i
 | inleft (right _) => formal d
 | inright _ => outside d (i - S d)
 end.
Definition inspect_outer d i := a_Var_b (S d + i).
Definition inspect_formal := a_Var_b.
Definition run_tm body outer formal := map_tm 0 (slots outer formal) body.
Definition run_co body outer formal := map_co 0 (slots outer formal) body.
Definition bind_tm (f:(nat -> nat -> tm) -> (nat -> tm) -> tm) := f inspect_outer inspect_formal.
Definition bind_co (f:(nat -> nat -> tm) -> (nat -> tm) -> co) := f inspect_outer inspect_formal.

Definition apply_term body u :=
  run_tm body (fun d i => a_Var_b (d+i)) (fun _ => u).
Definition apply_coercion body u :=
  run_co body (fun d i => a_Var_b (d+i)) (fun _ => u).
Definition old_slot u d i :=
  match lt_eq_lt_dec i d with
  | inleft (left _) => a_Var_b i
  | inleft (right _) => u
  | inright _ => a_Var_b (i-1)
  end.

Scheme map_tm_ind := Induction for tm Sort Prop
 with map_brs_ind := Induction for brs Sort Prop
 with map_co_ind := Induction for co Sort Prop
 with map_constraint_ind := Induction for constraint Sort Prop.
Combined Scheme all_map_ind from map_tm_ind, map_brs_ind, map_co_ind, map_constraint_ind.

Lemma map_id f (F : forall d i, f d i = a_Var_b i) :
 (forall t d, map_tm d f t = t) /\
 (forall b d, map_brs d f b = b) /\
 (forall c d, map_co d f c = c) /\
 (forall p d, map_constraint d f p = p).
Proof. apply all_map_ind; intros; cbn; try rewrite F; f_equal; auto. Qed.

Lemma inspect_slots d i : slots inspect_outer inspect_formal d i = a_Var_b i.
Proof.
 unfold slots,inspect_outer,inspect_formal.
 destruct (lt_eq_lt_dec i d) as [[LT|EQ]|GT]; [reflexivity|now subst|f_equal;lia].
Qed.
Lemma bind_run_tm body : bind_tm (run_tm body) = body.
Proof. exact (proj1 (map_id _ inspect_slots) body 0). Qed.
Lemma bind_run_co body : bind_co (run_co body) = body.
Proof. exact (proj1 (proj2 (proj2 (map_id _ inspect_slots))) body 0). Qed.

Lemma map_preserves_opening f u (F : forall d i, f d i = old_slot u d i) :
 (forall t d, map_tm d f t = open_tm_wrt_tm_rec d u t) /\
 (forall b d, map_brs d f b = open_brs_wrt_tm_rec d u b) /\
 (forall c d, map_co d f c = open_co_wrt_tm_rec d u c) /\
 (forall p d, map_constraint d f p = open_constraint_wrt_tm_rec d u p).
Proof. apply all_map_ind; intros; cbn; try rewrite F; f_equal; auto. Qed.
Lemma argument_slots u d i :
 slots (fun d' i' => a_Var_b (d'+i')) (fun _ => u) d i = old_slot u d i.
Proof.
 unfold slots,old_slot.
 destruct (lt_eq_lt_dec i d) as [[LT|EQ]|GT]; [reflexivity|reflexivity|f_equal;lia].
Qed.
Lemma apply_term_agrees b u : apply_term b u = open_tm_wrt_tm b u.
Proof. exact (proj1 (map_preserves_opening _ _ (argument_slots u)) b 0). Qed.
Lemma apply_coercion_agrees b u : apply_coercion b u = open_co_wrt_tm b u.
Proof. exact (proj1 (proj2 (proj2 (map_preserves_opening _ _ (argument_slots u)))) b 0). Qed.


End R.
Definition tm := R.tm.
Definition brs := R.brs.
Definition co := R.co.
Definition constraint := R.constraint.
Definition tm_scope := tm.
Definition scope_tm (x:tm) : tm_scope := x.
Definition inspect_tm (x:tm_scope) : tm := x.
Definition bind_tm f : tm_scope := R.bind_tm f.
Definition run_tm (x:tm_scope) := R.run_tm x.
Definition apply_tm (x:tm_scope) := R.apply_term x.
Definition co_scope := co.
Definition scope_co (x:co) : co_scope := x.
Definition inspect_co (x:co_scope) : co := x.
Definition bind_co f : co_scope := R.bind_co f.
Definition run_co (x:co_scope) := R.run_co x.
Definition apply_co (x:co_scope) := R.apply_coercion x.

Definition a_Star := R.a_Star.
Definition a_Var_b := R.a_Var_b.
Definition a_Var_f := R.a_Var_f.
Definition mk_a_Abs := R.a_Abs.
Definition mk_a_UAbs := R.a_UAbs.
Definition a_App := R.a_App.
Definition a_Fam := R.a_Fam.
Definition a_Const := R.a_Const.
Definition mk_a_Pi := R.a_Pi.
Definition a_Conv := R.a_Conv.
Definition a_CPi := R.a_CPi.
Definition a_CAbs := R.a_CAbs.
Definition a_UCAbs := R.a_UCAbs.
Definition a_CApp := R.a_CApp.
Definition a_Bullet := R.a_Bullet.
Definition a_DataCon := R.a_DataCon.
Definition a_Case := R.a_Case.
Definition view_tm (x:tm) : shape_tm tm brs co constraint tm_scope co_scope := match x with
 | R.a_Star  => shape_a_Star 
 | R.a_Var_b x0 => shape_a_Var_b x0
 | R.a_Var_f x0 => shape_a_Var_f x0
 | R.a_Abs x0 x1 x2 => shape_a_Abs x0 x1 x2
 | R.a_UAbs x0 x1 => shape_a_UAbs x0 x1
 | R.a_App x0 x1 x2 => shape_a_App x0 x1 x2
 | R.a_Fam x0 => shape_a_Fam x0
 | R.a_Const x0 => shape_a_Const x0
 | R.a_Pi x0 x1 x2 => shape_a_Pi x0 x1 x2
 | R.a_Conv x0 x1 => shape_a_Conv x0 x1
 | R.a_CPi x0 x1 => shape_a_CPi x0 x1
 | R.a_CAbs x0 x1 => shape_a_CAbs x0 x1
 | R.a_UCAbs x0 => shape_a_UCAbs x0
 | R.a_CApp x0 x1 => shape_a_CApp x0 x1
 | R.a_Bullet  => shape_a_Bullet 
 | R.a_DataCon x0 => shape_a_DataCon x0
 | R.a_Case x0 x1 => shape_a_Case x0 x1
end.
Definition make_tm (x:shape_tm tm brs co constraint tm_scope co_scope) : tm := match x with
 | shape_a_Star  => a_Star 
 | shape_a_Var_b x0 => a_Var_b x0
 | shape_a_Var_f x0 => a_Var_f x0
 | shape_a_Abs x0 x1 x2 => mk_a_Abs x0 x1 x2
 | shape_a_UAbs x0 x1 => mk_a_UAbs x0 x1
 | shape_a_App x0 x1 x2 => a_App x0 x1 x2
 | shape_a_Fam x0 => a_Fam x0
 | shape_a_Const x0 => a_Const x0
 | shape_a_Pi x0 x1 x2 => mk_a_Pi x0 x1 x2
 | shape_a_Conv x0 x1 => a_Conv x0 x1
 | shape_a_CPi x0 x1 => a_CPi x0 x1
 | shape_a_CAbs x0 x1 => a_CAbs x0 x1
 | shape_a_UCAbs x0 => a_UCAbs x0
 | shape_a_CApp x0 x1 => a_CApp x0 x1
 | shape_a_Bullet  => a_Bullet 
 | shape_a_DataCon x0 => a_DataCon x0
 | shape_a_Case x0 x1 => a_Case x0 x1
end.
Definition br_None := R.br_None.
Definition br_One := R.br_One.
Definition view_brs (x:brs) : shape_brs tm brs co constraint tm_scope co_scope := match x with
 | R.br_None  => shape_br_None 
 | R.br_One x0 x1 x2 => shape_br_One x0 x1 x2
end.
Definition make_brs (x:shape_brs tm brs co constraint tm_scope co_scope) : brs := match x with
 | shape_br_None  => br_None 
 | shape_br_One x0 x1 x2 => br_One x0 x1 x2
end.
Definition g_Triv := R.g_Triv.
Definition g_Var_b := R.g_Var_b.
Definition g_Var_f := R.g_Var_f.
Definition g_Beta := R.g_Beta.
Definition g_Refl := R.g_Refl.
Definition g_Refl2 := R.g_Refl2.
Definition g_Sym := R.g_Sym.
Definition g_Trans := R.g_Trans.
Definition mk_g_PiCong := R.g_PiCong.
Definition mk_g_AbsCong := R.g_AbsCong.
Definition g_AppCong := R.g_AppCong.
Definition g_PiFst := R.g_PiFst.
Definition g_CPiFst := R.g_CPiFst.
Definition g_IsoSnd := R.g_IsoSnd.
Definition g_PiSnd := R.g_PiSnd.
Definition g_CPiCong := R.g_CPiCong.
Definition g_CAbsCong := R.g_CAbsCong.
Definition g_CAppCong := R.g_CAppCong.
Definition g_CPiSnd := R.g_CPiSnd.
Definition g_Cast := R.g_Cast.
Definition g_EqCong := R.g_EqCong.
Definition g_IsoConv := R.g_IsoConv.
Definition g_Eta := R.g_Eta.
Definition g_Left := R.g_Left.
Definition g_Right := R.g_Right.
Definition view_co (x:co) : shape_co tm brs co constraint tm_scope co_scope := match x with
 | R.g_Triv  => shape_g_Triv 
 | R.g_Var_b x0 => shape_g_Var_b x0
 | R.g_Var_f x0 => shape_g_Var_f x0
 | R.g_Beta x0 x1 => shape_g_Beta x0 x1
 | R.g_Refl x0 => shape_g_Refl x0
 | R.g_Refl2 x0 x1 x2 => shape_g_Refl2 x0 x1 x2
 | R.g_Sym x0 => shape_g_Sym x0
 | R.g_Trans x0 x1 => shape_g_Trans x0 x1
 | R.g_PiCong x0 x1 x2 => shape_g_PiCong x0 x1 x2
 | R.g_AbsCong x0 x1 x2 => shape_g_AbsCong x0 x1 x2
 | R.g_AppCong x0 x1 x2 => shape_g_AppCong x0 x1 x2
 | R.g_PiFst x0 => shape_g_PiFst x0
 | R.g_CPiFst x0 => shape_g_CPiFst x0
 | R.g_IsoSnd x0 => shape_g_IsoSnd x0
 | R.g_PiSnd x0 x1 => shape_g_PiSnd x0 x1
 | R.g_CPiCong x0 x1 => shape_g_CPiCong x0 x1
 | R.g_CAbsCong x0 x1 x2 => shape_g_CAbsCong x0 x1 x2
 | R.g_CAppCong x0 x1 x2 => shape_g_CAppCong x0 x1 x2
 | R.g_CPiSnd x0 x1 x2 => shape_g_CPiSnd x0 x1 x2
 | R.g_Cast x0 x1 => shape_g_Cast x0 x1
 | R.g_EqCong x0 x1 x2 => shape_g_EqCong x0 x1 x2
 | R.g_IsoConv x0 x1 x2 => shape_g_IsoConv x0 x1 x2
 | R.g_Eta x0 => shape_g_Eta x0
 | R.g_Left x0 x1 => shape_g_Left x0 x1
 | R.g_Right x0 x1 => shape_g_Right x0 x1
end.
Definition make_co (x:shape_co tm brs co constraint tm_scope co_scope) : co := match x with
 | shape_g_Triv  => g_Triv 
 | shape_g_Var_b x0 => g_Var_b x0
 | shape_g_Var_f x0 => g_Var_f x0
 | shape_g_Beta x0 x1 => g_Beta x0 x1
 | shape_g_Refl x0 => g_Refl x0
 | shape_g_Refl2 x0 x1 x2 => g_Refl2 x0 x1 x2
 | shape_g_Sym x0 => g_Sym x0
 | shape_g_Trans x0 x1 => g_Trans x0 x1
 | shape_g_PiCong x0 x1 x2 => mk_g_PiCong x0 x1 x2
 | shape_g_AbsCong x0 x1 x2 => mk_g_AbsCong x0 x1 x2
 | shape_g_AppCong x0 x1 x2 => g_AppCong x0 x1 x2
 | shape_g_PiFst x0 => g_PiFst x0
 | shape_g_CPiFst x0 => g_CPiFst x0
 | shape_g_IsoSnd x0 => g_IsoSnd x0
 | shape_g_PiSnd x0 x1 => g_PiSnd x0 x1
 | shape_g_CPiCong x0 x1 => g_CPiCong x0 x1
 | shape_g_CAbsCong x0 x1 x2 => g_CAbsCong x0 x1 x2
 | shape_g_CAppCong x0 x1 x2 => g_CAppCong x0 x1 x2
 | shape_g_CPiSnd x0 x1 x2 => g_CPiSnd x0 x1 x2
 | shape_g_Cast x0 x1 => g_Cast x0 x1
 | shape_g_EqCong x0 x1 x2 => g_EqCong x0 x1 x2
 | shape_g_IsoConv x0 x1 x2 => g_IsoConv x0 x1 x2
 | shape_g_Eta x0 => g_Eta x0
 | shape_g_Left x0 x1 => g_Left x0 x1
 | shape_g_Right x0 x1 => g_Right x0 x1
end.
Definition Eq := R.Eq.
Definition view_constraint (x:constraint) : shape_constraint tm brs co constraint tm_scope co_scope := match x with
 | R.Eq x0 x1 x2 => shape_Eq x0 x1 x2
end.
Definition make_constraint (x:shape_constraint tm brs co constraint tm_scope co_scope) : constraint := match x with
 | shape_Eq x0 x1 x2 => Eq x0 x1 x2
end.
Definition open_tm_wrt_tm b := apply_tm (scope_tm b).
Definition open_co_wrt_tm b := apply_co (scope_co b).
Definition open_tm_wrt_co := R.open_tm_wrt_co.
Definition open_co_wrt_co := R.open_co_wrt_co.
Definition fv_tm_tm_tm := R.fv_tm_tm_tm.
Definition fv_tm_tm_co := R.fv_tm_tm_co.
Definition fv_tm_tm_brs := R.fv_tm_tm_brs.
Definition fv_tm_tm_constraint := R.fv_tm_tm_constraint.
Definition erase_tm := R.erase_tm.
Definition erase_brs := R.erase_brs.
Definition erase_constraint := R.erase_constraint.

Lemma view_a_Star : view_tm (a_Star ) = shape_a_Star .
Proof. reflexivity. Qed.
Lemma view_a_Var_b : forall x0, view_tm (a_Var_b x0) = shape_a_Var_b x0.
Proof. reflexivity. Qed.
Lemma view_a_Var_f : forall x0, view_tm (a_Var_f x0) = shape_a_Var_f x0.
Proof. reflexivity. Qed.
Lemma view_a_Abs : forall x0 x1 x2, view_tm (mk_a_Abs x0 x1 x2) = shape_a_Abs x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_a_UAbs : forall x0 x1, view_tm (mk_a_UAbs x0 x1) = shape_a_UAbs x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_App : forall x0 x1 x2, view_tm (a_App x0 x1 x2) = shape_a_App x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_a_Fam : forall x0, view_tm (a_Fam x0) = shape_a_Fam x0.
Proof. reflexivity. Qed.
Lemma view_a_Const : forall x0, view_tm (a_Const x0) = shape_a_Const x0.
Proof. reflexivity. Qed.
Lemma view_a_Pi : forall x0 x1 x2, view_tm (mk_a_Pi x0 x1 x2) = shape_a_Pi x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_a_Conv : forall x0 x1, view_tm (a_Conv x0 x1) = shape_a_Conv x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_CPi : forall x0 x1, view_tm (a_CPi x0 x1) = shape_a_CPi x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_CAbs : forall x0 x1, view_tm (a_CAbs x0 x1) = shape_a_CAbs x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_UCAbs : forall x0, view_tm (a_UCAbs x0) = shape_a_UCAbs x0.
Proof. reflexivity. Qed.
Lemma view_a_CApp : forall x0 x1, view_tm (a_CApp x0 x1) = shape_a_CApp x0 x1.
Proof. reflexivity. Qed.
Lemma view_a_Bullet : view_tm (a_Bullet ) = shape_a_Bullet .
Proof. reflexivity. Qed.
Lemma view_a_DataCon : forall x0, view_tm (a_DataCon x0) = shape_a_DataCon x0.
Proof. reflexivity. Qed.
Lemma view_a_Case : forall x0 x1, view_tm (a_Case x0 x1) = shape_a_Case x0 x1.
Proof. reflexivity. Qed.
Lemma make_view_tm : forall x, make_tm (view_tm x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma view_br_None : view_brs (br_None ) = shape_br_None .
Proof. reflexivity. Qed.
Lemma view_br_One : forall x0 x1 x2, view_brs (br_One x0 x1 x2) = shape_br_One x0 x1 x2.
Proof. reflexivity. Qed.
Lemma make_view_brs : forall x, make_brs (view_brs x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma view_g_Triv : view_co (g_Triv ) = shape_g_Triv .
Proof. reflexivity. Qed.
Lemma view_g_Var_b : forall x0, view_co (g_Var_b x0) = shape_g_Var_b x0.
Proof. reflexivity. Qed.
Lemma view_g_Var_f : forall x0, view_co (g_Var_f x0) = shape_g_Var_f x0.
Proof. reflexivity. Qed.
Lemma view_g_Beta : forall x0 x1, view_co (g_Beta x0 x1) = shape_g_Beta x0 x1.
Proof. reflexivity. Qed.
Lemma view_g_Refl : forall x0, view_co (g_Refl x0) = shape_g_Refl x0.
Proof. reflexivity. Qed.
Lemma view_g_Refl2 : forall x0 x1 x2, view_co (g_Refl2 x0 x1 x2) = shape_g_Refl2 x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_Sym : forall x0, view_co (g_Sym x0) = shape_g_Sym x0.
Proof. reflexivity. Qed.
Lemma view_g_Trans : forall x0 x1, view_co (g_Trans x0 x1) = shape_g_Trans x0 x1.
Proof. reflexivity. Qed.
Lemma view_g_PiCong : forall x0 x1 x2, view_co (mk_g_PiCong x0 x1 x2) = shape_g_PiCong x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_AbsCong : forall x0 x1 x2, view_co (mk_g_AbsCong x0 x1 x2) = shape_g_AbsCong x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_AppCong : forall x0 x1 x2, view_co (g_AppCong x0 x1 x2) = shape_g_AppCong x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_PiFst : forall x0, view_co (g_PiFst x0) = shape_g_PiFst x0.
Proof. reflexivity. Qed.
Lemma view_g_CPiFst : forall x0, view_co (g_CPiFst x0) = shape_g_CPiFst x0.
Proof. reflexivity. Qed.
Lemma view_g_IsoSnd : forall x0, view_co (g_IsoSnd x0) = shape_g_IsoSnd x0.
Proof. reflexivity. Qed.
Lemma view_g_PiSnd : forall x0 x1, view_co (g_PiSnd x0 x1) = shape_g_PiSnd x0 x1.
Proof. reflexivity. Qed.
Lemma view_g_CPiCong : forall x0 x1, view_co (g_CPiCong x0 x1) = shape_g_CPiCong x0 x1.
Proof. reflexivity. Qed.
Lemma view_g_CAbsCong : forall x0 x1 x2, view_co (g_CAbsCong x0 x1 x2) = shape_g_CAbsCong x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_CAppCong : forall x0 x1 x2, view_co (g_CAppCong x0 x1 x2) = shape_g_CAppCong x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_CPiSnd : forall x0 x1 x2, view_co (g_CPiSnd x0 x1 x2) = shape_g_CPiSnd x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_Cast : forall x0 x1, view_co (g_Cast x0 x1) = shape_g_Cast x0 x1.
Proof. reflexivity. Qed.
Lemma view_g_EqCong : forall x0 x1 x2, view_co (g_EqCong x0 x1 x2) = shape_g_EqCong x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_IsoConv : forall x0 x1 x2, view_co (g_IsoConv x0 x1 x2) = shape_g_IsoConv x0 x1 x2.
Proof. reflexivity. Qed.
Lemma view_g_Eta : forall x0, view_co (g_Eta x0) = shape_g_Eta x0.
Proof. reflexivity. Qed.
Lemma view_g_Left : forall x0 x1, view_co (g_Left x0 x1) = shape_g_Left x0 x1.
Proof. reflexivity. Qed.
Lemma view_g_Right : forall x0 x1, view_co (g_Right x0 x1) = shape_g_Right x0 x1.
Proof. reflexivity. Qed.
Lemma make_view_co : forall x, make_co (view_co x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma view_Eq : forall x0 x1 x2, view_constraint (Eq x0 x1 x2) = shape_Eq x0 x1 x2.
Proof. reflexivity. Qed.
Lemma make_view_constraint : forall x, make_constraint (view_constraint x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma inspect_scope_tm : forall x, inspect_tm (scope_tm x) = x.
Proof. reflexivity. Qed.
Lemma scope_inspect_tm : forall x, scope_tm (inspect_tm x) = x.
Proof. reflexivity. Qed.
Lemma bind_run_tm : forall x, bind_tm (run_tm x) = x.
Proof. apply R.bind_run_tm. Qed.
Lemma bind_quote_tm : forall f, inspect_tm (bind_tm f) = f (fun d i => a_Var_b (S d + i)) a_Var_b.
Proof. reflexivity. Qed.
Lemma open_apply_tm : forall x u, open_tm_wrt_tm x u = apply_tm (scope_tm x) u.
Proof. reflexivity. Qed.
Lemma open_oracle_tm : forall x u, apply_tm (scope_tm x) u = R.open_tm_wrt_tm x u.
Proof. apply R.apply_term_agrees. Qed.
Lemma inspect_scope_co : forall x, inspect_co (scope_co x) = x.
Proof. reflexivity. Qed.
Lemma scope_inspect_co : forall x, scope_co (inspect_co x) = x.
Proof. reflexivity. Qed.
Lemma bind_run_co : forall x, bind_co (run_co x) = x.
Proof. apply R.bind_run_co. Qed.
Lemma bind_quote_co : forall f, inspect_co (bind_co f) = f (fun d i => a_Var_b (S d + i)) a_Var_b.
Proof. reflexivity. Qed.
Lemma open_apply_co : forall x u, open_co_wrt_tm x u = apply_co (scope_co x) u.
Proof. reflexivity. Qed.
Lemma open_oracle_co : forall x u, apply_co (scope_co x) u = R.open_co_wrt_tm x u.
Proof. apply R.apply_coercion_agrees. Qed.

Definition map_tm := R.map_tm.
Definition map_brs := R.map_brs.
Definition map_co := R.map_co.
Definition map_constraint := R.map_constraint.
Definition open_tm_wrt_co_rec := R.open_tm_wrt_co_rec.
Definition open_brs_wrt_co_rec := R.open_brs_wrt_co_rec.
Definition open_co_wrt_co_rec := R.open_co_wrt_co_rec.
Definition open_constraint_wrt_co_rec := R.open_constraint_wrt_co_rec.
Definition slots (outside:nat -> nat -> tm) (formal:nat -> tm) d i :=
 match lt_eq_lt_dec i d with
 | inleft (left _) => a_Var_b i
 | inleft (right _) => formal d
 | inright _ => outside d (i - S d)
 end.
Lemma run_tm_map : forall b outside formal, run_tm b outside formal = map_tm 0 (slots outside formal) (inspect_tm b).
Proof. reflexivity. Qed.
Lemma apply_tm_run : forall b u, apply_tm b u = run_tm b (fun d i => a_Var_b (d+i)) (fun _ => u).
Proof. reflexivity. Qed.
Lemma open_tm_as_rec : forall b u, open_tm_wrt_co b u = open_tm_wrt_co_rec 0 u b.
Proof. reflexivity. Qed.
Lemma run_co_map : forall b outside formal, run_co b outside formal = map_co 0 (slots outside formal) (inspect_co b).
Proof. reflexivity. Qed.
Lemma apply_co_run : forall b u, apply_co b u = run_co b (fun d i => a_Var_b (d+i)) (fun _ => u).
Proof. reflexivity. Qed.
Lemma open_co_as_rec : forall b u, open_co_wrt_co b u = open_co_wrt_co_rec 0 u b.
Proof. reflexivity. Qed.
Lemma open_brs_wrt_co_rec_br_None : forall k u, open_brs_wrt_co_rec k u (br_None ) = br_None.
Proof. reflexivity. Qed.
Lemma open_brs_wrt_co_rec_br_One : forall k u K a brs5, open_brs_wrt_co_rec k u (br_One K a brs5) = br_One K (open_tm_wrt_co_rec k u a) (open_brs_wrt_co_rec k u brs5).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Star : forall k u, open_tm_wrt_co_rec k u (a_Star ) = a_Star.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Var_b : forall k u nat, open_tm_wrt_co_rec k u (a_Var_b nat) = a_Var_b nat.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Var_f : forall k u x, open_tm_wrt_co_rec k u (a_Var_f x) = a_Var_f x.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Abs : forall k u rho A b, open_tm_wrt_co_rec k u (mk_a_Abs rho A b) = mk_a_Abs rho (open_tm_wrt_co_rec k u A) (scope_tm (open_tm_wrt_co_rec k u (inspect_tm b))).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_UAbs : forall k u rho b, open_tm_wrt_co_rec k u (mk_a_UAbs rho b) = mk_a_UAbs rho (scope_tm (open_tm_wrt_co_rec k u (inspect_tm b))).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_App : forall k u a rho b, open_tm_wrt_co_rec k u (a_App a rho b) = a_App (open_tm_wrt_co_rec k u a) rho (open_tm_wrt_co_rec k u b).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Fam : forall k u F, open_tm_wrt_co_rec k u (a_Fam F) = a_Fam F.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Const : forall k u T, open_tm_wrt_co_rec k u (a_Const T) = a_Const T.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Pi : forall k u rho A B, open_tm_wrt_co_rec k u (mk_a_Pi rho A B) = mk_a_Pi rho (open_tm_wrt_co_rec k u A) (scope_tm (open_tm_wrt_co_rec k u (inspect_tm B))).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Conv : forall k u a g, open_tm_wrt_co_rec k u (a_Conv a g) = a_Conv (open_tm_wrt_co_rec k u a) (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_CPi : forall k u phi B, open_tm_wrt_co_rec k u (a_CPi phi B) = a_CPi (open_constraint_wrt_co_rec k u phi) (open_tm_wrt_co_rec (S k) u B).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_CAbs : forall k u phi b, open_tm_wrt_co_rec k u (a_CAbs phi b) = a_CAbs (open_constraint_wrt_co_rec k u phi) (open_tm_wrt_co_rec (S k) u b).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_UCAbs : forall k u b, open_tm_wrt_co_rec k u (a_UCAbs b) = a_UCAbs (open_tm_wrt_co_rec (S k) u b).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_CApp : forall k u a g, open_tm_wrt_co_rec k u (a_CApp a g) = a_CApp (open_tm_wrt_co_rec k u a) (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Bullet : forall k u, open_tm_wrt_co_rec k u (a_Bullet ) = a_Bullet.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_DataCon : forall k u K, open_tm_wrt_co_rec k u (a_DataCon K) = a_DataCon K.
Proof. reflexivity. Qed.
Lemma open_tm_wrt_co_rec_a_Case : forall k u a brs5, open_tm_wrt_co_rec k u (a_Case a brs5) = a_Case (open_tm_wrt_co_rec k u a) (open_brs_wrt_co_rec k u brs5).
Proof. reflexivity. Qed.
Lemma open_constraint_wrt_co_rec_Eq : forall k u a b A, open_constraint_wrt_co_rec k u (Eq a b A) = Eq (open_tm_wrt_co_rec k u a) (open_tm_wrt_co_rec k u b) (open_tm_wrt_co_rec k u A).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Triv : forall k u, open_co_wrt_co_rec k u (g_Triv ) = g_Triv.
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Var_b : forall k u nat, open_co_wrt_co_rec k u (g_Var_b nat) = match lt_eq_lt_dec nat k with | inleft (left _) => g_Var_b nat | inleft (right _) => u | inright _ => g_Var_b (nat - 1) end.
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Var_f : forall k u c, open_co_wrt_co_rec k u (g_Var_f c) = g_Var_f c.
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Beta : forall k u a b, open_co_wrt_co_rec k u (g_Beta a b) = g_Beta (open_tm_wrt_co_rec k u a) (open_tm_wrt_co_rec k u b).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Refl : forall k u a, open_co_wrt_co_rec k u (g_Refl a) = g_Refl (open_tm_wrt_co_rec k u a).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Refl2 : forall k u a b g, open_co_wrt_co_rec k u (g_Refl2 a b g) = g_Refl2 (open_tm_wrt_co_rec k u a) (open_tm_wrt_co_rec k u b) (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Sym : forall k u g, open_co_wrt_co_rec k u (g_Sym g) = g_Sym (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Trans : forall k u g1 g2, open_co_wrt_co_rec k u (g_Trans g1 g2) = g_Trans (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_PiCong : forall k u rho g1 g2, open_co_wrt_co_rec k u (mk_g_PiCong rho g1 g2) = mk_g_PiCong rho (open_co_wrt_co_rec k u g1) (scope_co (open_co_wrt_co_rec k u (inspect_co g2))).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_AbsCong : forall k u rho g1 g2, open_co_wrt_co_rec k u (mk_g_AbsCong rho g1 g2) = mk_g_AbsCong rho (open_co_wrt_co_rec k u g1) (scope_co (open_co_wrt_co_rec k u (inspect_co g2))).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_AppCong : forall k u g1 rho g2, open_co_wrt_co_rec k u (g_AppCong g1 rho g2) = g_AppCong (open_co_wrt_co_rec k u g1) rho (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_PiFst : forall k u g, open_co_wrt_co_rec k u (g_PiFst g) = g_PiFst (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_CPiFst : forall k u g, open_co_wrt_co_rec k u (g_CPiFst g) = g_CPiFst (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_IsoSnd : forall k u g, open_co_wrt_co_rec k u (g_IsoSnd g) = g_IsoSnd (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_PiSnd : forall k u g1 g2, open_co_wrt_co_rec k u (g_PiSnd g1 g2) = g_PiSnd (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_CPiCong : forall k u g1 g3, open_co_wrt_co_rec k u (g_CPiCong g1 g3) = g_CPiCong (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec (S k) u g3).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_CAbsCong : forall k u g1 g3 g4, open_co_wrt_co_rec k u (g_CAbsCong g1 g3 g4) = g_CAbsCong (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec (S k) u g3) (open_co_wrt_co_rec k u g4).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_CAppCong : forall k u g g1 g2, open_co_wrt_co_rec k u (g_CAppCong g g1 g2) = g_CAppCong (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_CPiSnd : forall k u g g1 g2, open_co_wrt_co_rec k u (g_CPiSnd g g1 g2) = g_CPiSnd (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Cast : forall k u g1 g2, open_co_wrt_co_rec k u (g_Cast g1 g2) = g_Cast (open_co_wrt_co_rec k u g1) (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_EqCong : forall k u g1 A g2, open_co_wrt_co_rec k u (g_EqCong g1 A g2) = g_EqCong (open_co_wrt_co_rec k u g1) (open_tm_wrt_co_rec k u A) (open_co_wrt_co_rec k u g2).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_IsoConv : forall k u phi1 phi2 g, open_co_wrt_co_rec k u (g_IsoConv phi1 phi2 g) = g_IsoConv (open_constraint_wrt_co_rec k u phi1) (open_constraint_wrt_co_rec k u phi2) (open_co_wrt_co_rec k u g).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Eta : forall k u a, open_co_wrt_co_rec k u (g_Eta a) = g_Eta (open_tm_wrt_co_rec k u a).
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Left : forall k u g g', open_co_wrt_co_rec k u (g_Left g g') = g_Left (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g').
Proof. reflexivity. Qed.
Lemma open_co_wrt_co_rec_g_Right : forall k u g g', open_co_wrt_co_rec k u (g_Right g g') = g_Right (open_co_wrt_co_rec k u g) (open_co_wrt_co_rec k u g').
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Triv : fv_tm_tm_co (g_Triv ) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Var_b : forall nat, fv_tm_tm_co (g_Var_b nat) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Var_f : forall c, fv_tm_tm_co (g_Var_f c) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Beta : forall a b, fv_tm_tm_co (g_Beta a b) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Refl : forall a, fv_tm_tm_co (g_Refl a) = (fv_tm_tm_tm a).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Refl2 : forall a b g, fv_tm_tm_co (g_Refl2 a b g) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b) \u (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Sym : forall g, fv_tm_tm_co (g_Sym g) = (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Trans : forall g1 g2, fv_tm_tm_co (g_Trans g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_PiCong : forall rho g1 g2, fv_tm_tm_co (mk_g_PiCong rho g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co (inspect_co g2)).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_AbsCong : forall rho g1 g2, fv_tm_tm_co (mk_g_AbsCong rho g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co (inspect_co g2)).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_AppCong : forall g1 rho g2, fv_tm_tm_co (g_AppCong g1 rho g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_PiFst : forall g, fv_tm_tm_co (g_PiFst g) = (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_CPiFst : forall g, fv_tm_tm_co (g_CPiFst g) = (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_IsoSnd : forall g, fv_tm_tm_co (g_IsoSnd g) = (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_PiSnd : forall g1 g2, fv_tm_tm_co (g_PiSnd g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_CPiCong : forall g1 g3, fv_tm_tm_co (g_CPiCong g1 g3) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g3).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_CAbsCong : forall g1 g3 g4, fv_tm_tm_co (g_CAbsCong g1 g3 g4) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g3) \u (fv_tm_tm_co g4).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_CAppCong : forall g g1 g2, fv_tm_tm_co (g_CAppCong g g1 g2) = (fv_tm_tm_co g) \u (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_CPiSnd : forall g g1 g2, fv_tm_tm_co (g_CPiSnd g g1 g2) = (fv_tm_tm_co g) \u (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Cast : forall g1 g2, fv_tm_tm_co (g_Cast g1 g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_EqCong : forall g1 A g2, fv_tm_tm_co (g_EqCong g1 A g2) = (fv_tm_tm_co g1) \u (fv_tm_tm_tm A) \u (fv_tm_tm_co g2).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_IsoConv : forall phi1 phi2 g, fv_tm_tm_co (g_IsoConv phi1 phi2 g) = (fv_tm_tm_constraint phi1) \u (fv_tm_tm_constraint phi2) \u (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Eta : forall a, fv_tm_tm_co (g_Eta a) = (fv_tm_tm_tm a).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Left : forall g g', fv_tm_tm_co (g_Left g g') = (fv_tm_tm_co g) \u (fv_tm_tm_co g').
Proof. reflexivity. Qed.
Lemma fv_tm_tm_co_g_Right : forall g g', fv_tm_tm_co (g_Right g g') = (fv_tm_tm_co g) \u (fv_tm_tm_co g').
Proof. reflexivity. Qed.
Lemma fv_tm_tm_brs_br_None : fv_tm_tm_brs (br_None ) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_brs_br_One : forall K a brs5, fv_tm_tm_brs (br_One K a brs5) = (fv_tm_tm_tm a) \u (fv_tm_tm_brs brs5).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Star : fv_tm_tm_tm (a_Star ) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Var_b : forall nat, fv_tm_tm_tm (a_Var_b nat) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Var_f : forall x, fv_tm_tm_tm (a_Var_f x) = {{x}}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Abs : forall rho A b, fv_tm_tm_tm (mk_a_Abs rho A b) = (fv_tm_tm_tm A) \u (fv_tm_tm_tm (inspect_tm b)).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_UAbs : forall rho b, fv_tm_tm_tm (mk_a_UAbs rho b) = (fv_tm_tm_tm (inspect_tm b)).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_App : forall a rho b, fv_tm_tm_tm (a_App a rho b) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Fam : forall F, fv_tm_tm_tm (a_Fam F) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Const : forall T, fv_tm_tm_tm (a_Const T) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Pi : forall rho A B, fv_tm_tm_tm (mk_a_Pi rho A B) = (fv_tm_tm_tm A) \u (fv_tm_tm_tm (inspect_tm B)).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Conv : forall a g, fv_tm_tm_tm (a_Conv a g) = (fv_tm_tm_tm a) \u (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_CPi : forall phi B, fv_tm_tm_tm (a_CPi phi B) = (fv_tm_tm_constraint phi) \u (fv_tm_tm_tm B).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_CAbs : forall phi b, fv_tm_tm_tm (a_CAbs phi b) = (fv_tm_tm_constraint phi) \u (fv_tm_tm_tm b).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_UCAbs : forall b, fv_tm_tm_tm (a_UCAbs b) = (fv_tm_tm_tm b).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_CApp : forall a g, fv_tm_tm_tm (a_CApp a g) = (fv_tm_tm_tm a) \u (fv_tm_tm_co g).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Bullet : fv_tm_tm_tm (a_Bullet ) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_DataCon : forall K, fv_tm_tm_tm (a_DataCon K) = {}.
Proof. reflexivity. Qed.
Lemma fv_tm_tm_tm_a_Case : forall a brs5, fv_tm_tm_tm (a_Case a brs5) = (fv_tm_tm_tm a) \u (fv_tm_tm_brs brs5).
Proof. reflexivity. Qed.
Lemma fv_tm_tm_constraint_Eq : forall a b A, fv_tm_tm_constraint (Eq a b A) = (fv_tm_tm_tm a) \u (fv_tm_tm_tm b) \u (fv_tm_tm_tm A).
Proof. reflexivity. Qed.
Lemma erase_tm_a_Star : erase_tm (a_Star ) = a_Star.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Var_b : forall n, erase_tm (a_Var_b n) = a_Var_b n.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Var_f : forall x, erase_tm (a_Var_f x) = a_Var_f x.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Abs : forall rho A b, erase_tm (mk_a_Abs rho A b) = mk_a_UAbs rho (scope_tm (erase_tm (inspect_tm b))).
Proof. reflexivity. Qed.
Lemma erase_tm_a_UAbs : forall rho b, erase_tm (mk_a_UAbs rho b) = mk_a_UAbs rho (scope_tm (erase_tm (inspect_tm b))).
Proof. reflexivity. Qed.
Lemma erase_tm_a_App_Rel : forall a b, erase_tm (a_App a Rel b) = a_App (erase_tm a) Rel (erase_tm b).
Proof. reflexivity. Qed.
Lemma erase_tm_a_App_Irrel : forall a b, erase_tm (a_App a Irrel b) = a_App (erase_tm a) Irrel a_Bullet.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Const : forall T, erase_tm (a_Const T) = a_Const T.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Fam : forall F, erase_tm (a_Fam F) = a_Fam F.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Pi : forall rho A B, erase_tm (mk_a_Pi rho A B) = mk_a_Pi rho (erase_tm A) (scope_tm (erase_tm (inspect_tm B))).
Proof. reflexivity. Qed.
Lemma erase_tm_a_Conv : forall a x1, erase_tm (a_Conv a x1) = erase_tm a.
Proof. reflexivity. Qed.
Lemma erase_tm_a_CPi : forall phi B, erase_tm (a_CPi phi B) = a_CPi (erase_constraint phi) (erase_tm B).
Proof. reflexivity. Qed.
Lemma erase_tm_a_CAbs : forall phi b, erase_tm (a_CAbs phi b) = a_UCAbs (erase_tm b).
Proof. reflexivity. Qed.
Lemma erase_tm_a_UCAbs : forall b, erase_tm (a_UCAbs b) = a_UCAbs (erase_tm b).
Proof. reflexivity. Qed.
Lemma erase_tm_a_CApp : forall a g, erase_tm (a_CApp a g) = a_CApp (erase_tm a) g_Triv.
Proof. reflexivity. Qed.
Lemma erase_tm_a_DataCon : forall K, erase_tm (a_DataCon K) = a_Star.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Case : forall a brs, erase_tm (a_Case a brs) = a_Star.
Proof. reflexivity. Qed.
Lemma erase_tm_a_Bullet : erase_tm (a_Bullet ) = a_Bullet.
Proof. reflexivity. Qed.
Lemma erase_brs_br_None : erase_brs (br_None ) = br_None.
Proof. reflexivity. Qed.
Lemma erase_brs_br_One : forall k a y, erase_brs (br_One k a y) = br_One k (erase_tm a) (erase_brs y).
Proof. reflexivity. Qed.
Lemma erase_constraint_Eq : forall A B A1, erase_constraint (Eq A B A1) = Eq (erase_tm A) (erase_tm B) (erase_tm A1).
Proof. reflexivity. Qed.
Lemma map_brs_br_None : forall k f, map_brs k f (br_None ) = br_None.
Proof. reflexivity. Qed.
Lemma map_brs_br_One : forall k f K a brs5, map_brs k f (br_One K a brs5) = br_One K (map_tm k f a) (map_brs k f brs5).
Proof. reflexivity. Qed.
Lemma map_tm_a_Star : forall k f, map_tm k f (a_Star ) = a_Star.
Proof. reflexivity. Qed.
Lemma map_tm_a_Var_b : forall k f i, map_tm k f (a_Var_b i) = f k i.
Proof. reflexivity. Qed.
Lemma map_tm_a_Var_f : forall k f x, map_tm k f (a_Var_f x) = a_Var_f x.
Proof. reflexivity. Qed.
Lemma map_tm_a_Abs : forall k f rho A b, map_tm k f (mk_a_Abs rho A b) = mk_a_Abs rho (map_tm k f A) (scope_tm (map_tm (S k) f (inspect_tm b))).
Proof. reflexivity. Qed.
Lemma map_tm_a_UAbs : forall k f rho b, map_tm k f (mk_a_UAbs rho b) = mk_a_UAbs rho (scope_tm (map_tm (S k) f (inspect_tm b))).
Proof. reflexivity. Qed.
Lemma map_tm_a_App : forall k f a rho b, map_tm k f (a_App a rho b) = a_App (map_tm k f a) rho (map_tm k f b).
Proof. reflexivity. Qed.
Lemma map_tm_a_Fam : forall k f F, map_tm k f (a_Fam F) = a_Fam F.
Proof. reflexivity. Qed.
Lemma map_tm_a_Const : forall k f T, map_tm k f (a_Const T) = a_Const T.
Proof. reflexivity. Qed.
Lemma map_tm_a_Pi : forall k f rho A B, map_tm k f (mk_a_Pi rho A B) = mk_a_Pi rho (map_tm k f A) (scope_tm (map_tm (S k) f (inspect_tm B))).
Proof. reflexivity. Qed.
Lemma map_tm_a_Conv : forall k f a g, map_tm k f (a_Conv a g) = a_Conv (map_tm k f a) (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_tm_a_CPi : forall k f phi B, map_tm k f (a_CPi phi B) = a_CPi (map_constraint k f phi) (map_tm k f B).
Proof. reflexivity. Qed.
Lemma map_tm_a_CAbs : forall k f phi b, map_tm k f (a_CAbs phi b) = a_CAbs (map_constraint k f phi) (map_tm k f b).
Proof. reflexivity. Qed.
Lemma map_tm_a_UCAbs : forall k f b, map_tm k f (a_UCAbs b) = a_UCAbs (map_tm k f b).
Proof. reflexivity. Qed.
Lemma map_tm_a_CApp : forall k f a g, map_tm k f (a_CApp a g) = a_CApp (map_tm k f a) (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_tm_a_Bullet : forall k f, map_tm k f (a_Bullet ) = a_Bullet.
Proof. reflexivity. Qed.
Lemma map_tm_a_DataCon : forall k f K, map_tm k f (a_DataCon K) = a_DataCon K.
Proof. reflexivity. Qed.
Lemma map_tm_a_Case : forall k f a brs5, map_tm k f (a_Case a brs5) = a_Case (map_tm k f a) (map_brs k f brs5).
Proof. reflexivity. Qed.
Lemma map_constraint_Eq : forall k f a b A, map_constraint k f (Eq a b A) = Eq (map_tm k f a) (map_tm k f b) (map_tm k f A).
Proof. reflexivity. Qed.
Lemma map_co_g_Triv : forall k f, map_co k f (g_Triv ) = g_Triv.
Proof. reflexivity. Qed.
Lemma map_co_g_Var_b : forall k f nat, map_co k f (g_Var_b nat) = g_Var_b nat.
Proof. reflexivity. Qed.
Lemma map_co_g_Var_f : forall k f c, map_co k f (g_Var_f c) = g_Var_f c.
Proof. reflexivity. Qed.
Lemma map_co_g_Beta : forall k f a b, map_co k f (g_Beta a b) = g_Beta (map_tm k f a) (map_tm k f b).
Proof. reflexivity. Qed.
Lemma map_co_g_Refl : forall k f a, map_co k f (g_Refl a) = g_Refl (map_tm k f a).
Proof. reflexivity. Qed.
Lemma map_co_g_Refl2 : forall k f a b g, map_co k f (g_Refl2 a b g) = g_Refl2 (map_tm k f a) (map_tm k f b) (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_co_g_Sym : forall k f g, map_co k f (g_Sym g) = g_Sym (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_co_g_Trans : forall k f g1 g2, map_co k f (g_Trans g1 g2) = g_Trans (map_co k f g1) (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_PiCong : forall k f rho g1 g2, map_co k f (mk_g_PiCong rho g1 g2) = mk_g_PiCong rho (map_co k f g1) (scope_co (map_co (S k) f (inspect_co g2))).
Proof. reflexivity. Qed.
Lemma map_co_g_AbsCong : forall k f rho g1 g2, map_co k f (mk_g_AbsCong rho g1 g2) = mk_g_AbsCong rho (map_co k f g1) (scope_co (map_co (S k) f (inspect_co g2))).
Proof. reflexivity. Qed.
Lemma map_co_g_AppCong : forall k f g1 rho g2, map_co k f (g_AppCong g1 rho g2) = g_AppCong (map_co k f g1) rho (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_PiFst : forall k f g, map_co k f (g_PiFst g) = g_PiFst (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_co_g_CPiFst : forall k f g, map_co k f (g_CPiFst g) = g_CPiFst (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_co_g_IsoSnd : forall k f g, map_co k f (g_IsoSnd g) = g_IsoSnd (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_co_g_PiSnd : forall k f g1 g2, map_co k f (g_PiSnd g1 g2) = g_PiSnd (map_co k f g1) (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_CPiCong : forall k f g1 g3, map_co k f (g_CPiCong g1 g3) = g_CPiCong (map_co k f g1) (map_co k f g3).
Proof. reflexivity. Qed.
Lemma map_co_g_CAbsCong : forall k f g1 g3 g4, map_co k f (g_CAbsCong g1 g3 g4) = g_CAbsCong (map_co k f g1) (map_co k f g3) (map_co k f g4).
Proof. reflexivity. Qed.
Lemma map_co_g_CAppCong : forall k f g g1 g2, map_co k f (g_CAppCong g g1 g2) = g_CAppCong (map_co k f g) (map_co k f g1) (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_CPiSnd : forall k f g g1 g2, map_co k f (g_CPiSnd g g1 g2) = g_CPiSnd (map_co k f g) (map_co k f g1) (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_Cast : forall k f g1 g2, map_co k f (g_Cast g1 g2) = g_Cast (map_co k f g1) (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_EqCong : forall k f g1 A g2, map_co k f (g_EqCong g1 A g2) = g_EqCong (map_co k f g1) (map_tm k f A) (map_co k f g2).
Proof. reflexivity. Qed.
Lemma map_co_g_IsoConv : forall k f phi1 phi2 g, map_co k f (g_IsoConv phi1 phi2 g) = g_IsoConv (map_constraint k f phi1) (map_constraint k f phi2) (map_co k f g).
Proof. reflexivity. Qed.
Lemma map_co_g_Eta : forall k f a, map_co k f (g_Eta a) = g_Eta (map_tm k f a).
Proof. reflexivity. Qed.
Lemma map_co_g_Left : forall k f g g', map_co k f (g_Left g g') = g_Left (map_co k f g) (map_co k f g').
Proof. reflexivity. Qed.
Lemma map_co_g_Right : forall k f g g', map_co k f (g_Right g g') = g_Right (map_co k f g) (map_co k f g').
Proof. reflexivity. Qed.
Lemma bind_as_scope_tm : forall f, bind_tm f = scope_tm (f (fun d i => a_Var_b (S d + i)) a_Var_b).
Proof. reflexivity. Qed.
Lemma bind_as_scope_co : forall f, bind_co f = scope_co (f (fun d i => a_Var_b (S d + i)) a_Var_b).
Proof. reflexivity. Qed.
Lemma syntax_ind : forall (P0 : tm -> Prop) (P1 : brs -> Prop) (P2 : co -> Prop) (P3 : constraint -> Prop),
  (P0 (a_Star)) ->
  (forall (x0:nat), P0 (a_Var_b x0)) ->
  (forall (x0:tmvar), P0 (a_Var_f x0)) ->
  (forall (x0:relflag), forall (x1:tm), P0 x1 -> forall (x2:tm_scope), P0 (inspect_tm x2) -> P0 (mk_a_Abs x0 x1 x2)) ->
  (forall (x0:relflag), forall (x1:tm_scope), P0 (inspect_tm x1) -> P0 (mk_a_UAbs x0 x1)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:relflag), forall (x2:tm), P0 x2 -> P0 (a_App x0 x1 x2)) ->
  (forall (x0:tyfam), P0 (a_Fam x0)) ->
  (forall (x0:const), P0 (a_Const x0)) ->
  (forall (x0:relflag), forall (x1:tm), P0 x1 -> forall (x2:tm_scope), P0 (inspect_tm x2) -> P0 (mk_a_Pi x0 x1 x2)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:co), P2 x1 -> P0 (a_Conv x0 x1)) ->
  (forall (x0:constraint), P3 x0 -> forall (x1:tm), P0 x1 -> P0 (a_CPi x0 x1)) ->
  (forall (x0:constraint), P3 x0 -> forall (x1:tm), P0 x1 -> P0 (a_CAbs x0 x1)) ->
  (forall (x0:tm), P0 x0 -> P0 (a_UCAbs x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:co), P2 x1 -> P0 (a_CApp x0 x1)) ->
  (P0 (a_Bullet)) ->
  (forall (x0:datacon), P0 (a_DataCon x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:brs), P1 x1 -> P0 (a_Case x0 x1)) ->
  (P1 (br_None)) ->
  (forall (x0:datacon), forall (x1:tm), P0 x1 -> forall (x2:brs), P1 x2 -> P1 (br_One x0 x1 x2)) ->
  (P2 (g_Triv)) ->
  (forall (x0:nat), P2 (g_Var_b x0)) ->
  (forall (x0:covar), P2 (g_Var_f x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:tm), P0 x1 -> P2 (g_Beta x0 x1)) ->
  (forall (x0:tm), P0 x0 -> P2 (g_Refl x0)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:tm), P0 x1 -> forall (x2:co), P2 x2 -> P2 (g_Refl2 x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> P2 (g_Sym x0)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Trans x0 x1)) ->
  (forall (x0:relflag), forall (x1:co), P2 x1 -> forall (x2:co_scope), P2 (inspect_co x2) -> P2 (mk_g_PiCong x0 x1 x2)) ->
  (forall (x0:relflag), forall (x1:co), P2 x1 -> forall (x2:co_scope), P2 (inspect_co x2) -> P2 (mk_g_AbsCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:relflag), forall (x2:co), P2 x2 -> P2 (g_AppCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> P2 (g_PiFst x0)) ->
  (forall (x0:co), P2 x0 -> P2 (g_CPiFst x0)) ->
  (forall (x0:co), P2 x0 -> P2 (g_IsoSnd x0)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_PiSnd x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_CPiCong x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> forall (x2:co), P2 x2 -> P2 (g_CAbsCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> forall (x2:co), P2 x2 -> P2 (g_CAppCong x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> forall (x2:co), P2 x2 -> P2 (g_CPiSnd x0 x1 x2)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Cast x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:tm), P0 x1 -> forall (x2:co), P2 x2 -> P2 (g_EqCong x0 x1 x2)) ->
  (forall (x0:constraint), P3 x0 -> forall (x1:constraint), P3 x1 -> forall (x2:co), P2 x2 -> P2 (g_IsoConv x0 x1 x2)) ->
  (forall (x0:tm), P0 x0 -> P2 (g_Eta x0)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Left x0 x1)) ->
  (forall (x0:co), P2 x0 -> forall (x1:co), P2 x1 -> P2 (g_Right x0 x1)) ->
  (forall (x0:tm), P0 x0 -> forall (x1:tm), P0 x1 -> forall (x2:tm), P0 x2 -> P3 (Eq x0 x1 x2)) ->
  (forall x, P0 x) /\ (forall x, P1 x) /\ (forall x, P2 x) /\ (forall x, P3 x).
Proof. apply R.all_map_ind. Qed.
Definition valid_tm_body f := exists b, forall outer formal, f outer formal = run_tm b outer formal.
Lemma run_bind_tm : forall f, valid_tm_body f ->
  forall outer formal, run_tm (bind_tm f) outer formal = f outer formal.
Proof.
 intros f [b H] outer formal. assert (B : bind_tm f = b).
 { unfold bind_tm, R.bind_tm. rewrite H.
   change (bind_tm (run_tm b) = b). apply bind_run_tm. }
 now rewrite B, H.
Qed.
Definition valid_co_body f := exists b, forall outer formal, f outer formal = run_co b outer formal.
Lemma run_bind_co : forall f, valid_co_body f ->
  forall outer formal, run_co (bind_co f) outer formal = f outer formal.
Proof.
 intros f [b H] outer formal. assert (B : bind_co f = b).
 { unfold bind_co, R.bind_co. rewrite H.
   change (bind_co (run_co b) = b). apply bind_run_co. }
 now rewrite B, H.
Qed.
End Binding.

(* These shorthands for bodies in their extended context keep the source
   rules readable. mk_a_Abs etc. also accept functions through bind_tm. *)
Notation a_Abs := (fun x0 x1 x2 => mk_a_Abs x0 x1 (scope_tm x2)) (only parsing).
Notation a_UAbs := (fun x0 x1 => mk_a_UAbs x0 (scope_tm x1)) (only parsing).
Notation a_Pi := (fun x0 x1 x2 => mk_a_Pi x0 x1 (scope_tm x2)) (only parsing).
Notation g_PiCong := (fun x0 x1 x2 => mk_g_PiCong x0 x1 (scope_co x2)) (only parsing).
Notation g_AbsCong := (fun x0 x1 x2 => mk_g_AbsCong x0 x1 (scope_co x2)) (only parsing).

Inductive sort : Set :=  (*r binding classifier *)
 | Tm (A:tm)
 | Co (phi:constraint).

Inductive sig_sort : Set :=  (*r signature classifier *)
 | Cs (A:tm)
 | Ax (a:tm) (A:tm).

Definition context : Set := list ( atom * sort ).

Definition available_props : Type := atoms.

Definition sig : Set := list (atom * sig_sort).


(** terms are locally-closed pre-terms *)
(** definitions *)

(* defns LC_constraint_co_brs_tm *)
Inductive lc_constraint : constraint -> Prop :=    (* defn lc_constraint *)
 | lc_Eq : forall (a b A:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm A) ->
     (lc_constraint (Eq a b A))
with lc_co : co -> Prop :=    (* defn lc_co *)
 | lc_g_Triv :
     (lc_co g_Triv)
 | lc_g_Var_f : forall (c:covar),
     (lc_co (g_Var_f c))
 | lc_g_Beta : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_co (g_Beta a b))
 | lc_g_Refl : forall (a:tm),
     (lc_tm a) ->
     (lc_co (g_Refl a))
 | lc_g_Refl2 : forall (a b:tm) (g:co),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_co g) ->
     (lc_co (g_Refl2 a b g))
 | lc_g_Sym : forall (g:co),
     (lc_co g) ->
     (lc_co (g_Sym g))
 | lc_g_Trans : forall (g1 g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_Trans g1 g2))
 | lc_g_PiCong : forall (rho:relflag) (g1:co) (g2:co_scope),
     (lc_co g1) ->
      ( forall x , lc_co  ( apply_co g2 (a_Var_f x) )  )  ->
     (lc_co (mk_g_PiCong rho g1 g2))
 | lc_g_AbsCong : forall (rho:relflag) (g1:co) (g2:co_scope),
     (lc_co g1) ->
      ( forall x , lc_co  ( apply_co g2 (a_Var_f x) )  )  ->
     (lc_co (mk_g_AbsCong rho g1 g2))
 | lc_g_AppCong : forall (g1:co) (rho:relflag) (g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_AppCong g1 rho g2))
 | lc_g_PiFst : forall (g:co),
     (lc_co g) ->
     (lc_co (g_PiFst g))
 | lc_g_CPiFst : forall (g:co),
     (lc_co g) ->
     (lc_co (g_CPiFst g))
 | lc_g_IsoSnd : forall (g:co),
     (lc_co g) ->
     (lc_co (g_IsoSnd g))
 | lc_g_PiSnd : forall (g1 g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_PiSnd g1 g2))
 | lc_g_CPiCong : forall (g1 g3:co),
     (lc_co g1) ->
      ( forall c , lc_co  ( open_co_wrt_co g3 (g_Var_f c) )  )  ->
     (lc_co (g_CPiCong g1 g3))
 | lc_g_CAbsCong : forall (g1 g3 g4:co),
     (lc_co g1) ->
      ( forall c , lc_co  ( open_co_wrt_co g3 (g_Var_f c) )  )  ->
     (lc_co g4) ->
     (lc_co (g_CAbsCong g1 g3 g4))
 | lc_g_CAppCong : forall (g g1 g2:co),
     (lc_co g) ->
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_CAppCong g g1 g2))
 | lc_g_CPiSnd : forall (g g1 g2:co),
     (lc_co g) ->
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_CPiSnd g g1 g2))
 | lc_g_Cast : forall (g1 g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_Cast g1 g2))
 | lc_g_EqCong : forall (g1:co) (A:tm) (g2:co),
     (lc_co g1) ->
     (lc_tm A) ->
     (lc_co g2) ->
     (lc_co (g_EqCong g1 A g2))
 | lc_g_IsoConv : forall (phi1 phi2:constraint) (g:co),
     (lc_constraint phi1) ->
     (lc_constraint phi2) ->
     (lc_co g) ->
     (lc_co (g_IsoConv phi1 phi2 g))
 | lc_g_Eta : forall (a:tm),
     (lc_tm a) ->
     (lc_co (g_Eta a))
 | lc_g_Left : forall (g g':co),
     (lc_co g) ->
     (lc_co g') ->
     (lc_co (g_Left g g'))
 | lc_g_Right : forall (g g':co),
     (lc_co g) ->
     (lc_co g') ->
     (lc_co (g_Right g g'))
with lc_brs : brs -> Prop :=    (* defn lc_brs *)
 | lc_br_None :
     (lc_brs br_None)
 | lc_br_One : forall (K:datacon) (a:tm) (brs5:brs),
     (lc_tm a) ->
     (lc_brs brs5) ->
     (lc_brs (br_One K a brs5))
with lc_tm : tm -> Prop :=    (* defn lc_tm *)
 | lc_a_Star :
     (lc_tm a_Star)
 | lc_a_Var_f : forall (x:tmvar),
     (lc_tm (a_Var_f x))
 | lc_a_Abs : forall (rho:relflag) (A:tm) (b:tm_scope),
     (lc_tm A) ->
      ( forall x , lc_tm  ( apply_tm b (a_Var_f x) )  )  ->
     (lc_tm (mk_a_Abs rho A b))
 | lc_a_UAbs : forall (rho:relflag) (b:tm_scope),
      ( forall x , lc_tm  ( apply_tm b (a_Var_f x) )  )  ->
     (lc_tm (mk_a_UAbs rho b))
 | lc_a_App : forall (a:tm) (rho:relflag) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_App a rho b))
 | lc_a_Fam : forall (F:tyfam),
     (lc_tm (a_Fam F))
 | lc_a_Const : forall (T:const),
     (lc_tm (a_Const T))
 | lc_a_Pi : forall (rho:relflag) (A:tm) (B:tm_scope),
     (lc_tm A) ->
      ( forall x , lc_tm  ( apply_tm B (a_Var_f x) )  )  ->
     (lc_tm (mk_a_Pi rho A B))
 | lc_a_Conv : forall (a:tm) (g:co),
     (lc_tm a) ->
     (lc_co g) ->
     (lc_tm (a_Conv a g))
 | lc_a_CPi : forall (phi:constraint) (B:tm),
     (lc_constraint phi) ->
      ( forall c , lc_tm  ( open_tm_wrt_co B (g_Var_f c) )  )  ->
     (lc_tm (a_CPi phi B))
 | lc_a_CAbs : forall (phi:constraint) (b:tm),
     (lc_constraint phi) ->
      ( forall c , lc_tm  ( open_tm_wrt_co b (g_Var_f c) )  )  ->
     (lc_tm (a_CAbs phi b))
 | lc_a_UCAbs : forall (b:tm),
      ( forall c , lc_tm  ( open_tm_wrt_co b (g_Var_f c) )  )  ->
     (lc_tm (a_UCAbs b))
 | lc_a_CApp : forall (a:tm) (g:co),
     (lc_tm a) ->
     (lc_co g) ->
     (lc_tm (a_CApp a g))
 | lc_a_Bullet :
     (lc_tm a_Bullet)
 | lc_a_DataCon : forall (K:datacon),
     (lc_tm (a_DataCon K))
 | lc_a_Case : forall (a:tm) (brs5:brs),
     (lc_tm a) ->
     (lc_brs brs5) ->
     (lc_tm (a_Case a brs5)).

(* defns LC_sort *)

Definition erase_sort s :=
 match s with
 | Tm a => Tm (erase_tm a)
 | Co p => Co (erase_constraint p)
end.

Definition erase_csort s :=
 match s with
 | Cs a   => Cs (erase_tm a)
 | Ax a A => Ax (erase_tm a) (erase_tm A)
end.

Definition erase_context G := map erase_sort G.
Definition erase_sig S := map erase_csort S.

(* -------------- A specific signature with Fix ------------ *)
Definition Fix : atom := proj1_sig (atom_fresh empty).

Definition FixDef : tm :=
  (a_Abs Irrel a_Star
         (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
                (a_App (a_Var_b 0) Rel
                       (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0))))).

Definition FixTy : tm :=
  a_Pi Irrel a_Star
       (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
             (a_Var_b 1)).

Definition an_toplevel : sig := Fix ~ Ax FixDef FixTy.

Definition toplevel : sig := erase_sig an_toplevel.

(** definitions *)

(* defns JValue *)
Inductive CoercedValue : tm -> Prop :=    (* defn CoercedValue *)
 | CV : forall (a:tm),
     Value a ->
     CoercedValue a
 | CC : forall (a:tm) (g:co),
     lc_co g ->
     Value a ->
     CoercedValue  ( (a_Conv a g) )
with Value : tm -> Prop :=    (* defn Value *)
 | Value_Star :
     Value a_Star
 | Value_Pi : forall (rho:relflag) (A B:tm),
     lc_tm A ->
     lc_tm (a_Pi rho A B) ->
     Value (a_Pi rho A B)
 | Value_CPi : forall (phi:constraint) (B:tm),
     lc_constraint phi ->
     lc_tm (a_CPi phi B) ->
     Value (a_CPi phi B)
 | Value_AbsRel : forall (A a:tm),
     lc_tm A ->
     lc_tm (a_Abs Rel A a) ->
     Value (a_Abs Rel A a)
 | Value_UAbsRel : forall (a:tm),
     lc_tm (a_UAbs Rel a) ->
     Value (a_UAbs Rel a)
 | Value_UAbsIrrel : forall (L:vars) (a:tm),
      ( forall x , x \notin  L  -> Value  ( open_tm_wrt_tm a (a_Var_f x) )  )  ->
     Value (a_UAbs Irrel a)
 | Value_AbsIrrel : forall (L:vars) (A a:tm),
     lc_tm A ->
      ( forall x , x \notin  L  -> CoercedValue  ( open_tm_wrt_tm a (a_Var_f x) )  )  ->
     Value (a_Abs Irrel A a)
 | Value_CAbs : forall (phi:constraint) (a:tm),
     lc_constraint phi ->
     lc_tm (a_CAbs phi a) ->
     Value (a_CAbs phi a)
 | Value_UCAbs : forall (a:tm),
     lc_tm (a_UCAbs a) ->
     Value (a_UCAbs a)
with value_type : tm -> Prop :=    (* defn value_type *)
 | value_type_Star :
     value_type a_Star
 | value_type_Pi : forall (rho:relflag) (A B:tm),
     lc_tm A ->
     lc_tm (a_Pi rho A B) ->
     value_type (a_Pi rho A B)
 | value_type_CPi : forall (phi:constraint) (B:tm),
     lc_constraint phi ->
     lc_tm (a_CPi phi B) ->
     value_type (a_CPi phi B).

(* defns Jconsistent *)
Inductive RhoCheck : relflag -> tmvar -> tm -> Prop :=    (* defn RhoCheck *)
 | Rho_Rel : forall (x:tmvar) (A:tm),
      True  ->
     RhoCheck Rel x A
 | Rho_IrrRel : forall (x:tmvar) (A:tm),
      x  \notin fv_tm_tm_tm  A  ->
     RhoCheck Irrel x A.

(* defns Jpar *)
Inductive Beta : tm -> tm -> Prop :=    (* defn Beta *)
 | Beta_AppAbs : forall (rho:relflag) (v b:tm),
     lc_tm b ->
     Value  ( (a_UAbs rho v) )  ->
     Beta (a_App  ( (a_UAbs rho v) )  rho b)  (open_tm_wrt_tm  v   b )
 | Beta_CAppCAbs : forall (a':tm),
     lc_tm (a_UCAbs a') ->
     Beta (a_CApp  ( (a_UCAbs a') )  g_Triv)  (open_tm_wrt_co  a'   g_Triv )
 | Beta_Axiom : forall (F:tyfam) (a A:tm),
      binds  F  (Ax  a A )   toplevel   ->
     Beta (a_Fam F) a
with reduction_in_one : tm -> tm -> Prop :=    (* defn reduction_in_one *)
 | E_AbsTerm : forall (L:vars) (a a':tm),
      ( forall x , x \notin  L  -> reduction_in_one  ( open_tm_wrt_tm a (a_Var_f x) )   ( open_tm_wrt_tm a' (a_Var_f x) )  )  ->
     reduction_in_one (a_UAbs Irrel a) (a_UAbs Irrel a')
 | E_AppLeft : forall (a:tm) (rho:relflag) (b a':tm),
     lc_tm b ->
     reduction_in_one a a' ->
     reduction_in_one (a_App a rho b) (a_App a' rho b)
 | E_CAppLeft : forall (a a':tm),
     reduction_in_one a a' ->
     reduction_in_one (a_CApp a g_Triv) (a_CApp a' g_Triv)
 | E_AppAbs : forall (rho:relflag) (v a:tm),
     lc_tm a ->
     Value  ( (a_UAbs rho v) )  ->
     reduction_in_one (a_App  ( (a_UAbs rho v) )  rho a)  (open_tm_wrt_tm  v   a )
 | E_CAppCAbs : forall (b:tm),
     lc_tm (a_UCAbs b) ->
     reduction_in_one (a_CApp  ( (a_UCAbs b) )  g_Triv)  (open_tm_wrt_co  b   g_Triv )
 | E_Axiom : forall (F:tyfam) (a A:tm),
      binds  F  (Ax  a A )   toplevel   ->
     reduction_in_one (a_Fam F) a
with reduction : tm -> tm -> Prop :=    (* defn reduction *)
 | Equal : forall (a:tm),
     lc_tm a ->
     reduction a a
 | Step : forall (a a' b:tm),
     reduction_in_one a b ->
     reduction b a' ->
     reduction a a'.

(* defns Jett *)
Inductive PropWff : context -> constraint -> Prop :=    (* defn PropWff *)
 | E_Wff : forall (G:context) (a b A:tm),
     Typing G a A ->
     Typing G b A ->
      ( Typing G A a_Star )  ->
     PropWff G (Eq a b A)
with Typing : context -> tm -> tm -> Prop :=    (* defn Typing *)
 | E_Star : forall (G:context),
     Ctx G ->
     Typing G a_Star a_Star
 | E_Var : forall (G:context) (x:tmvar) (A:tm),
     Ctx G ->
      binds  x  (Tm  A )  G  ->
     Typing G (a_Var_f x) A
 | E_Pi : forall (L:vars) (G:context) (rho:relflag) (A:tm) (B:tm_scope),
      ( forall x , x \notin  L  -> Typing  (( x ~ Tm  A ) ++  G )   ( apply_tm B (a_Var_f x) )  a_Star )  ->
      ( Typing G A a_Star )  ->
     Typing G (mk_a_Pi rho A B) a_Star
 | E_Abs : forall (L:vars) (G:context) (rho:relflag) (a:tm_scope) (A:tm) (B:tm_scope),
      ( forall x , x \notin  L  -> Typing  (( x ~ Tm  A ) ++  G )   ( apply_tm a (a_Var_f x) )   ( apply_tm B (a_Var_f x) )  )  ->
      ( Typing G A a_Star )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  ( apply_tm a (a_Var_f x) )  )  ->
     Typing G (mk_a_UAbs rho a) (mk_a_Pi rho A B)
 | E_App : forall (G:context) (b a B A:tm),
     Typing G b (a_Pi Rel A B) ->
     Typing G a A ->
     Typing G (a_App b Rel a)  (open_tm_wrt_tm  B   a )
 | E_IApp : forall (G:context) (b B a A:tm),
     Typing G b (a_Pi Irrel A B) ->
     Typing G a A ->
     Typing G (a_App b Irrel a_Bullet)  (open_tm_wrt_tm  B   a )
 | E_Conv : forall (G:context) (a B A:tm),
     Typing G a A ->
     DefEq G  (dom  G )  A B a_Star ->
      ( Typing G B a_Star )  ->
     Typing G a B
 | E_CPi : forall (L:vars) (G:context) (phi:constraint) (B:tm),
      ( forall c , c \notin  L  -> Typing  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
      ( PropWff G phi )  ->
     Typing G (a_CPi phi B) a_Star
 | E_CAbs : forall (L:vars) (G:context) (a:tm) (phi:constraint) (B:tm),
      ( forall c , c \notin  L  -> Typing  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
      ( PropWff G phi )  ->
     Typing G (a_UCAbs a) (a_CPi phi B)
 | E_CApp : forall (G:context) (a1 B1 a b A:tm),
     Typing G a1 (a_CPi  ( (Eq a b A) )  B1) ->
     DefEq G  (dom  G )  a b A ->
     Typing G (a_CApp a1 g_Triv)  (open_tm_wrt_co  B1   g_Triv )
 | E_Fam : forall (G:context) (F:tyfam) (A a:tm),
     Ctx G ->
      binds  F  (Ax  a A )   toplevel   ->
      ( Typing  nil  A a_Star )  ->
     Typing G (a_Fam F) A
with Iso : context -> available_props -> constraint -> constraint -> Prop :=    (* defn Iso *)
 | E_PropCong : forall (G:context) (D:available_props) (A1 B1 A A2 B2:tm),
     DefEq G D A1 A2 A ->
     DefEq G D B1 B2 A ->
     Iso G D (Eq A1 B1 A) (Eq A2 B2 A)
 | E_IsoConv : forall (G:context) (D:available_props) (A1 A2 A B:tm),
     DefEq G D A B a_Star ->
     PropWff G (Eq A1 A2 A) ->
     PropWff G (Eq A1 A2 B) ->
     Iso G D (Eq A1 A2 A) (Eq A1 A2 B)
 | E_CPiFst : forall (G:context) (D:available_props) (phi1 phi2:constraint) (B1 B2:tm),
     DefEq G D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star ->
     Iso G D phi1 phi2
with DefEq : context -> available_props -> tm -> tm -> tm -> Prop :=    (* defn DefEq *)
 | E_Assn : forall (G:context) (D:available_props) (a b A:tm) (c:covar),
     Ctx G ->
      binds  c  (Co   ( (Eq a b A) )  )  G  ->
      AtomSetImpl.In  c   D  ->
     DefEq G D a b A
 | E_Refl : forall (G:context) (D:available_props) (a A:tm),
     Typing G a A ->
     DefEq G D a a A
 | E_Sym : forall (G:context) (D:available_props) (a b A:tm),
     DefEq G D b a A ->
     DefEq G D a b A
 | E_Trans : forall (G:context) (D:available_props) (a b A a1:tm),
     DefEq G D a a1 A ->
     DefEq G D a1 b A ->
     DefEq G D a b A
 | E_Beta : forall (G:context) (D:available_props) (a1 a2 B:tm),
     Typing G a1 B ->
      ( Typing G a2 B )  ->
     Beta a1 a2 ->
     DefEq G D a1 a2 B
 | E_PiCong : forall (L:vars) (G:context) (D:available_props) (rho:relflag) (A1 B1 A2 B2:tm),
     DefEq G D A1 A2 a_Star ->
      ( forall x , x \notin  L  -> DefEq  (( x ~ Tm  A1 ) ++  G )  D  ( open_tm_wrt_tm B1 (a_Var_f x) )   ( open_tm_wrt_tm B2 (a_Var_f x) )  a_Star )  ->
      ( Typing G A1 a_Star )  ->
      ( Typing G (a_Pi rho A1 B1) a_Star )  ->
      ( Typing G (a_Pi rho A2 B2) a_Star )  ->
     DefEq G D  ( (a_Pi rho A1 B1) )   ( (a_Pi rho A2 B2) )  a_Star
 | E_AbsCong : forall (L:vars) (G:context) (D:available_props) (rho:relflag) (b1 b2 A1 B:tm),
      ( forall x , x \notin  L  -> DefEq  (( x ~ Tm  A1 ) ++  G )  D  ( open_tm_wrt_tm b1 (a_Var_f x) )   ( open_tm_wrt_tm b2 (a_Var_f x) )   ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
      ( Typing G A1 a_Star )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  ( open_tm_wrt_tm b1 (a_Var_f x) )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  ( open_tm_wrt_tm b2 (a_Var_f x) )  )  ->
     DefEq G D  ( (a_UAbs rho b1) )   ( (a_UAbs rho b2) )  (a_Pi rho A1 B)
 | E_AppCong : forall (G:context) (D:available_props) (a1 a2 b1 b2 B A:tm),
     DefEq G D a1 b1 (a_Pi Rel A B) ->
     DefEq G D a2 b2 A ->
     DefEq G D (a_App a1 Rel a2) (a_App b1 Rel b2)  (open_tm_wrt_tm  B   a2 )
 | E_IAppCong : forall (G:context) (D:available_props) (a1 b1 B a A:tm),
     DefEq G D a1 b1 (a_Pi Irrel A B) ->
     Typing G a A ->
     DefEq G D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet)  (open_tm_wrt_tm  B   a )
 | E_PiFst : forall (G:context) (D:available_props) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star ->
     DefEq G D A1 A2 a_Star
 | E_PiSnd : forall (G:context) (D:available_props) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star ->
     DefEq G D a1 a2 A1 ->
     DefEq G D  (open_tm_wrt_tm  B1   a1 )   (open_tm_wrt_tm  B2   a2 )  a_Star
 | E_CPiCong : forall (L:vars) (G:context) (D:available_props) (phi1:constraint) (A:tm) (phi2:constraint) (B:tm),
     Iso G D phi1 phi2 ->
      ( forall c , c \notin  L  -> DefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_tm_wrt_co A (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
      ( PropWff G phi1 )  ->
      ( Typing G (a_CPi phi1 A) a_Star )  ->
      ( Typing G (a_CPi phi2 B) a_Star )  ->
     DefEq G D (a_CPi phi1 A) (a_CPi phi2 B) a_Star
 | E_CAbsCong : forall (L:vars) (G:context) (D:available_props) (a b:tm) (phi1:constraint) (B:tm),
      ( forall c , c \notin  L  -> DefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co b (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
      ( PropWff G phi1 )  ->
     DefEq G D  ( (a_UCAbs a) )   ( (a_UCAbs b) )  (a_CPi phi1 B)
 | E_CAppCong : forall (G:context) (D:available_props) (a1 b1 B a b A:tm),
     DefEq G D a1 b1 (a_CPi  ( (Eq a b A) )  B) ->
     DefEq G  (dom  G )  a b A ->
     DefEq G D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv)  (open_tm_wrt_co  B   g_Triv )
 | E_CPiSnd : forall (G:context) (D:available_props) (B1 B2 a1 a2 A a1' a2' A':tm),
     DefEq G D (a_CPi  ( (Eq a1 a2 A) )  B1) (a_CPi  ( (Eq a1' a2' A') )  B2) a_Star ->
     DefEq G  (dom  G )  a1 a2 A ->
     DefEq G  (dom  G )  a1' a2' A' ->
     DefEq G D  (open_tm_wrt_co  B1   g_Triv )   (open_tm_wrt_co  B2   g_Triv )  a_Star
 | E_Cast : forall (G:context) (D:available_props) (a' b' A' a b A:tm),
     DefEq G D a b A ->
     Iso G D (Eq a b A) (Eq a' b' A') ->
     DefEq G D a' b' A'
 | E_EqConv : forall (G:context) (D:available_props) (a b B A:tm),
     DefEq G D a b A ->
     DefEq G  (dom  G )  A B a_Star ->
     DefEq G D a b B
 | E_IsoSnd : forall (G:context) (D:available_props) (A A' a b a' b':tm),
     Iso G D (Eq a b A) (Eq a' b' A') ->
     DefEq G D A A' a_Star
with Ctx : context -> Prop :=    (* defn Ctx *)
 | E_Empty :
     Ctx  nil
 | E_ConsTm : forall (G:context) (x:tmvar) (A:tm),
     Ctx G ->
     Typing G A a_Star ->
      ~ AtomSetImpl.In  x  (dom  G )  ->
     Ctx  (( x ~ Tm  A ) ++  G )
 | E_ConsCo : forall (G:context) (c:covar) (phi:constraint),
     Ctx G ->
     PropWff G phi ->
      ~ AtomSetImpl.In  c  (dom  G )  ->
     Ctx  (( c ~ Co  phi ) ++  G ) .

(* defns Jsig *)
Inductive AnnPropWff : context -> constraint -> Prop :=    (* defn AnnPropWff *)
 | An_Wff : forall (G:context) (a b A B:tm),
     AnnTyping G a A ->
     AnnTyping G b B ->
      (  (erase_tm  A )   =   (erase_tm  B )  )  ->
     AnnPropWff G (Eq a b A)
with AnnTyping : context -> tm -> tm -> Prop :=    (* defn AnnTyping *)
 | An_Star : forall (G:context),
     AnnCtx G ->
     AnnTyping G a_Star a_Star
 | An_Var : forall (G:context) (x:tmvar) (A:tm),
     AnnCtx G ->
      binds  x  (Tm  A )  G  ->
     AnnTyping G (a_Var_f x) A
 | An_Pi : forall (L:vars) (G:context) (rho:relflag) (A:tm) (B:tm_scope),
      ( forall x , x \notin  L  -> AnnTyping  (( x ~ Tm  A ) ++  G )   ( apply_tm B (a_Var_f x) )  a_Star )  ->
      ( AnnTyping G A a_Star )  ->
     AnnTyping G (mk_a_Pi rho A B) a_Star
 | An_Abs : forall (L:vars) (G:context) (rho:relflag) (A:tm) (a:tm_scope) (B:tm_scope),
      ( AnnTyping G A a_Star )  ->
      ( forall x , x \notin  L  -> AnnTyping  (( x ~ Tm  A ) ++  G )   ( apply_tm a (a_Var_f x) )   ( apply_tm B (a_Var_f x) )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( apply_tm a (a_Var_f x) )  )  )  ->
     AnnTyping G (mk_a_Abs rho A a) (mk_a_Pi rho A B)
 | An_App : forall (G:context) (b:tm) (rho:relflag) (a B A:tm),
     AnnTyping G b (a_Pi rho A B) ->
     AnnTyping G a A ->
     AnnTyping G (a_App b rho a)  (open_tm_wrt_tm  B   a )
 | An_Conv : forall (G:context) (a:tm) (g:co) (B A:tm),
     AnnTyping G a A ->
     AnnDefEq G  (dom  G )  g A B ->
     AnnTyping G B a_Star ->
     AnnTyping G (a_Conv a g) B
 | An_CPi : forall (L:vars) (G:context) (phi:constraint) (B:tm),
      ( AnnPropWff G phi )  ->
      ( forall c , c \notin  L  -> AnnTyping  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
     AnnTyping G (a_CPi phi B) a_Star
 | An_CAbs : forall (L:vars) (G:context) (phi:constraint) (a B:tm),
      ( AnnPropWff G phi )  ->
      ( forall c , c \notin  L  -> AnnTyping  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
     AnnTyping G (a_CAbs phi a) (a_CPi phi B)
 | An_CApp : forall (G:context) (a1:tm) (g:co) (B a b A1:tm),
     AnnTyping G a1 (a_CPi (Eq a b A1) B) ->
     AnnDefEq G  (dom  G )  g a b ->
     AnnTyping G (a_CApp a1 g)  (open_tm_wrt_co  B   g )
 | An_Fam : forall (G:context) (F:tyfam) (A a:tm),
     AnnCtx G ->
      binds  F  (Ax  a A )   an_toplevel   ->
      ( AnnTyping  nil  A a_Star )  ->
     AnnTyping G (a_Fam F) A
with AnnIso : context -> available_props -> co -> constraint -> constraint -> Prop :=    (* defn AnnIso *)
 | An_PropCong : forall (G:context) (D:available_props) (g1:co) (A:tm) (g2:co) (A1 B1 A2 B2:tm),
     AnnDefEq G D g1 A1 A2 ->
     AnnDefEq G D g2 B1 B2 ->
     AnnPropWff G (Eq A1 B1 A) ->
     AnnPropWff G (Eq A2 B2 A) ->
     AnnIso G D  ( (g_EqCong g1 A g2) )   ( (Eq A1 B1 A) )   ( (Eq A2 B2 A) )
 | An_CPiFst : forall (G:context) (D:available_props) (g:co) (phi1 phi2:constraint) (A2 B2:tm),
     AnnDefEq G D g (a_CPi phi1 A2) (a_CPi phi2 B2) ->
     AnnIso G D (g_CPiFst g) phi1 phi2
 | An_IsoSym : forall (G:context) (D:available_props) (g:co) (phi2 phi1:constraint),
     AnnIso G D g phi1 phi2 ->
     AnnIso G D (g_Sym g) phi2 phi1
 | An_IsoConv : forall (G:context) (D:available_props) (a1 a2 A a1' a2' B:tm) (g:co),
     AnnDefEq G D g A B ->
     AnnPropWff G (Eq a1 a2 A) ->
     AnnPropWff G (Eq a1' a2' B) ->
      (  (erase_tm  a1 )   =   (erase_tm  a1' )  )  ->
      (  (erase_tm  a2 )   =   (erase_tm  a2' )  )  ->
     AnnIso G D (g_IsoConv  ( (Eq a1 a2 A) )   ( (Eq a1' a2' B) )  g)  ( (Eq a1 a2 A) )   ( (Eq a1' a2' B) )
with AnnDefEq : context -> available_props -> co -> tm -> tm -> Prop :=    (* defn AnnDefEq *)
 | An_Assn : forall (G:context) (D:available_props) (c:covar) (a b A:tm),
     AnnCtx G ->
      binds  c  (Co  (Eq a b A) )  G  ->
      AtomSetImpl.In  c   D  ->
     AnnDefEq G D (g_Var_f c) a b
 | An_Refl : forall (G:context) (D:available_props) (a A:tm),
     AnnTyping G a A ->
     AnnDefEq G D (g_Refl a) a a
 | An_EraseEq : forall (G:context) (D:available_props) (a b:tm) (g:co) (A B:tm),
     AnnTyping G a A ->
     AnnTyping G b B ->
      (  (erase_tm  a )   =   (erase_tm  b )  )  ->
     AnnDefEq G  (dom  G )  g A B ->
     AnnDefEq G D (g_Refl2 a b g) a b
 | An_Sym : forall (G:context) (D:available_props) (g:co) (a b B A:tm) (g1:co),
     AnnTyping G b B ->
     AnnTyping G a A ->
      ( AnnDefEq G  (dom  G )  g1 B A )  ->
     AnnDefEq G D g b a ->
     AnnDefEq G D (g_Sym g) a b
 | An_Trans : forall (G:context) (D:available_props) (g1 g2:co) (a b a1 A A1:tm) (g3:co),
     AnnDefEq G D g1 a a1 ->
     AnnDefEq G D g2 a1 b ->
      ( AnnTyping G a A )  ->
      ( AnnTyping G a1 A1 )  ->
      ( AnnDefEq G  (dom  G )  g3 A A1 )  ->
     AnnDefEq G D  ( (g_Trans g1 g2) )  a b
 | An_Beta : forall (G:context) (D:available_props) (a1 a2 B0 B1:tm),
     AnnTyping G a1 B0 ->
     AnnTyping G a2 B1 ->
      (  (erase_tm  B0 )   =   (erase_tm  B1 )  )  ->
     Beta  (erase_tm  a1 )   (erase_tm  a2 )  ->
     AnnDefEq G D (g_Beta a1 a2) a1 a2
 | An_PiCong : forall (L:vars) (G:context) (D:available_props) (rho:relflag) (g1:co) (g2:co_scope) (A1:tm) (B1:tm_scope) (A2:tm) (B3:tm_scope) (B2:tm_scope),
     AnnDefEq G D g1 A1 A2 ->
      ( forall x , x \notin  L  -> AnnDefEq  (( x ~ Tm  A1 ) ++  G )  D  ( apply_co g2 (a_Var_f x) )   ( apply_tm B1 (a_Var_f x) )    (apply_tm B2   (a_Var_f x) )   )  ->
      ( forall x , x \notin  L  ->  (  ( apply_tm B3 (a_Var_f x) )   =   (apply_tm B2   (a_Conv (a_Var_f x) (g_Sym g1)) )  )  )  ->
     AnnTyping G (mk_a_Pi rho A1 B1) a_Star ->
     AnnTyping G (mk_a_Pi rho A1 B2) a_Star ->
     AnnTyping G (mk_a_Pi rho A2 B3) a_Star ->
     AnnDefEq G D (mk_g_PiCong rho g1 g2)  ( (mk_a_Pi rho A1 B1) )   ( (mk_a_Pi rho A2 B3) )
 | An_AbsCong : forall (L:vars) (G:context) (D:available_props) (rho:relflag) (g1:co) (g2:co_scope) (A1:tm) (b1:tm_scope) (A2:tm) (b3:tm_scope) (b2:tm_scope) (B:tm),
     AnnDefEq G D g1 A1 A2 ->
      ( forall x , x \notin  L  -> AnnDefEq  (( x ~ Tm  A1 ) ++  G )  D  ( apply_co g2 (a_Var_f x) )   ( apply_tm b1 (a_Var_f x) )    (apply_tm b2   (a_Var_f x) )   )  ->
      ( forall x , x \notin  L  ->  (  ( apply_tm b3 (a_Var_f x) )   =   (apply_tm b2   (a_Conv (a_Var_f x) (g_Sym g1)) )  )  )  ->
      ( AnnTyping G A1 a_Star )  ->
     AnnTyping G A2 a_Star ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( apply_tm b1 (a_Var_f x) )  )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( apply_tm b3 (a_Var_f x) )  )  )  ->
      ( AnnTyping G  ( (mk_a_Abs rho A1 b2) )  B )  ->
     AnnDefEq G D  ( (mk_g_AbsCong rho g1 g2) )   ( (mk_a_Abs rho A1 b1) )   ( (mk_a_Abs rho A2 b3) )
 | An_AppCong : forall (G:context) (D:available_props) (g1:co) (rho:relflag) (g2:co) (a1 a2 b1 b2 A B:tm) (g3:co),
     AnnDefEq G D g1 a1 b1 ->
     AnnDefEq G D g2 a2 b2 ->
     AnnTyping G (a_App a1 rho a2) A ->
     AnnTyping G (a_App b1 rho b2) B ->
      ( AnnDefEq G  (dom  G )  g3 A B )  ->
     AnnDefEq G D (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)
 | An_PiFst : forall (G:context) (D:available_props) (g:co) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     AnnDefEq G D g (a_Pi rho A1 B1) (a_Pi rho A2 B2) ->
     AnnDefEq G D (g_PiFst g) A1 A2
 | An_PiSnd : forall (G:context) (D:available_props) (g1 g2:co) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     AnnDefEq G D g1 (a_Pi rho A1 B1) (a_Pi rho A2 B2) ->
     AnnDefEq G D g2 a1 a2 ->
     AnnTyping G a1 A1 ->
     AnnTyping G a2 A2 ->
     AnnDefEq G D (g_PiSnd g1 g2)   (open_tm_wrt_tm  B1   a1 )     (open_tm_wrt_tm  B2   a2 )
 | An_CPiCong : forall (L:vars) (G:context) (D:available_props) (g1 g3:co) (phi1:constraint) (B1:tm) (phi2:constraint) (B3 B2:tm),
     AnnIso G D g1 phi1 phi2 ->
      ( forall c , c \notin  L  -> AnnDefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co B1 (g_Var_f c) )    (open_tm_wrt_co  B2   (g_Var_f c) )   )  ->
      ( forall c , c \notin  L  ->  (  ( open_tm_wrt_co B3 (g_Var_f c) )   =   (open_tm_wrt_co  B2   (g_Cast (g_Var_f c) (g_Sym g1)) )  )  )  ->
     AnnTyping G (a_CPi phi1 B1) a_Star ->
      ( AnnTyping G (a_CPi phi2 B3) a_Star )  ->
     AnnTyping G (a_CPi phi1 B2) a_Star ->
     AnnDefEq G D  ( (g_CPiCong g1 g3) )   ( (a_CPi phi1 B1) )   ( (a_CPi phi2 B3) )
 | An_CAbsCong : forall (L:vars) (G:context) (D:available_props) (g1 g3 g4:co) (phi1:constraint) (a1:tm) (phi2:constraint) (a3 a2 B1 B B2:tm),
     AnnIso G D g1 phi1 phi2 ->
      ( forall c , c \notin  L  -> AnnDefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co a1 (g_Var_f c) )    (open_tm_wrt_co  a2   (g_Var_f c) )   )  ->
      ( forall c , c \notin  L  ->  (  ( open_tm_wrt_co a3 (g_Var_f c) )   =   (open_tm_wrt_co  a2   (g_Cast (g_Var_f c) (g_Sym g1)) )  )  )  ->
     AnnTyping G  ( (a_CAbs phi1 a1) )  (a_CPi phi1 B1) ->
     AnnTyping G  ( (a_CAbs phi1 a2) )  B ->
     AnnTyping G  ( (a_CAbs phi2 a3) )  (a_CPi phi2 B2) ->
     AnnDefEq G  (dom  G )  g4 (a_CPi phi1 B1) (a_CPi phi2 B2) ->
     AnnDefEq G D  ( (g_CAbsCong g1 g3 g4) )   ( (a_CAbs phi1 a1) )   ( (a_CAbs phi2 a3) )
 | An_CAppCong : forall (G:context) (D:available_props) (g1 g2 g3:co) (a1 b1 a2 b2 a3 b3 A B:tm) (g4:co),
     AnnDefEq G D g1 a1 b1 ->
     AnnDefEq G  (dom  G )  g2 a2 b2 ->
     AnnDefEq G  (dom  G )  g3 a3 b3 ->
     AnnTyping G (a_CApp a1 g2) A ->
     AnnTyping G (a_CApp b1 g3) B ->
      ( AnnDefEq G  (dom  G )  g4 A B )  ->
     AnnDefEq G D (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)
 | An_CPiSnd : forall (G:context) (D:available_props) (g1 g2 g3:co) (B1 B2 a a' A b b' B:tm),
     AnnDefEq G D g1  ( (a_CPi (Eq a a' A) B1) )   ( (a_CPi (Eq b b' B) B2) )  ->
     AnnDefEq G  (dom  G )  g2 a a' ->
     AnnDefEq G  (dom  G )  g3 b b' ->
     AnnDefEq G D (g_CPiSnd g1 g2 g3)  (open_tm_wrt_co  B1   g2 )   (open_tm_wrt_co  B2   g3 )
 | An_Cast : forall (G:context) (D:available_props) (g1 g2:co) (b b' a a' A B:tm),
     AnnDefEq G D g1 a a' ->
     AnnIso G D g2 (Eq a a' A) (Eq b b' B) ->
     AnnDefEq G D (g_Cast g1 g2) b b'
 | An_IsoSnd : forall (G:context) (D:available_props) (g:co) (A B a a' b b':tm),
     AnnIso G D g  ( (Eq a a' A) )   ( (Eq b b' B) )  ->
     AnnDefEq G D (g_IsoSnd g) A B
with AnnCtx : context -> Prop :=    (* defn AnnCtx *)
 | An_Empty :
     AnnCtx  nil
 | An_ConsTm : forall (G:context) (x:tmvar) (A:tm),
     AnnCtx G ->
     AnnTyping G A a_Star ->
      ~ AtomSetImpl.In  x  (dom  G )  ->
     AnnCtx  (( x ~ Tm  A ) ++  G )
 | An_ConsCo : forall (G:context) (c:covar) (phi:constraint),
     AnnCtx G ->
     AnnPropWff G phi ->
      ~ AtomSetImpl.In  c  (dom  G )  ->
     AnnCtx  (( c ~ Co  phi ) ++  G )
with AnnSig : sig -> Prop :=    (* defn AnnSig *)
 | An_Sig_Empty :
     AnnSig  nil
 | An_Sig_ConsAx : forall (S:sig) (F:tyfam) (a A:tm),
     AnnSig S ->
     AnnTyping  nil  A a_Star ->
     AnnTyping  nil  a A ->
      ~ AtomSetImpl.In  F  (dom  S )  ->
     AnnSig  (( F ~ Ax a A )++ S ) .

(* defns Jred *)
