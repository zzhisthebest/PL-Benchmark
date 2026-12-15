Require Export usage_sig.
Local Open Scope nat_scope.

Inductive tm : Set :=
 | a_TyUnit : tm
 | a_TmUnit : tm
 | a_letunitB (a:tm) (b:tm) (B:tm)
 | a_Pi (q:usage) (A:tm) (B:tm)
 | a_Lam (q:usage) (A:tm) (a:tm)
 | a_App (a:tm) (b:tm)
 | a_Box (q:usage) (A:tm)
 | a_LetBoxB (a:tm) (b:tm) (B:tm)
 | a_Type : tm
 | a_Var (i:nat)
 | a_box (q:usage) (a:tm)
 | a_Let (a:tm) (b:tm)
 | a_Sum (A1:tm) (A2:tm)
 | a_Inj1 (a:tm)
 | a_Inj2 (a:tm)
 | a_Case (q:usage) (a:tm) (b1:tm) (b2:tm) (B:tm)
 | a_Sigma (q:usage) (A:tm) (B:tm)
 | a_Tensor (a:tm) (b:tm)
 | a_Spread (a:tm) (b:tm) (B:tm).

Definition lift_ren (f : nat -> nat) (i : nat) : nat :=
  match i with 0 => 0 | S j => S (f j) end.

Fixpoint ren (f : nat -> nat) (a0 : tm) : tm :=
  match a0 with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_letunitB a b B => a_letunitB (ren f a) (ren f b) (ren f B)
  | a_Pi q A B => a_Pi q (ren f A) (ren (lift_ren f) B)
  | a_Lam q A a => a_Lam q (ren f A) (ren (lift_ren f) a)
  | a_App a b => a_App (ren f a) (ren f b)
  | a_Box q A => a_Box q (ren f A)
  | a_LetBoxB a b B => a_LetBoxB (ren f a) (ren (lift_ren f) b) (ren f B)
  | a_Type => a_Type
  | a_Var i => a_Var (f i)
  | a_box q a => a_box q (ren f a)
  | a_Let a b => a_Let (ren f a) (ren (lift_ren f) b)
  | a_Sum A1 A2 => a_Sum (ren f A1) (ren f A2)
  | a_Inj1 a => a_Inj1 (ren f a)
  | a_Inj2 a => a_Inj2 (ren f a)
  | a_Case q a b1 b2 B => a_Case q (ren f a) (ren f b1) (ren f b2) (ren f B)
  | a_Sigma q A B => a_Sigma q (ren f A) (ren (lift_ren f) B)
  | a_Tensor a b => a_Tensor (ren f a) (ren f b)
  | a_Spread a b B => a_Spread (ren f a) (ren (lift_ren f) b) (ren f B)
  end.

Definition lift_inst (f : nat -> tm) (i : nat) : tm :=
  match i with 0 => a_Var 0 | S j => ren S (f j) end.

Fixpoint inst (f : nat -> tm) (a0 : tm) : tm :=
  match a0 with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_letunitB a b B => a_letunitB (inst f a) (inst f b) (inst f B)
  | a_Pi q A B => a_Pi q (inst f A) (inst (lift_inst f) B)
  | a_Lam q A a => a_Lam q (inst f A) (inst (lift_inst f) a)
  | a_App a b => a_App (inst f a) (inst f b)
  | a_Box q A => a_Box q (inst f A)
  | a_LetBoxB a b B => a_LetBoxB (inst f a) (inst (lift_inst f) b) (inst f B)
  | a_Type => a_Type
  | a_Var i => f i
  | a_box q a => a_box q (inst f a)
  | a_Let a b => a_Let (inst f a) (inst (lift_inst f) b)
  | a_Sum A1 A2 => a_Sum (inst f A1) (inst f A2)
  | a_Inj1 a => a_Inj1 (inst f a)
  | a_Inj2 a => a_Inj2 (inst f a)
  | a_Case q a b1 b2 B => a_Case q (inst f a) (inst f b1) (inst f b2) (inst f B)
  | a_Sigma q A B => a_Sigma q (inst f A) (inst (lift_inst f) B)
  | a_Tensor a b => a_Tensor (inst f a) (inst f b)
  | a_Spread a b B => a_Spread (inst f a) (inst (lift_inst f) b) (inst f B)
  end.

Definition open_body (body arg : tm) : tm :=
  inst (fun i => match i with 0 => arg | S j => a_Var j end) body.

Fixpoint lc_at (n : nat) (a0 : tm) : Prop :=
  match a0 with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_letunitB a b B => lc_at n a /\ lc_at n b /\ lc_at n B
  | a_Pi q A B => lc_at n A /\ lc_at (S n) B
  | a_Lam q A a => lc_at n A /\ lc_at (S n) a
  | a_App a b => lc_at n a /\ lc_at n b
  | a_Box q A => lc_at n A
  | a_LetBoxB a b B => lc_at n a /\ lc_at (S n) b /\ lc_at n B
  | a_Type => True
  | a_Var i => i < n
  | a_box q a => lc_at n a
  | a_Let a b => lc_at n a /\ lc_at (S n) b
  | a_Sum A1 A2 => lc_at n A1 /\ lc_at n A2
  | a_Inj1 a => lc_at n a
  | a_Inj2 a => lc_at n a
  | a_Case q a b1 b2 B => lc_at n a /\ lc_at n b1 /\ lc_at n b2 /\ lc_at n B
  | a_Sigma q A B => lc_at n A /\ lc_at (S n) B
  | a_Tensor a b => lc_at n a /\ lc_at n b
  | a_Spread a b B => lc_at n a /\ lc_at (S n) b /\ lc_at n B
  end.

Inductive Step (width : nat) : tm -> tm -> Prop :=
 | S_AppCong : forall (a b a':tm),
     lc_at width b ->
     Step width a a' ->
     Step width (a_App a b) (a_App a' b)
 | S_Beta : forall (q:usage) (A a b:tm),
     lc_at width A ->
     lc_at width (a_Lam q A a) ->
     lc_at width b ->
     Step width (a_App  ( (a_Lam q A a) )  b)  (open_body  a   b )
 | S_UnitCong : forall (a b B a':tm),
     lc_at width b ->
     lc_at width B ->
     Step width a a' ->
     Step width (a_letunitB a b B) (a_letunitB a' b B)
 | S_UnitBeta : forall (b B:tm),
     lc_at width B ->
     lc_at width b ->
     Step width (a_letunitB a_TmUnit b B) b
 | S_BoxCong : forall (a b B a':tm),
     lc_at width (a_LetBoxB a b B) ->
     lc_at width B ->
     Step width a a' ->
     Step width (a_LetBoxB a b B) (a_LetBoxB a' b B)
 | S_BoxBeta : forall (q:usage) (a b B:tm),
     lc_at width (a_LetBoxB (a_box q a) b B) ->
     lc_at width B ->
     lc_at width a ->
     Step width (a_LetBoxB (a_box q a) b B)  (open_body  b   a )
 | S_CaseCong : forall (q:usage) (a b1 b2 B a':tm),
     lc_at width b1 ->
     lc_at width b2 ->
     lc_at width B ->
     Step width a a' ->
     Step width (a_Case q a b1 b2 B) (a_Case q a' b1 b2 B)
 | S_Case1Beta : forall (q:usage) (a b1 b2 B:tm),
     lc_at width b2 ->
     lc_at width B ->
     lc_at width b1 ->
     lc_at width a ->
     Step width (a_Case q  ( (a_Inj1 a) )  b1 b2 B) (a_App b1 a)
 | S_Case2Beta : forall (q:usage) (a b1 b2 B:tm),
     lc_at width b1 ->
     lc_at width B ->
     lc_at width b2 ->
     lc_at width a ->
     Step width (a_Case q  ( (a_Inj2 a) )  b1 b2 B) (a_App b2 a)
 | S_SpreadCong : forall (a b B a':tm),
     lc_at width (a_Spread a b B) ->
     lc_at width B ->
     Step width a a' ->
     Step width (a_Spread a b B) (a_Spread a' b B)
 | S_SpreadBeta : forall (a0 a1 b B:tm),
     lc_at width (a_Spread (a_Tensor a0 a1) b B) ->
     lc_at width B ->
     lc_at width a0 ->
     lc_at width a1 ->
     Step width (a_Spread (a_Tensor a0 a1) b B) (a_App  (open_body  b   a0 )  a1).

