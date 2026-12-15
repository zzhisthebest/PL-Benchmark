namespace EffectExclusion

structure Lattice where
  T : Type
  meet : T → T → T
  join : T → T → T
  meet_comm : ∀ a b, meet a b = meet b a
  meet_assoc : ∀ a b c, meet (meet a b) c = meet a (meet b c)
  meet_absorb : ∀ a b, meet a (join a b) = a
  meet_idem : ∀ a, meet a a = a
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_absorb : ∀ a b, join a (meet a b) = a
  join_idem : ∀ a, join a a = a

  top : T
  bot : T
  negate : T → T
  ord : T → T → Prop
  meet_top : ∀ a, meet a top = a
  meet_bot : ∀ a, meet a bot = bot
  join_top : ∀ a, join a top = top
  join_bot : ∀ a, join a bot = a
  nontrivial : top ≠ bot
  distrib : ∀ a b c, meet a (join b c) = join (meet a b) (meet a c)
  negate_top : ∀ a, meet a (negate a) = bot
  negate_bot : ∀ a, join a (negate a) = top
  refl : ∀ a, ord a a
  antisymm : ∀ a b, ord a b → ord b a → a = b
  trans : ∀ a b c, ord a b → ord b c → ord a c
  meet_consistent : ∀ a b, ord a b ↔ a = meet a b
  join_consistent : ∀ a b, ord a b ↔ b = join a b

inductive qua (S : Lattice) where
  | qua_base : S.T → qua S
  | qua_bvar : Nat → qua S
  | qua_fvar : Nat → qua S
  | qua_meet : qua S → qua S → qua S
  | qua_join : qua S → qua S → qua S
  | qua_negate : qua S → qua S

mutual
inductive typ (S : Lattice) where
  | typ_top : typ S
  | typ_int : typ S
  | typ_bvar : Nat → typ S
  | typ_fvar : Nat → typ S
  | typ_arrow : qtyp S → qtyp S → typ S
  | typ_all : typ S → qtyp S → typ S
  | typ_qall : qua S → qtyp S → typ S
  | typ_sum : qtyp S → qtyp S → typ S
  | typ_pair : qtyp S → qtyp S → typ S
  | typ_ref : qtyp S → typ S

inductive qtyp (S : Lattice) where
  | qtyp_qtyp : qua S → typ S → qtyp S
end

inductive exp (S : Lattice) where
  | exp_int : qua S → Int → exp S
  | exp_bvar : Nat → exp S
  | exp_fvar : Nat → exp S
  | exp_abs : qua S → qtyp S → exp S → exp S
  | exp_app : exp S → exp S → exp S
  | exp_tabs : qua S → typ S → exp S → exp S
  | exp_tapp : exp S → typ S → exp S
  | exp_qabs : qua S → qua S → exp S → exp S
  | exp_qapp : exp S → qua S → exp S
  | exp_let : exp S → exp S → exp S
  | exp_inl : qua S → exp S → exp S
  | exp_inr : qua S → exp S → exp S
  | exp_case : exp S → exp S → exp S → exp S
  | exp_pair : qua S → exp S → exp S → exp S
  | exp_first : exp S → exp S
  | exp_second : exp S → exp S
  | exp_ref : qua S → exp S → exp S
  | exp_ref_label : qua S → Nat → exp S
  | exp_deref : exp S → exp S
  | exp_set_ref : exp S → exp S → exp S
  | exp_upqual : qua S → exp S → exp S
  | exp_check : qua S → exp S → exp S
  | exp_without : qua S → exp S → exp S
  | exp_do : S.T → exp S
  | exp_if0 : exp S → exp S → exp S → exp S

variable {S : Lattice}
open qua typ qtyp exp

def concretize : qua S → Option S.T
  | .qua_base b => some b
  | .qua_bvar _ | .qua_fvar _ => none
  | .qua_meet a b => return S.meet (← concretize a) (← concretize b)
  | .qua_join a b => return S.join (← concretize a) (← concretize b)
  | .qua_negate a => return S.negate (← concretize a)

def abstractize (b : S.T) : qua S := qua_base b

def open_qq_rec (K : Nat) (R : qua S) (Q : qua S) : qua S :=
  match Q with
  | qua_base b => qua_base b
  | qua_bvar J => if (K == J) then R else (qua_bvar J)
  | qua_fvar X => qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_join Q1 Q2 => qua_join (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_negate Q1 => qua_negate (open_qq_rec K R Q1)

mutual
def open_tt_rec (K : Nat) (U : typ S) (T : typ S) : typ S :=
  match T with
  | typ_top => typ_top
  | typ_int => typ_int
  | typ_bvar J => if K == J then U else (typ_bvar J)
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (open_tqt_rec K U T1) (open_tqt_rec (Nat.succ K) U T2)
  | typ_all T1 T2 => typ_all (open_tt_rec K U T1) (open_tqt_rec (Nat.succ K) U T2)
  | typ_qall Q T => typ_qall Q (open_tqt_rec (Nat.succ K) U T)
  | typ_sum T1 T2 => typ_sum (open_tqt_rec K U T1) (open_tqt_rec K U T2)
  | typ_pair T1 T2 => typ_pair (open_tqt_rec K U T1) (open_tqt_rec K U T2)
  | typ_ref T1 => typ_ref (open_tqt_rec K U T1)

def open_tqt_rec (K : Nat) (U : typ S) (T : qtyp S) : qtyp S :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp Q (open_tt_rec K U T)
end

mutual
def open_qt_rec (K : Nat) (R : qua S) (T : typ S) : typ S :=
  match T with
  | typ_top => typ_top
  | typ_int => typ_int
  | typ_bvar J => typ_bvar J
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (open_qqt_rec K R T1) (open_qqt_rec (Nat.succ K) R T2)
  | typ_all T1 T2 => typ_all (open_qt_rec K R T1) (open_qqt_rec (Nat.succ K) R T2)
  | typ_qall Q T => typ_qall (open_qq_rec K R Q) (open_qqt_rec (Nat.succ K) R T)
  | typ_sum T1 T2 => typ_sum (open_qqt_rec K R T1) (open_qqt_rec K R T2)
  | typ_pair T1 T2 => typ_pair (open_qqt_rec K R T1) (open_qqt_rec K R T2)
  | typ_ref T1 => typ_ref (open_qqt_rec K R T1)

def open_qqt_rec (K : Nat) (R : qua S) (T : qtyp S) : qtyp S :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp (open_qq_rec K R Q) (open_qt_rec K R T)
end

def open_te_rec (K : Nat) (U : typ S) (e : exp S) : exp S :=
  match e with
  | exp_int Q i => exp_int Q i
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs P (open_tqt_rec K U V)  (open_te_rec (Nat.succ K) U e1)
  | exp_app e1 e2 => exp_app  (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_tabs P V e1 => exp_tabs P (open_tt_rec K U V)  (open_te_rec (Nat.succ K) U e1)
  | exp_tapp e1 V => exp_tapp (open_te_rec K U e1) (open_tt_rec K U V)
  | exp_qabs P Q e1 => exp_qabs P Q (open_te_rec (Nat.succ K) U e1)
  | exp_qapp e1 Q => exp_qapp (open_te_rec K U e1) Q
  | exp_let e1 e2 => exp_let (open_te_rec K U e1) (open_te_rec (Nat.succ K) U e2)
  | exp_inl P e1 => exp_inl P (open_te_rec K U e1)
  | exp_inr P e2 => exp_inr P (open_te_rec K U e2)
  | exp_case e1 e2 e3 =>
      exp_case (open_te_rec K U e1) (open_te_rec (Nat.succ K) U e2) (open_te_rec (Nat.succ K) U e3)
  | exp_pair R e1 e2 => exp_pair R (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_first e1 => exp_first (open_te_rec K U e1)
  | exp_second e2 => exp_second (open_te_rec K U e2)
  | exp_ref P e1 => exp_ref P (open_te_rec K U e1)
  | exp_ref_label P l => exp_ref_label P l
  | exp_deref e1 => exp_deref (open_te_rec K U e1)
  | exp_set_ref e1 e2 => exp_set_ref (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_check P e1 => exp_check P (open_te_rec K U e1)
  | exp_upqual P e1 => exp_upqual P (open_te_rec K U e1)
  | exp_without P e1 => exp_without P (open_te_rec K U e1)
  | exp_do b => exp_do b
  | exp_if0 e1 e2 e3 =>
      exp_if0 (open_te_rec K U e1) (open_te_rec K U e2) (open_te_rec K U e3)

def open_qe_rec (K : Nat) (R : qua S) (e : exp S) : exp S :=
  match e with
  | exp_int P i => exp_int (open_qq_rec K R P) i
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs (open_qq_rec K R P) (open_qqt_rec K R V)  (open_qe_rec (Nat.succ K) R e1)
  | exp_app e1 e2 => exp_app  (open_qe_rec K R e1) (open_qe_rec K R e2)
  | exp_tabs P V e1 => exp_tabs (open_qq_rec K R P) (open_qt_rec K R V)  (open_qe_rec (Nat.succ K) R e1)
  | exp_tapp e1 V => exp_tapp (open_qe_rec K R e1) (open_qt_rec K R V)
  | exp_qabs P Q e1 => exp_qabs (open_qq_rec K R P) (open_qq_rec K R Q)  (open_qe_rec (Nat.succ K) R e1)
  | exp_qapp e1 Q => exp_qapp (open_qe_rec K R e1) (open_qq_rec K R Q)
  | exp_let e1 e2 => exp_let (open_qe_rec K R e1) (open_qe_rec (Nat.succ K) R e2)
  | exp_inl P e1 => exp_inl (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_inr P e2 => exp_inr (open_qq_rec K R P) (open_qe_rec K R e2)
  | exp_case e1 e2 e3 =>
      exp_case (open_qe_rec K R e1) (open_qe_rec (Nat.succ K) R e2) (open_qe_rec (Nat.succ K) R e3)
  | exp_pair P e1 e2 => exp_pair (open_qq_rec K R P) (open_qe_rec K R e1) (open_qe_rec K R e2)
  | exp_first e1 => exp_first (open_qe_rec K R e1)
  | exp_second e2 => exp_second (open_qe_rec K R e2)
  | exp_ref P e1 => exp_ref (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_ref_label P l => exp_ref_label (open_qq_rec K R P) l
  | exp_deref e1 => exp_deref (open_qe_rec K R e1)
  | exp_set_ref e1 e2 => exp_set_ref (open_qe_rec K R e1) (open_qe_rec K R e2)
  | exp_check P e1 => exp_check (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_upqual P e1 => exp_upqual (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_without P e1 => exp_without (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_do b => exp_do b
  | exp_if0 e1 e2 e3 =>
      exp_if0 (open_qe_rec K R e1) (open_qe_rec K R e2) (open_qe_rec K R e3)

def open_ee_rec (k : Nat) (f : exp S) (e : exp S) : exp S :=
  match e with
  | exp_int P i => exp_int P i
  | exp_bvar i => if k == i then f else (exp_bvar i)
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs P V (open_ee_rec (Nat.succ k) f e1)
  | exp_app e1 e2 => exp_app (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_tabs P V e1 => exp_tabs P V (open_ee_rec (Nat.succ k) f e1)
  | exp_tapp e1 V => exp_tapp (open_ee_rec k f e1) V
  | exp_qabs P Q e1 => exp_qabs P Q (open_ee_rec (Nat.succ k) f e1)
  | exp_qapp e1 Q => exp_qapp (open_ee_rec k f e1) Q
  | exp_let e1 e2 => exp_let (open_ee_rec k f e1) (open_ee_rec (Nat.succ k) f e2)
  | exp_inl P e1 => exp_inl P (open_ee_rec k f e1)
  | exp_inr P e2 => exp_inr P (open_ee_rec k f e2)
  | exp_case e1 e2 e3 =>
      exp_case (open_ee_rec k f e1)
               (open_ee_rec (Nat.succ k) f e2)
               (open_ee_rec (Nat.succ k) f e3)
  | exp_pair P e1 e2 => exp_pair P (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_first e1 => exp_first (open_ee_rec k f e1)
  | exp_second e2 => exp_second (open_ee_rec k f e2)
  | exp_ref P e1 => exp_ref P (open_ee_rec k f e1)
  | exp_ref_label P l => exp_ref_label P l
  | exp_deref e1 => exp_deref (open_ee_rec k f e1)
  | exp_set_ref e1 e2 => exp_set_ref (open_ee_rec k f e1) (open_ee_rec k f e2)
  | exp_check P e1 => exp_check P (open_ee_rec k f e1)
  | exp_upqual P e1 => exp_upqual P (open_ee_rec k f e1)
  | exp_without P e1 => exp_without P (open_ee_rec k f e1)
  | exp_do b => exp_do b
  | exp_if0 e1 e2 e3 =>
      exp_if0 (open_ee_rec k f e1)
              (open_ee_rec k f e2)
              (open_ee_rec k f e3)

def open_te := fun e U => open_te_rec (S := S) 0 U e

def open_ee := fun e1 e2 => open_ee_rec (S := S) 0 e2 e1

def open_qe := fun e R => open_qe_rec (S := S) 0 R e

def open_qqt := fun T R => open_qqt_rec (S := S) 0 R T

def open_tqt := fun T R => open_tqt_rec (S := S) 0 R T


inductive qual {S : Lattice} : qua S  →  Prop where
  | qual_base : qual (S := S) (qua_base b)
  | qual_fvar : qual (S := S) (qua_fvar X)
  | qual_meet : qual (S := S) Q1 → qual (S := S) Q2 → qual (S := S) (qua_meet Q1 Q2)
  | qual_join : qual (S := S) Q1 → qual (S := S) Q2 → qual (S := S) (qua_join Q1 Q2)
  | qual_negate : qual (S := S) Q1 → qual (S := S) (qua_negate Q1)

mutual
inductive lcType {S : Lattice} : typ S  →  Prop where
  | type_top : lcType (S := S) typ_top
  | type_int : lcType (S := S) typ_int
  | type_var : lcType (S := S) (typ_fvar X)
  | type_arrow : qtype T1 → qtype T2 → lcType (S := S) (typ_arrow T1 T2)
  | type_all : lcType (S := S) T1 → (∀ X : Nat, X ∉ (L : List Nat) → qtype (open_tqt T2 (typ_fvar X))) → lcType (S := S) (typ_all T1 T2)
  | type_qall : qual Q → (∀ X : Nat, X ∉ (L : List Nat) → qtype (open_qqt T (qua_fvar X))) → lcType (S := S) (typ_qall Q T)
  | type_sum : qtype T1 → qtype T2 → lcType (S := S) (typ_sum T1 T2)
  | type_pair : qtype T1 → qtype T2 → lcType (S := S) (typ_pair T1 T2)

inductive qtype {S : Lattice} : qtyp S  →  Prop where
  | qtype_qtyp : qual Q → lcType T → qtype (S := S) (qtyp_qtyp Q T)
end

inductive expr {S : Lattice} : exp S  →  Prop where
  | expr_int : qual P → expr (S := S) (exp_int P i)
  | expr_var : expr (S := S) (exp_fvar x)
  | expr_abs : qual P → qtype T → qual P → (∀ x : Nat, x ∉ (L : List Nat) → expr (S := S) (open_ee e1 (exp_fvar x))) → expr (S := S) (exp_abs P T e1)
  | expr_app : expr (S := S) e1 → expr (S := S) e2 → expr (S := S) (exp_app e1 e2)
  | expr_tabs : qual P → lcType T → (∀ X : Nat, X ∉ (L : List Nat) → expr (S := S) (open_te e1 (typ_fvar X))) → expr (S := S) (exp_tabs P T e1)
  | expr_tapp : expr (S := S) e1 → lcType V → expr (S := S) (exp_tapp e1 V)
  | expr_qabs : qual P → qual Q → (∀ X : Nat, X ∉ (L : List Nat) → expr (S := S) (open_qe e1 (qua_fvar X))) → expr (S := S) (exp_qabs P Q e1)
  | expr_qapp : expr (S := S) e1 → qual Q → expr (S := S) (exp_qapp e1 Q)
  | expr_let : expr (S := S) e1 → (∀ x : Nat, x ∉ (L : List Nat) → expr (S := S) (open_ee e2 (exp_fvar x))) → expr (S := S) (exp_let e1 e2)
  | expr_inl : qual P → expr (S := S) e1 → expr (S := S) (exp_inl P e1)
  | expr_inr : qual P → expr (S := S) e1 → expr (S := S) (exp_inr P e1)
  | expr_case : expr (S := S) e1 → (∀ x : Nat, x ∉ (L : List Nat) → expr (S := S) (open_ee e2 (exp_fvar x))) → (∀ x : Nat, x ∉ (L : List Nat) → expr (S := S) (open_ee e3 (exp_fvar x))) → expr (S := S) (exp_case e1 e2 e3)
  | expr_pair : qual P → expr (S := S) e1 → expr (S := S) e2 → expr (S := S) (exp_pair P e1 e2)
  | expr_first : expr (S := S) e1 → expr (S := S) (exp_first e1)
  | expr_second : expr (S := S) e1 → expr (S := S) (exp_second e1)
  | expr_upqual : qual P → expr (S := S) e1 → expr (S := S) (exp_upqual P e1)
  | expr_check : qual P → expr (S := S) e1 → expr (S := S) (exp_check P e1)
  | expr_without : qual P → expr (S := S) e1 → expr (S := S) (exp_without P e1)
  | expr_do : expr (S := S) (exp_do b)
  | expr_if0 : expr (S := S) e1 → expr (S := S) e2 → expr (S := S) e3 → expr (S := S) (exp_if0 e1 e2 e3)

inductive binding (S : Lattice) where
  | bind_sub : typ S  →  binding S
  | bind_typ : qtyp S  →  binding S
  | bind_qua : qua S  →  binding S
open binding
abbrev env (S : Lattice) := List (Nat × binding S)
def dom (E : env S) := E.map Prod.fst
def binds (x : Nat) (b : binding S) (E : env S) := (x,b) ∈ E

inductive wf_qua {S : Lattice} : env S  →  qua S  →  Prop where
  | wf_qua_base : wf_qua (S := S) E (qua_base b)
  | wf_qua_fvar : binds X (bind_qua R) E → wf_qua (S := S) E (qua_fvar X)
  | wf_qua_meet : wf_qua (S := S) E Q1 → wf_qua (S := S) E Q2 → wf_qua (S := S) E (qua_meet Q1 Q2)
  | wf_qua_join : wf_qua (S := S) E Q1 → wf_qua (S := S) E Q2 → wf_qua (S := S) E (qua_join Q1 Q2)
  | wf_qua_negate : wf_qua (S := S) E Q1 → wf_qua (S := S) E (qua_negate Q1)

mutual
inductive wf_typ {S : Lattice} : env S  →  typ S  →  Prop where
  | wf_typ_top : wf_typ (S := S) E typ_top
  | wf_typ_int : wf_typ (S := S) E typ_int
  | wf_typ_var : binds X (bind_sub U) E → wf_typ (S := S) E (typ_fvar X)
  | wf_typ_arrow : wf_qtyp E T1 → wf_qtyp E T2 → wf_typ (S := S) E (typ_arrow T1 T2)
  | wf_typ_all : wf_typ (S := S) E T1 → (∀ X : Nat, X ∉ (L : List Nat) → wf_qtyp ((X, bind_sub T1) :: E) (open_tqt T2 (typ_fvar X))) → wf_typ (S := S) E (typ_all T1 T2)
  | wf_typ_qall : wf_qua E T1 → (∀ X : Nat, X ∉ (L : List Nat) → wf_qtyp ((X, bind_qua T1) :: E) (open_qqt T2 (qua_fvar X))) → wf_typ (S := S) E (typ_qall T1 T2)
  | wf_typ_sum : wf_qtyp E T1 → wf_qtyp E T2 → wf_typ (S := S) E (typ_sum T1 T2)
  | wf_typ_pair : wf_qtyp E T1 → wf_qtyp E T2 → wf_typ (S := S) E (typ_pair T1 T2)

inductive wf_qtyp {S : Lattice} : env S  →  qtyp S  →  Prop where
  | wf_qtyp_qtyp : wf_qua E Q → wf_typ E T → wf_qtyp (S := S) E (qtyp_qtyp Q T)
end

inductive wf_env {S : Lattice} : env S  →  Prop where
  | wf_env_empty : wf_env (S := S) []
  | wf_env_sub : wf_env (S := S) E → wf_typ E T → X ∉ dom E → wf_env (S := S) ((X, bind_sub T) :: E)
  | wf_env_typ : wf_env (S := S) E → wf_qtyp E T → x ∉ dom E → wf_env (S := S) ((x, bind_typ T) :: E)
  | wf_env_qua : wf_env (S := S) E → wf_qua E Q → X ∉ dom E → wf_env (S := S) ((X, bind_qua Q) :: E)

inductive subqual {S : Lattice} : env S  →  qua S  →  qua S  →  Prop where
  | subqual_top : wf_env E → wf_qua E Q → subqual (S := S) E Q (qua_base S.top)
  | subqual_bot : wf_env E → wf_qua E Q → subqual (S := S) E (qua_base S.bot) Q
  | subqual_eval_elim : subqual (S := S) E Q Q' → concretize Q' = some b → subqual (S := S) E (qua_base b) R → subqual (S := S) E Q R
  | subqual_eval_intro : subqual (S := S) E Q' R → concretize Q' = some b → subqual (S := S) E Q (qua_base b) → subqual (S := S) E Q R
  | subqual_lift_elem : wf_env E → S.ord b1 b2 → subqual (S := S) E (qua_base b1) (qua_base b2)
  | subqual_refl_qvar : wf_env E → wf_qua E (qua_fvar X) → subqual (S := S) E (qua_fvar X) (qua_fvar X)
  | subqual_trans_qvar : binds X (bind_qua R) E → subqual (S := S) E R Q → subqual (S := S) E (qua_fvar X) Q
  | subqual_join_inl : subqual (S := S) E Q R1 → wf_qua E R2 → subqual (S := S) E Q (qua_join R1 R2)
  | subqual_join_inr : wf_qua E R1 → subqual (S := S) E Q R2 → subqual (S := S) E Q (qua_join R1 R2)
  | subqual_join_elim : subqual (S := S) E R1 Q → subqual (S := S) E R2 Q → subqual (S := S) E (qua_join R1 R2) Q
  | subqual_meet_eliml : subqual (S := S) E R1 Q → wf_qua E R2 → subqual (S := S) E (qua_meet R1 R2) Q
  | subqual_meet_elimr : wf_qua E R1 → subqual (S := S) E R2 Q → subqual (S := S) E (qua_meet R1 R2) Q
  | subqual_meet_intro : subqual (S := S) E Q R1 → subqual (S := S) E Q R2 → subqual (S := S) E Q (qua_meet R1 R2)
  | subqual_dist : wf_env E → wf_qua E Q → wf_qua E R → wf_qua E Src → subqual (S := S) E (qua_meet Q (qua_join R Src)) (qua_join (qua_meet Q R) (qua_meet Q Src))
  | subqual_trans : subqual (S := S) E Q R → subqual (S := S) E R Src → subqual (S := S) E Q Src
  | subqual_negate_intro : wf_env E → wf_qua E Q → subqual (S := S) E (qua_base S.top) (qua_join Q (qua_negate Q))
  | subqual_negate_elim : wf_env E → wf_qua E Q → subqual (S := S) E (qua_meet Q (qua_negate Q)) (qua_base S.bot)
  | subqual_refl_negate : wf_env E → wf_qua E Q → subqual (S := S) E (qua_negate Q) (qua_negate Q)

mutual
inductive sub {S : Lattice} : env S  →  typ S  →  typ S  →  Prop where
  | sub_top : wf_env E → wf_typ E Src → sub (S := S) E Src typ_top
  | sub_refl_int : wf_env E → sub (S := S) E typ_int typ_int
  | sub_refl_tvar : wf_env E → wf_typ E (typ_fvar X) → sub (S := S) E (typ_fvar X) (typ_fvar X)
  | sub_trans_tvar : binds X (bind_sub U) E → sub (S := S) E U T → sub (S := S) E (typ_fvar X) T
  | sub_arrow : subqtype E T1 S1 → subqtype E S2 T2 → sub (S := S) E (typ_arrow S1 S2) (typ_arrow T1 T2)
  | sub_all : sub (S := S) E T1 S1 → (∀ X : Nat, X ∉ (L : List Nat) → subqtype ((X, bind_sub T1) :: E) (open_tqt S2 (typ_fvar X)) (open_tqt T2 (typ_fvar X))) → sub (S := S) E (typ_all S1 S2) (typ_all T1 T2)
  | sub_qall : subqual E T1 S1 → (∀ X : Nat, X ∉ (L : List Nat) → subqtype ((X, bind_qua T1) :: E) (open_qqt S2 (qua_fvar X)) (open_qqt T2 (qua_fvar X))) → sub (S := S) E (typ_qall S1 S2) (typ_qall T1 T2)
  | sub_sum : subqtype E S1 T1 → subqtype E S2 T2 → sub (S := S) E (typ_sum S1 S2) (typ_sum T1 T2)
  | sub_pair : subqtype E S1 T1 → subqtype E S2 T2 → sub (S := S) E (typ_pair S1 S2) (typ_pair T1 T2)

inductive subqtype {S : Lattice} : env S  →  qtyp S  →  qtyp S  →  Prop where
  | sub_qtyp_qtyp : subqual E Q1 Q2 → sub E T1 T2 → subqtype (S := S) E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2)
end

inductive typing {S : Lattice} : env S  →  qua S  →  exp S  →  qtyp S  →  Prop where
  | typing_int : wf_env E → wf_qua E P → typing (S := S) E (qua_base S.bot) (exp_int P i) (qtyp_qtyp P typ_int)
  | typing_var : wf_env E → binds x (bind_typ T) E → typing (S := S) E (qua_base S.bot) (exp_fvar x) T
  | typing_abs : (∀ x : Nat, x ∉ (L : List Nat) → typing (S := S) ((x, bind_typ V) :: E) P (open_ee e1 (exp_fvar x)) T1) → typing (S := S) E (qua_base S.bot) (exp_abs P V e1) (qtyp_qtyp P (typ_arrow V T1))
  | typing_app : typing (S := S) E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) → typing (S := S) E Q e2 T1 → typing (S := S) E Q (exp_app e1 e2) T2
  | typing_tabs : (∀ X : Nat, X ∉ (L : List Nat) → typing (S := S) ((X, bind_sub V) :: E) P (open_te e1 (typ_fvar X)) (open_tqt T1 (typ_fvar X))) → typing (S := S) E (qua_base S.bot) (exp_tabs P V e1) (qtyp_qtyp P (typ_all V T1))
  | typing_tapp : typing (S := S) E Q e1 (qtyp_qtyp Q (typ_all T1 T2)) → sub E T T1 → typing (S := S) E Q (exp_tapp e1 T) (open_tqt T2 T)
  | typing_qabs : wf_qua E P → (∀ X : Nat, X ∉ (L : List Nat) → typing (S := S) ((X, bind_qua Q) :: E) P (open_qe e1 (qua_fvar X)) (open_qqt T1 (qua_fvar X))) → typing (S := S) E (qua_base S.bot) (exp_qabs P Q e1) (qtyp_qtyp P (typ_qall Q T1))
  | typing_qapp : typing (S := S) E Q e1 (qtyp_qtyp Q (typ_qall Q1 T)) → subqual E Q Q1 → typing (S := S) E Q (exp_qapp e1 Q) (open_qqt T Q)
  | typing_sub : typing (S := S) E Q e Src → subqtype E Src T → typing (S := S) E Q e T
  | typing_subqual : typing (S := S) E Q e T → subqual E Q R → typing (S := S) E R e T
  | typing_let : typing (S := S) E Q e1 T1 → (∀ x : Nat, x ∉ (L : List Nat) → typing (S := S) ((x, bind_typ T1) :: E) Q (open_ee e2 (exp_fvar x)) T2) → typing (S := S) E Q (exp_let e1 e2) T2
  | typing_inl : wf_qua E P → typing (S := S) E Q e1 T1 → wf_qtyp E T2 → typing (S := S) E Q (exp_inl P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | typing_inr : wf_qua E P → typing (S := S) E Q e1 T2 → wf_qtyp E T1 → typing (S := S) E Q (exp_inr P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | typing_case : typing (S := S) E Q e1 (qtyp_qtyp P (typ_sum T1 T2)) → (∀ x : Nat, x ∉ (L : List Nat) → typing (S := S) ((x, bind_typ T1) :: E) Q (open_ee e2 (exp_fvar x)) T) → (∀ x : Nat, x ∉ (L : List Nat) → typing (S := S) ((x, bind_typ T2) :: E) Q (open_ee e3 (exp_fvar x)) T) → typing (S := S) E Q (exp_case e1 e2 e3) T
  | typing_pair : wf_qua E P → typing (S := S) E Q e1 T1 → typing (S := S) E Q e2 T2 → typing (S := S) E Q (exp_pair P e1 e2) (qtyp_qtyp P (typ_pair T1 T2))
  | typing_first : typing (S := S) E Q e (qtyp_qtyp P (typ_pair T1 T2)) → typing (S := S) E Q (exp_first e) T1
  | typing_second : typing (S := S) E Q e (qtyp_qtyp P (typ_pair T1 T2)) → typing (S := S) E Q (exp_second e) T2
  | typing_upqual : typing (S := S) E R e (qtyp_qtyp Q T) → subqual E Q P → typing (S := S) E R (exp_upqual P e) (qtyp_qtyp P T)
  | typing_check : typing (S := S) E R e (qtyp_qtyp Q T) → subqual E Q P → typing (S := S) E R (exp_check P e) (qtyp_qtyp Q T)
  | typing_without : typing (S := S) E R e (qtyp_qtyp Q T) → subqual E R (qua_negate P) → typing (S := S) E R (exp_without P e) (qtyp_qtyp Q T)
  | typing_do : wf_env E → typing (S := S) E (qua_base b) (exp_do b) (qtyp_qtyp (qua_base S.bot) typ_int)
  | typing_if0 : typing (S := S) E R e1 (qtyp_qtyp Q typ_int) → typing (S := S) E R e2 T → typing (S := S) E R e3 T → typing (S := S) E R (exp_if0 e1 e2 e3) T

inductive value {S : Lattice} : exp S  →  Prop where
  | value_int : qual P → value (S := S) (exp_int P x)
  | value_abs : expr (exp_abs P T e1) → value (S := S) (exp_abs P T e1)
  | value_tabs : expr (exp_tabs P T e1) → value (S := S) (exp_tabs P T e1)
  | value_qabs : expr (exp_qabs P Q e1) → value (S := S) (exp_qabs P Q e1)
  | value_inl : qual P → value (S := S) e1 → value (S := S) (exp_inl P e1)
  | value_inr : qual P → value (S := S) e1 → value (S := S) (exp_inr P e1)
  | value_pair : qual P → value (S := S) e1 → value (S := S) e2 → value (S := S) (exp_pair P e1 e2)

inductive frame (S : Lattice) where
  | frame_abs (e : exp S) : frame S
  | frame_app (f : exp S) : frame S
  | frame_tabs (T : typ S) : frame S
  | frame_qabs (R : qua S) : frame S
  | frame_let (e : exp S) : frame S
  | frame_inl (P : qua S) : frame S
  | frame_inr (P : qua S) : frame S
  | frame_case (e1 : exp S) (e2 : exp S) : frame S
  | frame_pair_1 (P : qua S) (e1 : exp S) : frame S
  | frame_pair_2 (P : qua S) (e2 : exp S) : frame S
  | frame_first : frame S
  | frame_second : frame S
  | frame_upqual (P : qua S) : frame S
  | frame_check (P : qua S) : frame S
  | frame_without : S.T  →  frame S
  | frame_barrier : S.T  →  frame S
  | frame_if0 (e1 : exp S) (e2: exp S) : frame S
open frame
abbrev ctx (S : Lattice) := List (frame S)

inductive typing_ctx {S : Lattice} : env S  →  qua S  →  ctx S  →  qtyp S  →  qtyp S  →  Prop where
  | typing_ctx_done : wf_env E → wf_qua E Q → wf_qtyp E T → typing_ctx (S := S) E Q [] T T
  | typing_ctx_abs : typing_ctx (S := S) E Q c T2 U → typing E Q e1 T1 → typing_ctx (S := S) E Q (frame_abs e1 :: c) (qtyp_qtyp Q (typ_arrow T1 T2)) U
  | typing_ctx_app : typing_ctx (S := S) E Q c T2 U → value e1 → typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) → typing_ctx (S := S) E Q (frame_app e1 :: c) T1 U
  | typing_ctx_tabs : typing_ctx (S := S) E Q c (open_tqt T2 T1') U → sub E T1' T1 → (∀ X : Nat, X ∉ (L : List Nat) → wf_qtyp ((X, bind_sub T1) :: E) (open_tqt T2 (typ_fvar X))) → typing_ctx (S := S) E Q (frame_tabs T1' :: c) (qtyp_qtyp Q (typ_all T1 T2)) U
  | typing_ctx_qabs : typing_ctx (S := S) E Q c (open_qqt T2 R') U → subqual E R' R → (∀ X : Nat, X ∉ (L : List Nat) → wf_qtyp ((X, bind_qua R) :: E) (open_qqt T2 (qua_fvar X))) → typing_ctx (S := S) E Q (frame_qabs R' :: c) (qtyp_qtyp Q (typ_qall R T2)) U
  | typing_ctx_let : typing_ctx (S := S) E Q c T2 U → (∀ x : Nat, x ∉ (L : List Nat) → typing ((x, bind_typ T1) :: E) Q (open_ee e1 (exp_fvar x)) T2) → typing_ctx (S := S) E Q (frame_let e1 :: c) T1 U
  | typing_ctx_inl : typing_ctx (S := S) E Q c (qtyp_qtyp P (typ_sum T1 T2)) U → typing_ctx (S := S) E Q (frame_inl P :: c) T1 U
  | typing_ctx_inr : typing_ctx (S := S) E Q c (qtyp_qtyp P (typ_sum T1 T2)) U → typing_ctx (S := S) E Q (frame_inr P :: c) T2 U
  | typing_ctx_case : wf_qua E P → typing_ctx (S := S) E Q c T U → (∀ x : Nat, x ∉ (L : List Nat) → typing ((x, bind_typ T1) :: E) Q (open_ee e2 (exp_fvar x)) T) → (∀ x : Nat, x ∉ (L : List Nat) → typing ((x, bind_typ T2) :: E) Q (open_ee e3 (exp_fvar x)) T) → typing_ctx (S := S) E Q (frame_case e2 e3 :: c) (qtyp_qtyp P (typ_sum T1 T2)) U
  | typing_ctx_pair_1 : wf_qua E P → typing_ctx (S := S) E Q c (qtyp_qtyp P (typ_pair T1 T2)) U → typing E Q e T2 → typing_ctx (S := S) E Q (frame_pair_1 P e :: c) T1 U
  | typing_ctx_pair_2 : wf_qua E P → typing_ctx (S := S) E Q c (qtyp_qtyp P (typ_pair T1 T2)) U → value v → typing E Q v T1 → typing_ctx (S := S) E Q (frame_pair_2 P v :: c) T2 U
  | typing_ctx_first : wf_qua E P → typing_ctx (S := S) E Q c T1 U → wf_qtyp E T2 → typing_ctx (S := S) E Q (frame_first :: c) (qtyp_qtyp P (typ_pair T1 T2)) U
  | typing_ctx_second : wf_qua E P → typing_ctx (S := S) E Q c T2 U → wf_qtyp E T1 → typing_ctx (S := S) E Q (frame_second :: c) (qtyp_qtyp P (typ_pair T1 T2)) U
  | typing_ctx_barrier : typing_ctx (S := S) E Q c T U → (concretize Q) = some s → S.ord t s → typing_ctx (S := S) E (abstractize t) (frame_barrier t :: c) T U
  | typing_ctx_upqual : typing_ctx (S := S) E Q c (qtyp_qtyp P T) U → typing_ctx (S := S) E Q (frame_upqual P :: c) (qtyp_qtyp P T) U
  | typing_ctx_check : wf_qua E R → typing_ctx (S := S) E Q c (qtyp_qtyp P T) U → typing_ctx (S := S) E Q (frame_check R :: c) (qtyp_qtyp (qua_meet P R) T) U
  | typing_ctx_sub : typing_ctx (S := S) E Q c T U → subqtype E Src T → typing_ctx (S := S) E Q c Src U
  | typing_ctx_subqual : typing_ctx (S := S) E Q c T U → subqual E R Q → typing_ctx (S := S) E R c T U
  | typing_ctx_without : typing_ctx (S := S) E Q c T U → typing_ctx (S := S) E (qua_meet (abstractize (S.negate t)) Q) (frame_without t :: c) T U
  | typing_ctx_if0 : wf_qua E Q → typing_ctx (S := S) E R c T U → typing E R e2 T → typing E R e3 T → typing_ctx (S := S) E R (frame_if0 e2 e3 :: c) (qtyp_qtyp Q typ_int) U

inductive state (S : Lattice) where
  | state_step (e : exp S) (c : ctx S) : state S
open state

inductive typing_state {S : Lattice} : env S  →  state S  →  qtyp S  →  Prop where
  | typing_step : typing E Q e T → typing_ctx E Q c T U → typing_state (S := S) E (state_step (e) (c)) U

inductive barrier_compatible {S : Lattice} : ctx S  →  S.T  →  Prop where
  | barrier_compatible_done : barrier_compatible (S := S) [] s
  | barrier_compatible_frame : barrier_compatible (S := S) c s → S.ord s t → barrier_compatible (S := S) (frame_barrier t :: c) s
  | barrier_compatible_without : barrier_compatible (S := S) c s → S.ord s (S.negate t) → barrier_compatible (S := S) (frame_without t :: c) s
  | barrier_compatible_other : barrier_compatible (S := S) c s → (∀ t, f ≠ frame_barrier t) → (∀ t, f ≠ frame_without t) → barrier_compatible (S := S) (f :: c) s

inductive step {S : Lattice} : state S  →  state S  →  Prop where
  | step_barrier : value e → step (S := S) (state_step (e) (frame_barrier s :: k)) (state_step (e) (k))
  | step_app_1 : step (S := S) (state_step ((exp_app e1 e2)) (k)) (state_step (e1) (frame_abs e2 :: k))
  | step_app_2 : value v → step (S := S) (state_step (v) (frame_abs e2 :: k)) (state_step (e2) (frame_app v :: k))
  | step_tapp : step (S := S) (state_step ((exp_tapp e1 T)) (k)) (state_step (e1) (frame_tabs T :: k))
  | step_qapp : step (S := S) (state_step ((exp_qapp e1 Q)) (k)) (state_step (e1) (frame_qabs Q :: k))
  | step_let : step (S := S) (state_step ((exp_let e1 e2)) (k)) (state_step (e1) (frame_let e2 :: k))
  | step_inl : step (S := S) (state_step ((exp_inl P e1)) (k)) (state_step (e1) (frame_inl P :: k))
  | step_inr : step (S := S) (state_step ((exp_inr P e1)) (k)) (state_step (e1) (frame_inr P :: k))
  | step_case : step (S := S) (state_step ((exp_case e1 e2 e3)) (k)) (state_step (e1) (frame_case e2 e3 :: k))
  | step_pair_1 : step (S := S) (state_step ((exp_pair P e1 e2)) (k)) (state_step (e1) (frame_pair_1 P e2 :: k))
  | step_pair_2 : value v → step (S := S) (state_step (v) (frame_pair_1 P e2 :: k)) (state_step (e2) (frame_pair_2 P v :: k))
  | step_first : step (S := S) (state_step ((exp_first e1)) (k)) (state_step (e1) (frame_first :: k))
  | step_second : step (S := S) (state_step ((exp_second e1)) (k)) (state_step (e1) (frame_second :: k))
  | step_app_abs : value e2 → concretize Q = some t → barrier_compatible k t → step (S := S) (state_step (e2) (frame_app (exp_abs Q V e1) :: k)) (state_step ((open_ee e1 e2)) (frame_barrier t :: k))
  | step_app_tabs : lcType V → concretize P = some t → barrier_compatible k t → step (S := S) (state_step ((exp_tabs P T e1)) (frame_tabs V :: k)) (state_step ((open_te e1 V)) (frame_barrier t :: k))
  | step_app_qabs : qual R → concretize P = some t → barrier_compatible k t → step (S := S) (state_step ((exp_qabs P Q e1)) (frame_qabs R :: k)) (state_step ((open_qe e1 R)) (frame_barrier t :: k))
  | step_let_value : value v1 → step (S := S) (state_step (v1) (frame_let e2 :: k)) (state_step ((open_ee e2 v1)) (k))
  | step_case_inl : value v1 → step (S := S) (state_step ((exp_inl P v1)) (frame_case e2 e3 :: k)) (state_step ((open_ee e2 v1)) (k))
  | step_case_inr : value v1 → step (S := S) (state_step ((exp_inr P v1)) (frame_case e2 e3 :: k)) (state_step ((open_ee e3 v1)) (k))
  | step_first_pair : value v1 → value v2 → step (S := S) (state_step ((exp_pair P v1 v2)) (frame_first :: k)) (state_step (v1) (k))
  | step_second_pair : value v1 → value v2 → step (S := S) (state_step ((exp_pair P v1 v2)) (frame_second :: k)) (state_step (v2) (k))
  | step_make_inl : value v1 → step (S := S) (state_step (v1) (frame_inl P :: k)) (state_step ((exp_inl P v1)) (k))
  | step_make_inr : value v1 → step (S := S) (state_step (v1) (frame_inr P :: k)) (state_step ((exp_inr P v1)) (k))
  | step_make_pair : value v2 → value v1 → step (S := S) (state_step (v2) (frame_pair_2 P v1 :: k)) (state_step ((exp_pair P v1 v2)) (k))
  | step_upqual_1 : step (S := S) (state_step ((exp_upqual P e1)) (k)) (state_step (e1) ((frame_upqual P :: k)))
  | step_upqual_int : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_int Q z)) (frame_upqual P :: k)) (state_step ((exp_int P z)) (k))
  | step_upqual_abs : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_abs Q V e1)) (frame_upqual P :: k)) (state_step ((exp_abs P V e1)) (k))
  | step_upqual_tabs : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_tabs Q V e1)) (frame_upqual P :: k)) (state_step ((exp_tabs P V e1)) (k))
  | step_upqual_qabs : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_qabs Q V e1)) (frame_upqual P :: k)) (state_step ((exp_qabs P V e1)) (k))
  | step_upqual_inl : value v1 → concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_inl Q v1)) (frame_upqual P :: k)) (state_step ((exp_inl P v1)) (k))
  | step_upqual_inr : value v1 → concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_inr Q v1)) (frame_upqual P :: k)) (state_step ((exp_inr P v1)) (k))
  | step_upqual_pair : value v1 → value v2 → S.ord cQ cP → concretize P = some cP → concretize Q = some cQ → step (S := S) (state_step ((exp_pair Q v1 v2)) (frame_upqual P :: k)) (state_step ((exp_pair P v1 v2)) (k))
  | step_check_1 : step (S := S) (state_step ((exp_check P e1)) (k)) (state_step (e1) ((frame_check P :: k)))
  | step_check_int : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_int Q z)) (frame_check P :: k)) (state_step ((exp_int Q z)) (k))
  | step_check_abs : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_abs Q V e1)) (frame_check P :: k)) (state_step ((exp_abs Q V e1)) (k))
  | step_check_tabs : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_tabs Q V e1)) (frame_check P :: k)) (state_step ((exp_tabs Q V e1)) (k))
  | step_check_qabs : concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_qabs Q V e1)) (frame_check P :: k)) (state_step ((exp_qabs Q V e1)) (k))
  | step_check_inl : value v1 → concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_inl Q v1)) (frame_check P :: k)) (state_step ((exp_inl Q v1)) (k))
  | step_check_inr : value v1 → concretize P = some cP → concretize Q = some cQ → S.ord cQ cP → step (S := S) (state_step ((exp_inr Q v1)) (frame_check P :: k)) (state_step ((exp_inr Q v1)) (k))
  | step_check_pair : value v1 → value v2 → concretize P = some cP → concretize Q = some cQ → step (S := S) (state_step ((exp_pair Q v1 v2)) (frame_check P :: k)) (state_step ((exp_pair Q v1 v2)) (k))
  | step_without : concretize Q = some t → step (S := S) (state_step (exp_without Q e1) (k)) (state_step (e1) (frame_without t :: k))
  | step_elim_without : value e → step (S := S) (state_step (e) (frame_without s :: k)) (state_step (e) (k))
  | step_do : barrier_compatible k b → step (S := S) (state_step (exp_do b) (k)) (state_step ((exp_int (qua_base S.bot) 42)) (k))
  | step_if0 : step (S := S) (state_step ((exp_if0 e1 e2 e3)) (k)) (state_step (e1) (frame_if0 e2 e3 :: k))
  | step_if0_zero : step (S := S) (state_step ((exp_int Q 0)) (frame_if0 e2 e3 :: k)) (state_step (e2) (k))
  | step_if0_nonzero : (n ≠ 0) → step (S := S) (state_step ((exp_int Q n)) (frame_if0 e2 e3 :: k)) (state_step (e3) (k))

inductive done_state {S : Lattice} : state S  →  Prop where
  | done_value : value v → done_state (S := S) (state_step v [])

theorem preservation {E : env S} {a b : state S} {U : qtyp S} :
    typing_state E a U → step a b → typing_state E b U := by sorry

theorem progress {a : state S} {U : qtyp S} :
    typing_state [] a U → done_state a ∨ ∃ b, step a b := by sorry

end EffectExclusion
