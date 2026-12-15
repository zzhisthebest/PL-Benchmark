namespace ExtendedBase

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
  ord : T → T → Prop
  meet_top : ∀ a, meet a top = a
  meet_bot : ∀ a, meet a bot = bot
  join_top : ∀ a, join a top = top
  join_bot : ∀ a, join a bot = a
  nontrivial : top ≠ bot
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

mutual
inductive typ (S : Lattice) where
  | typ_top : typ S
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

variable {S : Lattice}
open qua typ qtyp exp

def concretize : qua S → Option S.T
  | .qua_base b => some b
  | .qua_bvar _ | .qua_fvar _ => none
  | .qua_meet a b => return S.meet (← concretize a) (← concretize b)
  | .qua_join a b => return S.join (← concretize a) (← concretize b)


def open_qq_rec (K : Nat) (R : qua S) (Q : qua S) : qua S :=
  match Q with
  | qua_base b => qua_base b
  | qua_bvar J => if (K = J) then R else (qua_bvar J)
  | qua_fvar X => qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_join Q1 Q2 => qua_join (open_qq_rec K R Q1) (open_qq_rec K R Q2)


mutual
def open_tt_rec (K : Nat) (U : typ S) (T : typ S) : typ S :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => if K = J then U else (typ_bvar J)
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


def open_qe_rec (K : Nat) (R : qua S) (e : exp S) : exp S :=
  match e with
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


def open_ee_rec (k : Nat) (f : exp S) (e : exp S) : exp S :=
  match e with
  | exp_bvar i => if k = i then f else (exp_bvar i)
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


def open_te e U := open_te_rec (S := S) 0 U e

def open_ee e1 e2 := open_ee_rec (S := S) 0 e2 e1

def open_qe e R := open_qe_rec (S := S) 0 R e

def open_qqt T R := open_qqt_rec (S := S) 0 R T

def open_tqt T R := open_tqt_rec (S := S) 0 R T


inductive qual {S : Lattice} : qua S → Prop where
  | qual_base : ∀ b,
      qual (qua_base b)
  | qual_fvar : ∀ (X : Nat),
      qual (qua_fvar X)
  | qual_meet : ∀ Q1 Q2,
      qual Q1 →
      qual Q2 →
      qual (qua_meet Q1 Q2)
  | qual_join : ∀ Q1 Q2,
      qual Q1 →
      qual Q2 →
      qual (qua_join Q1 Q2)

mutual
inductive type {S : Lattice} : typ S → Prop where
  | type_top :
      type typ_top
  | type_var : ∀ X,
      type (typ_fvar X)
  | type_arrow : ∀ T1 T2,
      qtype T1 →
      qtype T2 →
      type (typ_arrow T1 T2)
  | type_all : ∀ (L : List Nat) T1 T2,
      type T1 →
      (∀ (X : Nat), X ∉ L → qtype (open_tqt T2 (typ_fvar X))) →
      type (typ_all T1 T2)
  | type_qall : ∀ (L : List Nat) Q T,
      qual Q →
      (∀ (X : Nat), X ∉ L → qtype (open_qqt T (qua_fvar X))) →
      type (typ_qall Q T)
  | type_sum : ∀ T1 T2,
      qtype T1 →
      qtype T2 →
      type (typ_sum T1 T2)
  | type_pair : ∀ T1 T2,
      qtype T1 →
      qtype T2 →
      type (typ_pair T1 T2)
inductive qtype {S : Lattice} : qtyp S → Prop where
  | qtype_qtyp : ∀ Q T,
      qual Q →
      type T →
      qtype (qtyp_qtyp Q T)
end

inductive expr {S : Lattice} : exp S → Prop where
  | expr_var : ∀ x,
      expr (exp_fvar x)
  | expr_abs : ∀ (L : List Nat) P T e1,
      qual P →
      qtype T →
      (∀ (x : Nat), x ∉ L → expr (open_ee e1 (exp_fvar x))) →
      expr (exp_abs P T e1)
  | expr_app : ∀ e1 e2,
      expr e1 →
      expr e2 →
      expr (exp_app e1 e2)
  | expr_tabs : ∀ (L : List Nat) P T e1,
      qual P →
      type T →
      (∀ (X : Nat), X ∉ L → expr (open_te e1 (typ_fvar X))) →
      expr (exp_tabs P T e1)
  | expr_tapp : ∀ e1 V,
      expr e1 →
      type V →
      expr (exp_tapp e1 V)
  | expr_qabs : ∀ (L : List Nat) P Q e1,
      qual P →
      qual Q →
      (∀ (X : Nat), X ∉ L → expr (open_qe e1 (qua_fvar X))) →
      expr (exp_qabs P Q e1)
  | expr_qapp : ∀ e1 Q,
      expr e1 →
      qual Q →
      expr (exp_qapp e1 Q)
  | expr_let : ∀ (L : List Nat) e1 e2,
      expr e1 →
      (∀ (x : Nat), x ∉ L → expr (open_ee e2 (exp_fvar x))) →
      expr (exp_let e1 e2)
  | expr_inl : ∀ P e1,
      qual P →
      expr e1 →
      expr (exp_inl P e1)
  | expr_inr : ∀ P e1,
      qual P →
      expr e1 →
      expr (exp_inr P e1)
  | expr_case : ∀ (L : List Nat) e1 e2 e3,
      expr e1 →
      (∀ (x : Nat), x ∉ L → expr (open_ee e2 (exp_fvar x))) →
      (∀ (x : Nat), x ∉ L → expr (open_ee e3 (exp_fvar x))) →
      expr (exp_case e1 e2 e3)
  | expr_pair : ∀ P e1 e2,
      qual P →
      expr e1 →
      expr e2 →
      expr (exp_pair P e1 e2)
  | expr_first : ∀ e1,
      expr e1 →
      expr (exp_first e1)
  | expr_second : ∀ e1,
      expr e1 →
      expr (exp_second e1)
  | expr_upqual : ∀ P e1,
      qual P →
      expr e1 →
      expr (exp_upqual P e1)
  | expr_check : ∀ P e1,
      qual P →
      expr e1 →
      expr (exp_check P e1)

def body_e (e : exp S) :=
  ∃ L : List Nat, ∀ (x : Nat), x ∉ L → expr (open_ee e (exp_fvar x))

inductive binding (S : Lattice) where
  | bind_sub : typ S → binding S
  | bind_typ : qtyp S → binding S
  | bind_qua : qua S → binding S

open binding
abbrev env (S : Lattice) := List (Nat × binding S)
def binds (x : Nat) (b : binding S) (E : env S) := (x,b) ∈ E
def dom (E : env S) := E.map Prod.fst

inductive wf_qua {S : Lattice} : env S → qua S → Prop where
  | wf_qua_base : ∀ E b,
      wf_qua E (qua_base b)
  | wf_qua_fvar : ∀ R E (X : Nat),
      binds X (bind_qua R) E →
      wf_qua E (qua_fvar X)
  | wf_qua_meet : ∀ E Q1 Q2,
      wf_qua E Q1 →
      wf_qua E Q2 →
      wf_qua E (qua_meet Q1 Q2)
  | wf_qua_join : ∀ E Q1 Q2,
      wf_qua E Q1 →
      wf_qua E Q2 →
      wf_qua E (qua_join Q1 Q2)

mutual
inductive wf_typ {S : Lattice} : env S → typ S → Prop where
  | wf_typ_top : ∀ E,
      wf_typ E typ_top
  | wf_typ_var : ∀ U E (X : Nat),
      binds X (bind_sub U) E →
      wf_typ E (typ_fvar X)
  | wf_typ_arrow : ∀ E T1 T2,
      wf_qtyp E T1 →
      wf_qtyp E T2 →
      wf_typ E (typ_arrow T1 T2)
  | wf_typ_all : ∀ (L : List Nat) E T1 T2,
      wf_typ E T1 →
      (∀ (X : Nat), X ∉ L →
        wf_qtyp ((X, bind_sub T1) :: E) (open_tqt T2 (typ_fvar X))) →
      wf_typ E (typ_all T1 T2)
  | wf_typ_qall : ∀ (L : List Nat) E T1 T2,
      wf_qua E T1 →
      (∀ (X : Nat), X ∉ L →
        wf_qtyp ((X, bind_qua T1) :: E) (open_qqt T2 (qua_fvar X))) →
      wf_typ E (typ_qall T1 T2)
  | wf_typ_sum : ∀ E T1 T2,
      wf_qtyp E T1 →
      wf_qtyp E T2 →
      wf_typ E (typ_sum T1 T2)
  | wf_typ_pair : ∀ E T1 T2,
      wf_qtyp E T1 →
      wf_qtyp E T2 →
      wf_typ E (typ_pair T1 T2)
inductive wf_qtyp {S : Lattice} : env S → qtyp S → Prop where
  | wf_qtyp_qtyp : ∀ E Q T,
      wf_qua E Q →
      wf_typ E T →
      wf_qtyp E (qtyp_qtyp Q T)
end

inductive wf_env {S : Lattice} : env S → Prop where
  | wf_env_empty :
      wf_env []
  | wf_env_sub : ∀ (E : env S) (X : Nat) (T : typ S),
      wf_env E →
      wf_typ E T →
      X ∉ dom E →
      wf_env ((X, bind_sub T) :: E)
  | wf_env_typ : ∀ (E : env S) (x : Nat) (T : qtyp S),
      wf_env E →
      wf_qtyp E T →
      x ∉ dom E →
      wf_env ((x, bind_typ T) :: E)
  | wf_env_qua : ∀ (E : env S) (X : Nat) (Q : qua S),
      wf_env E →
      wf_qua E Q →
      X ∉ dom E →
      wf_env ((X, bind_qua Q) :: E)

inductive subqual {S : Lattice} : env S → qua S → qua S → Prop where
  | subqual_top : ∀ E Q,
      wf_env E →
      wf_qua E Q →
      subqual E Q (qua_base S.top)
  | subqual_bot : ∀ E Q,
      wf_env E →
      wf_qua E Q →
      subqual E (qua_base S.bot) Q
  | subqual_eval_elim : ∀ E Q' Q R b,
      subqual E Q Q' →
      concretize Q' = some b →
      subqual E (qua_base b) R →
      subqual E Q R
  | subqual_eval_intro : ∀ E Q' Q R b,
      subqual E Q' R →
      concretize Q' = some b →
      subqual E Q (qua_base b) →
      subqual E Q R
  | subqual_lift_elem : ∀ E b1 b2,
      wf_env E →
      S.ord b1 b2 →
      subqual E (qua_base b1) (qua_base b2)
  | subqual_refl_qvar : ∀ E X,
      wf_env E →
      wf_qua E (qua_fvar X) →
      subqual E (qua_fvar X) (qua_fvar X)
  | subqual_trans_qvar : ∀ R E Q X,
      binds X (bind_qua R) E →
      subqual E R Q →
      subqual E (qua_fvar X) Q
  | subqual_join_inl : ∀ E R1 R2 Q,
      subqual E Q R1 →
      wf_qua E R2 →
      subqual E Q (qua_join R1 R2)
  | subqual_join_inr : ∀ E R1 R2 Q,
      wf_qua E R1 →
      subqual E Q R2 →
      subqual E Q (qua_join R1 R2)
  | subqual_join_elim : ∀ E R1 R2 Q,
      subqual E R1 Q →
      subqual E R2 Q →
      subqual E (qua_join R1 R2) Q
  | subqual_meet_eliml : ∀ E R1 R2 Q,
      subqual E R1 Q →
      wf_qua E R2 →
      subqual E (qua_meet R1 R2) Q
  | subqual_meet_elimr : ∀ E R1 R2 Q,
      wf_qua E R1 →
      subqual E R2 Q →
      subqual E (qua_meet R1 R2) Q
  | subqual_meet_intro : ∀ E R1 R2 Q,
      subqual E Q R1 →
      subqual E Q R2 →
      subqual E Q (qua_meet R1 R2)

mutual
inductive sub {S : Lattice} : env S → typ S → typ S → Prop where
  | sub_top : ∀ E S,
      wf_env E →
      wf_typ E S →
      sub E S typ_top
  | sub_refl_tvar : ∀ E X,
      wf_env E →
      wf_typ E (typ_fvar X) →
      sub E (typ_fvar X) (typ_fvar X)
  | sub_trans_tvar : ∀ U E T X,
      binds X (bind_sub U) E →
      sub E U T →
      sub E (typ_fvar X) T
  | sub_arrow : ∀ E S1 S2 T1 T2,
      subqtype E T1 S1 →
      subqtype E S2 T2 →
      sub E (typ_arrow S1 S2) (typ_arrow T1 T2)
  | sub_all : ∀ (L : List Nat) E S1 S2 T1 T2,
      sub E T1 S1 →
      (∀ (X : Nat), X ∉ L →
          subqtype ((X, bind_sub T1) :: E) (open_tqt S2 (typ_fvar X)) (open_tqt T2 (typ_fvar X))) →
      sub E (typ_all S1 S2) (typ_all T1 T2)
  | sub_qall : ∀ (L : List Nat) E S1 S2 T1 T2,
      subqual E T1 S1 →
      (∀ (X : Nat), X ∉ L →
          subqtype ((X, bind_qua T1) :: E) (open_qqt S2 (qua_fvar X)) (open_qqt T2 (qua_fvar X))) →
      sub E (typ_qall S1 S2) (typ_qall T1 T2)
  | sub_sum : ∀ E S1 S2 T1 T2,
      subqtype E S1 T1 →
      subqtype E S2 T2 →
      sub E (typ_sum S1 S2) (typ_sum T1 T2)
  | sub_pair : ∀ E S1 S2 T1 T2,
      subqtype E S1 T1 →
      subqtype E S2 T2 →
      sub E (typ_pair S1 S2) (typ_pair T1 T2)
inductive subqtype {S : Lattice} : env S → qtyp S → qtyp S → Prop where
  | sub_qtyp_qtyp : ∀ E Q1 T1 Q2 T2,
      subqual E Q1 Q2 →
      sub E T1 T2 →
      subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2)
end

inductive typing {S : Lattice} : env S → exp S → qtyp S → Prop where
  | typing_var : ∀ E x T,
      wf_env E →
      binds x (bind_typ T) E →
      typing E (exp_fvar x) T
  | typing_abs : ∀ (L : List Nat) E P V e1 T1,
      wf_qua E P →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ V) :: E) (open_ee e1 (exp_fvar x)) T1) →
      typing E (exp_abs P V e1) (qtyp_qtyp P (typ_arrow V T1))
  | typing_app : ∀ Q T1 E e1 e2 T2,
      typing E e1 (qtyp_qtyp Q (typ_arrow T1 T2)) →
      typing E e2 T1 →
      typing E (exp_app e1 e2) T2
  | typing_tabs : ∀ (L : List Nat) P E V e1 T1,
      wf_qua E P →
      (∀ (X : Nat), X ∉ L →
        typing ((X, bind_sub V) :: E) (open_te e1 (typ_fvar X)) (open_tqt T1 (typ_fvar X))) →
      typing E (exp_tabs P V e1) (qtyp_qtyp P (typ_all V T1))
  | typing_tapp : ∀ Q T1 E e1 T T2,
      typing E e1 (qtyp_qtyp Q (typ_all T1 T2)) →
      sub E T T1 →
      typing E (exp_tapp e1 T) (open_tqt T2 T)
  | typing_qabs : ∀ (L : List Nat) E P Q e1 T1,
      wf_qua E P →
      (∀ (X : Nat), X ∉ L →
        typing ((X, bind_qua Q) :: E) (open_qe e1 (qua_fvar X)) (open_qqt T1 (qua_fvar X))) →
      typing E (exp_qabs P Q e1) (qtyp_qtyp P (typ_qall Q T1))
  | typing_qapp : ∀ R Q E e1 Q1 T,
      typing E e1 (qtyp_qtyp R (typ_qall Q1 T)) →
      subqual E Q Q1 →
      typing E (exp_qapp e1 Q) (open_qqt T Q)
  | typing_sub : ∀ S E e T,
      typing E e S →
      subqtype E S T →
      typing E e T
  | typing_let : ∀ (L : List Nat) T1 T2 e1 e2 E,
      typing E e1 T1 →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T1) :: E) (open_ee e2 (exp_fvar x)) T2) →
      typing E (exp_let e1 e2) T2
  | typing_inl : ∀ P T1 T2 e1 E,
      wf_qua E P →
      typing E e1 T1 →
      wf_qtyp E T2 →
      typing E (exp_inl P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | typing_inr : ∀ P T1 T2 e1 E,
      wf_qua E P →
      typing E e1 T2 →
      wf_qtyp E T1 →
      typing E (exp_inr P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | typing_case : ∀ (L : List Nat) Q T1 T2 T e1 e2 e3 E,
      typing E e1 (qtyp_qtyp Q (typ_sum T1 T2)) →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T1) :: E) (open_ee e2 (exp_fvar x)) T) →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T2) :: E) (open_ee e3 (exp_fvar x)) T) →
      typing E (exp_case e1 e2 e3) T
  | typing_pair : ∀ P T1 T2 e1 e2 E,
      wf_qua E P →
      typing E e1 T1 →
      typing E e2 T2 →
      typing E (exp_pair P e1 e2) (qtyp_qtyp P (typ_pair T1 T2))
  | typing_first : ∀ Q T1 T2 e E,
      typing E e (qtyp_qtyp Q (typ_pair T1 T2)) →
      typing E (exp_first e) T1
  | typing_second : ∀ Q T1 T2 e E,
      typing E e (qtyp_qtyp Q (typ_pair T1 T2)) →
      typing E (exp_second e) T2
  | typing_upqual : ∀ E Q T P e,
      typing E e (qtyp_qtyp Q T) →
      subqual E Q P →
      typing E (exp_upqual P e) (qtyp_qtyp P T)
  | typing_check : ∀ E Q T P e,
      typing E e (qtyp_qtyp Q T) →
      subqual E Q P →
      typing E (exp_check P e) (qtyp_qtyp Q T)

inductive value {S : Lattice} : exp S → Prop where
  | value_abs : ∀ P T e1,
      expr (exp_abs P T e1) →
      value (exp_abs P T e1)
  | value_tabs : ∀ P T e1,
      expr (exp_tabs P T e1) →
      value (exp_tabs P T e1)
 | value_qabs : ∀ P Q e1,
      expr (exp_qabs P Q e1) →
      value (exp_qabs P Q e1)
  | value_inl : ∀ P e1,
      qual P →
      value e1 →
      value (exp_inl P e1)
  | value_inr : ∀ P e1,
      qual P →
      value e1 →
      value (exp_inr P e1)
  | value_pair : ∀ P e1 e2,
      qual P →
      value e1 →
      value e2 →
      value (exp_pair P e1 e2)

inductive red {S : Lattice} : exp S → exp S → Prop where
  | red_app_1 : ∀ e1 e1' e2,
      expr e2 →
      red e1 e1' →
      red (exp_app e1 e2) (exp_app e1' e2)
  | red_app_2 : ∀ e1 e2 e2',
      value e1 →
      red e2 e2' →
      red (exp_app e1 e2) (exp_app e1 e2')
  | red_tapp : ∀ e1 e1' V,
      type V →
      red e1 e1' →
      red (exp_tapp e1 V) (exp_tapp e1' V)
  | red_qapp : ∀ e1 e1' R,
      qual R →
      red e1 e1' →
      red (exp_qapp e1 R) (exp_qapp e1' R)
  | red_abs : ∀ P T e1 v2,
      expr (exp_abs P T e1) →
      value v2 →
      red (exp_app (exp_abs P T e1) v2) (open_ee e1 v2)
  | red_tabs : ∀ P T1 e1 T2,
      expr (exp_tabs P T1 e1) →
      type T2 →
      red (exp_tapp (exp_tabs P T1 e1) T2) (open_te e1 T2)
  | red_qabs : ∀ P Q1 e1 Q2,
      expr (exp_qabs P Q1 e1) →
      qual Q2 →
      red (exp_qapp (exp_qabs P Q1 e1) Q2) (open_qe e1 Q2)
  | red_let_1 : ∀ e1 e1' e2,
      red e1 e1' →
      body_e e2 →
      red (exp_let e1 e2) (exp_let e1' e2)
  | red_let : ∀ v1 e2,
      value v1 →
      body_e e2 →
      red (exp_let v1 e2) (open_ee e2 v1)
  | red_inl_1 : ∀ P e1 e1',
      qual P →
      red e1 e1' →
      red (exp_inl P e1) (exp_inl P e1')
  | red_inr_1 : ∀ P e1 e1',
      qual P →
      red e1 e1' →
      red (exp_inr P e1) (exp_inr P e1')
  | red_case_1 : ∀ e1 e1' e2 e3,
      red e1 e1' →
      body_e e2 →
      body_e e3 →
      red (exp_case e1 e2 e3) (exp_case e1' e2 e3)
  | red_case_inl : ∀ P v1 e2 e3,
      qual P →
      value v1 →
      body_e e2 →
      body_e e3 →
      red (exp_case (exp_inl P v1) e2 e3) (open_ee e2 v1)
  | red_case_inr : ∀ P v1 e2 e3,
      qual P →
      value v1 →
      body_e e2 →
      body_e e3 →
      red (exp_case (exp_inr P v1) e2 e3) (open_ee e3 v1)
  | red_pair_1 : ∀ P e1 e1' e2,
      qual P →
      red e1 e1' →
      expr e2 →
      red (exp_pair P e1 e2) (exp_pair P e1' e2)
  | red_pair_2 : ∀ P v1 e2 e2',
      qual P →
      value v1 →
      red e2 e2' →
      red (exp_pair P v1 e2) (exp_pair P v1 e2')
  | red_pair_first_1 : ∀ e1 e1',
      red e1 e1' →
      red (exp_first e1) (exp_first e1')
  | red_pair_second_1 : ∀ e1 e1',
      red e1 e1' →
      red (exp_second e1) (exp_second e1')
  | red_pair_first_2 : ∀ P v1 v2,
      qual P →
      value v1 →
      value v2 →
      red (exp_first (exp_pair P v1 v2)) v1
  | red_pair_second_2 : ∀ P v1 v2,
      qual P →
      value v1 →
      value v2 →
      red (exp_second (exp_pair P v1 v2)) v2

  | red_upqual_1 : ∀ P e1 e1',
      qual P →
      red e1 e1' →
      red (exp_upqual P e1) (exp_upqual P e1')
  | red_upqual_abs : ∀ P Q cP cQ V e1,
      qual P →
      qual Q →
      expr (exp_abs Q V e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_upqual P (exp_abs Q V e1)) (exp_abs P V e1)
  | red_upqual_tabs : ∀ P Q cP cQ V e1,
      qual P →
      qual Q →
      expr (exp_tabs Q V e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_upqual P (exp_tabs Q V e1)) (exp_tabs P V e1)
  | red_upqual_qabs : ∀ P Q cP cQ V e1,
      qual P →
      qual Q →
      expr (exp_qabs Q V e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_upqual P (exp_qabs Q V e1)) (exp_qabs P V e1)
   | red_upqual_inl : ∀ P Q cP cQ e1,
      qual P →
      qual Q →
      expr (exp_inl Q e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_upqual P (exp_inl Q e1)) (exp_inl P e1)
   | red_upqual_inr : ∀ P Q cP cQ e1,
      qual P →
      qual Q →
      expr (exp_inr Q e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_upqual P (exp_inr Q e1)) (exp_inr P e1)
   | red_upqual_pair : ∀ P Q cP cQ e1 e2,
      qual P →
      qual Q →
      expr (exp_pair Q e1 e2) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_upqual P (exp_pair Q e1 e2)) (exp_pair P e1 e2)
  | red_check_1 : ∀ P e1 e1',
      qual P →
      red e1 e1' →
      red (exp_check P e1) (exp_check P e1')
  | red_check_abs : ∀ P Q cP cQ V e1,
      qual P →
      qual Q →
      expr (exp_abs Q V e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_check P (exp_abs Q V e1)) (exp_abs Q V e1)
  | red_check_tabs : ∀ P Q cP cQ V e1,
      qual P →
      qual Q →
      expr (exp_tabs Q V e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_check P (exp_tabs Q V e1)) (exp_tabs Q V e1)
  | red_check_qabs : ∀ P Q cP cQ V e1,
      qual P →
      qual Q →
      expr (exp_qabs Q V e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_check P (exp_qabs Q V e1)) (exp_qabs Q V e1)
   | red_check_inl : ∀ P Q cP cQ e1,
      qual P →
      qual Q →
      expr (exp_inl Q e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_check P (exp_inl Q e1)) (exp_inl Q e1)
   | red_check_inr : ∀ P Q cP cQ e1,
      qual P →
      qual Q →
      expr (exp_inr Q e1) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_check P (exp_inr Q e1)) (exp_inr Q e1)
   | red_check_pair : ∀ P Q cP cQ e1 e2,
      qual P →
      qual Q →
      expr (exp_pair Q e1 e2) →
      concretize P = some cP →
      concretize Q = some cQ →
      S.ord cQ cP →
      red (exp_check P (exp_pair Q e1 e2)) (exp_pair Q e1 e2)



theorem preservation {E : env S} (e e' : exp S) (T : qtyp S) : typing E e T → red e e' → typing E e' T := by sorry

theorem progress (e : exp S) (T : qtyp S) : typing [] e T → value e ∨ ∃ e', red e e' := by sorry

end ExtendedBase
