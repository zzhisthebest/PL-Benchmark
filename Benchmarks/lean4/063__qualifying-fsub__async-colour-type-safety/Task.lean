namespace FuncColour

inductive qua where
  | qua_top : qua
  | qua_bvar : Nat → qua
  | qua_fvar : Nat → qua
  | qua_meet : qua → qua → qua
  | qua_join : qua → qua → qua
  | qua_bot : qua





mutual
inductive typ where
  | typ_top : typ
  | typ_bvar : Nat → typ
  | typ_fvar : Nat → typ
  | typ_arrow : qtyp → qtyp → typ
  | typ_all : typ → qtyp → typ
  | typ_qall : qua → qtyp → typ
  | typ_sum : qtyp → qtyp → typ
  | typ_pair : qtyp → qtyp → typ
  | typ_ref : qtyp → typ
inductive qtyp where
  | qtyp_qtyp : qua → typ → qtyp
end

inductive exp where
  | exp_bvar : Nat → exp
  | exp_fvar : Nat → exp
  | exp_abs : qua → qtyp → exp → exp
  | exp_app : exp → exp → exp
  | exp_tabs : qua → typ → exp → exp
  | exp_tapp : exp → typ → exp
  | exp_qabs : qua → qua → exp → exp
  | exp_qapp : exp → qua → exp
  | exp_let : exp → exp → exp
  | exp_inl : qua → exp → exp
  | exp_inr : qua → exp → exp
  | exp_case : exp → exp → exp → exp
  | exp_pair : qua → exp → exp → exp
  | exp_first : exp → exp
  | exp_second : exp → exp
  | exp_ref : qua → exp → exp
  | exp_ref_label : qua → Nat → exp
  | exp_deref : exp → exp
  | exp_set_ref : exp → exp → exp
  | exp_upqual : qua → exp → exp
  | exp_check : qua → exp → exp

open qua typ qtyp exp

inductive concrete_qua where | cqua_top | cqua_bot
open concrete_qua

def concretize (q : qua) : (Option concrete_qua) :=
  match q with
  | qua_top => some cqua_top
  | qua_fvar X => none
  | qua_bvar n => none
  | qua_join Q1 Q2 =>
    match (concretize Q1) with
    | some cqua_top => some cqua_top
    | some cqua_bot => (concretize Q2)
    | none => none

  | qua_meet Q1 Q2 =>
    match (concretize Q1) with
    | some cqua_top => (concretize Q2)
    | some cqua_bot => some cqua_bot
    | none => none

  | qua_bot => some cqua_bot

def abstractize (s : concrete_qua) :=
  match s with
  | cqua_top => qua_top
  | cqua_bot => qua_bot

inductive cqua_compatible : concrete_qua → concrete_qua → Prop where
  | cqua_compatible_same : ∀ s, cqua_compatible s s
  | cqua_compatible_up : cqua_compatible cqua_bot cqua_top



def open_qq_rec (K : Nat) (R : qua) (Q : qua) : qua :=
  match Q with
  | qua_top => qua_top
  | qua_bvar J => if (K = J) then R else (qua_bvar J)
  | qua_fvar X => qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_join Q1 Q2 => qua_join (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_bot => qua_bot


mutual
def open_tt_rec (K : Nat) (U : typ) (T : typ) : typ :=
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
  def open_tqt_rec (K : Nat) (U : typ) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp Q (open_tt_rec K U T)
end


mutual
def open_qt_rec (K : Nat) (R : qua) (T : typ) : typ :=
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
  def open_qqt_rec (K : Nat) (R : qua) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp (open_qq_rec K R Q) (open_qt_rec K R T)
end


def open_te_rec (K : Nat) (U : typ) (e : exp) : exp :=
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


def open_qe_rec (K : Nat) (R : qua) (e : exp) : exp :=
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


def open_ee_rec (k : Nat) (f : exp) (e : exp) : exp :=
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


def open_te e U := open_te_rec 0 U e

def open_ee e1 e2 := open_ee_rec 0 e2 e1

def open_qe e R := open_qe_rec 0 R e

def open_qqt T R := open_qqt_rec 0 R T

def open_tqt T R := open_tqt_rec 0 R T


inductive qual : qua → Prop where
  | qual_top :
      qual qua_top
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
  | qual_bot :
      qual qua_bot

mutual
inductive type : typ → Prop where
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
inductive qtype : qtyp → Prop where
  | qtype_qtyp : ∀ Q T,
      qual Q →
      type T →
      qtype (qtyp_qtyp Q T)
end

inductive expr : exp → Prop where
  | expr_var : ∀ x,
      expr (exp_fvar x)
  | expr_abs : ∀ (L : List Nat) P T e1,
      qual P →
      qtype T →
      qual P →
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

inductive binding : Type where
  | bind_sub : typ → binding
  | bind_typ : qtyp → binding
  | bind_qua : qua → binding

open binding
abbrev env := List (Nat × binding)
def binds (x : Nat) (b : binding) (E : env) := (x,b) ∈ E
def dom (E : env) := E.map Prod.fst

inductive wf_qua : env → qua → Prop where
  | wf_qua_top : ∀ E,
      wf_qua E qua_top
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
  | wf_qua_bot : ∀ E,
      wf_qua E qua_bot

mutual
inductive wf_typ : env → typ → Prop where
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
inductive wf_qtyp : env → qtyp → Prop where
  | wf_qtyp_qtyp : ∀ E Q T,
      wf_qua E Q →
      wf_typ E T →
      wf_qtyp E (qtyp_qtyp Q T)
end

inductive wf_env : env → Prop where
  | wf_env_empty :
      wf_env []
  | wf_env_sub : ∀ (E : env) (X : Nat) (T : typ),
      wf_env E →
      wf_typ E T →
      X ∉ dom E →
      wf_env ((X, bind_sub T) :: E)
  | wf_env_typ : ∀ (E : env) (x : Nat) (T : qtyp),
      wf_env E →
      wf_qtyp E T →
      x ∉ dom E →
      wf_env ((x, bind_typ T) :: E)
  | wf_env_qua : ∀ (E : env) (X : Nat) (Q : qua),
      wf_env E →
      wf_qua E Q →
      X ∉ dom E →
      wf_env ((X, bind_qua Q) :: E)

inductive subqual : env → qua → qua → Prop where
  | subqual_top : ∀ E Q,
      wf_env E →
      wf_qua E Q →
      subqual E Q qua_top
  | subqual_bot : ∀ E Q,
      wf_env E →
      wf_qua E Q →
      subqual E qua_bot Q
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
inductive sub : env → typ → typ → Prop where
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
inductive subqtype : env → qtyp → qtyp → Prop where
  | sub_qtyp_qtyp : ∀ E Q1 T1 Q2 T2,
      subqual E Q1 Q2 →
      sub E T1 T2 →
      subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2)
end

inductive typing : env → qua → exp → qtyp → Prop where

  | typing_var : ∀ E x T,
      wf_env E →
      binds x (bind_typ T) E →
      typing E qua_bot (exp_fvar x) T

  | typing_abs : ∀ (L : List Nat) E P V e1 T1,
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ V) :: E) P (open_ee e1 (exp_fvar x)) T1) →
      typing E qua_bot (exp_abs P V e1) (qtyp_qtyp P (typ_arrow V T1))

  | typing_app : ∀ Q T1 E e1 e2 T2,
      typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) →
      typing E Q e2 T1 →
      typing E Q (exp_app e1 e2) T2

  | typing_tabs : ∀ (L : List Nat) E P V e1 T1,
      (∀ (X : Nat), X ∉ L →
        typing ((X, bind_sub V) :: E) P (open_te e1 (typ_fvar X)) (open_tqt T1 (typ_fvar X))) →
      typing E qua_bot (exp_tabs P V e1) (qtyp_qtyp P (typ_all V T1))

  | typing_tapp : ∀ Q T1 E e1 T T2,
      typing E Q e1 (qtyp_qtyp Q (typ_all T1 T2)) →
      sub E T T1 →
      typing E Q (exp_tapp e1 T) (open_tqt T2 T)

  | typing_qabs : ∀ (L : List Nat) E P Q e1 T1,
      wf_qua E P →
      (∀ (X : Nat), X ∉ L →
        typing ((X, bind_qua Q) :: E) P (open_qe e1 (qua_fvar X)) (open_qqt T1 (qua_fvar X))) →
      typing E qua_bot (exp_qabs P Q e1) (qtyp_qtyp P (typ_qall Q T1))

  | typing_qapp : ∀ Q E e1 Q1 T,
      typing E Q e1 (qtyp_qtyp Q (typ_qall Q1 T)) →
      subqual E Q Q1 →
      typing E Q (exp_qapp e1 Q) (open_qqt T Q)

  | typing_sub : ∀ S E Q e T,
      typing E Q e S →
      subqtype E S T →
      typing E Q e T

  | typing_subqual : ∀ E Q R e T,
      typing E Q e T →
      subqual E Q R →
      typing E R e T

  | typing_let : ∀ (L : List Nat) T1 T2 e1 e2 E Q,
      typing E Q e1 T1 →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T1) :: E) Q (open_ee e2 (exp_fvar x)) T2) →
      typing E Q (exp_let e1 e2) T2

  | typing_inl : ∀ T1 T2 P e1 E Q,
      wf_qua E P →
      typing E Q e1 T1 →
      wf_qtyp E T2 →
      typing E Q (exp_inl P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | typing_inr : ∀ T1 T2 P e1 E Q,
      wf_qua E P →
      typing E Q e1 T2 →
      wf_qtyp E T1 →
      typing E Q (exp_inr P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | typing_case : ∀ (L : List Nat) T1 T2 P T e1 e2 e3 E Q,
      typing E Q e1 (qtyp_qtyp P (typ_sum T1 T2)) →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T1) :: E) Q (open_ee e2 (exp_fvar x)) T) →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T2) :: E) Q (open_ee e3 (exp_fvar x)) T) →
      typing E Q (exp_case e1 e2 e3) T
  | typing_pair : ∀ T1 T2 P e1 e2 E Q,
      wf_qua E P →
      typing E Q e1 T1 →
      typing E Q e2 T2 →
      typing E Q (exp_pair P e1 e2) (qtyp_qtyp P (typ_pair T1 T2))
  | typing_first : ∀ Q T1 T2 P e E,
      typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) →
      typing E Q (exp_first e) T1
  | typing_second : ∀ Q T1 T2 P e E,
      typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) →
      typing E Q (exp_second e) T2
  | typing_upqual : ∀ E R Q T P e,
      typing E R e (qtyp_qtyp Q T) →
      subqual E Q P →
      typing E R (exp_upqual P e) (qtyp_qtyp P T)
  | typing_check : ∀ E R Q T P e,
      typing E R e (qtyp_qtyp Q T) →
      subqual E Q P →
      typing E R (exp_check P e) (qtyp_qtyp Q T)

inductive value : exp → Prop where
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

inductive frame : Type where

  | frame_abs (e : exp) : frame

  | frame_app (f : exp) : frame

  | frame_tabs (T : typ) : frame

  | frame_qabs (R : qua) : frame

  | frame_let (e : exp) : frame

  | frame_inl (P : qua) : frame

  | frame_inr (P : qua) : frame

  | frame_case (e1 : exp) (e2 : exp) : frame

  | frame_pair_1 (P : qua) (e1 : exp) : frame

  | frame_pair_2 (P : qua) (e2 : exp) : frame

  | frame_first : frame

  | frame_second : frame

  | frame_upqual (P : qua) : frame

  | frame_check (P : qua) : frame

  | frame_barrier : concrete_qua → frame

open frame
abbrev ctx := List frame

inductive typing_ctx : env → qua → ctx → qtyp → Prop where

  | typing_ctx_done : ∀ E Q T,
      wf_env E →
      wf_qua E Q →
      wf_qtyp E T →
      typing_ctx E Q [] T

  | typing_ctx_abs : ∀ E Q c e1 T1 T2,
      typing_ctx E Q c T2 →
      typing E Q e1 T1 →
      typing_ctx E Q (frame_abs e1 :: c) (qtyp_qtyp Q (typ_arrow T1 T2))

  | typing_ctx_app : ∀ E Q c e1 T1 T2,
      typing_ctx E Q c T2 →
      value e1 →
      typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) →
      typing_ctx E Q (frame_app e1 :: c) T1

  | typing_ctx_tabs : ∀ (L : List Nat) E Q c T1 T1' T2,
      typing_ctx E Q c (open_tqt T2 T1') →
      sub E T1' T1 →
      (∀ (X : Nat), X ∉ L →
          wf_qtyp ((X, bind_sub T1) :: E) (open_tqt T2 (typ_fvar X))) →
      typing_ctx E Q (frame_tabs T1' :: c) (qtyp_qtyp Q (typ_all T1 T2))
  | typing_ctx_qabs : ∀ (L : List Nat) E Q c R R' T2,
      typing_ctx E Q c (open_qqt T2 R') →
      subqual E R' R →
      (∀ (X : Nat), X ∉ L →
          wf_qtyp ((X, bind_qua R) :: E) (open_qqt T2 (qua_fvar X))) →
      typing_ctx E Q (frame_qabs R' :: c) (qtyp_qtyp Q (typ_qall R T2))

  | typing_ctx_let : ∀ (L : List Nat) E Q c e1 T1 T2,
      typing_ctx E Q c T2 →
      (∀ x, x ∉ L → typing ((x, bind_typ T1) :: E) Q (open_ee e1 (exp_fvar x)) T2) →
      typing_ctx E Q (frame_let e1 :: c) T1

  | typing_ctx_inl : ∀ E P Q c T1 T2,
      typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)) →
      typing_ctx E Q (frame_inl P :: c) T1
  | typing_ctx_inr : ∀ E P Q c T1 T2,
      typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)) →
      typing_ctx E Q (frame_inr P :: c) T2

  | typing_ctx_case : ∀ (L : List Nat) E P Q c T T1 T2 e2 e3,
      wf_qua E P →
      typing_ctx E Q c T →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T1) :: E) Q (open_ee e2 (exp_fvar x)) T) →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ T2) :: E) Q (open_ee e3 (exp_fvar x)) T) →
      typing_ctx E Q (frame_case e2 e3 :: c) (qtyp_qtyp P (typ_sum T1 T2))

  | typing_ctx_pair_1 : ∀ E P Q c e T1 T2,
      wf_qua E P →
      typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) →
      typing E Q e T2 →
      typing_ctx E Q (frame_pair_1 P e :: c) T1
  | typing_ctx_pair_2 : ∀ E P Q c v T1 T2,
      wf_qua E P →
      typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) →
      value v →
      typing E Q v T1 →
      typing_ctx E Q (frame_pair_2 P v :: c) T2

  | typing_ctx_first : ∀ E P Q c T1 T2,
      wf_qua E P →
      typing_ctx E Q c T1 →
      wf_qtyp E T2 →
      typing_ctx E Q (frame_first :: c) (qtyp_qtyp P (typ_pair T1 T2))
  | typing_ctx_second : ∀ E P Q c T1 T2,
      wf_qua E P →
      typing_ctx E Q c T2 →
      wf_qtyp E T1 →
      typing_ctx E Q (frame_second :: c) (qtyp_qtyp P (typ_pair T1 T2))

  | typing_ctx_barrier : ∀ E Q c s t T,
      typing_ctx E Q c T →
      (concretize Q) = some s →
      cqua_compatible t s →
      typing_ctx E (abstractize t) (frame_barrier t :: c) T

  | typing_ctx_upqual : ∀ E Q c P T,
      typing_ctx E Q c (qtyp_qtyp P T) →
      typing_ctx E Q (frame_upqual P :: c) (qtyp_qtyp P T)
  | typing_ctx_check :  ∀ E Q c R P T,
      wf_qua E R →
      typing_ctx E Q c (qtyp_qtyp P T) →
      typing_ctx E Q (frame_check R :: c) (qtyp_qtyp (qua_meet P R) T)

  | typing_ctx_sub : ∀ E Q c S T,
      typing_ctx E Q c T →
      subqtype E S T →
      typing_ctx E Q c S
  | typing_ctx_subqual : ∀ E Q R c T,
      typing_ctx E Q c T →
      subqual E R Q →
      typing_ctx E R c T

inductive state : Type where
  | state_step (e : exp) (c : ctx) : state

inductive typing_state : env → state → Prop where
  | typing_step : ∀ E Q e c T,
    typing E Q e T →
    typing_ctx E Q c T →
    typing_state E (state.state_step ( e ) ( c ))

inductive barrier_compatible : ctx → concrete_qua → Prop where
  | barrier_compatible_done : ∀ s, barrier_compatible [] s
  | barrier_compatible_frame : ∀ c s t,
      barrier_compatible c s →
      cqua_compatible s t →
      barrier_compatible (frame_barrier t :: c) s
  | barrier_compatible_other : ∀ c s f,
      barrier_compatible c s →
      (∀ t, f ≠ frame_barrier t) →
      barrier_compatible (f :: c) s

inductive step : state → state → Prop where

  | step_barrier : ∀ e s k,
      value e →
      step (state.state_step ( e ) ( frame_barrier s :: k )) (state.state_step ( e ) ( k ))

  | step_app_1 : ∀ e1 e2 k,
      step (state.state_step ( (exp_app e1 e2) ) ( k ))
         (state.state_step ( e1 ) ( frame_abs e2 :: k ))
  | step_app_2 : ∀ v e2 k,
      value v →
      step (state.state_step ( v ) ( frame_abs e2 :: k ))
         (state.state_step ( e2 ) ( frame_app v :: k ))
  | step_tapp : ∀ e1 T k,
      step (state.state_step ( (exp_tapp e1 T) ) ( k ))
         (state.state_step ( e1 ) ( frame_tabs T :: k ))
  | step_qapp : ∀ e1 Q k,
      step (state.state_step ( (exp_qapp e1 Q) ) ( k ))
         (state.state_step ( e1 ) ( frame_qabs Q :: k ))
  | step_let : ∀ e1 e2 k,
      step (state.state_step ( (exp_let e1 e2) ) ( k ))
         (state.state_step ( e1 ) ( frame_let e2 :: k ))
  | step_inl : ∀ e1 P k,
      step (state.state_step ( (exp_inl P e1) ) ( k ))
         (state.state_step ( e1 ) ( frame_inl P :: k ))
  | step_inr : ∀ e1 k P,
      step (state.state_step ( (exp_inr P e1) ) ( k ))
         (state.state_step ( e1 ) ( frame_inr P :: k ))
  | step_case : ∀ e1 e2 e3 k,
      step (state.state_step ( (exp_case e1 e2 e3) ) ( k ))
         (state.state_step ( e1 ) ( frame_case e2 e3 :: k ))
  | step_pair_1 : ∀ P e1 e2 k,
      step (state.state_step ( (exp_pair P e1 e2) ) ( k ))
         (state.state_step ( e1 ) ( frame_pair_1 P e2 :: k ))
  | step_pair_2 : ∀ P v e2 k,
      value v →
      step (state.state_step ( v ) ( frame_pair_1 P e2 :: k ))
         (state.state_step ( e2 ) ( frame_pair_2 P v :: k ))
  | step_first : ∀ e1 k,
      step (state.state_step ( (exp_first e1) ) ( k ))
         (state.state_step ( e1 ) ( frame_first :: k ))
  | step_second : ∀ e1 k,
      step (state.state_step ( (exp_second e1) ) ( k ))
         (state.state_step ( e1 ) ( frame_second :: k ))

  | step_app_abs : ∀ Q V e1 e2 t k,
      value e2 →
      concretize Q = some t →
      barrier_compatible k t →
      step (state.state_step ( e2 ) ( frame_app (exp_abs Q V e1) :: k ))
         (state.state_step ( (open_ee e1 e2) ) ( frame_barrier t :: k ))
  | step_app_tabs : ∀ P T e1 V t k,
      type V →
      concretize P = some t →
      barrier_compatible k t →
      step (state.state_step ( (exp_tabs P T e1) ) ( frame_tabs V :: k ))
         (state.state_step ( (open_te e1 V) ) ( frame_barrier t :: k ))
  | step_app_qabs : ∀ P Q e1 R t k,
      qual R →
      concretize P = some t →
      barrier_compatible k t →
      step (state.state_step ( (exp_qabs P Q e1) ) ( frame_qabs R :: k ))
         (state.state_step ( (open_qe e1 R) ) ( frame_barrier t :: k ))
  | step_let_value : ∀ v1 e2 k,
      value v1 →
      step (state.state_step ( v1 ) ( frame_let e2 :: k ))
         (state.state_step ( (open_ee e2 v1) ) ( k ))
  | step_case_inl : ∀ P v1 e2 e3 k,
      value v1 →
      step (state.state_step ( (exp_inl P v1) ) ( frame_case e2 e3 :: k ))
         (state.state_step ( (open_ee e2 v1) ) ( k ))
  | step_case_inr : ∀ P v1 e2 e3 k,
      value v1 →
      step (state.state_step ( (exp_inr P v1) ) ( frame_case e2 e3 :: k ))
         (state.state_step ( (open_ee e3 v1) ) ( k ))
  | step_first_pair : ∀ P v1 v2 k,
      value v1 →
      value v2 →
      step (state.state_step ( (exp_pair P v1 v2) ) ( frame_first :: k ))
         (state.state_step ( v1 ) ( k ))
  | step_second_pair : ∀ P v1 v2 k,
      value v1 →
      value v2 →
      step (state.state_step ( (exp_pair P v1 v2) ) ( frame_second :: k ))
         (state.state_step ( v2 ) ( k ))
  | step_make_inl : ∀ P v1 k,
      value v1 →
        step (state.state_step ( v1 ) ( frame_inl P :: k ))
             (state.state_step ( (exp_inl P v1) ) ( k ))
  | step_make_inr : ∀ P v1 k,
      value v1 →
        step (state.state_step ( v1 ) ( frame_inr P :: k ))
             (state.state_step ( (exp_inr P v1) ) ( k ))
  | step_make_pair : ∀ P v1 v2 k,
      value v2 →
      value v1 →
            step (state.state_step ( v2 ) ( frame_pair_2 P v1 :: k ))
                 (state.state_step ( (exp_pair P v1 v2) ) ( k ))

  | step_upqual_1 : ∀ P e1 k,
      step  (state.state_step ( (exp_upqual P e1) ) ( k ))
       (state.state_step ( e1 ) ( (frame_upqual P :: k) ))
  | step_upqual_abs : ∀ P Q cP cQ V e1 k,
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_abs Q V e1) ) ( frame_upqual P :: k ))
       (state.state_step ( (exp_abs P V e1) ) ( k ))
  | step_upqual_tabs : ∀ P Q cP cQ V e1 k,
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_tabs Q V e1) ) ( frame_upqual P :: k ))
       (state.state_step ( (exp_tabs P V e1) ) ( k ))
  | step_upqual_qabs : ∀ P Q cP cQ V e1 k,
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_qabs Q V e1) ) ( frame_upqual P :: k ))
       (state.state_step ( (exp_qabs P V e1) ) ( k ))
  | step_upqual_inl : ∀ P Q cP cQ v1 k,
      value v1 →
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_inl Q v1) ) ( frame_upqual P :: k ))
       (state.state_step ( (exp_inl P v1) ) ( k ))
  | step_upqual_inr : ∀ P Q cP cQ v1 k,
      value v1 →
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_inr Q v1) ) ( frame_upqual P :: k ))
       (state.state_step ( (exp_inr P v1) ) ( k ))
  | step_upqual_pair : ∀ P Q cP cQ v1 v2 k,
      value v1 →
      value v2 →
      cqua_compatible cQ cP →
      concretize P = some cP →
      concretize Q = some cQ →
      step  (state.state_step ( (exp_pair Q v1 v2) ) ( frame_upqual P :: k ))
       (state.state_step ( (exp_pair P v1 v2) ) ( k ))
  | step_check_1 : ∀ P e1 k,
      step  (state.state_step ( (exp_check P e1) ) ( k ))
       (state.state_step ( e1 ) ( (frame_check P :: k) ))
  | step_check_abs : ∀ P Q cP cQ V e1 k,
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_abs Q V e1) ) ( frame_check P :: k ))
       (state.state_step ( (exp_abs Q V e1) ) ( k ))
  | step_check_tabs : ∀ P Q cP cQ V e1 k,
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_tabs Q V e1) ) ( frame_check P :: k ))
       (state.state_step ( (exp_tabs Q V e1) ) ( k ))
  | step_check_qabs : ∀ P Q cP cQ V e1 k,
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_qabs Q V e1) ) ( frame_check P :: k ))
       (state.state_step ( (exp_qabs Q V e1) ) ( k ))
  | step_check_inl : ∀ P Q cP cQ v1 k,
      value v1 →
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_inl Q v1) ) ( frame_check P :: k ))
       (state.state_step ( (exp_inl Q v1) ) ( k ))
  | step_check_inr : ∀ P Q cP cQ v1 k,
      value v1 →
      concretize P = some cP →
      concretize Q = some cQ →
      cqua_compatible cQ cP →
      step  (state.state_step ( (exp_inr Q v1) ) ( frame_check P :: k ))
       (state.state_step ( (exp_inr Q v1) ) ( k ))
  | step_check_pair : ∀ P Q cP cQ v1 v2 k,
      value v1 →
      value v2 →
      concretize P = some cP →
      concretize Q = some cQ →
      step  (state.state_step ( (exp_pair Q v1 v2) ) ( frame_check P :: k ))
       (state.state_step ( (exp_pair Q v1 v2) ) ( k ))

inductive done_state : state → Prop where
  | done_value : ∀ v, value v → done_state (state.state_step v [])


theorem preservation : ∀ E s s', typing_state E s → step s s' → typing_state E s' := by sorry

theorem progress : ∀ s, typing_state [] s → done_state s ∨ ∃ s', step s s' := by sorry

end FuncColour
