import Syntax

namespace CaptureTrack
open qua typ qtyp exp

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
  | type_arrow : ∀ (L : List Nat) T1 T2,
      qtype T1 →
      (∀ (X : Nat), X ∉ L → qtype (open_qqt T2 (qua_fvar X))) →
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
      (∀ (x : Nat), x ∉ L → expr (open_ee e1 (exp_fvar x) (qua_fvar x))) →
      expr (exp_abs P T e1)
  | expr_app : ∀ e1 e2 Q,
      expr e1 →
      expr e2 →
      qual Q →
      expr (exp_app e1 e2 Q)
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
  | expr_let : ∀ (L : List Nat) Q e1 e2,
      qual Q →
      expr e1 →
      (∀ (x : Nat), x ∉ L → expr (open_ee e2 (exp_fvar x) (qua_fvar x))) →
      expr (exp_let Q e1 e2)
  | expr_inl : ∀ P e1,
      qual P →
      expr e1 →
      expr (exp_inl P e1)
  | expr_inr : ∀ P e1,
      qual P →
      expr e1 →
      expr (exp_inr P e1)
  | expr_case : ∀ (L : List Nat) e1 Q1 e2 Q2 e3,
      expr e1 →
      qual Q1 →
      qual Q2 →
      (∀ (x : Nat), x ∉ L → expr (open_ee e2 (exp_fvar x) (qua_fvar x))) →
      (∀ (x : Nat), x ∉ L → expr (open_ee e3 (exp_fvar x) (qua_fvar x))) →
      expr (exp_case e1 Q1 e2 Q2 e3)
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
  | wf_qua_term_fvar : ∀ T E (x : Nat),
      binds x (bind_typ T) E →
      wf_qua E (qua_fvar x)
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
  | wf_typ_arrow : ∀ (L : List Nat) E T1 T2,
      wf_qtyp E T1 →
      (∀ (X : Nat), X ∉ L →
        wf_qtyp ((X, bind_typ T1) :: E) (open_qqt T2 (qua_fvar X))) →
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
  | subqual_trans_term_qvar : ∀ R E T Q X,
      binds X (bind_typ (qtyp_qtyp R T)) E →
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
  | sub_arrow : ∀ (L : List Nat) E S1 S2 T1 T2,
      subqtype E T1 S1 →
      (∀ (X : Nat), X ∉ L →
        subqtype ((X, bind_typ T1) :: E) (open_qqt S2 (qua_fvar X)) (open_qqt T2 (qua_fvar X))) →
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


def fv_exp_for_qua (e : exp) : qua :=
  match e with
  | exp_bvar i => qua_bot
  | exp_fvar x => qua_fvar x
  | exp_abs P V e1 => (fv_exp_for_qua e1)
  | exp_app e1 e2 q => (qua_join (fv_exp_for_qua e1) (fv_exp_for_qua e2))
  | exp_tabs P V e1 => (fv_exp_for_qua e1)
  | exp_tapp e1 V => (fv_exp_for_qua e1)
  | exp_qabs P Q e1 => (fv_exp_for_qua e1)
  | exp_qapp e1 Q => (fv_exp_for_qua e1)
  | exp_let q e1 e2 => (qua_join (fv_exp_for_qua e1) (fv_exp_for_qua e2))
  | exp_inl P e1 => (fv_exp_for_qua e1)
  | exp_inr P e2 => (fv_exp_for_qua e2)
  | exp_case e1 q1 e2 q2 e3 => (qua_join (fv_exp_for_qua e1) (qua_join
      (fv_exp_for_qua e2) (fv_exp_for_qua e3)))
  | exp_pair P e1 e2 => (qua_join (fv_exp_for_qua e1) (fv_exp_for_qua e2))
  | exp_first e1 => (fv_exp_for_qua e1)
  | exp_second e2 => (fv_exp_for_qua e2)
  | exp_ref P e1 => (fv_exp_for_qua e1)
  | exp_ref_label P l => qua_bot
  | exp_deref e1 => (fv_exp_for_qua e1)
  | exp_set_ref e1 e2 => (qua_join (fv_exp_for_qua e1) (fv_exp_for_qua e2))
  | exp_upqual P e1 => (fv_exp_for_qua e1)
  | exp_check P e1 => (fv_exp_for_qua e1)
 

inductive typing : env → exp → qtyp → Prop where
  | typing_var : ∀ E x Q S,
      wf_env E →
      binds x (bind_typ (qtyp_qtyp Q S)) E →
      typing E (exp_fvar x) (qtyp_qtyp (qua_fvar x) S)
  | typing_abs : ∀ (L : List Nat) P E V e1 T1,
      subqual E (fv_exp_for_qua e1) P →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ V) :: E) (open_ee e1 (exp_fvar x) (qua_fvar x)) (open_qqt T1 (qua_fvar x))) →
      typing E (exp_abs P V e1) (qtyp_qtyp P (typ_arrow V T1))
  | typing_app : ∀ Q R T1 E e1 e2 T2,
      typing E e1 (qtyp_qtyp Q (typ_arrow (qtyp_qtyp R T1) T2)) →
      typing E e2 (qtyp_qtyp R T1) →
      typing E (exp_app e1 e2 R) (open_qqt T2 R)
  | typing_tabs : ∀ (L : List Nat) P E V e1 T1,
      subqual E (fv_exp_for_qua e1) P →
      (∀ (X : Nat), X ∉ L →
        typing ((X, bind_sub V) :: E) (open_te e1 (typ_fvar X)) (open_tqt T1 (typ_fvar X))) →
      typing E (exp_tabs P V e1) (qtyp_qtyp P (typ_all V T1))
  | typing_tapp : ∀ Q T1 E e1 T T2,
      typing E e1 (qtyp_qtyp Q (typ_all T1 T2)) →
      sub E T T1 →
      typing E (exp_tapp e1 T) (open_tqt T2 T)
  | typing_qabs : ∀ (L : List Nat) E P Q e1 T1,
      subqual E (fv_exp_for_qua e1) P →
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
  | typing_let : ∀ (L : List Nat) Q S T2 e1 e2 E,
      typing E e1 (qtyp_qtyp Q S) →
      wf_qtyp E T2 →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ (qtyp_qtyp Q S)) :: E) (open_ee e2 (exp_fvar x) (qua_fvar x)) T2) →
      typing E (exp_let Q e1 e2) T2
  | typing_inl : ∀ P Q1 S1 T2 e1 E,
      subqual E Q1 P →
      typing E e1 (qtyp_qtyp Q1 S1) →
      wf_qtyp E T2 →
      typing E (exp_inl P e1) (qtyp_qtyp P (typ_sum (qtyp_qtyp Q1 S1) T2))
  | typing_inr : ∀ P T1 Q2 S2 e1 E,
      subqual E Q2 P →
      typing E e1 (qtyp_qtyp Q2 S2) →
      wf_qtyp E T1 →
      typing E (exp_inr P e1) (qtyp_qtyp P (typ_sum T1 (qtyp_qtyp Q2 S2)))
  | typing_case : ∀ (L : List Nat) R Q1 S1 Q2 S2 T e1 e2 e3 E,
      typing E e1 (qtyp_qtyp R (typ_sum (qtyp_qtyp Q1 S1) (qtyp_qtyp Q2 S2))) →
      wf_qtyp E T →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ (qtyp_qtyp Q1 S1)) :: E) (open_ee e2 (exp_fvar x) (qua_fvar x)) T) →
      (∀ (x : Nat), x ∉ L →
        typing ((x, bind_typ (qtyp_qtyp Q2 S2)) :: E) (open_ee e3 (exp_fvar x) (qua_fvar x)) T) →
      typing E (exp_case e1 Q1 e2 Q2 e3) T
  | typing_pair : ∀ P Q1 S1 Q2 S2 e1 e2 E,
      subqual E (qua_join Q1 Q2) P →
      typing E e1 (qtyp_qtyp Q1 S1) →
      typing E e2 (qtyp_qtyp Q2 S2) →
      typing E (exp_pair P e1 e2) (qtyp_qtyp P (typ_pair (qtyp_qtyp Q1 S1) (qtyp_qtyp Q2 S2)))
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

theorem capture_prediction : ∀ E u Q U,
  value u → typing E u (qtyp_qtyp Q U) → subqual E (fv_exp_for_qua u) Q := by sorry

end CaptureTrack
