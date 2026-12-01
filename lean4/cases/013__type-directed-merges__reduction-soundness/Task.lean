namespace Merges
abbrev Atom := Nat
inductive typ where
  | t_int : typ
  | t_top : typ
  | t_arrow : typ → typ → typ
  | t_and : typ → typ → typ
open typ

inductive dexp where
  | de_var_b : Nat → dexp
  | de_var_f : Atom → dexp
  | de_top : dexp
  | de_lit : Nat → dexp
  | de_abs : dexp → dexp
  | de_app : dexp → dexp → dexp
  | de_merge : dexp → dexp → dexp
  | de_fixpoint : dexp → dexp
open dexp

inductive exp where
  | e_var_b : Nat → exp
  | e_var_f : Atom → exp
  | e_top : exp
  | e_lit : Nat → exp
  | e_abs : typ → exp → typ → exp
  | e_fixpoint : exp → typ → exp
  | e_app : exp → exp → exp
  | e_merge : exp → exp → exp
  | e_anno : exp → typ → exp
open exp

def open_exp_wrt_exp_rec (k : Nat) (e_5 : exp) : exp → exp
  | e_var_b j => if j < k then e_var_b j else if j = k then e_5 else e_var_b (Nat.pred j)
  | e_var_f x => e_var_f x
  | e_top => e_top
  | e_lit i5 => e_lit i5
  | e_abs A e B => e_abs A (open_exp_wrt_exp_rec (k+1) e_5 e) B
  | e_fixpoint e A => e_fixpoint (open_exp_wrt_exp_rec (k+1) e_5 e) A
  | e_app e1 e2 => e_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | e_merge e1 e2 => e_merge (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | e_anno e A => e_anno (open_exp_wrt_exp_rec k e_5 e) A
def open_exp_wrt_exp (body arg : exp) := open_exp_wrt_exp_rec 0 arg body

def open_dexp_wrt_dexp_rec (k : Nat) (ee_5 : dexp) : dexp → dexp
  | de_var_b j => if j < k then de_var_b j else if j = k then ee_5 else de_var_b (Nat.pred j)
  | de_var_f x => de_var_f x
  | de_top => de_top
  | de_lit i5 => de_lit i5
  | de_abs ee => de_abs (open_dexp_wrt_dexp_rec (k+1) ee_5 ee)
  | de_app ee1 ee2 => de_app (open_dexp_wrt_dexp_rec k ee_5 ee1) (open_dexp_wrt_dexp_rec k ee_5 ee2)
  | de_merge ee1 ee2 => de_merge (open_dexp_wrt_dexp_rec k ee_5 ee1) (open_dexp_wrt_dexp_rec k ee_5 ee2)
  | de_fixpoint ee => de_fixpoint (open_dexp_wrt_dexp_rec (k+1) ee_5 ee)
def open_dexp_wrt_dexp (body arg : dexp) := open_dexp_wrt_dexp_rec 0 arg body

inductive lc_dexp : dexp → Prop where
  | lc_de_var_f : ∀ (x:Atom),
      (lc_dexp (de_var_f x))
  | lc_de_top : (lc_dexp de_top)
  | lc_de_lit : ∀ (i5:Nat),
      (lc_dexp (de_lit i5))
  | lc_de_abs : ∀ (ee:dexp),
      ( ∀ x , lc_dexp ( open_dexp_wrt_dexp ee (de_var_f x) ) ) →
      (lc_dexp (de_abs ee))
  | lc_de_app : ∀ (ee1 ee2:dexp),
      (lc_dexp ee1) →
      (lc_dexp ee2) →
      (lc_dexp (de_app ee1 ee2))
  | lc_de_merge : ∀ (ee1 ee2:dexp),
      (lc_dexp ee1) →
      (lc_dexp ee2) →
      (lc_dexp (de_merge ee1 ee2))
  | lc_de_fixpoint : ∀ (ee:dexp),
      ( ∀ x , lc_dexp ( open_dexp_wrt_dexp ee (de_var_f x) ) ) →
      (lc_dexp (de_fixpoint ee))

inductive lc_exp : exp → Prop where
  | lc_e_var_f : ∀ (x:Atom),
      (lc_exp (e_var_f x))
  | lc_e_top : (lc_exp e_top)
  | lc_e_lit : ∀ (i5:Nat),
      (lc_exp (e_lit i5))
  | lc_e_abs : ∀ (A:typ) (e:exp) (B:typ),
      ( ∀ x , lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) →
      (lc_exp (e_abs A e B))
  | lc_e_fixpoint : ∀ (e:exp) (A:typ),
      ( ∀ x , lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) →
      (lc_exp (e_fixpoint e A))
  | lc_e_app : ∀ (e1 e2:exp),
      (lc_exp e1) →
      (lc_exp e2) →
      (lc_exp (e_app e1 e2))
  | lc_e_merge : ∀ (e1 e2:exp),
      (lc_exp e1) →
      (lc_exp e2) →
      (lc_exp (e_merge e1 e2))
  | lc_e_anno : ∀ (e:exp) (A:typ),
      (lc_exp e) →
      (lc_exp (e_anno e A))

inductive value : exp → Prop where
  | value_unit : value e_top
  | value_lit : ∀ (i5:Nat),
      value (e_lit i5)
  | value_anno : ∀ (A:typ) (e:exp) (B:typ),
      lc_exp (e_abs A e B) →
      value (e_abs A e B)
  | value_merge : ∀ (v1 v2:exp),
      value v1 →
      value v2 →
      value (e_merge v1 v2)

inductive topLike : typ → Prop where
  | TL_top : topLike t_top
  | TL_and : ∀ (A B:typ),
      topLike A →
      topLike B →
      topLike (t_and A B)
  | TL_arr : ∀ (A B:typ),
      topLike B →
      topLike (t_arrow A B)

inductive ord : typ → Prop where
  | O_top : ord t_top
  | O_int : ord t_int
  | O_arrow : ∀ (A B:typ),
      ord (t_arrow A B)

inductive sub : typ → typ → Prop where
  | S_z : sub t_int t_int
  | S_top : ∀ (A:typ),
      sub A t_top
  | S_toparr : ∀ (A B1 B2:typ),
      sub t_top B2 →
      sub A (t_arrow B1 B2)
  | S_arr : ∀ (A1 A2 B1 B2:typ),
      sub B1 A1 →
      sub A2 B2 →
      sub (t_arrow A1 A2) (t_arrow B1 B2)
  | S_andl1 : ∀ (A1 A2 A3:typ),
      sub A1 A3 →
      sub (t_and A1 A2) A3
  | S_andl2 : ∀ (A1 A2 A3:typ),
      sub A2 A3 →
      sub (t_and A1 A2) A3
  | S_andr : ∀ (A1 A2 A3:typ),
      sub A1 A2 →
      sub A1 A3 →
      sub A1 (t_and A2 A3)

inductive TypedReduce : exp → typ → exp → Prop where
 | TReduce_lit : ∀ (i5:Nat),
     TypedReduce (e_lit i5) t_int (e_lit i5)
 | TReduce_top : ∀ (v:exp),
     lc_exp v →
     TypedReduce v t_top e_top
 | TReduce_toparr : ∀ (v:exp) (A B:typ),
     lc_exp v →
     topLike B →
     TypedReduce v (t_arrow A B) (e_abs t_top e_top B)
 | TReduce_arrow : ∀ (A:typ) (e:exp) (B C D:typ),
     lc_exp (e_abs A e B) →
      Not ( topLike D )  →
     sub C A →
     sub B D →
     TypedReduce (e_abs A e B)  (t_arrow C D)  (e_abs A e D)
 | TReduce_mergevl : ∀ (v1 v2:exp) (A:typ) (v1':exp),
     lc_exp v2 →
     TypedReduce v1 A v1' →
     ord A →
     TypedReduce (e_merge v1 v2) A v1'
 | TReduce_mergevr : ∀ (v1 v2:exp) (A:typ) (v2':exp),
     lc_exp v1 →
     TypedReduce v2 A v2' →
     ord A →
     TypedReduce (e_merge v1 v2) A v2'
 | TReduce_and : ∀ (v:exp) (A B:typ) (v1 v2:exp),
     TypedReduce v A v1 →
     TypedReduce v B v2 →
     TypedReduce v (t_and A B) (e_merge v1 v2)

inductive step : exp → exp → Prop where
  | Step_beta : ∀ (A:typ) (e:exp) (D:typ) (v v':exp),
      lc_exp (e_abs A e D) →
      value v →
      TypedReduce v A v' →
      step (e_app ( (e_abs A e D) ) v) (e_anno ( (open_exp_wrt_exp e v' ) ) D)
  | Step_annov : ∀ (v:exp) (A:typ) (v':exp),
      value v →
      TypedReduce v A v' →
      step (e_anno v A) v'
  | Step_appl : ∀ (e1 e2 e1':exp),
      lc_exp e2 →
      step e1 e1' →
      step (e_app e1 e2) (e_app e1' e2)
  | Step_appr : ∀ (v1 e2 e2':exp),
      value v1 →
      step e2 e2' →
      step (e_app v1 e2) (e_app v1 e2')
  | Step_mergel : ∀ (e1 e2 e1':exp),
      lc_exp e2 →
      step e1 e1' →
      step (e_merge e1 e2) (e_merge e1' e2)
  | Step_merger : ∀ (v1 e2 e2':exp),
      value v1 →
      step e2 e2' →
      step (e_merge v1 e2) (e_merge v1 e2')
  | Step_anno : ∀ (e:exp) (A:typ) (e':exp),
      step e e' →
      step (e_anno e A) (e_anno e' A)
  | Step_fix : ∀ (e:exp) (A:typ),
      lc_exp (e_fixpoint e A) →
      step (e_fixpoint e A) (open_exp_wrt_exp e (e_fixpoint e A) )

inductive DValue : dexp → Prop where
  | DVal_var : ∀ (x:Atom),
      DValue (de_var_f x)
  | DVal_top : DValue de_top
  | DVal_nat : ∀ (i5:Nat),
      DValue (de_lit i5)
  | DVal_abs : ∀ (ee:dexp),
      lc_dexp (de_abs ee) →
      DValue (de_abs ee)
  | DVal_merge : ∀ (vv1 vv2:dexp),
      DValue vv1 →
      DValue vv2 →
      DValue (de_merge vv1 vv2)

inductive DunfieldStep : dexp → dexp → Prop where
  | DStep_appl : ∀ (ee1 ee2 ee1':dexp),
      lc_dexp ee2 →
      DunfieldStep ee1 ee1' →
      DunfieldStep (de_app ee1 ee2) (de_app ee1' ee2)
  | DStep_appr : ∀ (vv1 ee2 ee2':dexp),
      DValue vv1 →
      DunfieldStep ee2 ee2' →
      DunfieldStep (de_app vv1 ee2) (de_app vv1 ee2')
  | DStep_beta : ∀ (ee vv:dexp),
      lc_dexp (de_abs ee) →
      DValue vv →
      DunfieldStep (de_app ( (de_abs ee) ) vv) ( (open_dexp_wrt_dexp ee vv ) )
  | DStep_fix : ∀ (ee:dexp),
      lc_dexp (de_fixpoint ee) →
      DunfieldStep (de_fixpoint ee) (open_dexp_wrt_dexp ee (de_fixpoint ee) )
  | DStep_unmergel : ∀ (ee1 ee2:dexp),
      lc_dexp ee2 →
      lc_dexp ee1 →
      DunfieldStep (de_merge ee1 ee2) ee1
  | DStep_unmerger : ∀ (ee1 ee2:dexp),
      lc_dexp ee1 →
      lc_dexp ee2 →
      DunfieldStep (de_merge ee1 ee2) ee2
  | DStep_mergel : ∀ (ee1 ee2 ee1':dexp),
      lc_dexp ee2 →
      DunfieldStep ee1 ee1' →
      DunfieldStep (de_merge ee1 ee2) (de_merge ee1' ee2)
  | DStep_merger : ∀ (vv1 ee2 ee2':dexp),
      DValue vv1 →
      DunfieldStep ee2 ee2' →
      DunfieldStep (de_merge vv1 ee2) (de_merge vv1 ee2')
  | DStep_split : ∀ (ee:dexp),
      lc_dexp ee →
      DunfieldStep ee (de_merge ee ee)
  | DStep_top : ∀ (ee:dexp),
      lc_dexp ee →
      DunfieldStep ee de_top
  | DStep_toparr : DunfieldStep de_top (de_abs de_top)

inductive Star (R : α → α → Prop) : α → α → Prop where
  | refl (x) : Star R x x
  | step : R a b → Star R b c → Star R a c

def eraseAnno : exp → dexp
  | e_var_b j => de_var_b j
  | e_var_f x => de_var_f x
  | e_top => de_top
  | e_lit n => de_lit n
  | e_abs _ b _ => de_abs (eraseAnno b)
  | e_fixpoint b _ => de_fixpoint (eraseAnno b)
  | e_app f a => de_app (eraseAnno f) (eraseAnno a)
  | e_merge a b => de_merge (eraseAnno a) (eraseAnno b)
  | e_anno b _ => eraseAnno b

theorem reduction_soundness (e e' : exp) : step e e' → Star DunfieldStep (eraseAnno e) (eraseAnno e') := by
  sorry
end Merges
