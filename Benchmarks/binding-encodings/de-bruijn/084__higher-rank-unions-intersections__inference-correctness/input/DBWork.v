Require Export DBSyntax.
Require Import Metalib.Metatheory.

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


Definition subst_typ_in_typ A X := inst typ_index (solve_slot X A).
Definition subst_typ_in_exp A X := inst_exp typ_index (solve_slot X A).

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


Definition lexical_width (b : abind) : nat :=
  match b with abind_tvar_empty | abind_stvar_empty => 1 | _ => 0 end.

Fixpoint width (w : aworklist) : nat :=
  match w with
  | aworklist_empty => 0
  | aworklist_cons_work rest _ => width rest
  | aworklist_cons_var rest _ b => lexical_width b + width rest
  end.

(* The solution A is relative to the prefix at the solved declaration.
   Each later lexical declaration shifts A by one, but a pending check,
   a term declaration or another unknown introduces no lexical type. *)
Fixpoint subst_typ_in_aworklist (A : typ) (X : typvar) (w : aworklist) :=
  match w with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_work rest job =>
      aworklist_cons_work (subst_typ_in_aworklist A X rest)
        (subst_typ_in_work (rename (Nat.add (width rest)) A) X job)
  | aworklist_cons_var rest Y b =>
      aworklist_cons_var (subst_typ_in_aworklist A X rest) Y
        (subst_typ_in_abind (rename (Nat.add (width rest)) A) X b)
  end.
