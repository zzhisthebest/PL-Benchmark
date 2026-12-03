Require Export DBSplit.
Require Import Metalib.Metatheory.
Import ListNotations.

Fixpoint open_exp_wrt_exp_rec (k:nat) (e_5:exp) (e__6:exp) {struct e__6}: exp :=
  match e__6 with
  | exp_unit => exp_unit
  | (exp_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => exp_var_b nat
        | inleft (right _) => e_5
        | inright _ => exp_var_b (nat - 1)
      end
  | (exp_var_f x) => exp_var_f x
  | (exp_abs e) => exp_abs (open_exp_wrt_exp_rec (S k) e_5 e)
  | (exp_app e1 e2) => exp_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | (exp_tabs e) => exp_tabs (open_exp_wrt_exp_rec k e_5 e)
  | (exp_tapp e A) => exp_tapp (open_exp_wrt_exp_rec k e_5 e) A
  | (exp_anno e A) => exp_anno (open_exp_wrt_exp_rec k e_5 e) A
end.

(* In the unchanged term-binder rules opening only uses a free term name. *)
Definition open_term e (x : expvar) := open_exp_wrt_exp_rec 0 (exp_var_f x) e.

Fixpoint rigids (G : aenv) : list abind :=
  match G with
  | [] => []
  | (_,b)::rest => match b with abind_tvar_empty | abind_stvar_empty => b :: rigids rest
                               | _ => rigids rest end
  end.

(* Term annotations in an environment entry refer to its tail. *)
Fixpoint term_annotation (x : expvar) (G : aenv) (k : nat) (A : typ) : Prop :=
  match G with
  | [] => False
  | (y,b)::rest =>
    match b with
    | abind_var_typ B => (x = y /\ A = rename (Nat.add k) B) \/ term_annotation x rest k A
    | _ => term_annotation x rest (lexical_width b + k) A
    end
  end.

Fixpoint scoped (w : nat) (A : typ) : Prop :=
  match A with
  | typ_index i => i < w
  | typ_all B => scoped (S w) B
  | typ_arrow B C | typ_union B C | typ_intersection B C => scoped w B /\ scoped w C
  | _ => True end.

(* Original s_in is not mere occurrence: a union or intersection needs both sides. *)
Inductive strong_in : nat -> nat -> typ -> Prop :=
| si_here : forall w i, strong_in w i (typ_index i)
| si_left : forall w i A B, scoped w B -> strong_in w i A -> strong_in w i (typ_arrow A B)
| si_right : forall w i A B, scoped w A -> strong_in w i B -> strong_in w i (typ_arrow A B)
| si_all : forall w i B, strong_in (S w) (S i) B -> strong_in w i (typ_all B)
| si_union : forall w i A B, strong_in w i A -> strong_in w i B -> strong_in w i (typ_union A B)
| si_inter : forall w i A B, strong_in w i A -> strong_in w i B -> strong_in w i (typ_intersection A B).

Inductive wf_typ : aenv -> typ -> Prop :=
| wf_unit : forall G, wf_typ G typ_unit
| wf_bot : forall G, wf_typ G typ_bot
| wf_top : forall G, wf_typ G typ_top
| wf_var : forall G i b, nth_error (rigids G) i = Some b -> wf_typ G (typ_index i)
| wf_unknown : forall G X, binds X abind_etvar_empty G -> wf_typ G (typ_unknown X)
| wf_arrow : forall G A B, wf_typ G A -> wf_typ G B -> wf_typ G (typ_arrow A B)
| wf_all : forall L G B, strong_in (S (length (rigids G))) 0 B ->
    (forall X, X `notin` L -> wf_typ ((X,abind_tvar_empty)::G) B) -> wf_typ G (typ_all B)
| wf_union : forall G A B, wf_typ G A -> wf_typ G B -> wf_typ G (typ_union A B)
| wf_inter : forall G A B, wf_typ G A -> wf_typ G B -> wf_typ G (typ_intersection A B).

Inductive wf_exp : aenv -> exp -> Prop :=
| wf_eunit : forall G, wf_exp G exp_unit
| wf_evar : forall G x A, term_annotation x G 0 A -> wf_exp G (exp_var_f x)
| wf_eabs : forall L G e A, wf_typ G A ->
    (forall x, x `notin` L -> wf_exp ((x,abind_var_typ A)::G) (open_term e x)) -> wf_exp G (exp_abs e)
| wf_eapp : forall G a b, wf_exp G a -> wf_exp G b -> wf_exp G (exp_app a b)
| wf_etabs : forall L G e B, strong_in (S (length (rigids G))) 0 B ->
    (forall X, X `notin` L -> wf_exp ((X,abind_tvar_empty)::G) (exp_anno e B)) ->
    wf_exp G (exp_tabs (exp_anno e B))
| wf_etapp : forall G e A, wf_typ G A -> wf_exp G e -> wf_exp G (exp_tapp e A)
| wf_eanno : forall G e A, wf_typ G A -> wf_exp G e -> wf_exp G (exp_anno e A).

Definition as_algo (b : dbind) :=
  match b with dbind_tvar_empty => abind_tvar_empty | dbind_stvar_empty => abind_stvar_empty
             | dbind_typ A => abind_var_typ A end.
Definition env_view (G : denv) : aenv := List.map (fun p => (fst p,as_algo (snd p))) G.
Definition d_wf_typ (G : denv) := wf_typ (env_view G).
Definition d_wf_exp (G : denv) := wf_exp (env_view G).
Definition a_wf_typ := wf_typ.
Definition a_wf_exp := wf_exp.
