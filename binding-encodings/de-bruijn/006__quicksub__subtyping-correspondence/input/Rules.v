Require Import Metalib.Metatheory.

Require Import Program.Equality.

(* The head of the context is position zero. Atoms label environment
   entries and variance sets; they are not constructors of syntax. *)
Inductive typ : Set := typ_top | typ_nat | typ_var (i:nat)
 | typ_mu (body:typ) | typ_arrow (s t:typ).
Inductive type : nat->typ->Prop :=
 | type_top : forall n,type n typ_top
 | type_nat : forall n,type n typ_nat
 | type_var : forall n i, i<n -> type n (typ_var i)
 | type_arrow : forall n a b,type n a->type n b->type n (typ_arrow a b)
 | type_mu : forall n b,type (S n) b->type n (typ_mu b).
Fixpoint fv_at (labels:list atom) (k:nat) (t:typ) : atoms :=
 match t with
 | typ_var i=>if Nat.ltb i k then {} else
    match List.nth_error labels (i-k) with Some x=>singleton x|None=>{} end
 | typ_mu b=>fv_at labels (S k) b
 | typ_arrow a b=>union (fv_at labels k a) (fv_at labels k b)
 | _=>{} end.
Definition labels_of {B:Set} (E:list (atom*B)) := List.map (@fst atom B) E.

Inductive IsoMode := Neg | Pos.

Inductive CmpMode := Lt | Eq.

Inductive binding : Set :=
  | bind_sub : IsoMode -> binding
  | bind_typ : typ -> binding.

Definition env := list (atom * binding).

Definition emp := Metatheory.empty.

Notation empty := (@nil (atom * binding)).

Inductive WFS : env -> typ -> Prop :=
| WFS_top : forall E, WFS E typ_top
| WFS_nat : forall E, WFS E typ_nat
| WFS_fvar : forall X E im i,
    List.nth_error E i = Some (X, bind_sub im) ->
    WFS E (typ_var i)
| WFS_arrow : forall E A B,
    WFS E A ->
    WFS E B ->
    WFS E (typ_arrow A B)
| WFS_rec : forall L E A im,


      (forall  X , X \notin L ->
        WFS (X ~ bind_sub im ++ E) A) ->
      WFS E (typ_mu A).

Inductive wf_env : env -> Prop :=
  | wf_env_empty :
      wf_env empty
  | wf_env_sub : forall (E : env) (X : atom) im,
      wf_env E ->
      X \notin dom E ->
      wf_env (X ~ bind_sub im ++ E)
  | wf_env_typ : forall (E : env) (x : atom) (T : typ),
      wf_env E ->
      WFS E T ->
      x `notin` dom E ->
      wf_env (x ~ bind_typ T ++ E).

Definition flip_im (im : IsoMode) : IsoMode :=
  match im with
    | Neg => Pos
    | Pos => Neg
  end.

Definition compose_cm (cm1 cm2 : CmpMode) (evs1 evs2 : atoms ) : option (CmpMode) :=
  match cm1, cm2 with
    | Lt, Lt => Some Lt
    | Eq, Lt => if AtomSetImpl.is_empty evs1 then Some Lt else None
    | Lt, Eq => if AtomSetImpl.is_empty evs2 then Some Lt else None
    | Eq, Eq => Some Eq
  end.

Inductive Sub : IsoMode -> CmpMode -> atoms -> env -> typ -> typ -> Prop :=





| Sa_nat: forall E im,
    wf_env E ->
    Sub im Eq emp E typ_nat typ_nat





| Sa_top_eq: forall E im,
    wf_env E ->
    Sub im Eq emp E typ_top typ_top






| Sa_top_lt: forall E im A,
    wf_env E -> WFS E A -> A <> typ_top ->
    Sub im Lt emp E A typ_top
| Sa_fvar_pos: forall E X im i,
    wf_env E -> List.nth_error E i = Some (X, bind_sub im) ->
    Sub im Eq emp E (typ_var i) (typ_var i)
| Sa_fvar_neg: forall E X im i,
    wf_env E -> List.nth_error E i = Some (X, bind_sub (flip_im im)) ->
    Sub im Eq (singleton X) E (typ_var i) (typ_var i)
| Sa_arrow: forall E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im,
    Sub (flip_im im) cm1 evs1 E B1 A1 ->
    Sub im cm2 evs2 E A2 B2 ->
    compose_cm cm1 cm2 evs1 evs2 = Some cm ->
    Sub im cm (evs1 `union` evs2) E (typ_arrow A1 A2) (typ_arrow B1 B2)
| Sa_rec_lt: forall L A1 A2 evs E im,
    (forall X,  X \notin L ->
        Sub im Lt evs (X ~ bind_sub im ++ E) A1 A2) ->

    Sub im Lt evs E (typ_mu A1) (typ_mu A2)
| Sa_rec_eq_notin: forall L A1 A2 evs E im,
    (forall X,  X \notin L ->
        Sub im Eq evs (X ~ bind_sub im ++ E) A1 A2) ->
    Sub im Eq evs E (typ_mu A1) (typ_mu A2)





| Sa_rec_eq_in: forall L A1 A2 evs E im,
    (forall X,  X \notin L ->
        Sub im Eq (add X evs) (X ~ bind_sub im ++ E) A1 A2) ->
    Sub im Eq (evs `union` fv_at (labels_of E) 1 A1) E (typ_mu A1) (typ_mu A2)
| Sa_evs_proper: forall im cm evs evs' E A1 A2,
    Sub im cm evs E A1 A2 ->
    evs [=] evs' ->
    Sub im cm evs' E A1 A2
.
