Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Import Binder.
Module Labels <: CONSTANTS.
 Inductive entry := top_tag | nat_tag | free_tag (x:atom).
 Definition label := entry.
End Labels.
Module Core := Kernel Labels.
Import Core.Syntax.
Definition typ := dtype.
Definition typ_top := Const Labels.top_tag.
Definition typ_nat := Const Labels.nat_tag.
Definition typ_fvar x := Const (Labels.free_tag x).
Definition typ_loose := Var.
Definition typ_arrow := Funty.
Definition typ_mu := All.
Definition is_body := Body.
Coercion typ_fvar : atom >-> dtype.
Definition fv_tt (t:typ) := List.fold_right
 (fun c s=>match c with Labels.free_tag x=>add x s|_=>s end) Metatheory.empty (support t).
(* Object-language free variables are labels; [replace] is for kernel probes. *)
Definition subst_name x := replace_label
  (fun c => match c with
   | Labels.free_tag y => if Atom.eq_dec x y then true else false
   | _ => false
   end).
Lemma open_at_fresh_name : forall f x u, is_body f -> x \notin fv_tt (typ_mu f) ->
  subst_name x u (f (typ_fvar x)) = f u.
Proof.
  intros f x u F Fresh. unfold subst_name, typ_fvar.
  apply instantiate_label; [exact F| |destruct (Atom.eq_dec x x); congruence].
  unfold fv_tt, typ_mu in Fresh.
  generalize dependent Fresh. generalize (support (All f)) as cs.
  intros cs. induction cs as [|c cs IH]; simpl; intros Fresh d D; [contradiction|].
  destruct c; simpl in Fresh; destruct D as [<-|D]; simpl; try reflexivity;
    try (apply IH; [fsetdec|assumption]).
  destruct (Atom.eq_dec x x0); subst; [exfalso; fsetdec|reflexivity].
Qed.
Inductive type : typ -> Prop :=
  | type_top :
      type typ_top
  | type_nat :
      type typ_nat
  | type_var : forall X,
      type (typ_fvar X)
  | type_arrow : forall T1 T2,
      type T1 ->
      type T2 ->
      type (typ_arrow T1 T2)
  | type_mu : forall L T,
    is_body T ->
      (forall X, X \notin L -> type (T (typ_fvar X))) ->
      type (typ_mu T)
.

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
| WFS_fvar : forall X E im,
    binds X (bind_sub im) E ->
    WFS E (typ_fvar X)
| WFS_arrow : forall E A B,
    WFS E A ->
    WFS E B ->
    WFS E (typ_arrow A B)
| WFS_rec : forall L E A im,
    is_body A ->


      (forall  X , X \notin L ->
        WFS (X ~ bind_sub im ++ E) (A (typ_fvar X))) ->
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
| Sa_fvar_pos: forall E X im,
    wf_env E -> binds X (bind_sub im) E ->
    Sub im Eq emp E (typ_fvar X) (typ_fvar X)
| Sa_fvar_neg: forall E X im,
    wf_env E -> binds X (bind_sub (flip_im im)) E ->
    Sub im Eq (singleton X) E (typ_fvar X) (typ_fvar X)
| Sa_arrow: forall E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im,
    Sub (flip_im im) cm1 evs1 E B1 A1 ->
    Sub im cm2 evs2 E A2 B2 ->
    compose_cm cm1 cm2 evs1 evs2 = Some cm ->
    Sub im cm (evs1 `union` evs2) E (typ_arrow A1 A2) (typ_arrow B1 B2)
| Sa_rec_lt: forall L A1 A2 evs E im,
    is_body A1 -> is_body A2 ->
    (forall X,  X \notin L ->
        Sub im Lt evs (X ~ bind_sub im ++ E) (A1 (typ_fvar X)) (A2 (typ_fvar X))) ->

    Sub im Lt evs E (typ_mu A1) (typ_mu A2)
| Sa_rec_eq_notin: forall L A1 A2 evs E im,
    is_body A1 -> is_body A2 ->
    (forall X,  X \notin L ->
        Sub im Eq evs (X ~ bind_sub im ++ E) (A1 (typ_fvar X)) (A2 (typ_fvar X))) ->
    Sub im Eq evs E (typ_mu A1) (typ_mu A2)





| Sa_rec_eq_in: forall L A1 A2 evs E im,
    is_body A1 -> is_body A2 ->
    (forall X,  X \notin L ->
        Sub im Eq (add X evs) (X ~ bind_sub im ++ E) (A1 (typ_fvar X)) (A2 (typ_fvar X))) ->
    Sub im Eq (evs `union` fv_tt (typ_mu A1)) E (typ_mu A1) (typ_mu A2)
| Sa_evs_proper: forall im cm evs evs' E A1 A2,
    Sub im cm evs E A1 A2 ->
    evs [=] evs' ->
    Sub im cm evs' E A1 A2
.
