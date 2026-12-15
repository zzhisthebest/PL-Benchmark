Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Export Variance.

Inductive posvar: IsoMode -> atom -> typ -> typ -> Prop :=
| pos_nat: forall X m,
    posvar m X typ_nat typ_nat
| pos_top: forall X A m,
    type A ->
    posvar m X A typ_top
| pos_top_flip: forall X A m,
    type A ->
    posvar m X typ_top A
| pos_fvar_x: forall X,
    posvar Pos X (typ_fvar X) (typ_fvar X)
| pos_fvar_y: forall X Y m,
    X <> Y ->
    posvar m X (typ_fvar Y) (typ_fvar Y)
| pos_arrow: forall X m A1 A2 B1 B2,
    posvar (flip_im m) X B1 A1 ->
    posvar m X A2 B2 ->
    posvar m X (typ_arrow A1 A2) (typ_arrow B1 B2)
| pos_rec: forall binder1 binder2 X m A B L,
    (forall Y, Y \notin ((L `union` {{X}}) `union` ((names (typ_mu binder1 A)) `union` (names (typ_mu binder2 B)))) ->
               posvar m X (open_body binder1 A Y) (open_body binder2 B Y)) ->
     (forall Y, Y \notin ((L `union` {{X}}) `union` ((names (typ_mu binder1 A)) `union` (names (typ_mu binder2 B)))) ->
               posvar Pos Y (open_body binder1 A Y) (open_body binder2 B Y)) ->
    posvar m X (typ_mu binder1 A) (typ_mu binder2 B)
| pos_rec_t : forall binder1 binder2 A B X m L,
    alpha (typ_mu binder1 A) (typ_mu binder2 B) ->
    X \notin fv_tt (typ_mu binder1 A) ->
    (forall Y, Y \notin ((L `union` {{X}}) `union` ((names (typ_mu binder1 A)) `union` (names (typ_mu binder2 B)))) ->
               type (open_body binder1 A Y)) ->
    posvar m X (typ_mu binder1 A) (typ_mu binder2 B).
