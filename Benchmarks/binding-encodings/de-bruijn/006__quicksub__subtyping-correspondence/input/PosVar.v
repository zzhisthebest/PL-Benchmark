Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Export Variance.

Inductive posvar : list atom -> IsoMode -> atom -> typ -> typ -> Prop :=
| pos_nat : forall G X m, posvar G m X typ_nat typ_nat
| pos_top : forall G X A m, type (length G) A -> posvar G m X A typ_top
| pos_top_flip : forall G X A m, type (length G) A -> posvar G m X typ_top A
| pos_fvar_x : forall G X i, List.nth_error G i=Some X ->
    posvar G Pos X (typ_var i) (typ_var i)
| pos_fvar_y : forall G X Y i m, List.nth_error G i=Some Y -> X<>Y ->
    posvar G m X (typ_var i) (typ_var i)
| pos_arrow : forall G X m A1 A2 B1 B2,
    posvar G (flip_im m) X B1 A1 -> posvar G m X A2 B2 ->
    posvar G m X (typ_arrow A1 A2) (typ_arrow B1 B2)
| pos_rec : forall G X m A B L,
    (forall Y, Y \notin L \u {{X}} -> posvar (Y::G) m X A B) ->
    (forall Y, Y \notin L \u {{X}} -> posvar (Y::G) Pos Y A B) ->
    posvar G m X (typ_mu A) (typ_mu B)
| pos_rec_t : forall G A X m,
    X \notin fv_at G 1 A -> type (S (length G)) A ->
    posvar G m X (typ_mu A) (typ_mu A).
