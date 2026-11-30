Set Implicit Arguments.

Require Import LibExtra SyntaxClasses.

Require Import Vars Types Context.

Inductive objctx: Set :=

| objctx_empty: objctx
| objctx_lit(x: var)(T: typ): objctx
| objctx_heap(y: var)(T: typ): objctx
.

Notation ctx_met G xz TZ xc TC := (G § xz / v_par ~ TZ § xc / v_recv ~ (open xz TC)).

Notation open_met xz xc T := (open xz (open_rec 1 xc T)) (only parsing).

Notation close_met z r T := (close z (close_rec 1 r T)) (only parsing).

Definition ctx_obj(G: ctx)(Go: objctx) :=
  match Go with
  | objctx_empty => G
  | objctx_lit x T => G § x / v_self ~ open x T
  | objctx_heap y T => G
  end.

Notation ctx_met_refined G xz TZ xc TC TC2 := (G § xz / v_par ~ TZ § xc / v_recv ~ (typ_and (open xz TC) TC2)).

Notation ctx_met_refined_heap G xz TZ xc TC y T := (ctx_met_refined G xz TZ xc TC (typ_and (open y T) (open xc T))).

Notation "G '§§&' Go" := (ctx_obj G Go)  (at level 28, left associativity).
