From Coq Require Import Strings.String Bool.Bool ZArith.BinInt ZArith.ZArith Lists.List micromega.Lia.

Require Import VST.zlist.Zlist Poulet4.P4light.Syntax.Value Poulet4.P4light.Syntax.Syntax.

From Poulet4.P4light.Syntax Require Import Typed P4String SyntaxUtil.

From Poulet4.Utils Require Import AList AListUtil P4Arith.

Import ListNotations.

Section BitStringSlice.

Context {A : Type}.

Fixpoint bitstring_slice' (bits: list A) (lo : nat) (hi : nat) (slice: list A) : list A :=
    match bits, lo, hi with
    | _ ::tl, S lo', S hi' => bitstring_slice' tl lo' hi' slice
    | hd::tl, O, S hi' => bitstring_slice' tl O hi' (hd::slice)
    | hd::tl, O, O => hd::slice
    | _, _, _ => slice
    end.

Definition bitstring_slice (bits: list A) (lo : nat) (hi : nat) : list A :=
    bitstring_slice' (List.rev bits) lo hi [].

End BitStringSlice.

Coercion pos_of_N: N >-> positive.

Section Ops.

Context {tags_t: Type} {inhabitant_tags_t : Inhabitant tags_t}.

Notation Val := (@ValueBase bool).

End Ops.
