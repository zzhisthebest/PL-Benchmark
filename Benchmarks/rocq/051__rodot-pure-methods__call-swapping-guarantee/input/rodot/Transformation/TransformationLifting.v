Set Implicit Arguments.

Require Import LibExtra DotTactics AbstractSyntax.

Require Import Context Equivalence Indep GeneralTyping.

Require Import Transformation TransformationTerm.

Section WithTypingMode.

Context (typing_mode: Mode).

Inductive trf_local_idtyp_trm (TL: TermTransform): TermTransform :=

| trf_local_idtyp_trm_local G e T ta tb S:
    〈G⁏e ⊢ ta ∶ T〉 ∼TL∼> 〈G⁏e ⊢ tb ∶ T〉 ->
    G ⁏ e ⊢ T <: S ->
    〈G⁏e ⊢ ta ∶ S〉 ∼(trf_local_idtyp_trm TL)∼> 〈G⁏e ⊢ tb ∶ S〉

| trf_local_idtyp_trm_letl G e tla tlb T Tl tr L S:
    〈G⁏e ⊢ tla ∶ Tl〉 ∼(trf_local_idtyp_trm TL)∼> 〈G⁏e ⊢ tlb ∶ Tl〉 ->
    (forall x, x \notin L -> (G § x / v_let ~ Tl) ⁏ e ⊢ (open x tr) ∶ T) ->
    G ⁏ e ⊢ T <: S ->
    〈G⁏e ⊢ (trm_let tla tr) ∶ S〉 ∼(trf_local_idtyp_trm TL)∼> 〈G⁏e ⊢ (trm_let tlb tr) ∶ S〉

| trf_local_idtyp_trm_letr G e tl T Tl tra trb L S:
    (forall x, x \notin L ->
      〈G § x / v_let ~ Tl⁏e ⊢ (open x tra) ∶ T〉 ∼(trf_local_idtyp_trm TL)∼> 〈G § x / v_let ~ Tl⁏e ⊢ (open x trb) ∶ T〉
    ) ->
    G ⁏ e ⊢ tl ∶ Tl ->
    G ⁏ e ⊢ T <: S ->
    〈G⁏e ⊢ (trm_let tl tra) ∶ S〉 ∼(trf_local_idtyp_trm TL)∼> 〈G⁏e ⊢ (trm_let tl trb) ∶ S〉

| trf_local_idtyp_trm_litl G e tla tlb T Tl tr L S:
    〈G⁏e ⊢ tla ∶ Tl〉 ∼(trf_local_idtyp_lit TL)∼> 〈G⁏e ⊢ tlb ∶ Tl〉 ->
    (forall x, x \notin L ->
      (G § x / v_let ~ Tl) ⁏ e ⊢ (open x tr) ∶ T
    ) ->
    G ⁏ e ⊢ T <: S ->
    〈G⁏e ⊢ (trm_lit tla tr) ∶ S〉 ∼(trf_local_idtyp_trm TL)∼> 〈G⁏e ⊢ (trm_lit tlb tr) ∶ S〉

| trf_local_idtyp_trm_litr G e tl T Tl tra trb L S:
    (forall x, x \notin L ->
      〈G § x / v_let ~ Tl⁏e ⊢ (open x tra) ∶ T〉 ∼(trf_local_idtyp_trm TL)∼> 〈G § x / v_let ~ Tl⁏e ⊢ (open x trb) ∶ T〉
    ) ->
    G ⁏ e ⊢ tl ∶ Tl ->
    G ⁏ e ⊢ T <: S ->
    〈G⁏e ⊢ (trm_lit tl tra) ∶ S〉 ∼(trf_local_idtyp_trm TL)∼> 〈G⁏e ⊢ (trm_lit tl trb) ∶ S〉

with trf_local_idtyp_lit (TL: TermTransform): LitTransform :=

| trf_local_idtyp_lit_fun G e T U ta tb L:
    mode_has_fun typing_mode ->
    (forall x, x \notin L ->
      〈G § x / v_par ~ T⁏e ⊢ (open x ta) ∶ (open x U)〉 ∼(trf_local_idtyp_trm TL)∼> 〈G § x / v_par ~ T⁏e ⊢ (open x tb) ∶ (open x U)〉
    ) ->
    〈G⁏e ⊢ (lit_fun T ta) ∶ (typ_fun T U)〉 ∼(trf_local_idtyp_lit TL)∼> 〈G⁏e ⊢ (lit_fun T tb) ∶ (typ_fun T U)〉

| trf_local_idtyp_lit_obj G e T dsa dsb L:
    (forall x, x \notin L ->
      〈G§§(objctx_lit x T)⁏e ⊢ (open x dsa) ∶ (open x T)〉 ∼(trf_local_idtyp_defs TL)∼> 〈G§§(objctx_lit x T)⁏e ⊢ (open x dsb) ∶ (open x T)〉
    ) ->
    typ_indep_b 0 T ->
    〈G⁏e ⊢ (lit_obj T dsa) ∶ (typ_objlit typing_mode T)〉 ∼(trf_local_idtyp_lit TL)∼> 〈G⁏e ⊢ (lit_obj T dsb) ∶ (typ_objlit typing_mode T)〉

with trf_local_idtyp_def (TL: TermTransform): DefTransform :=

| trf_local_idtyp_def_met G Go e T TC TZ m ta tb L:
    ( forall xz, xz \notin L ->
      forall xc, xc <> xz -> xc \notin L ->
      〈(ctx_obj_met typing_mode G Go xz TZ xc TC)⁏e ⊢ (open_met xz xc ta) ∶ (open_met xz xc T)〉 ∼(trf_local_idtyp_trm TL)∼> 〈(ctx_obj_met typing_mode G Go xz TZ xc TC)⁏e ⊢ (open_met xz xc tb) ∶ (open_met xz xc T)〉
    ) ->
    〈G §§ Go⁏e ⊢ (def_met m ta) ∶ (dec_met m TC TZ T)〉 ∼(trf_local_idtyp_def TL)∼> 〈G §§ Go⁏e ⊢ (def_met m tb) ∶ (dec_met m TC TZ T)〉

with trf_local_idtyp_defs (TL: TermTransform): DefsTransform :=

| trf_local_idtyp_defs_one G Go e D dsla dslb:
    〈G §§ Go⁏e ⊢ dsla ∶ D〉 ∼(trf_local_idtyp_def TL)∼> 〈G §§ Go⁏e ⊢ dslb ∶ D〉 ->
    〈G §§ Go⁏e ⊢ (defs_cons defs_nil dsla) ∶ typ_rcd D〉 ∼(trf_local_idtyp_defs TL)∼> 〈G §§ Go⁏e ⊢ (defs_cons defs_nil dslb) ∶ typ_rcd D〉

| trf_local_idtyp_defs_consl G Go e T D dsla dslb dsr:
    〈G §§ Go⁏e ⊢ dsla ∶ T〉 ∼(trf_local_idtyp_defs TL)∼> 〈G §§ Go⁏e ⊢ dslb ∶ T〉 ->
    G §§ Go⁏e ⊢ dsr ∶d D ->
    defs_hasnt dsla (label_of dsr) ->
    defs_hasnt dslb (label_of dsr) ->
    〈G §§ Go⁏e ⊢ (defs_cons dsla dsr) ∶ (typ_and T (typ_rcd D))〉 ∼(trf_local_idtyp_defs TL)∼> 〈G §§ Go⁏e ⊢ (defs_cons dslb dsr) ∶ (typ_and T (typ_rcd D))〉

| trf_local_idtyp_defs_consr G Go e T D dsl dsra dsrb:
    〈G§§Go⁏e ⊢ dsra ∶ D〉 ∼(trf_local_idtyp_def TL)∼> 〈G§§Go⁏e ⊢ dsrb ∶ D〉 ->
    G §§ Go⁏e ⊢ dsl ∶ T ->
    defs_hasnt dsl (label_of dsra) ->
    defs_hasnt dsl (label_of dsrb) ->
    〈G §§ Go⁏e ⊢ (defs_cons dsl dsra) ∶ (typ_and T (typ_rcd D))〉 ∼(trf_local_idtyp_defs TL)∼> 〈G §§ Go⁏e ⊢ (defs_cons dsl dsrb) ∶ (typ_and T (typ_rcd D))〉
.

End WithTypingMode.
