Set Implicit Arguments.

Require Import LibExtra DotTactics AbstractSyntax.

Require Import Context Equivalence Indep GeneralTyping.

Require Import Transformation TransformationTerm TransformationLifting.

Require Import ConfigTyping TFree HeapCorrespondence InertContext ConfigTypingAccessories.

Require Import TypedOperationalSemantics OperationalSemantics ConfigVarkinds EnvCorrespondence.

Definition TransformHeap := Transform renv ctx heap.

Definition TransformItem := Transform TrfContextTy var item.

Definition TransformStack := Transform TrfContextTy (typ*typ) stack.

Definition TransformConfig := Transform ctx typ config.

Section WithTypingMode.

Context (typing_mode: Mode).

Definition TransformCondConfTyped (TEa: TypedElement ctx typ config) :=
  match TEa with
    〈G ⊢ C ∶ T〉 => ty_config G C T
  end.

Inductive trf_focus_idtyp_conf (TL: TermTransform): TransformConfig:=

  trf_focus_idtyp_conf_focus G e fs S ta tb Tt Ts T Lva Lvb:
    ty_config_accessories G e fs S ta T Lva ->
    ty_config_accessories G e fs S tb T Lvb ->
    heap_correspond G e S ->
    ty_stack G e Ts fs T ->
    〈G⁏e ⊢ ta ∶ Tt〉 ∼TL∼> 〈G⁏e ⊢ tb ∶ Tt〉 ->
    G ⁏ e ⊢ Tt <: Ts ->
    〈G ⊢ ta; fs; S; e; Lva ∶ T〉 ∼(trf_focus_idtyp_conf TL)∼> 〈G ⊢ tb; fs; S; e; Lvb ∶ T〉.

Inductive trf_lift_idtyp_stack (TL: TermTransform): TransformStack :=
| trf_lift_idtyp_stack_e Ga ea fs ta tb T1a T2a T3a L:
    (forall x, x \notin L ->
      〈Ga § x / v_let ~ T1a⁏ea ⊢ (open x ta) ∶ T2a〉 ∼(trf_local_idtyp_trm typing_mode TL)∼> 〈Ga § x / v_let ~ T1a⁏ea ⊢ (open x tb) ∶ T2a〉
    ) ->
    ty_stack Ga ea T2a fs T3a ->
    〈Ga⁏ea ⊢ (stack_cons (frame_let ta) fs) ∶ (T1a, T3a)〉 ∼(trf_lift_idtyp_stack TL)∼> 〈Ga⁏ea ⊢ (stack_cons (frame_let tb) fs) ∶ (T1a, T3a)〉
| trf_lift_idtyp_stack_n Ga ea fsa fsb t T1a T2a T3a L:
    〈Ga⁏ea ⊢ fsa ∶ (T2a,T3a)〉 ∼(trf_lift_idtyp_stack TL)∼> 〈Ga⁏ea ⊢ fsb ∶ (T2a,T3a)〉 ->
    (forall x, x \notin L ->
      Ga § x / v_let ~ T1a ⁏ea ⊢ open x t ∶ T2a
    ) ->
    〈Ga⁏ea ⊢ (stack_cons (frame_let t) fsa) ∶ (T1a,T3a)〉 ∼(trf_lift_idtyp_stack TL)∼> 〈Ga⁏ea ⊢ (stack_cons (frame_let t) fsb) ∶ (T1a,T3a)〉.

Inductive trf_lift_idtyp_item (TL: TermTransform): TransformItem :=
| trf_lift_idtyp_item_fun G e y ta tb S T L:
    mode_has_fun' typing_mode = true ->
    ctx_binds y (typ_fun S T) G ->
    (forall x, x \notin L ->
       〈(G § x / v_par ~ S) ⁏ e ⊢  (open x ta) ∶ (open x T)〉 ∼(trf_local_idtyp_trm typing_mode TL)∼> 〈(G § x / v_par ~ S) ⁏ e ⊢ (open x tb) ∶ (open x T)〉
    ) ->
    all_tfree_k G ta v_ref ->
    all_tfree_k G tb v_ref ->
    〈G⁏e ⊢ (item_fun ta) ∶ y〉 ∼(trf_lift_idtyp_item TL)∼> 〈G⁏e ⊢ (item_fun tb) ∶ y〉
| trf_lift_idtyp_item_obj G e y dsa dsb U S:
    ctx_binds y (typ_objref U S) G ->
    〈G§§(objctx_heap y U)⁏e ⊢ dsa ∶ (open y U)〉 ∼(trf_local_idtyp_defs typing_mode TL )∼> 〈G§§(objctx_heap y U)⁏e ⊢ dsb ∶ (open y U)〉 ->
    defs_varkinds G dsa ->
    defs_varkinds G dsb ->
    〈G⁏e ⊢ (item_obj dsa) ∶ y〉 ∼(trf_lift_idtyp_item TL)∼> 〈G⁏e ⊢ (item_obj dsb) ∶ y〉.

Inductive trf_lift_idtyp_heap (TL: TermTransform): TransformHeap :=
| trf_lift_idtyp_heap_e G e ita itb S x:

    (forall y, y \in dom S ->
      ty_item_s typing_mode G e S y
    ) ->

    〈G⁏e ⊢ ita ∶ x〉 ∼(trf_lift_idtyp_item TL)∼> 〈G⁏e ⊢ itb ∶ x〉 ->
    〈e ⊢ (S & x ~ ita) ∶ G〉 ∼(trf_lift_idtyp_heap TL)∼> 〈e ⊢ (S & x ~ itb) ∶ G〉
| trf_lift_idtyp_heap_n G e Sa Sb x it:
    〈e ⊢ Sa ∶ G〉 ∼(trf_lift_idtyp_heap TL)∼> 〈e ⊢ Sb ∶ G〉 ->
    ty_item_s typing_mode G e (x ~ it) x ->
    〈e ⊢ (Sa & x ~ it) ∶ G〉 ∼(trf_lift_idtyp_heap TL)∼> 〈e ⊢ (Sb & x ~ it) ∶ G〉.

Inductive trf_lift_idtyp_conf (TL: TermTransform): TransformConfig :=

| trf_lift_idtyp_conf_focus G T Ca Cb:
    〈G ⊢ Ca ∶ T〉 ∼(trf_focus_idtyp_conf (trf_local_idtyp_trm typing_mode TL))∼> 〈G ⊢ Cb ∶ T〉 ->
    〈G ⊢ Ca ∶ T〉 ∼(trf_lift_idtyp_conf TL)∼> 〈G ⊢ Cb ∶ T〉

| trf_lift_idtyp_conf_heap G e fs Sa Sb t Tt T Lva Lvb:
    ty_config_accessories G e fs Sa t T Lva ->
    ty_config_accessories G e fs Sb t T Lvb ->
    heap_correspond_accessories G e Sa ->
    heap_correspond_accessories G e Sb ->
    〈e ⊢ Sa ∶ G〉 ∼(trf_lift_idtyp_heap TL)∼> 〈e ⊢ Sb ∶ G〉 ->
    ty_stack G e Tt fs T ->
    G⁏e ⊢ t ∶ Tt ->
    〈G ⊢ (t; fs; Sa; e; Lva) ∶ T〉 ∼(trf_lift_idtyp_conf TL)∼> 〈G ⊢ (t; fs; Sb; e; Lvb) ∶ T〉

| trf_lift_idtyp_conf_stack G e fsa fsb S t Tt T Lva Lvb:
    ty_config_accessories G e fsa S t T Lva ->
    ty_config_accessories G e fsb S t T Lvb ->
    heap_correspond G e S ->
    〈G⁏e ⊢ fsa ∶ (Tt,T)〉 ∼(trf_lift_idtyp_stack TL)∼> 〈G⁏e ⊢ fsb ∶ (Tt,T)〉 ->
    G⁏e ⊢ t ∶ Tt ->
    〈G ⊢ (t; fsa; S; e; Lva) ∶ T〉 ∼(trf_lift_idtyp_conf TL)∼> 〈G ⊢ (t; fsb; S; e; Lvb) ∶ T〉.

End WithTypingMode.
