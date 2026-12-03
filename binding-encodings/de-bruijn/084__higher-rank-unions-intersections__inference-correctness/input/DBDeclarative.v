Require Export DBFormation.
Require Import Metalib.Metatheory.
Definition open_type A B := inst (plug B) typ_unknown A.
Definition open_exp_wrt_exp e v := open_exp_wrt_exp_rec 0 v e.

Inductive mono : aenv -> typ -> Prop :=
| m_unit : forall G, mono G typ_unit
| m_var : forall G i, nth_error (rigids G) i = Some abind_tvar_empty -> mono G (typ_index i)
| m_unknown : forall G X, binds X abind_etvar_empty G -> mono G (typ_unknown X)
| m_arrow : forall G A B, mono G A -> mono G B -> mono G (typ_arrow A B).
Definition d_mono_typ (G : denv) := mono (env_view G).
Definition a_mono_typ := mono.

Inductive wneq : aenv -> typ -> Prop :=
| ne_unit : forall G, wneq G typ_unit
| ne_top : forall G, wneq G typ_top
| ne_var : forall G i, nth_error (rigids G) i = Some abind_tvar_empty -> wneq G (typ_index i)
| ne_unknown : forall G X, binds X abind_etvar_empty G -> wneq G (typ_unknown X)
| ne_arrow : forall G A B, scoped (length (rigids G)) A -> scoped (length (rigids G)) B ->
    wneq G (typ_arrow A B)
| ne_union1 : forall G A B, scoped (length (rigids G)) B -> wneq G A -> wneq G (typ_union A B)
| ne_union2 : forall G A B, scoped (length (rigids G)) A -> wneq G B -> wneq G (typ_union A B)
| ne_inter : forall G A B, wneq G A -> wneq G B -> wneq G (typ_intersection A B).
Definition d_wneq_all (G : denv) := wneq (env_view G).
Definition a_wneq_all := wneq.
Inductive d_wf_tenv : denv -> Prop :=
 | d_wf_tenv__empty :
     d_wf_tenv  nil
 | d_wf_tenv__tvar : forall (Ψ:denv) (X:typvar),
     d_wf_tenv Ψ ->
      ( X   `notin` dom ( Ψ ))  ->
     d_wf_tenv  ( X ~ dbind_tvar_empty  ++  Ψ )
 | d_wf_tenv__typ : forall (Ψ:denv) (x:expvar) (A:typ),
     d_wf_tenv Ψ ->
     d_wf_typ Ψ A ->
      ( x   `notin` dom ( Ψ ))  ->
     d_wf_tenv  ( x ~ (dbind_typ A)  ++  Ψ ) .

Inductive d_wf_env : denv -> Prop :=
 | d_wf_env__empty : forall (Ψ:denv),
     d_wf_tenv Ψ ->
     d_wf_env Ψ
 | d_wf_env__stvar : forall (Ψ:denv) (X:typvar),
     d_wf_env Ψ ->
      ( X   `notin` dom ( Ψ ))  ->
     d_wf_env  ( X ~ dbind_stvar_empty  ++  Ψ ) .

Inductive d_sub : denv -> typ -> typ -> Prop :=
  | d_sub__top : forall (Ψ:denv) (A:typ),
      d_wf_env Ψ ->
      d_wf_typ Ψ A ->
      d_sub Ψ A typ_top
  | d_sub__bot : forall (Ψ:denv) (B:typ),
      d_wf_env Ψ ->
      d_wf_typ Ψ B ->
      d_sub Ψ typ_bot B
  | d_sub__unit : forall (Ψ:denv),
      d_wf_env Ψ ->
      d_sub Ψ typ_unit typ_unit
  | d_sub__tvar : forall (Ψ:denv) (X:nat),
      d_wf_env Ψ ->
      d_wf_typ Ψ (typ_index X) ->
      d_sub Ψ (typ_index X) (typ_index X)
  | d_sub__arrow : forall (Ψ:denv) (A1 A2 B1 B2:typ),
      d_sub Ψ B1 A1 ->
      d_sub Ψ A2 B2 ->
      d_sub Ψ (typ_arrow A1 A2) (typ_arrow B1 B2)
  | d_sub__all : forall (L:vars) (Ψ:denv) (A B:typ),
      strong_in (S (length (rigids (env_view Ψ)))) 0 A ->
      strong_in (S (length (rigids (env_view Ψ)))) 0 B ->
      ( forall X , X \notin  L  -> d_sub  ( X ~ dbind_stvar_empty  ++  Ψ )   A   B  )  ->
      d_sub Ψ (typ_all A) (typ_all B)
  | d_sub__alll : forall (Ψ:denv) (A B T:typ),
      d_wneq_all Ψ B ->
      strong_in (S (length (rigids (env_view Ψ)))) 0 A ->
      d_mono_typ Ψ T ->
      d_sub Ψ  (open_type  A   T )  B ->
      d_sub Ψ (typ_all A) B
  | d_sub__intersection1 : forall (Ψ:denv) (A B1 B2:typ),
      d_sub Ψ A B1 ->
      d_sub Ψ A B2 ->
      d_sub Ψ A (typ_intersection B1 B2)
  | d_sub__intersection2 : forall (Ψ:denv) (A1 A2 B:typ),
      d_sub Ψ A1 B ->
      d_wf_typ Ψ A2 ->
      d_sub Ψ (typ_intersection A1 A2) B
  | d_sub__intersection3 : forall (Ψ:denv) (A1 A2 B:typ),
      d_sub Ψ A2 B ->
      d_wf_typ Ψ A1 ->
      d_sub Ψ (typ_intersection A1 A2) B
  | d_sub__union1 : forall (Ψ:denv) (A B1 B2:typ),
      d_sub Ψ A B1 ->
      d_wf_typ Ψ B2 ->
      d_sub Ψ A (typ_union B1 B2)
  | d_sub__union2 : forall (Ψ:denv) (A B1 B2:typ),
      d_sub Ψ A B2 ->
      d_wf_typ Ψ B1 ->
      d_sub Ψ A (typ_union B1 B2)
  | d_sub__union3 : forall (Ψ:denv) (A1 A2 B:typ),
      d_sub Ψ A1 B ->
      d_sub Ψ A2 B ->
      d_sub Ψ (typ_union A1 A2) B.

Inductive d_inftapp : denv -> typ -> typ -> typ -> Prop :=
  | d_inftapp__bot : forall (Ψ:denv) (B:typ),
      d_wf_tenv Ψ ->
      d_wf_typ Ψ B ->
      d_inftapp Ψ typ_bot B typ_bot
  | d_inftapp__all : forall (Ψ:denv) (A B:typ),
      d_wf_tenv Ψ ->
      d_wf_typ Ψ (typ_all A) ->
      d_wf_typ Ψ B ->
      d_inftapp Ψ (typ_all A) B (open_type  A B )
  | d_inftapp__intersection1 : forall (Ψ:denv) (A1 A2 B C:typ),
      d_wf_typ Ψ A2 ->
      d_inftapp Ψ A1 B C ->
      d_inftapp Ψ (typ_intersection A1 A2) B C
  | d_inftapp__intersection2 : forall (Ψ:denv) (A1 A2 B C:typ),
      d_wf_typ Ψ A1 ->
      d_inftapp Ψ A2 B C ->
      d_inftapp Ψ (typ_intersection A1 A2) B C
  | d_inftapp__union : forall (Ψ:denv) (A1 A2 B C1 C2:typ),
      d_inftapp Ψ A1 B C1 ->
      d_inftapp Ψ A2 B C2 ->
      d_inftapp Ψ (typ_union A1 A2) B (typ_union C1 C2).

Inductive d_infabs : denv -> typ -> typ -> typ -> Prop :=
  | d_infabs__bot : forall (Ψ:denv),
      d_wf_tenv Ψ ->
      d_infabs Ψ typ_bot typ_top typ_bot
  | d_infabs__arr : forall (Ψ:denv) (A B:typ),
      d_wf_tenv Ψ ->
      d_wf_typ Ψ A ->
      d_wf_typ Ψ B ->
      d_infabs Ψ (typ_arrow A B) A B
  | d_infabs__all : forall (Ψ:denv) (A B C T:typ),
      d_mono_typ Ψ T ->
      d_wf_typ Ψ (typ_all A) ->
      d_infabs Ψ  (open_type  A  T ) B C ->
      d_infabs Ψ (typ_all A) B C
  | d_infabs__intersection1 : forall (Ψ:denv) (A1 A2 B C:typ),
      d_wf_typ Ψ A2 ->
      d_infabs Ψ A1 B C ->
      d_infabs Ψ (typ_intersection A1 A2) B C
  | d_infabs__intersection2 : forall (Ψ:denv) (A1 A2 B C:typ),
      d_wf_typ Ψ A1 ->
      d_infabs Ψ A2 B C->
      d_infabs Ψ (typ_intersection A1 A2) B C
  | d_infabs__union : forall (Ψ:denv) (A1 A2 B1 B2 C1 C2:typ),
      d_infabs Ψ A1 B1 C1 ->
      d_infabs Ψ A2 B2 C2 ->
      d_infabs Ψ (typ_union A1 A2) (typ_intersection B1 B2) (typ_union C1 C2).

Inductive typing_mode :=
  | typingmode__inf
  | typingmode__chk.

Inductive d_chk_inf : denv -> exp -> typing_mode -> typ -> Prop :=
  | d_chk_inf__inf_var : forall (Ψ:denv) (x:expvar) (A:typ),
      d_wf_tenv Ψ ->
      term_annotation x (env_view Ψ) 0 A  ->
      d_chk_inf Ψ (exp_var_f x) typingmode__inf A
  | d_chk_inf__inf_anno : forall (Ψ:denv) (e:exp) (A:typ),
      d_wf_typ Ψ A ->
      d_chk_inf Ψ e typingmode__chk A ->
      d_chk_inf Ψ  ( (exp_anno e A) )  typingmode__inf A
  | d_chk_inf__inf_unit : forall (Ψ:denv),
      d_wf_tenv Ψ ->
      d_chk_inf Ψ exp_unit typingmode__inf typ_unit
  | d_chk_inf__inf_app : forall (Ψ:denv) (e1 e2:exp) (A B C:typ),
      d_chk_inf Ψ e1 typingmode__inf A ->
      d_infabs Ψ A B C ->
      d_chk_inf Ψ e2 typingmode__chk B ->
      d_chk_inf Ψ  ( (exp_app e1 e2) ) typingmode__inf C
  | d_chk_inf__inf_abs_mono : forall (L:vars) (Ψ:denv) (e:exp) (A B:typ),
      d_mono_typ Ψ (typ_arrow A B) ->
      ( forall x , x \notin  L  -> d_chk_inf  ( x ~ (dbind_typ A)  ++  Ψ )   ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk B ) ->
      d_chk_inf Ψ (exp_abs e) typingmode__inf (typ_arrow A B)
  | d_chk_inf__inf_tabs : forall (L:vars) (Ψ:denv) (e:exp) (A:typ),
      strong_in (S (length (rigids (env_view Ψ)))) 0 A ->
      ( forall X , X \notin  L  -> d_chk_inf  ( X ~ dbind_tvar_empty  ++  Ψ ) e typingmode__chk A  )  ->
      d_chk_inf Ψ (exp_tabs (exp_anno e A)) typingmode__inf (typ_all A)
  | d_chk_inf__inf_tapp : forall (Ψ:denv) (e1:exp) (A B C:typ),
      d_wf_typ Ψ B ->
      d_chk_inf Ψ e1 typingmode__inf A ->
      d_inftapp Ψ A B C ->
      d_chk_inf Ψ (exp_tapp e1 B) typingmode__inf C
  | d_chk_inf__chk_abstop : forall (L:vars) (Ψ:denv) (e:exp),
      ( forall x , x \notin  L  -> d_chk_inf  ( x ~ (dbind_typ typ_bot)  ++  Ψ )   ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk typ_top )  ->
      d_chk_inf Ψ (exp_abs e) typingmode__chk typ_top
  | d_chk_inf__chk_abs : forall (L:vars) (Ψ:denv) (e:exp) (A1 A2:typ),
      d_wf_typ Ψ A1 ->
      ( forall x , x \notin  L  -> d_chk_inf  ( x ~ (dbind_typ A1)  ++  Ψ )  ( open_exp_wrt_exp e (exp_var_f x) ) typingmode__chk A2 )  ->
      d_chk_inf Ψ (exp_abs e) typingmode__chk (typ_arrow A1 A2)

  | d_chk_inf__chk_sub : forall (Ψ:denv) (e:exp) (A B:typ),
      d_chk_inf Ψ e typingmode__inf B ->
      d_sub Ψ B A ->
      d_chk_inf Ψ e typingmode__chk A
  | d_chk_inf__chk_inter : forall (Ψ:denv) (e:exp) (A1 A2:typ),
      d_chk_inf Ψ e typingmode__chk A1 ->
      d_chk_inf Ψ e typingmode__chk A2 ->
      d_chk_inf Ψ e typingmode__chk (typ_intersection A1 A2)
  | d_chk_inf__chk_union1 : forall (Ψ:denv) (e:exp) (A1 A2:typ),
      d_chk_inf Ψ e typingmode__chk A1 ->
      d_wf_typ Ψ A2 ->
      d_chk_inf Ψ e typingmode__chk (typ_union A1 A2)
  | d_chk_inf__chk_union2 : forall (Ψ:denv) (e:exp) (A1 A2:typ),
      d_chk_inf Ψ e typingmode__chk A2 ->
      d_wf_typ Ψ A1 ->
      d_chk_inf Ψ e typingmode__chk (typ_union A1 A2).
