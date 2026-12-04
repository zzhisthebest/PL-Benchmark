Require Import Coq.Program.Equality.

Require Import Program.Tactics.

Require Import Metalib.Metatheory.

Require Import List.

Require Import uni.notations.

Require Import uni.algo_worklist.def_extra.

Open Scope aworklist_scope.

Open Scope dworklist_scope.
Require Import Lia.


(* ---- local closedness predicate, equivalent to lc_typ ---- *)
Fixpoint lcn (k:nat) (A:typ) : Prop :=
  match A with
  | typ_unit | typ_top | typ_bot | typ_var_f _ => True
  | typ_var_b n => n < k
  | typ_arrow A1 A2 | typ_union A1 A2 | typ_intersection A1 A2 => lcn k A1 /\ lcn k A2
  | typ_all A => lcn (S k) A
  end.

Lemma lcn_open_rec : forall A k Y, lcn k (open_typ_wrt_typ_rec k (typ_var_f Y) A) <-> lcn (S k) A.
Proof.
  induction A; intros k Y; simpl; try tauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; lia.
  - rewrite IHA1, IHA2. tauto.
  - specialize (IHA (S k) Y). simpl in IHA. exact IHA.
  - rewrite IHA1, IHA2. tauto.
  - rewrite IHA1, IHA2. tauto.
Qed.

(* declarative environment of a worklist; etvars are skipped *)
Fixpoint awl_to_denv (Γ : aworklist) : denv :=
  match Γ with
  | aworklist_empty => nil
  | aworklist_cons_work Γ' _ => awl_to_denv Γ'
  | aworklist_cons_var Γ' x b =>
      match b with
      | abind_tvar_empty => x ~ dbind_tvar_empty ++ awl_to_denv Γ'
      | abind_stvar_empty => x ~ dbind_stvar_empty ++ awl_to_denv Γ'
      | abind_etvar_empty => awl_to_denv Γ'
      | abind_var_typ A => x ~ dbind_typ A ++ awl_to_denv Γ'
      end
  end.

(* semantics of continuations *)
Fixpoint sem_conts (Ψ:denv) (cs:conts) (A:typ) {struct cs} : Prop :=
  match cs with
  | conts_infabs cd => exists B C, d_infabs Ψ A B C /\ sem_contd Ψ cd B C
  | conts_inftapp B cs' => exists C, d_inftapp Ψ A B C /\ sem_conts Ψ cs' C
  | conts_inftappunion A2 B cs' => exists C2, d_inftapp Ψ A2 B C2 /\ sem_conts Ψ cs' (typ_union A C2)
  | conts_unioninftapp C1 cs' => sem_conts Ψ cs' (typ_union C1 A)
  | conts_sub B => d_sub Ψ A B
  end
with sem_contd (Ψ:denv) (cd:contd) (B C:typ) {struct cd} : Prop :=
  match cd with
  | contd_infabsunion A2 cd' => exists B2 C2, d_infabs Ψ A2 B2 C2 /\ sem_contd Ψ cd' (typ_intersection B B2) (typ_union C C2)
  | contd_infapp e cs' => d_chk_inf Ψ e typingmode__chk B /\ sem_conts Ψ cs' C
  | contd_unioninfabs B1 C1 cd' => sem_contd Ψ cd' (typ_intersection B1 B) (typ_union C1 C)
  end.

Definition sem_work (Ψ:denv) (w:work) : Prop :=
  match w with
  | work_infer e cs => exists A, d_chk_inf Ψ e typingmode__inf A /\ sem_conts Ψ cs A
  | work_check e A => d_chk_inf Ψ e typingmode__chk A
  | work_infabs A cd => exists B C, d_infabs Ψ A B C /\ sem_contd Ψ cd B C
  | work_infabsunion B1 C1 A2 cd => exists B2 C2, d_infabs Ψ A2 B2 C2 /\ sem_contd Ψ cd (typ_intersection B1 B2) (typ_union C1 C2)
  | work_infapp A B e cs => d_chk_inf Ψ e typingmode__chk A /\ sem_conts Ψ cs B
  | work_inftapp A1 A2 cs => exists C, d_inftapp Ψ A1 A2 C /\ sem_conts Ψ cs C
  | work_sub A1 A2 => d_sub Ψ A1 A2
  | work_inftappunion A1 A2 B cs => exists C2, d_inftapp Ψ A2 B C2 /\ sem_conts Ψ cs (typ_union A1 C2)
  | work_unioninftapp A1 A2 cs => sem_conts Ψ cs (typ_union A1 A2)
  | work_unioninfabs A1 B1 A2 B2 cd => sem_contd Ψ cd (typ_intersection A1 A2) (typ_union B1 B2)
  | work_applys cs A => sem_conts Ψ cs A
  | work_applyd cd A B => sem_contd Ψ cd A B
  end.
Open Scope list_scope.
Local Notation Ψof := awl_to_denv.

Inductive d_wl_red : aworklist -> Prop :=
  | d_wl_red__empty : d_wl_red aworklist_empty
  | d_wl_red__gc_var : forall Γ X b, d_wl_red Γ -> d_wl_red (aworklist_cons_var Γ X b)
  | d_wl_red__sub_top : forall Γ B1,
      d_wf_env (Ψof Γ) -> d_wf_typ (Ψof Γ) B1 ->
      d_wl_red Γ -> d_wl_red (aworklist_cons_work Γ (work_sub B1 typ_top))
  | d_wl_red__sub_bot : forall Γ A,
      d_wf_env (Ψof Γ) -> d_wf_typ (Ψof Γ) A ->
      d_wl_red Γ -> d_wl_red (aworklist_cons_work Γ (work_sub typ_bot A))
  | d_wl_red__sub_unit : forall Γ,
      d_wf_env (Ψof Γ) ->
      d_wl_red Γ -> d_wl_red (aworklist_cons_work Γ (work_sub typ_unit typ_unit))
  | d_wl_red__sub_tvar : forall Γ X,
      d_wf_env (Ψof Γ) -> d_wf_typ (Ψof Γ) (typ_var_f X) ->
      d_wl_red Γ -> d_wl_red (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_var_f X)))
  | d_wl_red__subarrow : forall Γ B1 B2 A1 A2,
      d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2)))
  | d_wl_red__sub_alll : forall (L:vars) Γ B1 A1 T,
      d_wneq_all (Ψof Γ) A1 ->
      (forall X, X \notin L -> s_in X (open_typ_wrt_typ B1 (typ_var_f X))) ->
      d_mono_typ (Ψof Γ) T ->
      d_wl_red (aworklist_cons_work Γ (work_sub (open_typ_wrt_typ B1 T) A1)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub (typ_all B1) A1))
  | d_wl_red__sub_all : forall (L:vars) Γ B1 A1,
      (forall X, X \notin L -> s_in X (open_typ_wrt_typ B1 (typ_var_f X))) ->
      (forall X, X \notin L -> s_in X (open_typ_wrt_typ A1 (typ_var_f X))) ->
      (forall X, X \notin L -> d_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
                   (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X))))) ->
      d_wl_red (aworklist_cons_work Γ (work_sub (typ_all B1) (typ_all A1)))
  | d_wl_red__sub_intersection1 : forall Γ A1 B1 B2,
      d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub A1 B2)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub A1 (typ_intersection B1 B2)))
  | d_wl_red__sub_intersection2 : forall Γ B1 B2 A1,
      d_wf_typ (Ψof Γ) B2 ->
      d_wl_red (aworklist_cons_work Γ (work_sub B1 A1)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1))
  | d_wl_red__sub_intersection3 : forall Γ B1 B2 A1,
      d_wf_typ (Ψof Γ) B1 ->
      d_wl_red (aworklist_cons_work Γ (work_sub B2 A1)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1))
  | d_wl_red__sub_union1 : forall Γ B1 A1 A2,
      d_wf_typ (Ψof Γ) A2 ->
      d_wl_red (aworklist_cons_work Γ (work_sub B1 A1)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2)))
  | d_wl_red__sub_union2 : forall Γ B1 A1 A2,
      d_wf_typ (Ψof Γ) A1 ->
      d_wl_red (aworklist_cons_work Γ (work_sub B1 A2)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2)))
  | d_wl_red__sub_union3 : forall Γ B1 B2 A1,
      d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A1)) (work_sub B2 A1)) ->
      d_wl_red (aworklist_cons_work Γ (work_sub (typ_union B1 B2) A1))
  | d_wl_red__chk_sub : forall Γ e A1,
      d_wl_red (aworklist_cons_work Γ (work_infer e (conts_sub A1))) ->
      d_wl_red (aworklist_cons_work Γ (work_check e A1))
  | d_wl_red__chk_absarrow : forall (L:vars) Γ e A1 A2,
      d_wf_typ (Ψof Γ) A1 ->
      (forall x, x \notin L -> d_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1))
                   (work_check (open_exp_wrt_exp e (exp_var_f x)) A2))) ->
      d_wl_red (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2)))
  | d_wl_red__chk_abstop : forall (L:vars) Γ e,
      (forall x, x \notin L -> d_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot))
                   (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top))) ->
      d_wl_red (aworklist_cons_work Γ (work_check (exp_abs e) typ_top))
  | d_wl_red__chk_inter : forall Γ e A1 A2,
      d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2)) ->
      d_wl_red (aworklist_cons_work Γ (work_check e (typ_intersection A1 A2)))
  | d_wl_red__chk_union1 : forall Γ e A1 A2,
      d_wf_typ (Ψof Γ) A2 ->
      d_wl_red (aworklist_cons_work Γ (work_check e A1)) ->
      d_wl_red (aworklist_cons_work Γ (work_check e (typ_union A1 A2)))
  | d_wl_red__chk_union2 : forall Γ e A1 A2,
      d_wf_typ (Ψof Γ) A1 ->
      d_wl_red (aworklist_cons_work Γ (work_check e A2)) ->
      d_wl_red (aworklist_cons_work Γ (work_check e (typ_union A1 A2)))
  | d_wl_red__inf_var : forall Γ x cs A,
      d_wf_tenv (Ψof Γ) ->
      binds x (dbind_typ A) (Ψof Γ) ->
      d_wl_red (aworklist_cons_work Γ (work_applys cs A)) ->
      d_wl_red (aworklist_cons_work Γ (work_infer (exp_var_f x) cs))
  | d_wl_red__inf_anno : forall Γ e A cs,
      d_wf_typ (Ψof Γ) A ->
      d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs A)) (work_check e A)) ->
      d_wl_red (aworklist_cons_work Γ (work_infer (exp_anno e A) cs))
  | d_wl_red__inf_tabs : forall (L:vars) Γ e A cs,
      (forall X, X \notin L -> s_in X (open_typ_wrt_typ A (typ_var_f X))) ->
      (forall X, X \notin L -> d_wl_red (aworklist_cons_work
          (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
          (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))))) ->
      d_wl_red (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs))
  | d_wl_red__inf_abs_mono : forall (L:vars) Γ e cs T1 T2,
      d_mono_typ (Ψof Γ) (typ_arrow T1 T2) ->
      (forall x, x \notin L -> d_wl_red (aworklist_cons_work
          (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_arrow T1 T2))) x (abind_var_typ T1))
          (work_check (open_exp_wrt_exp e (exp_var_f x)) T2))) ->
      d_wl_red (aworklist_cons_work Γ (work_infer (exp_abs e) cs))
  | d_wl_red__inf_unit : forall Γ cs,
      d_wf_tenv (Ψof Γ) ->
      d_wl_red (aworklist_cons_work Γ (work_applys cs typ_unit)) ->
      d_wl_red (aworklist_cons_work Γ (work_infer exp_unit cs))
  | d_wl_red__inf_app : forall Γ e1 e2 cs,
      d_wl_red (aworklist_cons_work Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs)))) ->
      d_wl_red (aworklist_cons_work Γ (work_infer (exp_app e1 e2) cs))
  | d_wl_red__infapp : forall Γ A B e cs,
      d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e A)) ->
      d_wl_red (aworklist_cons_work Γ (work_infapp A B e cs))
  | d_wl_red__infabs_arr : forall Γ A B cd,
      d_wf_tenv (Ψof Γ) -> d_wf_typ (Ψof Γ) A -> d_wf_typ (Ψof Γ) B ->
      d_wl_red (aworklist_cons_work Γ (work_applyd cd A B)) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs (typ_arrow A B) cd))
  | d_wl_red__infabs_bot : forall Γ cd,
      d_wf_tenv (Ψof Γ) ->
      d_wl_red (aworklist_cons_work Γ (work_applyd cd typ_top typ_bot)) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs typ_bot cd))
  | d_wl_red__infabs_all : forall Γ A cd T,
      d_mono_typ (Ψof Γ) T -> d_wf_typ (Ψof Γ) (typ_all A) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs (open_typ_wrt_typ A T) cd)) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs (typ_all A) cd))
  | d_wl_red__infabs_inter1 : forall Γ A1 A2 cd,
      d_wf_typ (Ψof Γ) A2 ->
      d_wl_red (aworklist_cons_work Γ (work_infabs A1 cd)) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd))
  | d_wl_red__infabs_inter2 : forall Γ A1 A2 cd,
      d_wf_typ (Ψof Γ) A1 ->
      d_wl_red (aworklist_cons_work Γ (work_infabs A2 cd)) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd))
  | d_wl_red__infabs_union : forall Γ A1 A2 cd,
      d_wl_red (aworklist_cons_work Γ (work_infabs A1 (contd_infabsunion A2 cd))) ->
      d_wl_red (aworklist_cons_work Γ (work_infabs (typ_union A1 A2) cd))
  | d_wl_red__infabsunion : forall Γ B1 C1 A2 cd,
      d_wl_red (aworklist_cons_work Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd))) ->
      d_wl_red (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd))
  | d_wl_red__unioninfabs : forall Γ B2 C2 B1 C1 cd,
      d_wl_red (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2))) ->
      d_wl_red (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd))
  | d_wl_red__inf_tapp : forall Γ e B cs,
      d_wf_typ (Ψof Γ) B ->
      d_wl_red (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs))) ->
      d_wl_red (aworklist_cons_work Γ (work_infer (exp_tapp e B) cs))
  | d_wl_red__inftapp_all : forall Γ A B cs,
      d_wf_tenv (Ψof Γ) -> d_wf_typ (Ψof Γ) (typ_all A) -> d_wf_typ (Ψof Γ) B ->
      d_wl_red (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B))) ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp (typ_all A) B cs))
  | d_wl_red__inftapp_bot : forall Γ B cs,
      d_wf_tenv (Ψof Γ) -> d_wf_typ (Ψof Γ) B ->
      d_wl_red (aworklist_cons_work Γ (work_applys cs typ_bot)) ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp typ_bot B cs))
  | d_wl_red__inftapp_inter1 : forall Γ A1 A2 B cs,
      d_wf_typ (Ψof Γ) A2 ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp A1 B cs)) ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs))
  | d_wl_red__inftapp_inter2 : forall Γ A1 A2 B cs,
      d_wf_typ (Ψof Γ) A1 ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp A2 B cs)) ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs))
  | d_wl_red__inftapp_union : forall Γ A1 A2 B cs,
      d_wl_red (aworklist_cons_work Γ (work_inftapp A1 B (conts_inftappunion A2 B cs))) ->
      d_wl_red (aworklist_cons_work Γ (work_inftapp (typ_union A1 A2) B cs))
  | d_wl_red__inftappunion : forall Γ C1 A2 B cs,
      d_wl_red (aworklist_cons_work Γ (work_inftapp A2 B (conts_unioninftapp C1 cs))) ->
      d_wl_red (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs))
  | d_wl_red__unioninftapp : forall Γ C2 C1 cs,
      d_wl_red (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2))) ->
      d_wl_red (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs))
  | d_wl_red__applys : forall Γ w A cs,
      apply_conts cs A w ->
      d_wl_red (aworklist_cons_work Γ w) ->
      d_wl_red (aworklist_cons_work Γ (work_applys cs A))
  | d_wl_red__applyd : forall Γ w A B cd,
      apply_contd cd A B w ->
      d_wl_red (aworklist_cons_work Γ w) ->
      d_wl_red (aworklist_cons_work Γ (work_applyd cd A B)).
Open Scope list_scope.

Definition subst_ty := list (atom * typ).

Fixpoint lk (Y:atom) (θ:subst_ty) : option typ :=
  match θ with
  | nil => None
  | (X,T) :: θ' => if eq_var Y X then Some T else lk Y θ'
  end.

Fixpoint apply (θ:subst_ty) (A:typ) : typ :=
  match A with
  | typ_unit => typ_unit
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_var_b n => typ_var_b n
  | typ_var_f Y => match lk Y θ with Some T => T | None => typ_var_f Y end
  | typ_arrow A1 A2 => typ_arrow (apply θ A1) (apply θ A2)
  | typ_all A1 => typ_all (apply θ A1)
  | typ_union A1 A2 => typ_union (apply θ A1) (apply θ A2)
  | typ_intersection A1 A2 => typ_intersection (apply θ A1) (apply θ A2)
  end.

(* expressions never contain existential variables (invariant exp_noetv), so substitution leaves them alone *)
Definition apply_exp (θ:subst_ty) (e:exp) : exp := e.
Fixpoint ap_conts (θ:subst_ty) (cs:conts) : conts :=
  match cs with
  | conts_infabs cd => conts_infabs (ap_contd θ cd)
  | conts_inftapp A cs' => conts_inftapp (apply θ A) (ap_conts θ cs')
  | conts_inftappunion A1 A2 cs' => conts_inftappunion (apply θ A1) (apply θ A2) (ap_conts θ cs')
  | conts_unioninftapp A2 cs' => conts_unioninftapp (apply θ A2) (ap_conts θ cs')
  | conts_sub A => conts_sub (apply θ A)
  end
with ap_contd (θ:subst_ty) (cd:contd) : contd :=
  match cd with
  | contd_infabsunion A cd' => contd_infabsunion (apply θ A) (ap_contd θ cd')
  | contd_infapp e cs => contd_infapp (apply_exp θ e) (ap_conts θ cs)
  | contd_unioninfabs A B cd' => contd_unioninfabs (apply θ A) (apply θ B) (ap_contd θ cd')
  end.

Definition apply_work (θ:subst_ty) (w:work) : work :=
  match w with
  | work_infer e cs => work_infer (apply_exp θ e) (ap_conts θ cs)
  | work_check e A => work_check (apply_exp θ e) (apply θ A)
  | work_infabs A cd => work_infabs (apply θ A) (ap_contd θ cd)
  | work_infabsunion A1 B1 A2 cd => work_infabsunion (apply θ A1) (apply θ B1) (apply θ A2) (ap_contd θ cd)
  | work_infapp A B e cs => work_infapp (apply θ A) (apply θ B) (apply_exp θ e) (ap_conts θ cs)
  | work_inftapp A1 A2 cs => work_inftapp (apply θ A1) (apply θ A2) (ap_conts θ cs)
  | work_sub A1 A2 => work_sub (apply θ A1) (apply θ A2)
  | work_inftappunion A1 A2 B cs => work_inftappunion (apply θ A1) (apply θ A2) (apply θ B) (ap_conts θ cs)
  | work_unioninftapp A1 A2 cs => work_unioninftapp (apply θ A1) (apply θ A2) (ap_conts θ cs)
  | work_unioninfabs A1 B1 A2 B2 cd => work_unioninfabs (apply θ A1) (apply θ B1) (apply θ A2) (apply θ B2) (ap_contd θ cd)
  | work_applys cs A => work_applys (ap_conts θ cs) (apply θ A)
  | work_applyd cd A B => work_applyd (ap_contd θ cd) (apply θ A) (apply θ B)
  end.

(* transfer: apply θ everywhere and drop existential variables *)
Fixpoint tr (θ:subst_ty) (Γ:aworklist) : aworklist :=
  match Γ with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_work Γ' w => aworklist_cons_work (tr θ Γ') (apply_work θ w)
  | aworklist_cons_var Γ' X b =>
      match b with
      | abind_etvar_empty => tr θ Γ'
      | abind_var_typ A => aworklist_cons_var (tr θ Γ') X (abind_var_typ (apply θ A))
      | _ => aworklist_cons_var (tr θ Γ') X b
      end
  end.

(* θ solves every existential variable with a monotype in scope *)
Fixpoint θ_ok (θ:subst_ty) (Γ:aworklist) : Prop :=
  match Γ with
  | aworklist_empty => True
  | aworklist_cons_work Γ' _ => θ_ok θ Γ'
  | aworklist_cons_var Γ' X b =>
      θ_ok θ Γ' /\
      match b with
      | abind_etvar_empty => exists T, lk X θ = Some T /\ d_mono_typ (awl_to_denv (tr θ Γ')) T
      | _ => lk X θ = None
      end
  end.
Open Scope aworklist_scope.
Open Scope list_scope.

Fixpoint sem_awl (Ω : aworklist) : Prop :=
  match Ω with
  | aworklist_empty => True
  | aworklist_cons_work Ω' w => sem_work (awl_to_denv Ω') w /\ sem_awl Ω'
  | aworklist_cons_var Ω' _ _ => sem_awl Ω'
  end.

Lemma apply_conts_sem : forall Ψ cs A w,
  uni.def_extra.apply_conts cs A w -> sem_work Ψ w -> sem_conts Ψ cs A.
Proof.
  intros Ψ cs A w H. destruct H; simpl; auto.
Qed.

Lemma apply_contd_sem : forall Ψ cd A B w,
  uni.def_extra.apply_contd cd A B w -> sem_work Ψ w -> sem_contd Ψ cd A B.
Proof.
  intros Ψ cd A B w H. destruct H; simpl; auto.
Qed.

Ltac fresh_of L :=
  let X := fresh "X" in let HX := fresh "HX" in
  destruct (atom_fresh L) as [X HX].

Lemma d_wl_red_sem : forall Ω, d_wl_red Ω -> sem_awl Ω.
Proof.
  intros Ω H. induction H; simpl in *; auto.
  all: try (destruct IHd_wl_red as [IH1 IH2]).
  all: try (destruct IH2 as [IH2 IH3]).
  all: try (split; [ econstructor; eauto | auto ]; fail).
  all: try (split; [ | auto ]; fail).
  - (* sub_all *)
    fresh_of L. destruct (H2 X HX) as [_ ?].
    split; [ | auto ].
    eapply d_sub__all with (L:=L); [ exact H | exact H0 | intros Y HY; exact (proj1 (H2 Y HY)) ].
  - (* chk_sub *)
    destruct IH1 as [B [? ?]]. split; [ eapply d_chk_inf__chk_sub; eauto | auto ].
  - (* chk_absarrow *)
    fresh_of L. 
    match goal with H : forall X, X `notin` L -> _ /\ _ |- _ => rename H into HH end.
    destruct (HH X HX) as [_ ?]. split; [ | auto ].
    eapply d_chk_inf__chk_abs with (L:=L); [ auto | intros y Hy; exact (proj1 (HH y Hy)) ].
  - (* chk_abstop *)
    fresh_of L.
    match goal with H : forall X, X `notin` L -> _ /\ _ |- _ => rename H into HH end.
    destruct (HH X HX) as [_ ?]. split; [ | auto ].
    eapply d_chk_inf__chk_abstop with (L:=L); intros y Hy; exact (proj1 (HH y Hy)).
  - (* inf_var *)
    split; [ | auto ]. exists A. split; [ constructor; auto | auto ].
  - (* inf_anno *)
    split; [ | auto ]. exists A. split; [ constructor; auto | auto ].
  - (* inf_tabs *)
    fresh_of L.
    match goal with H : forall X, X `notin` L -> _ /\ _ |- _ => rename H into HH end.
    destruct (HH X HX) as [_ [? ?]]. split; [ | auto ].
    exists (typ_all A). split; [ | auto ].
    eapply d_chk_inf__inf_tabs with (L:=L); [ auto | intros y Hy; exact (proj1 (HH y Hy)) ].
  - (* inf_abs_mono *)
    fresh_of L.
    match goal with H : forall X, X `notin` L -> _ /\ _ |- _ => rename H into HH end.
    destruct (HH X HX) as [_ [? ?]]. split; [ | auto ].
    exists (typ_arrow T1 T2). split; [ | auto ].
    eapply d_chk_inf__inf_abs_mono with (L:=L); [ auto | intros y Hy; exact (proj1 (HH y Hy)) ].
  - (* inf_unit *)
    split; [ | auto ]. exists typ_unit. split; [ constructor; auto | auto ].
  - (* inf_app *)
    destruct IH1 as [A0 [? [B0 [C0 [? [? ?]]]]]].
    split; [ | auto ]. exists C0. split; [ econstructor; eauto | auto ].
  - (* infabs_arr *)
    split; [ | auto ]. exists A, B. split; [ constructor; auto | auto ].
  - split; [ | auto ]. exists typ_top, typ_bot. split; [ constructor; auto | auto ].
  - destruct IH1 as [B0 [C0 [? ?]]]. split; [ | auto ]. exists B0, C0. split; [ econstructor; eauto | auto ].
  - destruct IH1 as [B0 [C0 [? ?]]]. split; [ | auto ]. exists B0, C0. split; [ eapply d_infabs__intersection1; eauto | auto ].
  - destruct IH1 as [B0 [C0 [? ?]]]. split; [ | auto ]. exists B0, C0. split; [ eapply d_infabs__intersection2; eauto | auto ].
  - destruct IH1 as [B0 [C0 [? [B2 [C2 [? ?]]]]]]. split; [ | auto ].
    exists (typ_intersection B0 B2), (typ_union C0 C2). split; [ econstructor; eauto | auto ].
  - (* inf_tapp *)
    destruct IH1 as [A0 [? [C0 [? ?]]]]. split; [ | auto ]. exists C0. split; [ econstructor; eauto | auto ].
  - split; [ | auto ]. exists (open_typ_wrt_typ A B). split; [ constructor; auto | auto ].
  - split; [ | auto ]. exists typ_bot. split; [ constructor; auto | auto ].
  - destruct IH1 as [C0 [? ?]]. split; [ | auto ]. exists C0. split; [ eapply d_inftapp__intersection1; eauto | auto ].
  - destruct IH1 as [C0 [? ?]]. split; [ | auto ]. exists C0. split; [ eapply d_inftapp__intersection2; eauto | auto ].
  - destruct IH1 as [C1 [? [C2 [? ?]]]]. split; [ | auto ].
    exists (typ_union C1 C2). split; [ econstructor; eauto | auto ].
  - (* applys *)
    split; [ | auto ]. eapply apply_conts_sem; eauto.
  - split; [ | auto ]. eapply apply_contd_sem; eauto.
Qed.

Lemma d_wl_red_sound_chk : forall e A,
  d_wl_red (work_check e A ⫤ᵃ aworklist_empty) -> nil ⊢ e ⇐ A.
Proof.
  intros e A H. apply d_wl_red_sem in H. simpl in H. tauto.
Qed.

Lemma d_wl_red_sound_inf : forall e,
  d_wl_red (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) -> exists A, nil ⊢ e ⇒ A.
Proof.
  intros e H. apply d_wl_red_sem in H. simpl in H.
  destruct H as [[A [? _]] _]. eauto.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ================= LN helpers (via lcn) ================= *)

Lemma W2_lcn_mono : forall A k j, k <= j -> lcn k A -> lcn j A.
Proof.
  induction A; simpl; intros k j Hkj H; try tauto; try lia.
  - destruct H; split; eauto.
  - eapply IHA; [|exact H]; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma W2_open_closed : forall A k j C, lcn j A -> j <= k -> open_typ_wrt_typ_rec k C A = A.
Proof.
  induction A; simpl; intros k j C H Hjk; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - erewrite IHA; eauto; lia.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - destruct H; erewrite IHA1, IHA2; eauto.
Qed.

Lemma W2_subst_lcn : forall A X B k, lcn k A -> lcn 0 B -> lcn k (subst_typ_in_typ B X A).
Proof.
  induction A; simpl; intros XX B k H HB; try tauto.
  - destruct (eq_var X XX); simpl; auto. eapply W2_lcn_mono; [|exact HB]. lia.
  - destruct H; split; eauto.
  - eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma W2_subst_open_var : forall A X Y B k, Y <> X -> lcn 0 B ->
  subst_typ_in_typ B X (open_typ_wrt_typ_rec k (typ_var_f Y) A)
  = open_typ_wrt_typ_rec k (typ_var_f Y) (subst_typ_in_typ B X A).
Proof.
  induction A; simpl; intros XX Y B k HY HB; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    destruct (eq_var Y XX); [congruence|reflexivity].
  - destruct (eq_var X XX); simpl.
    + symmetry. eapply W2_open_closed; [exact HB|lia].
    + reflexivity.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
Qed.

Lemma subst_intro : forall A X B k, X `notin` ftvar_in_typ A ->
  open_typ_wrt_typ_rec k B A = subst_typ_in_typ B X (open_typ_wrt_typ_rec k (typ_var_f X) A).
Proof.
  induction A; simpl; intros XX B k HX; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    match goal with |- context [if ?c then _ else _] => destruct c end; [reflexivity|congruence].
  - destruct (eq_var X XX); [subst; fsetdec|reflexivity].
  - rewrite <- IHA1, <- IHA2; auto.
  - rewrite <- IHA; auto.
  - rewrite <- IHA1, <- IHA2; auto.
  - rewrite <- IHA1, <- IHA2; auto.
Qed.

Fixpoint tsize (A:typ) : nat :=
  match A with
  | typ_arrow A1 A2 | typ_union A1 A2 | typ_intersection A1 A2 => S (tsize A1 + tsize A2)
  | typ_all A1 => S (tsize A1)
  | _ => 1
  end.

Lemma tsize_open : forall A k Y, tsize (open_typ_wrt_typ_rec k (typ_var_f Y) A) = tsize A.
Proof.
  induction A; simpl; intros; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
  - rewrite IHA; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
Qed.

Lemma lcn_lc_n : forall n A, tsize A <= n -> lcn 0 A -> lc_typ A.
Proof.
  induction n; intros A Hs Hl; destruct A; simpl in Hs, Hl; try lia;
    try (constructor; fail).
  - destruct Hl; constructor; apply IHn; auto; lia.
  - constructor. intros X. apply IHn.
    + unfold open_typ_wrt_typ. rewrite tsize_open. lia.
    + unfold open_typ_wrt_typ. apply lcn_open_rec. auto.
  - destruct Hl; constructor; apply IHn; auto; lia.
  - destruct Hl; constructor; apply IHn; auto; lia.
Qed.

Lemma lcn_lc : forall A, lcn 0 A -> lc_typ A.
Proof. intros. eapply lcn_lc_n; eauto. Qed.

Lemma lc_lcn : forall A, lc_typ A -> lcn 0 A.
Proof.
  induction 1; simpl; try tauto.
  apply (proj1 (lcn_open_rec A 0 (fresh nil))). apply H0.
Qed.

(* ================= wf helpers ================= *)

Lemma wf_lcn : forall Ψ A, d_wf_typ Ψ A -> lcn 0 A.
Proof.
  induction 1; simpl; try tauto.
  destruct (atom_fresh L) as [X HX].
  apply (proj1 (lcn_open_rec A 0 X)). apply H1; auto.
Qed.

Lemma wf_weaken : forall Ψ A, d_wf_typ Ψ A ->
  forall Ψ', (forall x b, binds x b Ψ -> binds x b Ψ') -> d_wf_typ Ψ' A.
Proof.
  induction 1; intros Ψ' Hinc; eauto using d_wf_typ.
  eapply d_wf_typ__all with (L := L); auto.
  intros X HX. apply H1; auto.
  intros y b Hb. apply binds_cons_iff in Hb. apply binds_cons_iff.
  destruct Hb as [Hb|Hb]; [left; auto|right; auto].
Qed.

Lemma W2_s_in_subst : forall Y D, s_in Y D -> forall X B, lcn 0 B -> Y <> X ->
  s_in Y (subst_typ_in_typ B X D).
Proof.
  induction 1; intros XX B HB HY; simpl.
  - destruct (eq_var X XX); [congruence|constructor].
  - constructor; auto. apply lcn_lc. apply W2_subst_lcn; auto. apply lc_lcn; auto.
  - apply s_in__arrow2; auto. apply lcn_lc. apply W2_subst_lcn; auto. apply lc_lcn; auto.
  - apply s_in__all with (L := L \u singleton XX). intros Y0 HY0.
    unfold open_typ_wrt_typ; rewrite <- W2_subst_open_var; auto.
    apply H0; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma wf_subst : forall Ψ' D, d_wf_typ Ψ' D ->
  forall Ψ2 X Ψ B, Ψ' = Ψ2 ++ (X ~ dbind_tvar_empty) ++ Ψ ->
  X `notin` dom Ψ2 -> X `notin` dom Ψ -> d_wf_typ Ψ B ->
  d_wf_typ (Ψ2 ++ Ψ) (subst_typ_in_typ B X D).
Proof.
  induction 1; intros Ψ2 XX Ψ0 B Heq Hn2 Hn0 HB; subst; simpl; eauto using d_wf_typ.
  - destruct (eq_var X XX).
    + subst. eapply wf_weaken; [exact HB|]. intros. apply binds_app_iff. right. auto.
    + constructor. apply binds_app_iff in H. apply binds_app_iff.
      destruct H as [H|H]; [left; auto|right].
      apply binds_cons_iff in H. destruct H as [[? ?]|H]; [congruence|auto].
  - destruct (eq_var X XX).
    + subst. exfalso. apply binds_app_iff in H. destruct H as [H|H].
      * apply binds_In in H. fsetdec.
      * apply binds_cons_iff in H. destruct H as [[? ?]|H]; [discriminate|].
        apply binds_In in H. fsetdec.
    + apply d_wf_typ__stvar. apply binds_app_iff in H. apply binds_app_iff.
      destruct H as [H|H]; [left; auto|right].
      apply binds_cons_iff in H. destruct H as [[? ?]|H]; [congruence|auto].
  - apply d_wf_typ__all with (L := L \u singleton XX).
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- W2_subst_open_var; try fsetdec.
      * apply W2_s_in_subst; try fsetdec.
        -- apply H; fsetdec.
        -- eapply wf_lcn; eauto.
      * eapply wf_lcn; eauto.
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- W2_subst_open_var; try fsetdec.
      * apply (H1 Y ltac:(fsetdec) (Y ~ dbind_tvar_empty ++ Ψ2) XX Ψ0 B); try reflexivity.
        all: simpl; try fsetdec; auto.
      * eapply wf_lcn; eauto.
Qed.

Lemma wf_open : forall Ψ A T, d_wf_typ Ψ (typ_all A) -> d_wf_typ Ψ T ->
  d_wf_typ Ψ (open_typ_wrt_typ A T).
Proof.
  intros Ψ A T H HT. inversion H; subst.
  destruct (atom_fresh (L \u ftvar_in_typ A \u dom Ψ)) as [X HX].
  assert (Hw := wf_subst _ _ (H3 X ltac:(fsetdec)) nil X Ψ T eq_refl ltac:(simpl; fsetdec) ltac:(fsetdec) HT).
  simpl in Hw. unfold open_typ_wrt_typ.
  rewrite (subst_intro A X T 0) by fsetdec. auto.
Qed.

Lemma mono_wf : forall Ψ T, d_mono_typ Ψ T -> d_wf_typ Ψ T.
Proof. induction 1; eauto using d_wf_typ. Qed.

Lemma wf_tenv_binds : forall Ψ, d_wf_tenv Ψ -> forall x A, binds x (dbind_typ A) Ψ -> d_wf_typ Ψ A.
Proof.
  induction 1; intros x0 A0 Hb.
  - inversion Hb.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb]; [discriminate|].
    eapply wf_weaken; [eapply IHd_wf_tenv; eauto|].
    intros. apply binds_cons_iff; right; auto.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
    + inversion H3; subst. eapply wf_weaken; [exact H0|].
      intros. apply binds_cons_iff; right; auto.
    + eapply wf_weaken; [eapply IHd_wf_tenv; eauto|].
      intros. apply binds_cons_iff; right; auto.
Qed.

Lemma wf_infabs : forall Ψ A B C, d_infabs Ψ A B C -> d_wf_typ Ψ A ->
  d_wf_typ Ψ B /\ d_wf_typ Ψ C.
Proof.
  induction 1; intros Hw; try (inversion Hw; subst; fail).
  - split; constructor.
  - split; auto.
  - apply IHd_infabs. apply wf_open; auto. apply mono_wf; auto.
  - inversion Hw; subst. auto.
  - inversion Hw; subst. auto.
  - inversion Hw; subst. destruct (IHd_infabs1 H4), (IHd_infabs2 H5).
    split; constructor; auto.
Qed.

Lemma wf_inftapp : forall Ψ A B C, d_inftapp Ψ A B C -> d_wf_typ Ψ A -> d_wf_typ Ψ B ->
  d_wf_typ Ψ C.
Proof.
  induction 1; intros Hw Hb; try (inversion Hw; subst; fail).
  - constructor.
  - apply wf_open; auto.
  - inversion Hw; subst. auto.
  - inversion Hw; subst. auto.
  - inversion Hw; subst. constructor; auto.
Qed.

Lemma wf_typing_inf : forall Ψ e m A, d_chk_inf Ψ e m A ->
  match m with typingmode__inf => d_wf_exp Ψ e -> d_wf_typ Ψ A | typingmode__chk => True end.
Proof.
  induction 1; simpl; try exact I; intros Hw.
  - eapply wf_tenv_binds; eauto.
  - inversion Hw; subst. auto.
  - constructor.
  - inversion Hw; subst. apply IHd_chk_inf1 in H5.
    destruct (wf_infabs _ _ _ _ H0 H5) as [_ ?]; auto.
  - apply mono_wf. auto.
  - inversion Hw; subst.
    apply d_wf_typ__all with (L := L0); auto.
    intros X HX. match goal with Hx : forall X, X `notin` L0 -> d_wf_exp _ _ |- _ => specialize (Hx X HX); inversion Hx; subst; auto end.
  - inversion Hw; subst. apply IHd_chk_inf in H6.
    eapply wf_inftapp; eauto.
Qed.

(* ================= push lemmas ================= *)

Lemma push_sub : forall Ψ A B, d_sub Ψ A B -> forall Ω, Ψ = awl_to_denv Ω ->
  d_wl_red Ω -> d_wl_red (work_sub A B ⫤ᵃ Ω).
Proof.
  induction 1; intros Ω EQ HΩ; subst.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply d_wl_red__subarrow.
    apply IHd_sub2; [reflexivity|].
    apply IHd_sub1; [reflexivity|]; auto.
  - apply d_wl_red__sub_all with (L := L); auto.
    intros X HX. apply (H2 X HX (X ~ᵃ ■ ;ᵃ Ω)); [reflexivity|].
    constructor; auto.
  - apply d_wl_red__sub_alll with (L := L) (T := T); auto.
  - apply d_wl_red__sub_intersection1.
    apply IHd_sub2; [reflexivity|].
    apply IHd_sub1; [reflexivity|]; auto.
  - apply d_wl_red__sub_intersection2; auto.
  - apply d_wl_red__sub_intersection3; auto.
  - apply d_wl_red__sub_union1; auto.
  - apply d_wl_red__sub_union2; auto.
  - apply d_wl_red__sub_union3.
    apply IHd_sub2; [reflexivity|].
    apply IHd_sub1; [reflexivity|]; auto.
Qed.

Lemma push_infabs : forall Ψ A B C, d_infabs Ψ A B C -> forall Ω cd, Ψ = awl_to_denv Ω ->
  d_wl_red (work_applyd cd B C ⫤ᵃ Ω) -> d_wl_red (work_infabs A cd ⫤ᵃ Ω).
Proof.
  induction 1; intros Ω cd EQ HΩ; subst.
  - constructor; auto.
  - constructor; auto.
  - eapply d_wl_red__infabs_all; eauto.
  - apply d_wl_red__infabs_inter1; auto.
  - apply d_wl_red__infabs_inter2; auto.
  - apply d_wl_red__infabs_union.
    apply IHd_infabs1; auto.
    eapply d_wl_red__applyd; [constructor|].
    apply d_wl_red__infabsunion.
    apply IHd_infabs2; auto.
    eapply d_wl_red__applyd; [constructor|].
    apply d_wl_red__unioninfabs. auto.
Qed.

Lemma push_inftapp : forall Ψ A B C, d_inftapp Ψ A B C -> forall Ω cs, Ψ = awl_to_denv Ω ->
  d_wl_red (work_applys cs C ⫤ᵃ Ω) -> d_wl_red (work_inftapp A B cs ⫤ᵃ Ω).
Proof.
  induction 1; intros Ω cs EQ HΩ; subst.
  - constructor; auto.
  - constructor; auto.
  - apply d_wl_red__inftapp_inter1; auto.
  - apply d_wl_red__inftapp_inter2; auto.
  - apply d_wl_red__inftapp_union.
    apply IHd_inftapp1; auto.
    eapply d_wl_red__applys; [constructor|].
    apply d_wl_red__inftappunion.
    apply IHd_inftapp2; auto.
    eapply d_wl_red__applys; [constructor|].
    apply d_wl_red__unioninftapp. auto.
Qed.

Definition Ptyp (Ψ:denv) (e:exp) (m:typing_mode) (A:typ) : Prop :=
  forall Ω, Ψ = awl_to_denv Ω -> d_wl_red Ω ->
  match m with
  | typingmode__chk => d_wl_red (work_check e A ⫤ᵃ Ω)
  | typingmode__inf => forall cs, d_wl_red (work_applys cs A ⫤ᵃ Ω) ->
                                  d_wl_red (work_infer e cs ⫤ᵃ Ω)
  end.

Lemma push_typing : forall Ψ e m A, d_chk_inf Ψ e m A -> Ptyp Ψ e m A.
Proof.
  induction 1; unfold Ptyp in *; intros Ω EQ HΩ; subst; simpl in *.
  - intros cs Hcs. apply d_wl_red__inf_var with (A := A); auto.
  - intros cs Hcs. apply d_wl_red__inf_anno; [auto|].
    apply (IHd_chk_inf (work_applys cs A ⫤ᵃ Ω) eq_refl); auto.
  - intros cs Hcs. apply d_wl_red__inf_unit; auto.
  - intros cs Hcs. apply d_wl_red__inf_app.
    apply (IHd_chk_inf1 Ω eq_refl HΩ).
    eapply d_wl_red__applys; [constructor|].
    eapply push_infabs; eauto.
    eapply d_wl_red__applyd; [constructor|].
    apply d_wl_red__infapp.
    apply (IHd_chk_inf2 (work_applys cs C ⫤ᵃ Ω) eq_refl); auto.
  - intros cs Hcs. apply d_wl_red__inf_abs_mono with (L := L) (T1 := A) (T2 := B); [auto|].
    intros x Hx. apply (H1 x Hx (x ~ᵃ A ;ᵃ (work_applys cs (typ_arrow A B) ⫤ᵃ Ω))); auto.
    apply d_wl_red__gc_var; auto.
  - intros cs Hcs. apply d_wl_red__inf_tabs with (L := L); [auto|].
    intros X Hx. apply (H1 X Hx (X ~ᵃ □ ;ᵃ (work_applys cs (typ_all A) ⫤ᵃ Ω))); auto.
    apply d_wl_red__gc_var; auto.
  - intros cs Hcs. apply d_wl_red__inf_tapp; auto.
    apply (IHd_chk_inf Ω eq_refl HΩ).
    eapply d_wl_red__applys; [constructor|].
    eapply push_inftapp; eauto.
  - eapply d_wl_red__chk_abstop with (L := L).
    intros x Hx. apply (H0 x Hx (x ~ᵃ typ_bot ;ᵃ Ω)); auto.
    apply d_wl_red__gc_var; auto.
  - eapply d_wl_red__chk_absarrow with (L := L); auto.
    intros x Hx. apply (H1 x Hx (x ~ᵃ A1 ;ᵃ Ω)); auto.
    apply d_wl_red__gc_var; auto.
  - apply d_wl_red__chk_sub.
    apply (IHd_chk_inf Ω eq_refl HΩ).
    eapply d_wl_red__applys; [constructor|].
    eapply push_sub; eauto.
  - apply d_wl_red__chk_inter.
    apply IHd_chk_inf2; [reflexivity|].
    apply IHd_chk_inf1; auto.
  - apply d_wl_red__chk_union1; auto.
  - apply d_wl_red__chk_union2; auto.
Qed.

Lemma d_wl_red_complete_chk : forall e A,
  nil ᵉ⊢ᵈ e -> nil ᵗ⊢ᵈ A -> nil ⊢ e ⇐ A ->
  d_wl_red (work_check e A ⫤ᵃ aworklist_empty).
Proof.
  intros e A _ _ H. apply push_typing in H. apply (H aworklist_empty eq_refl).
  constructor.
Qed.

Lemma d_wl_red_complete_inf : forall e A,
  nil ᵉ⊢ᵈ e -> nil ⊢ e ⇒ A ->
  d_wl_red (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty).
Proof.
  intros e A Hw H. pose proof (wf_typing_inf _ _ _ _ H) as Hwf. simpl in Hwf.
  specialize (Hwf Hw).
  apply push_typing in H. apply (H aworklist_empty eq_refl).
  - constructor.
  - eapply d_wl_red__applys; [constructor|].
    constructor.
    + constructor. constructor.
    + auto.
    + constructor.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

Definition d2a_bind (b:dbind) : abind :=
  match b with
  | dbind_tvar_empty => abind_tvar_empty
  | dbind_stvar_empty => abind_stvar_empty
  | dbind_typ B => abind_var_typ B
  end.

Definition d2a_env (Ψ:denv) : aenv := map d2a_bind Ψ.

Lemma d2a_env_cons : forall x b Ψ, d2a_env (x ~ b ++ Ψ) = x ~ d2a_bind b ++ d2a_env Ψ.
Proof. reflexivity. Qed.

Lemma d_to_a_wf_typ_gen : forall Ψ A, d_wf_typ Ψ A -> a_wf_typ (d2a_env Ψ) A.
Proof.
  intros Ψ A H. induction H.
  - constructor.
  - constructor.
  - constructor.
  - apply a_wf_typ__tvar. apply (binds_map_2 _ _ d2a_bind) in H. exact H.
  - apply a_wf_typ__stvar. apply (binds_map_2 _ _ d2a_bind) in H. exact H.
  - constructor; auto.
  - eapply a_wf_typ__all with (L:=L); [exact H|]. intros X HX. apply H1; eauto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma d_to_a_wf_typ_nil : forall A, d_wf_typ nil A -> a_wf_typ nil A.
Proof. intros A H. exact (d_to_a_wf_typ_gen _ _ H). Qed.

Lemma d_to_a_wf_exp_gen : forall Ψ e, d_wf_exp Ψ e -> a_wf_exp (d2a_env Ψ) e.
Proof.
  intros Ψ e H. induction H.
  - constructor.
  - eapply a_wf_exp__var. apply (binds_map_2 _ _ d2a_bind) in H. exact H.
  - eapply a_wf_exp__abs.
    + apply d_to_a_wf_typ_gen; eauto.
    + intros x Hx. apply H1; eauto.
  - constructor; auto.
  - eapply a_wf_exp__tabs.
    + exact H.
    + intros X HX. apply H1; eauto.
  - constructor; auto using d_to_a_wf_typ_gen.
  - constructor; auto using d_to_a_wf_typ_gen.
Qed.

Lemma d_to_a_wf_exp_nil : forall e, d_wf_exp nil e -> a_wf_exp nil e.
Proof. intros e H. exact (d_to_a_wf_exp_gen _ _ H). Qed.

(* closed types *)
Lemma ftvar_open_rec_lower : forall A n B,
  ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec n B A).
Proof.
  induction A; intros m B; simpl; try fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - apply IHA.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
Qed.

Lemma a_wf_typ_ftvar : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] dom Σ.
Proof.
  intros Σ A H. induction H; simpl.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - pick fresh X for (L \u ftvar_in_typ A).
    assert (HX : X \notin L) by auto.
    specialize (H1 X HX).
    pose proof (ftvar_open_rec_lower A 0 (typ_var_f X)) as Hl. unfold open_typ_wrt_typ in H1.
    intros y Hy0. pose proof Hy0 as Hy. apply Hl in Hy. apply H1 in Hy.
    simpl in Hy. apply AtomSetImpl.add_3 in Hy.
    + exact Hy.
    + intro Heq. subst. apply Fr. auto.
  - fsetdec.
  - fsetdec.
Qed.

Lemma apply_no_ftvar : forall A θ,
  (forall Y, Y `in` ftvar_in_typ A -> lk Y θ = None) -> apply θ A = A.
Proof.
  induction A; intros θ H; simpl in *; auto.
  - rewrite H; [reflexivity | fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma closed_apply_typ : forall A θ, a_wf_typ nil A -> apply θ A = A.
Proof.
  intros A θ H. apply apply_no_ftvar. intros Y HY.
  apply a_wf_typ_ftvar in H. apply H in HY. simpl in HY. fsetdec.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

Definition lc_subst (θ:subst_ty) : Prop := forall X T, lk X θ = Some T -> lcn 0 T.

Fixpoint no_stvar (Σ:aenv) : Prop :=
  match Σ with
  | nil => True
  | (_, abind_stvar_empty) :: Σ' => False
  | _ :: Σ' => no_stvar Σ'
  end.

Fixpoint ftvar_in_exp (e:exp) : atoms :=
  match e with
  | exp_unit | exp_var_b _ | exp_var_f _ => {}
  | exp_abs e1 | exp_tabs e1 => ftvar_in_exp e1
  | exp_app e1 e2 => ftvar_in_exp e1 \u ftvar_in_exp e2
  | exp_tapp e1 A | exp_anno e1 A => ftvar_in_exp e1 \u ftvar_in_typ A
  end.

(* well-formed expression whose annotations never mention an existential variable *)
Definition wf_exp (Σ:aenv) (e:exp) : Prop :=
  a_wf_exp Σ e /\ forall X, binds X abind_etvar_empty Σ -> X \notin ftvar_in_exp e.

Fixpoint wf_conts (Σ:aenv) (cs:conts) : Prop :=
  match cs with
  | conts_infabs cd => wf_contd Σ cd
  | conts_inftapp A cs' => a_wf_typ Σ A /\ wf_conts Σ cs'
  | conts_inftappunion A1 A2 cs' => a_wf_typ Σ A1 /\ a_wf_typ Σ A2 /\ wf_conts Σ cs'
  | conts_unioninftapp A2 cs' => a_wf_typ Σ A2 /\ wf_conts Σ cs'
  | conts_sub A => a_wf_typ Σ A
  end
with wf_contd (Σ:aenv) (cd:contd) : Prop :=
  match cd with
  | contd_infabsunion A cd' => a_wf_typ Σ A /\ wf_contd Σ cd'
  | contd_infapp e cs' => wf_exp Σ e /\ wf_conts Σ cs'
  | contd_unioninfabs A B cd' => a_wf_typ Σ A /\ a_wf_typ Σ B /\ wf_contd Σ cd'
  end.

Definition wf_work (Σ:aenv) (w:work) : Prop :=
  match w with
  | work_infer e cs => wf_exp Σ e /\ wf_conts Σ cs
  | work_check e A => wf_exp Σ e /\ a_wf_typ Σ A
  | work_infabs A cd => a_wf_typ Σ A /\ wf_contd Σ cd
  | work_infabsunion A1 B1 A2 cd => a_wf_typ Σ A1 /\ a_wf_typ Σ B1 /\ a_wf_typ Σ A2 /\ wf_contd Σ cd
  | work_infapp A B e cs => a_wf_typ Σ A /\ a_wf_typ Σ B /\ wf_exp Σ e /\ wf_conts Σ cs
  | work_inftapp A1 A2 cs => a_wf_typ Σ A1 /\ a_wf_typ Σ A2 /\ wf_conts Σ cs
  | work_sub A1 A2 => a_wf_typ Σ A1 /\ a_wf_typ Σ A2
  | work_inftappunion A1 A2 B cs => a_wf_typ Σ A1 /\ a_wf_typ Σ A2 /\ a_wf_typ Σ B /\ wf_conts Σ cs
  | work_unioninftapp A1 A2 cs => a_wf_typ Σ A1 /\ a_wf_typ Σ A2 /\ wf_conts Σ cs
  | work_unioninfabs A1 B1 A2 B2 cd => a_wf_typ Σ A1 /\ a_wf_typ Σ B1 /\ a_wf_typ Σ A2 /\ a_wf_typ Σ B2 /\ wf_contd Σ cd
  | work_applys cs A => wf_conts Σ cs /\ a_wf_typ Σ A
  | work_applyd cd A B => wf_contd Σ cd /\ a_wf_typ Σ A /\ a_wf_typ Σ B
  end.

Definition is_sub (w:work) : Prop := match w with work_sub _ _ => True | _ => False end.

(* invariant of algorithmic worklists *)
Fixpoint wf_awl (Γ:aworklist) : Prop :=
  match Γ with
  | aworklist_empty => True
  | aworklist_cons_var Γ' X b =>
      wf_awl Γ' /\ X \notin dom (awl_to_aenv Γ') /\
      match b with
      | abind_var_typ A => a_wf_typ (awl_to_aenv Γ') A /\ no_stvar (awl_to_aenv Γ')
      | abind_tvar_empty => no_stvar (awl_to_aenv Γ')
      | _ => True
      end
  | aworklist_cons_work Γ' w =>
      wf_awl Γ' /\ wf_work (awl_to_aenv Γ') w /\ (~ is_sub w -> no_stvar (awl_to_aenv Γ'))
  end.

Open Scope aworklist_scope.
Open Scope list_scope.

(* ================= LN helpers (via lcn) ================= *)

Lemma w4_lcn_mono : forall A k j, k <= j -> lcn k A -> lcn j A.
Proof.
  induction A; simpl; intros k j Hkj H; try tauto; try lia.
  - destruct H; split; eauto.
  - eapply IHA; [|exact H]; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma w4_open_closed : forall A k j C, lcn j A -> j <= k -> open_typ_wrt_typ_rec k C A = A.
Proof.
  induction A; simpl; intros k j C H Hjk; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - erewrite IHA; eauto; lia.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - destruct H; erewrite IHA1, IHA2; eauto.
Qed.

Fixpoint w4_tsize (A:typ) : nat :=
  match A with
  | typ_arrow A1 A2 | typ_union A1 A2 | typ_intersection A1 A2 => S (w4_tsize A1 + w4_tsize A2)
  | typ_all A1 => S (w4_tsize A1)
  | _ => 1
  end.

Lemma w4_tsize_open : forall A k Y, w4_tsize (open_typ_wrt_typ_rec k (typ_var_f Y) A) = w4_tsize A.
Proof.
  induction A; simpl; intros; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
  - rewrite IHA; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
Qed.

Lemma w4_lcn_lc_n : forall n A, w4_tsize A <= n -> lcn 0 A -> lc_typ A.
Proof.
  induction n; intros A Hs Hl; destruct A; simpl in Hs, Hl; try lia;
    try (constructor; fail).
  - destruct Hl; constructor; apply IHn; auto; lia.
  - constructor. intros X. apply IHn.
    + unfold open_typ_wrt_typ. rewrite w4_tsize_open. lia.
    + unfold open_typ_wrt_typ. apply lcn_open_rec. auto.
  - destruct Hl; constructor; apply IHn; auto; lia.
  - destruct Hl; constructor; apply IHn; auto; lia.
Qed.

Fixpoint dθ (θ:subst_ty) : atoms :=
  match θ with
  | nil => {}
  | (X,_) :: θ' => {{X}} \u dθ θ'
  end.

Lemma dθ_notin : forall θ X, X `notin` dθ θ -> lk X θ = None.
Proof.
  induction θ as [|[Y T] θ IH]; simpl; intros X H; auto.
  destruct (eq_var X Y); [subst; fsetdec|]. apply IH. fsetdec.
Qed.

(* ================= Group A ================= *)
Lemma lc_typ_iff_lcn : forall A, lc_typ A <-> lcn 0 A.
Proof.
  intros A. split.
  - induction 1; simpl; try tauto.
    apply (proj1 (lcn_open_rec A 0 (fresh nil))). apply H0.
  - intros H. eapply w4_lcn_lc_n; eauto.
Qed.

Lemma d_mono_lcn : forall Ψ T, d_mono_typ Ψ T -> lcn 0 T.
Proof. induction 1; simpl; auto. Qed.

Lemma apply_lcn : forall θ A k, lc_subst θ -> lcn k A -> lcn k (apply θ A).
Proof.
  intros θ A. induction A; intros k Hθ; simpl; intros H; try tauto.
  - destruct (lk X θ) eqn:E; simpl; auto.
    eapply w4_lcn_mono; [|eapply Hθ; eauto]. lia.
  - destruct H; split; auto.
  - apply IHA; auto.
  - destruct H; split; auto.
  - destruct H; split; auto.
Qed.

Lemma w4_apply_open_rec : forall θ, lc_subst θ -> forall A k B,
  apply θ (open_typ_wrt_typ_rec k B A) = open_typ_wrt_typ_rec k (apply θ B) (apply θ A).
Proof.
  intros θ Hθ. induction A; intros k B; simpl; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - destruct (lk X θ) eqn:E; simpl.
    + symmetry. eapply w4_open_closed; [eapply Hθ; eauto|lia].
    + reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
  - rewrite IHA; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
  - rewrite IHA1, IHA2; reflexivity.
Qed.

Lemma apply_open : forall θ A B, lc_subst θ ->
  apply θ (open_typ_wrt_typ A B) = open_typ_wrt_typ (apply θ A) (apply θ B).
Proof. intros. unfold open_typ_wrt_typ. apply w4_apply_open_rec; auto. Qed.

Lemma apply_open_var : forall θ A X, lc_subst θ -> lk X θ = None ->
  apply θ (open_typ_wrt_typ A (typ_var_f X)) = open_typ_wrt_typ (apply θ A) (typ_var_f X).
Proof.
  intros. rewrite apply_open by auto. simpl. rewrite H0. reflexivity.
Qed.

Lemma apply_subst_eq : forall θ A B X, lk X θ = Some (apply θ A) ->
  apply θ (subst_typ_in_typ A X B) = apply θ B.
Proof.
  intros θ A B X H. induction B; simpl; try congruence.
  destruct (eq_var X0 X).
  - subst. simpl. rewrite H. reflexivity.
  - simpl. reflexivity.
Qed.

Lemma apply_s_in : forall θ Y A, lc_subst θ -> lk Y θ = None -> s_in Y A -> s_in Y (apply θ A).
Proof.
  intros θ Y A Hθ HY H. induction H; simpl.
  - rewrite HY. constructor.
  - constructor; auto. apply lc_typ_iff_lcn. apply apply_lcn; auto. apply lc_typ_iff_lcn; auto.
  - apply s_in__arrow2; auto. apply lc_typ_iff_lcn. apply apply_lcn; auto. apply lc_typ_iff_lcn; auto.
  - apply s_in__all with (L := L \u dθ θ).
    intros Y0 HY0. assert (lk Y0 θ = None) by (apply dθ_notin; fsetdec).
    rewrite <- apply_open_var by auto. apply H0; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

(* ================= Group B helpers ================= *)
Lemma w4_binds_head : forall {A:Type} (Y:atom) (c:A) X b (E:list (atom*A)),
  binds Y c (X ~ b ++ E) <-> (Y = X /\ c = b) \/ binds Y c E.
Proof. intros. apply binds_cons_iff. Qed.

Lemma w4_binds_tail : forall {A:Type} (Y:atom) (c:A) X b (E:list (atom*A)),
  binds Y c E -> binds Y c (X ~ b ++ E).
Proof. intros. apply w4_binds_head. auto. Qed.

Lemma w4_binds_hd : forall {A:Type} (X:atom) (b:A) (E:list (atom*A)), binds X b (X ~ b ++ E).
Proof. intros. apply w4_binds_head. auto. Qed.

Lemma w4_wf_weaken : forall Ψ A, d_wf_typ Ψ A ->
  forall Ψ', (forall x b, binds x b Ψ -> binds x b Ψ') -> d_wf_typ Ψ' A.
Proof.
  induction 1; intros Ψ' Hinc; eauto using d_wf_typ.
  eapply d_wf_typ__all with (L := L); auto.
  intros X HX. apply H1; auto.
  intros y b Hb. apply w4_binds_head in Hb. rewrite w4_binds_head.
  destruct Hb as [Hb|Hb]; [left; auto|right; auto].
Qed.

Lemma w4_mono_weaken : forall Ψ A, d_mono_typ Ψ A ->
  forall Ψ', (forall x b, binds x b Ψ -> binds x b Ψ') -> d_mono_typ Ψ' A.
Proof. induction 1; intros Ψ' Hinc; eauto using d_mono_typ. Qed.

Lemma w4_mono_wf : forall Ψ T, d_mono_typ Ψ T -> d_wf_typ Ψ T.
Proof. induction 1; eauto using d_wf_typ. Qed.

Lemma w4_mono_wneq : forall Ψ T, d_mono_typ Ψ T -> d_wneq_all Ψ T.
Proof.
  intros Ψ T H. pose proof (d_mono_lcn _ _ H) as Hl. induction H; simpl in Hl.
  - constructor.
  - constructor; auto.
  - constructor; apply lc_typ_iff_lcn; tauto.
Qed.

Lemma w4_a_wf_lcn : forall Σ A, a_wf_typ Σ A -> lcn 0 A.
Proof.
  induction 1; simpl; try tauto.
  destruct (atom_fresh L) as [X HX].
  apply (proj1 (lcn_open_rec A 0 X)). apply H1; auto.
Qed.

Lemma w4_ftvar_open : forall A k B XX, XX `in` ftvar_in_typ A -> XX `in` ftvar_in_typ (open_typ_wrt_typ_rec k B A).
Proof.
  induction A; simpl; intros k B XX H; try fsetdec.
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
  - eauto.
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
Qed.

Lemma w4_a_wf_ftvar : forall Σ A, a_wf_typ Σ A -> forall XX, XX `in` ftvar_in_typ A -> XX `in` dom Σ.
Proof.
  induction 1; simpl; intros XX HX; try fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - destruct (atom_fresh (L \u singleton XX)) as [Y HY].
    assert (Hin : XX `in` ftvar_in_typ (open_typ_wrt_typ A (typ_var_f Y))).
    { unfold open_typ_wrt_typ. apply w4_ftvar_open. auto. }
    specialize (H1 Y ltac:(fsetdec) XX Hin). simpl in H1. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - apply union_iff in HX. destruct HX; auto.
Qed.

Lemma w4_apply_agree_typ : forall θ1 θ2 A,
  (forall X, X `in` ftvar_in_typ A -> lk X θ1 = lk X θ2) -> apply θ1 A = apply θ2 A.
Proof.
  intros θ1 θ2. induction A; simpl; intros H; try reflexivity.
  - rewrite (H X); [reflexivity|fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma w4_agree_wf_typ : forall θ1 θ2 Σ A,
  (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> a_wf_typ Σ A -> apply θ1 A = apply θ2 A.
Proof.
  intros. apply w4_apply_agree_typ. intros X HX. apply H. eapply w4_a_wf_ftvar; eauto.
Qed.

Scheme conts_ind' := Induction for conts Sort Prop
  with contd_ind' := Induction for contd Sort Prop.
Combined Scheme conts_contd_ind from conts_ind', contd_ind'.

Lemma w4_agree_conts_contd : forall θ1 θ2,
  (forall cs, forall Σ, (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_conts Σ cs -> ap_conts θ1 cs = ap_conts θ2 cs) /\
  (forall cd, forall Σ, (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_contd Σ cd -> ap_contd θ1 cd = ap_contd θ2 cd).
Proof.
  intros θ1 θ2. apply conts_contd_ind; simpl.
  - intros cd IH Σ Hag Hw. erewrite IH; eauto.
  - intros A cs IH Σ Hag [Hw1 Hw2]. erewrite IH, w4_agree_wf_typ; eauto.
  - intros A1 A2 cs IH Σ Hag [Hw1 [Hw2 Hw3]]. erewrite IH, (w4_agree_wf_typ _ _ _ A1), (w4_agree_wf_typ _ _ _ A2); eauto.
  - intros A cs IH Σ Hag [Hw1 Hw2]. erewrite IH, w4_agree_wf_typ; eauto.
  - intros A Σ Hag Hw. erewrite w4_agree_wf_typ; eauto.
  - intros A cd IH Σ Hag [Hw1 Hw2]. erewrite IH, w4_agree_wf_typ; eauto.
  - intros e cs IH Σ Hag [Hw1 Hw2]. erewrite IH; eauto.
  - intros A B cd IH Σ Hag [Hw1 [Hw2 Hw3]]. erewrite IH, (w4_agree_wf_typ _ _ _ A), (w4_agree_wf_typ _ _ _ B); eauto.
Qed.

Lemma w4_agree_work : forall θ1 θ2 Σ w,
  (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_work Σ w -> apply_work θ1 w = apply_work θ2 w.
Proof.
  intros θ1 θ2 Σ w H Hw.
  destruct (w4_agree_conts_contd θ1 θ2) as [Hc Hd].
  destruct w; simpl in Hw |- *; unfold apply_exp;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat match goal with Ha : a_wf_typ Σ ?A |- _ => rewrite (w4_agree_wf_typ θ1 θ2 Σ A H Ha); clear Ha end;
    try erewrite Hc by eauto; try erewrite Hd by eauto; reflexivity.
Qed.

Lemma w4_wf_awl_uniq : forall Γ, wf_awl Γ -> uniq (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; intros H.
  - constructor.
  - destruct H as [H1 [H2 H3]]. apply uniq_push; auto.
  - destruct H as [H1 _]. auto.
Qed.

Lemma w4_dom_tr : forall θ Γ Z, Z `in` dom (awl_to_denv (tr θ Γ)) -> Z `in` dom (awl_to_aenv Γ).
Proof.
  intros θ.
  induction Γ; simpl; intros Z H.
  - fsetdec.
  - destruct ab; simpl in H |- *; try (apply IHΓ in H; fsetdec);
      (rewrite AtomSetFacts.add_iff in H; destruct H as [H|H]; [fsetdec | apply IHΓ in H; fsetdec]).
  - apply IHΓ in H. auto.
Qed.

(* ================= the "good" relation between algorithmic and declarative envs ================= *)
Definition good (θ:subst_ty) (Σ:aenv) (Ψ:denv) : Prop :=
  uniq Σ /\
  (forall X, binds X abind_tvar_empty Σ -> lk X θ = None /\ binds X dbind_tvar_empty Ψ) /\
  (forall X, binds X abind_stvar_empty Σ -> lk X θ = None /\ binds X dbind_stvar_empty Ψ) /\
  (forall X, binds X abind_etvar_empty Σ -> exists T, lk X θ = Some T /\ d_mono_typ Ψ T) /\
  (forall X, binds X dbind_tvar_empty Ψ -> binds X abind_tvar_empty Σ) /\
  (forall X, binds X dbind_stvar_empty Ψ -> binds X abind_stvar_empty Σ).

Ltac w4_bc :=
  repeat match goal with
  | H : binds _ _ (_ ~ _ ++ _) |- _ => rewrite w4_binds_head in H
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  end;
  try discriminate; subst.

Ltac w4_fwd H1 :=
  match goal with
  | H : binds ?Y _ _ |- _ /\ _ =>
      destruct (H1 _ H) as [? ?]; split; [assumption | apply w4_binds_tail; assumption]
  end.

Ltac w4_fwd_e H3 :=
  match goal with
  | H : binds ?Y _ _ |- exists T, _ =>
      destruct (H3 _ H) as (T & ? & ?); exists T; split;
      [assumption | eapply w4_mono_weaken; [eassumption | intros; apply w4_binds_tail; assumption]]
  end.

Lemma w4_good_tvar : forall θ Σ Ψ X, good θ Σ Ψ -> X `notin` dom Σ -> lk X θ = None ->
  good θ (X ~ abind_tvar_empty ++ Σ) (X ~ dbind_tvar_empty ++ Ψ).
Proof.
  intros θ Σ Ψ X (Hu & H1 & H2 & H3 & H4 & H5) Hn Hl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply uniq_push; auto.
  - intros Y HY. w4_bc; [split; [exact Hl|apply w4_binds_hd] | w4_fwd H1].
  - intros Y HY. w4_bc. w4_fwd H2.
  - intros Y HY. w4_bc. w4_fwd_e H3.
  - intros Y HY. w4_bc; [apply w4_binds_hd | apply w4_binds_tail; auto].
  - intros Y HY. w4_bc. apply w4_binds_tail; auto.
Qed.

Lemma w4_good_stvar : forall θ Σ Ψ X, good θ Σ Ψ -> X `notin` dom Σ -> lk X θ = None ->
  good θ (X ~ abind_stvar_empty ++ Σ) (X ~ dbind_stvar_empty ++ Ψ).
Proof.
  intros θ Σ Ψ X (Hu & H1 & H2 & H3 & H4 & H5) Hn Hl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply uniq_push; auto.
  - intros Y HY. w4_bc. w4_fwd H1.
  - intros Y HY. w4_bc; [split; [exact Hl|apply w4_binds_hd] | w4_fwd H2].
  - intros Y HY. w4_bc. w4_fwd_e H3.
  - intros Y HY. w4_bc. apply w4_binds_tail; auto.
  - intros Y HY. w4_bc; [apply w4_binds_hd | apply w4_binds_tail; auto].
Qed.

Lemma w4_good_etvar : forall θ Σ Ψ X, good θ Σ Ψ -> X `notin` dom Σ ->
  (exists T, lk X θ = Some T /\ d_mono_typ Ψ T) ->
  good θ (X ~ abind_etvar_empty ++ Σ) Ψ.
Proof.
  intros θ Σ Ψ X (Hu & H1 & H2 & H3 & H4 & H5) Hn Hl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply uniq_push; auto.
  - intros Y HY. w4_bc. apply H1; auto.
  - intros Y HY. w4_bc. apply H2; auto.
  - intros Y HY. w4_bc; auto.
  - intros Y HY. apply w4_binds_tail; auto.
  - intros Y HY. apply w4_binds_tail; auto.
Qed.

Lemma w4_good_var : forall θ Σ Ψ X A A', good θ Σ Ψ -> X `notin` dom Σ -> 
  good θ (X ~ abind_var_typ A ++ Σ) (X ~ dbind_typ A' ++ Ψ).
Proof.
  intros θ Σ Ψ X A A' (Hu & H1 & H2 & H3 & H4 & H5) Hn.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply uniq_push; auto.
  - intros Y HY. w4_bc. w4_fwd H1.
  - intros Y HY. w4_bc. w4_fwd H2.
  - intros Y HY. w4_bc. w4_fwd_e H3.
  - intros Y HY. w4_bc. apply w4_binds_tail; auto.
  - intros Y HY. w4_bc. apply w4_binds_tail; auto.
Qed.

Lemma w4_good_tr : forall Γ θ, wf_awl Γ -> θ_ok θ Γ -> good θ (awl_to_aenv Γ) (awl_to_denv (tr θ Γ)).
Proof.
  induction Γ; simpl; intros θ Hwf Hok.
  - repeat split; intros; try (inversion H; fail). constructor.
  - destruct Hwf as (Hwf & Hn & Hb). destruct Hok as [Hok Hk].
    specialize (IHΓ θ Hwf Hok).
    destruct ab; simpl.
    + apply w4_good_tvar; auto.
    + apply w4_good_stvar; auto.
    + apply w4_good_etvar; auto.
    + apply w4_good_var; auto.
  - destruct Hwf as (Hwf & _). auto.
Qed.

(* ================= general lemmas over good ================= *)
Lemma w4_wf_good : forall θ, lc_subst θ -> forall Σ A, a_wf_typ Σ A ->
  forall Ψ, good θ Σ Ψ -> d_wf_typ Ψ (apply θ A).
Proof.
  intros θ Hθ Σ A H. induction H; intros Ψ Hg; simpl; try (constructor; fail).
  - destruct Hg as (_ & H1 & _). destruct (H1 _ H) as [Hl ?]. rewrite Hl. constructor; auto.
  - destruct Hg as (_ & _ & H2 & _). destruct (H2 _ H) as [Hl ?]. rewrite Hl. apply d_wf_typ__stvar; auto.
  - destruct Hg as (_ & _ & _ & H3 & _). destruct (H3 _ H) as (T & Hl & ?). rewrite Hl. apply w4_mono_wf; auto.
  - constructor; auto.
  - apply d_wf_typ__all with (L := L \u dθ θ \u dom Σ).
    + intros X HX. assert (lk X θ = None) by (apply dθ_notin; fsetdec).
      rewrite <- apply_open_var by auto. eapply apply_s_in; [exact Hθ | assumption | apply H; fsetdec].
    + intros X HX. assert (lk X θ = None) by (apply dθ_notin; fsetdec).
      rewrite <- apply_open_var by auto. apply H1; [fsetdec|].
      apply w4_good_tvar; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma w4_mono_good : forall θ Σ A, a_mono_typ Σ A ->
  forall Ψ, good θ Σ Ψ -> d_mono_typ Ψ (apply θ A).
Proof.
  intros θ Σ A H. induction H; intros Ψ Hg; simpl; try (constructor; fail).
  - destruct Hg as (_ & H1 & _). destruct (H1 _ H) as [Hl ?]. rewrite Hl. constructor; auto.
  - destruct Hg as (_ & _ & _ & H3 & _). destruct (H3 _ H) as (T & Hl & ?). rewrite Hl. auto.
  - constructor; auto.
Qed.

(* a stvar of Σ cannot appear as a tvar of Ψ *)
Lemma w4_stvar_not_tvar : forall θ Σ Ψ X, good θ Σ Ψ -> binds X abind_stvar_empty Σ ->
  binds X dbind_tvar_empty Ψ -> False.
Proof.
  intros θ Σ Ψ X (Hu & H1 & H2 & H3 & H4 & H5) Hs Ht.
  apply H4 in Ht. pose proof (binds_unique _ _ _ _ _ Hs Ht Hu). discriminate.
Qed.

Lemma w4_mono_rev_good : forall θ, lc_subst θ -> forall Σ A, a_wf_typ Σ A ->
  forall Ψ, good θ Σ Ψ -> d_mono_typ Ψ (apply θ A) -> a_mono_typ Σ A.
Proof.
  intros θ Hθ Σ A H. induction H; intros Ψ Hg Hm; simpl in Hm; try (inversion Hm; fail).
  - constructor.
  - constructor; auto.
  - exfalso. assert (Hg0 := Hg); destruct Hg0 as (Hu & _ & H2 & _ & H4 & _). destruct (H2 _ H) as [Hl ?].
    rewrite Hl in Hm. inversion Hm; subst. match goal with Hb : binds _ dbind_tvar_empty _ |- _ => eapply w4_stvar_not_tvar; [exact Hg | exact H | exact Hb] end.
  - apply a_mono_typ__etvar; auto.
  - inversion Hm; subst. constructor; eauto.
Qed.

Lemma w4_wneq_good : forall θ, lc_subst θ -> forall Σ A, a_wneq_all Σ A ->
  forall Ψ, good θ Σ Ψ -> d_wneq_all Ψ (apply θ A).
Proof.
  intros θ Hθ Σ A H. induction H; intros Ψ Hg; simpl.
  - constructor.
  - constructor.
  - destruct Hg as (_ & H1 & _). destruct (H1 _ H) as [Hl ?]. rewrite Hl. constructor; auto.
  - destruct Hg as (_ & _ & _ & H3 & _). destruct (H3 _ H) as (T & Hl & ?). rewrite Hl.
    apply w4_mono_wneq; auto.
  - constructor; apply lc_typ_iff_lcn; apply apply_lcn; auto; apply lc_typ_iff_lcn; auto.
  - constructor; auto. apply lc_typ_iff_lcn; apply apply_lcn; auto; apply lc_typ_iff_lcn; auto.
  - apply d_wneq_all__union2; auto. apply lc_typ_iff_lcn; apply apply_lcn; auto; apply lc_typ_iff_lcn; auto.
  - constructor; auto.
Qed.

Lemma w4_wneq_rev_good : forall θ, lc_subst θ -> forall Σ A, a_wf_typ Σ A ->
  forall Ψ, good θ Σ Ψ -> d_wneq_all Ψ (apply θ A) -> a_wneq_all Σ A.
Proof.
  intros θ Hθ Σ A H. induction H; intros Ψ Hg Hm; simpl in Hm; try (inversion Hm; fail).
  - constructor.
  - constructor.
  - apply a_wneq_all__tvar; auto.
  - exfalso. assert (Hg0 := Hg); destruct Hg0 as (Hu & _ & H2 & _ & H4 & _). destruct (H2 _ H) as [Hl ?].
    rewrite Hl in Hm. inversion Hm; subst. match goal with Hb : binds _ dbind_tvar_empty _ |- _ => eapply w4_stvar_not_tvar; [exact Hg | exact H | exact Hb] end.
  - apply a_wneq_all__etvar; auto.
  - inversion Hm; subst. constructor; apply lc_typ_iff_lcn; eapply w4_a_wf_lcn; eauto.
  - inversion Hm; subst.
    + apply a_wneq_all__union1; eauto. apply lc_typ_iff_lcn; eapply w4_a_wf_lcn; eauto.
    + apply a_wneq_all__union2; eauto. apply lc_typ_iff_lcn; eapply w4_a_wf_lcn; eauto.
  - inversion Hm; subst. constructor; eauto.
Qed.

(* ================= Group B ================= *)
Lemma tr_wf_typ : forall Γ θ A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_wf_typ (awl_to_aenv Γ) A -> d_wf_typ (awl_to_denv (tr θ Γ)) (apply θ A).
Proof.
  intros. eapply w4_wf_good; eauto. apply w4_good_tr; auto.
Qed.

Lemma tr_wf_env : forall Γ θ, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  d_wf_env (awl_to_denv (tr θ Γ)) /\ (no_stvar (awl_to_aenv Γ) -> d_wf_tenv (awl_to_denv (tr θ Γ))).
Proof.
  induction Γ; simpl; intros θ Hwf Hθ Hok.
  - split; [constructor; constructor | intros; constructor].
  - destruct Hwf as (Hwf & Hn & Hb). destruct Hok as [Hok Hk].
    specialize (IHΓ θ Hwf Hθ Hok). destruct IHΓ as [IH1 IH2].
    assert (Hn' : X `notin` dom (awl_to_denv (tr θ Γ))) by (intro Hd; apply Hn; eapply w4_dom_tr; eauto).
    destruct ab; simpl in *.
    + assert (Ht : d_wf_tenv (awl_to_denv (tr θ Γ))) by (apply IH2; exact Hb).
      split.
      * apply d_wf_env__empty. apply d_wf_tenv__tvar; auto.
      * intros _. apply d_wf_tenv__tvar; auto.
    + split.
      * apply d_wf_env__stvar; auto.
      * tauto.
    + split; auto.
    + destruct Hb as [Hb Hs].
      assert (Ht : d_wf_tenv (awl_to_denv (tr θ Γ))) by (apply IH2; exact Hs).
      assert (Hw : d_wf_typ (awl_to_denv (tr θ Γ)) (apply θ A)) by (eapply tr_wf_typ; eauto).
      split.
      * apply d_wf_env__empty. apply d_wf_tenv__typ; auto.
      * intros _. apply d_wf_tenv__typ; auto.
  - destruct Hwf as (Hwf & _ & _). auto.
Qed.

Lemma tr_mono : forall Γ θ A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_mono_typ (awl_to_aenv Γ) A -> d_mono_typ (awl_to_denv (tr θ Γ)) (apply θ A).
Proof.
  intros. eapply w4_mono_good; eauto. apply w4_good_tr; auto.
Qed.

Lemma tr_mono_rev : forall Γ θ A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_wf_typ (awl_to_aenv Γ) A -> d_mono_typ (awl_to_denv (tr θ Γ)) (apply θ A) ->
  a_mono_typ (awl_to_aenv Γ) A.
Proof.
  intros. eapply w4_mono_rev_good; eauto. apply w4_good_tr; auto.
Qed.

Lemma tr_wneq : forall Γ θ A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_wneq_all (awl_to_aenv Γ) A -> d_wneq_all (awl_to_denv (tr θ Γ)) (apply θ A).
Proof.
  intros. eapply w4_wneq_good; eauto. apply w4_good_tr; auto.
Qed.

Lemma tr_wneq_rev : forall Γ θ A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_wf_typ (awl_to_aenv Γ) A -> d_wneq_all (awl_to_denv (tr θ Γ)) (apply θ A) ->
  a_wneq_all (awl_to_aenv Γ) A.
Proof.
  intros. eapply w4_wneq_rev_good; eauto. apply w4_good_tr; auto.
Qed.

Lemma tr_binds_var : forall Γ θ x A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  binds x (abind_var_typ A) (awl_to_aenv Γ) -> binds x (dbind_typ (apply θ A)) (awl_to_denv (tr θ Γ)).
Proof.
  induction Γ; simpl; intros θ x A Hwf Hθ Hok Hb.
  - inversion Hb.
  - destruct Hwf as (Hwf & Hn & _). destruct Hok as [Hok Hk].
    simpl in Hb; apply w4_binds_head in Hb.
    destruct ab; simpl; try (destruct Hb as [[? ?]|Hb]; [discriminate|]; apply w4_binds_tail; eauto).
    + destruct Hb as [[? ?]|Hb]; [discriminate|]; eauto.
    + destruct Hb as [[? Heq]|Hb]; [inversion Heq; subst; apply w4_binds_hd | apply w4_binds_tail; eauto].
  - destruct Hwf as (Hwf & _ & _). eauto.
Qed.

Lemma tr_binds_var_rev : forall Γ θ x A', wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  binds x (dbind_typ A') (awl_to_denv (tr θ Γ)) ->
  exists A, binds x (abind_var_typ A) (awl_to_aenv Γ) /\ A' = apply θ A.
Proof.
  induction Γ; simpl; intros θ x A' Hwf Hθ Hok Hb.
  - inversion Hb.
  - destruct Hwf as (Hwf & Hn & _). destruct Hok as [Hok Hk].
    destruct ab; simpl in Hb;
      try (apply w4_binds_head in Hb; destruct Hb as [[? ?]|Hb]; [discriminate|];
           destruct (IHΓ θ x A' Hwf Hθ Hok Hb) as (A & ? & ?); exists A; split; [apply w4_binds_tail; auto | auto]).
    + destruct (IHΓ θ x A' Hwf Hθ Hok Hb) as (A & ? & ?); exists A; split; [apply w4_binds_tail; auto | auto].
    + apply w4_binds_head in Hb. destruct Hb as [[? Heq]|Hb].
      * inversion Heq; subst. exists A. split; [apply w4_binds_hd | auto].
      * destruct (IHΓ θ x A' Hwf Hθ Hok Hb) as (A0 & ? & ?); exists A0; split; [apply w4_binds_tail; auto | auto].
  - destruct Hwf as (Hwf & _ & _). eauto.
Qed.

Lemma tr_agree : forall Γ θ1 θ2, wf_awl Γ -> lc_subst θ1 -> lc_subst θ2 ->
  (forall Y, Y `in` dom (awl_to_aenv Γ) -> lk Y θ1 = lk Y θ2) ->
  tr θ1 Γ = tr θ2 Γ /\ (θ_ok θ1 Γ <-> θ_ok θ2 Γ).
Proof.
  induction Γ; simpl; intros θ1 θ2 Hwf H1 H2 Hag.
  - split; tauto.
  - destruct Hwf as (Hwf & Hn & Hb).
    destruct (IHΓ θ1 θ2 Hwf H1 H2 ltac:(intros; apply Hag; fsetdec)) as [Htr Hok].
    assert (HX : lk X θ1 = lk X θ2) by (apply Hag; fsetdec).
    destruct ab; simpl.
    + rewrite Htr. split; [reflexivity|]. rewrite HX, Hok. tauto.
    + rewrite Htr. split; [reflexivity|]. rewrite HX, Hok. tauto.
    + rewrite Htr. split; [reflexivity|]. rewrite HX, Hok. tauto.
    + destruct Hb as [Hb Hs]. rewrite Htr.
      rewrite (w4_agree_wf_typ θ1 θ2 (awl_to_aenv Γ) A) by (auto; intros; apply Hag; fsetdec).
      split; [reflexivity|]. rewrite HX, Hok. tauto.
  - destruct Hwf as (Hwf & Hw & _).
    destruct (IHΓ θ1 θ2 Hwf H1 H2 Hag) as [Htr Hok].
    rewrite Htr, (w4_agree_work θ1 θ2 (awl_to_aenv Γ) w) by auto.
    split; [reflexivity | assumption].
Qed.

Lemma tr_extend : forall Γ θ X T, wf_awl Γ -> lc_subst θ -> X `notin` dom (awl_to_aenv Γ) -> lcn 0 T ->
  tr ((X,T)::θ) Γ = tr θ Γ /\ (θ_ok θ Γ -> θ_ok ((X,T)::θ) Γ).
Proof.
  intros Γ θ X T Hwf Hθ Hn HT.
  assert (Hθ' : lc_subst ((X,T)::θ)).
  { intros Y U H. simpl in H. destruct (eq_var Y X).
    - inversion H; subst; auto.
    - eapply Hθ; eauto. }
  destruct (tr_agree Γ ((X,T)::θ) θ Hwf Hθ' Hθ) as [H1 H2].
  - intros Y HY. simpl. destruct (eq_var Y X); [subst; fsetdec|reflexivity].
  - split; [assumption|]. tauto.
Qed.
(* ===================================================================== *)

(* ---------- basic list / worklist lemmas ---------- *)
Lemma aenv_app : forall D G, awl_to_aenv (awl_app D G) = awl_to_aenv D ++ awl_to_aenv G.
Proof. induction D; simpl; intros; try rewrite IHD; reflexivity. Qed.

Lemma denv_app : forall D G, awl_to_denv (awl_app D G) = awl_to_denv D ++ awl_to_denv G.
Proof.
  induction D; simpl; intros; try reflexivity.
  - destruct ab; simpl; rewrite IHD; reflexivity.
  - rewrite IHD; reflexivity.
Qed.

Lemma tr_app : forall θ D G, tr θ (awl_app D G) = awl_app (tr θ D) (tr θ G).
Proof.
  induction D; simpl; intros; try reflexivity.
  - destruct ab; simpl; rewrite IHD; reflexivity.
  - rewrite IHD; reflexivity.
Qed.

Lemma in_dom_binds : forall (Σ:aenv) Z, Z `in` dom Σ -> exists b, binds Z b Σ.
Proof.
  induction Σ as [|[x b] Σ IH]; simpl; intros Z H.
  - fsetdec.
  - destruct (Z == x).
    + subst. exists b. left. reflexivity.
    + destruct (IH Z) as [b' Hb']; [fsetdec|]. exists b'. right. exact Hb'.
Qed.

Lemma binds_dom : forall (Σ:aenv) Z b, binds Z b Σ -> Z `in` dom Σ.
Proof. intros; eapply binds_In; eauto. Qed.

(* ---------- names in the environments of worklists ---------- *)
Lemma wf_awl_uniq : forall Γ, wf_awl Γ -> uniq (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; intros H; try tauto.
  - constructor.
  - destruct H as [H1 [H2 H3]]. simpl. apply uniq_push; auto.
Qed.

(* ---------- compat / Rel ---------- *)
Definition compat (b b' : abind) : Prop :=
  b = b' \/ exists B B', b = abind_var_typ B /\ b' = abind_var_typ B'.

Lemma compat_nv : forall b b', compat b b' -> (forall B, b <> abind_var_typ B) -> b' = b.
Proof.
  intros b b' [H|[B [B' [H1 H2]]]] Hn; [auto|]. exfalso. eapply Hn; eauto.
Qed.

Lemma compat_refl : forall b, compat b b.
Proof. intros; left; reflexivity. Qed.

Definition Rel (X:atom) (Σ Σ' : aenv) : Prop :=
  forall Z b, binds Z b Σ -> ~ (Z = X /\ b = abind_etvar_empty) ->
    exists b', compat b b' /\ binds Z b' Σ'.

Lemma Rel_cons : forall X Σ Σ' Z b b', Rel X Σ Σ' -> compat b b' ->
  Rel X ((Z,b)::Σ) ((Z,b')::Σ').
Proof.
  intros X Σ Σ' Z b b' HR Hc Z0 b0 Hb Hn.
  destruct Hb as [Hb|Hb].
  - injection Hb as <- <-. exists b'. split; [exact Hc|left; reflexivity].
  - destruct (HR _ _ Hb Hn) as [b1 [Hc1 Hb1]]. exists b1. split; [exact Hc1 | right; exact Hb1].
Qed.

Lemma Rel_cons1 : forall X Σ Σ' Z b, Rel X Σ Σ' -> Rel X ((Z,b)::Σ) ((Z,b)::Σ').
Proof. intros. apply Rel_cons; auto using compat_refl. Qed.

Lemma Rel_nv : forall X Σ Σ' Z b, Rel X Σ Σ' -> binds Z b Σ -> (forall B, b <> abind_var_typ B) ->
  ~ (Z = X /\ b = abind_etvar_empty) -> binds Z b Σ'.
Proof.
  intros X Σ Σ' Z b HR Hb Hn Hne.
  destruct (HR _ _ Hb Hne) as [b' [Hc Hb']].
  rewrite (compat_nv _ _ Hc Hn) in Hb'. exact Hb'.
Qed.

Lemma Rel_incl : forall X Σ Σ', (forall Z b, binds Z b Σ -> binds Z b Σ') -> Rel X Σ Σ'.
Proof.
  intros X Σ Σ' H Z b Hb _. exists b. split; [apply compat_refl|apply H; auto].
Qed.

(* ---------- locally nameless facts on lcn ---------- *)
Lemma lcn_mono : forall A k j, k <= j -> lcn k A -> lcn j A.
Proof.
  induction A; simpl; intros k j Hkj H; try tauto; try lia.
  - destruct H; split; eauto.
  - eapply IHA; [|exact H]; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma open_closed : forall A k j C, lcn j A -> j <= k -> open_typ_wrt_typ_rec k C A = A.
Proof.
  induction A; simpl; intros k j C H Hjk; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - erewrite IHA; eauto; lia.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - destruct H; erewrite IHA1, IHA2; eauto.
Qed.

Lemma subst_open_var : forall A X Y B k, Y <> X -> lcn 0 B ->
  subst_typ_in_typ B X (open_typ_wrt_typ_rec k (typ_var_f Y) A)
  = open_typ_wrt_typ_rec k (typ_var_f Y) (subst_typ_in_typ B X A).
Proof.
  induction A; simpl; intros XX Y B k HY HB; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    destruct (eq_var Y XX); [congruence|reflexivity].
  - destruct (eq_var X XX); simpl.
    + symmetry. eapply open_closed; [exact HB|lia].
    + reflexivity.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
Qed.

Lemma subst_lcn : forall A X B k, lcn k A -> lcn 0 B -> lcn k (subst_typ_in_typ B X A).
Proof.
  induction A; simpl; intros XX B k H HB; try tauto.
  - destruct (eq_var X XX); simpl; auto. eapply lcn_mono; [|exact HB]. lia.
  - destruct H; split; eauto.
  - eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma s_in_subst : forall Y D, s_in Y D -> forall X B, lcn 0 B -> Y <> X ->
  s_in Y (subst_typ_in_typ B X D).
Proof.
  induction 1; intros XX B HB HY; simpl.
  - destruct (eq_var X XX); [congruence|constructor].
  - constructor; auto. apply lc_typ_iff_lcn. apply subst_lcn; auto. apply lc_typ_iff_lcn; auto.
  - apply s_in__arrow2; auto. apply lc_typ_iff_lcn. apply subst_lcn; auto. apply lc_typ_iff_lcn; auto.
  - apply s_in__all with (L := L \u singleton XX). intros Y0 HY0.
    unfold open_typ_wrt_typ; rewrite <- subst_open_var; auto.
    apply H0; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma subst_typ_fresh : forall A X B, X `notin` ftvar_in_typ A -> subst_typ_in_typ B X A = A.
Proof.
  induction A; simpl; intros XX B H; try reflexivity;
    try (rewrite IHA1, IHA2; [reflexivity|fsetdec|fsetdec]).
  - destruct (eq_var X XX); [fsetdec|reflexivity].
  - rewrite IHA; auto.
Qed.

Lemma subst_exp_fresh : forall e X B, X `notin` ftvar_in_exp e -> subst_typ_in_exp B X e = e.
Proof.
  induction e; simpl; intros XX B H; try reflexivity;
    try (rewrite IHe; [reflexivity|fsetdec]).
  - rewrite IHe1, IHe2; [reflexivity|fsetdec|fsetdec].
  - rewrite IHe, subst_typ_fresh; [reflexivity|fsetdec|fsetdec].
  - rewrite IHe, subst_typ_fresh; [reflexivity|fsetdec|fsetdec].
Qed.

(* ---------- ftvar and open ---------- *)
Lemma ftvar_open_typ_upper : forall A k Y,
  ftvar_in_typ (open_typ_wrt_typ_rec k (typ_var_f Y) A) [<=] ftvar_in_typ A `union` singleton Y.
Proof.
  induction A; simpl; intros k Y; try fsetdec.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - apply IHA.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
Qed.

Lemma ftvar_open_typ_lower : forall A k Y,
  ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec k (typ_var_f Y) A).
Proof.
  induction A; simpl; intros k Y; try fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - apply IHA.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
Qed.

Lemma ftvar_open_exp_exp : forall e k y,
  ftvar_in_exp (open_exp_wrt_exp_rec k (exp_var_f y) e) = ftvar_in_exp e.
Proof.
  induction e; simpl; intros k y; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - apply IHe.
  - rewrite IHe1, IHe2; reflexivity.
  - apply IHe.
  - rewrite IHe; reflexivity.
  - rewrite IHe; reflexivity.
Qed.

Lemma ftvar_open_exp_typ_upper : forall e k Y,
  ftvar_in_exp (open_exp_wrt_typ_rec k (typ_var_f Y) e) [<=] ftvar_in_exp e `union` singleton Y.
Proof.
  induction e; simpl; intros k Y; try fsetdec.
  - specialize (IHe k Y); fsetdec.
  - specialize (IHe1 k Y); specialize (IHe2 k Y); fsetdec.
  - specialize (IHe (S k) Y); fsetdec.
  - specialize (IHe k Y); specialize (ftvar_open_typ_upper A k Y); fsetdec.
  - specialize (IHe k Y); specialize (ftvar_open_typ_upper A k Y); fsetdec.
Qed.

Lemma ftvar_open_exp_typ_lower : forall e k Y,
  ftvar_in_exp e [<=] ftvar_in_exp (open_exp_wrt_typ_rec k (typ_var_f Y) e).
Proof.
  induction e; simpl; intros k Y; try fsetdec.
  - specialize (IHe k Y); fsetdec.
  - specialize (IHe1 k Y); specialize (IHe2 k Y); fsetdec.
  - specialize (IHe (S k) Y); fsetdec.
  - specialize (IHe k Y); specialize (ftvar_open_typ_lower A k Y); fsetdec.
  - specialize (IHe k Y); specialize (ftvar_open_typ_lower A k Y); fsetdec.
Qed.

(* ---------- wf / mono types: weakening and substitution ---------- *)
Lemma a_wf_typ_incl : forall Σ A, a_wf_typ Σ A ->
  forall Σ', (forall Z b, binds Z b Σ -> binds Z b Σ') -> a_wf_typ Σ' A.
Proof.
  induction 1; intros Σ' Hinc; eauto using a_wf_typ.
  eapply a_wf_typ__all with (L := L); auto.
  intros X HX. apply H1; auto.
  intros y b Hb. apply binds_cons_iff in Hb. apply binds_cons_iff.
  destruct Hb as [Hb|Hb]; [left; auto|right; auto].
Qed.

Lemma a_wf_typ_cons : forall Σ A Z b, a_wf_typ Σ A -> a_wf_typ ((Z,b)::Σ) A.
Proof.
  intros. eapply a_wf_typ_incl; [eassumption|]. intros. right; assumption.
Qed.

Lemma a_wf_typ_subst : forall Σ B, a_wf_typ Σ B ->
  forall Σ' X A, Rel X Σ Σ' -> lcn 0 A -> a_wf_typ Σ' A ->
  a_wf_typ Σ' (subst_typ_in_typ A X B).
Proof.
  induction 1; intros Σ' XX AA HR HA HW; simpl; eauto using a_wf_typ.
  - destruct (eq_var X XX); [exact HW|]. constructor.
    eapply Rel_nv; [eassumption|eassumption|intros ? ?; discriminate|]. intros [? ?]; congruence.
  - destruct (eq_var X XX); [exact HW|]. apply a_wf_typ__stvar.
    eapply Rel_nv; [eassumption|eassumption|intros ? ?; discriminate|]. intros [? ?]; congruence.
  - destruct (eq_var X XX); [exact HW|]. apply a_wf_typ__etvar.
    eapply Rel_nv; [eassumption|eassumption|intros ? ?; discriminate|]. intros [? ?]; congruence.
  - apply a_wf_typ__all with (L := L \u singleton XX).
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- subst_open_var; try fsetdec.
      * apply s_in_subst; try fsetdec; auto.
      * auto.
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- subst_open_var; try fsetdec; auto.
      apply (H1 Y ltac:(fsetdec) ((Y,abind_tvar_empty)::Σ') XX AA); auto.
      * apply Rel_cons1; auto.
      * apply a_wf_typ_cons; auto.
Qed.

Lemma a_wf_typ_rel : forall Σ B X Σ', a_wf_typ Σ B -> X `notin` ftvar_in_typ B -> Rel X Σ Σ' ->
  a_wf_typ Σ' B.
Proof.
  intros. rewrite <- (subst_typ_fresh B X typ_unit); auto.
  eapply a_wf_typ_subst; eauto. simpl. auto. constructor.
Qed.

Lemma a_mono_lcn : forall Σ A, a_mono_typ Σ A -> lcn 0 A.
Proof. induction 1; simpl; auto. Qed.

Lemma a_mono_wf : forall Σ A, a_mono_typ Σ A -> a_wf_typ Σ A.
Proof. induction 1; eauto using a_wf_typ. Qed.

Lemma a_mono_ftvar : forall Σ A, a_mono_typ Σ A -> forall Z, Z `in` ftvar_in_typ A ->
  binds Z abind_tvar_empty Σ \/ binds Z abind_etvar_empty Σ.
Proof.
  induction 1; simpl; intros Z HZ; try fsetdec.
  - assert (Z = X) by fsetdec. subst. left; auto.
  - assert (Z = X) by fsetdec. subst. right; auto.
  - apply union_iff in HZ. destruct HZ; auto.
Qed.

Lemma a_mono_incl : forall Σ A, a_mono_typ Σ A ->
  forall Σ', (forall Z b, binds Z b Σ -> binds Z b Σ') -> a_mono_typ Σ' A.
Proof. induction 1; intros; eauto using a_mono_typ. Qed.

Lemma a_mono_rel : forall Σ A, a_mono_typ Σ A -> forall X Σ', X `notin` ftvar_in_typ A -> Rel X Σ Σ' ->
  a_mono_typ Σ' A.
Proof.
  induction 1; simpl; intros XX Σ' Hn HR.
  - constructor.
  - constructor. eapply Rel_nv; [eassumption|eassumption|intros ? ?; discriminate|]. intros [? ?]; congruence.
  - apply a_mono_typ__etvar. eapply Rel_nv; [eassumption|eassumption|intros ? ?; discriminate|]. intros [? ?]. subst. fsetdec.
  - constructor; [apply (IHa_mono_typ1 XX Σ')|apply (IHa_mono_typ2 XX Σ')]; auto; fsetdec.
Qed.

Lemma a_mono_strengthen : forall Σ Y b A, a_mono_typ ((Y,b)::Σ) A ->
  (forall Z, Z `in` ftvar_in_typ A -> Z <> Y) -> a_mono_typ Σ A.
Proof.
  intros Σ Y b A H. remember ((Y,b)::Σ) as Σ0. revert Σ Y b HeqΣ0.
  induction H; intros Σ0 Y b Heq Hn; subst; simpl in Hn; eauto using a_mono_typ.
  - constructor. destruct H as [H|H]; [|auto]. injection H as <- <-. exfalso. eapply Hn; [|reflexivity]. fsetdec.
  - apply a_mono_typ__etvar. destruct H as [H|H]; [|auto]. injection H as <- <-. exfalso. eapply Hn; [|reflexivity]. fsetdec.
  - constructor; [eapply IHa_mono_typ1|eapply IHa_mono_typ2]; eauto; intros; apply Hn; fsetdec.
Qed.

(* when the head binding is not a (e)tvar and its name is fresh *)
Lemma a_mono_strengthen_nv : forall Σ Y b A, a_mono_typ ((Y,b)::Σ) A ->
  Y `notin` dom Σ -> b <> abind_tvar_empty -> b <> abind_etvar_empty -> a_mono_typ Σ A.
Proof.
  intros Σ Y b A H Hf H1 H2. eapply a_mono_strengthen; eauto.
  intros Z HZ ?. subst Z. destruct (a_mono_ftvar _ _ H Y HZ) as [Hb|Hb].
  - destruct Hb as [Hb|Hb]; [congruence|]. eapply binds_dom_contradiction; eauto.
  - destruct Hb as [Hb|Hb]; [congruence|]. eapply binds_dom_contradiction; eauto.
Qed.

Lemma a_mono_strengthen_fresh : forall Σ Y b A, a_mono_typ ((Y,b)::Σ) A ->
  Y `notin` ftvar_in_typ A -> a_mono_typ Σ A.
Proof.
  intros. eapply a_mono_strengthen; eauto. intros Z HZ ?. subst. fsetdec.
Qed.

(* ---------- wf expressions ---------- *)
Lemma a_wf_exp_rel : forall Σ e, a_wf_exp Σ e ->
  forall X Σ', X `notin` ftvar_in_exp e -> Rel X Σ Σ' -> a_wf_exp Σ' e.
Proof.
  induction 1; simpl; intros XX Σ' Hn HR.
  - constructor.
  - destruct (HR _ _ H) as [b' [Hc Hb']]; [intros [_ ?]; discriminate|].
    destruct Hc as [E|[B [B' [E1 E2]]]]; subst; eapply a_wf_exp__var; eauto.
  - apply a_wf_exp__abs with (L := L) (T := typ_unit); [constructor|].
    intros x Hx. apply (H1 x Hx XX ((x, abind_var_typ typ_unit)::Σ')).
    + unfold open_exp_wrt_exp. rewrite ftvar_open_exp_exp. auto.
    + apply Rel_cons; auto. right. exists T, typ_unit. auto.
  - constructor; [apply (IHa_wf_exp1 XX Σ')|apply (IHa_wf_exp2 XX Σ')]; auto; fsetdec.
  - apply a_wf_exp__tabs with (L := L \u singleton XX).
    + intros Y HY. apply H; fsetdec.
    + intros Y HY. apply (H1 Y ltac:(fsetdec) XX ((Y,abind_tvar_empty)::Σ')).
      * simpl. unfold open_exp_wrt_typ, open_typ_wrt_typ.
        pose proof (ftvar_open_exp_typ_upper e 0 Y) as U1.
        pose proof (ftvar_open_typ_upper A 0 Y) as U2.
        assert (XX <> Y) by fsetdec. fsetdec.
      * apply Rel_cons1; auto.
  - constructor; [|apply (IHa_wf_exp XX Σ'); auto; fsetdec].
    eapply a_wf_typ_rel; eauto; fsetdec.
  - constructor; [|apply (IHa_wf_exp XX Σ'); auto; fsetdec].
    eapply a_wf_typ_rel; eauto; fsetdec.
Qed.

Lemma a_wf_typ_ftvar_dom : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] dom Σ.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_dom in H. fsetdec.
  - apply binds_dom in H. fsetdec.
  - apply binds_dom in H. fsetdec.
  - intros Z HZ.
    destruct (atom_fresh (L \u singleton Z)) as [Y HY].
    assert (HZ' : Z `in` ftvar_in_typ (open_typ_wrt_typ A (typ_var_f Y))).
    { apply (ftvar_open_typ_lower A 0 Y). auto. }
    specialize (H1 Y ltac:(fsetdec) Z HZ'). simpl in H1. fsetdec.
Qed.

Lemma a_wf_exp_ftvar_dom : forall Σ e, a_wf_exp Σ e -> ftvar_in_exp e [<=] dom Σ.
Proof.
  induction 1; simpl; try fsetdec.
  - intros Z HZ.
    destruct (atom_fresh (L \u singleton Z)) as [Y HY].
    specialize (H1 Y ltac:(fsetdec) Z). simpl in H1.
    unfold open_exp_wrt_exp in H1. rewrite ftvar_open_exp_exp in H1.
    assert (Z `in` add Y (dom Σ)) by (apply H1; auto). fsetdec.
  - intros Z HZ.
    destruct (atom_fresh (L \u singleton Z)) as [Y HY].
    specialize (H1 Y ltac:(fsetdec) Z). simpl in H1.
    unfold open_exp_wrt_typ, open_typ_wrt_typ in H1.
    pose proof (ftvar_open_exp_typ_lower e 0 Y) as L1.
    pose proof (ftvar_open_typ_lower A 0 Y) as L2.
    assert (Z `in` add Y (dom Σ)) by (apply H1; fsetdec). fsetdec.
  - pose proof (a_wf_typ_ftvar_dom _ _ H). fsetdec.
  - pose proof (a_wf_typ_ftvar_dom _ _ H). fsetdec.
Qed.

(* environment of the result may only add etvars that are new (not in the old environment) *)
Definition EtvOK (Σ Σ':aenv) : Prop :=
  forall Z, binds Z abind_etvar_empty Σ' -> binds Z abind_etvar_empty Σ \/ Z `notin` dom Σ.

Lemma wf_exp_rel : forall Σ e X Σ', wf_exp Σ e -> X `notin` ftvar_in_exp e -> Rel X Σ Σ' ->
  EtvOK Σ Σ' -> wf_exp Σ' e.
Proof.
  intros Σ e X Σ' [H1 H2] Hn HR HE. split.
  - eapply a_wf_exp_rel; eauto.
  - intros Z HZ. destruct (HE _ HZ) as [H|H]; [apply H2; auto|].
    intros HI. apply H. eapply a_wf_exp_ftvar_dom; eauto.
Qed.

Lemma wf_exp_incl : forall Σ e Σ', wf_exp Σ e ->
  (forall Z b, binds Z b Σ -> binds Z b Σ') -> EtvOK Σ Σ' -> wf_exp Σ' e.
Proof.
  intros Σ e Σ' H Hinc HE.
  destruct (atom_fresh (ftvar_in_exp e \u dom Σ)) as [X HX].
  eapply wf_exp_rel; eauto. apply Rel_incl; auto.
Qed.

Lemma wf_exp_binds_noX : forall Σ e X, wf_exp Σ e -> binds X abind_etvar_empty Σ ->
  X `notin` ftvar_in_exp e.
Proof. intros Σ e X [H1 H2] H. apply H2; auto. Qed.

(* ---------- substitution context ---------- *)
Record SubstCtx (X:atom) (A:typ) (Σ Σ':aenv) : Prop := mkSC {
  sc_binds : binds X abind_etvar_empty Σ;
  sc_rel : Rel X Σ Σ';
  sc_etv : EtvOK Σ Σ';
  sc_lcn : lcn 0 A;
  sc_wf : a_wf_typ Σ' A }.

Lemma sc_typ : forall X A Σ Σ' B, SubstCtx X A Σ Σ' -> a_wf_typ Σ B ->
  a_wf_typ Σ' (subst_typ_in_typ A X B).
Proof.
  intros X A Σ Σ' B HC H. destruct HC as [_ HR _ HA HW]. eapply a_wf_typ_subst; eauto.
Qed.

Lemma sc_exp_eq : forall X A Σ Σ' e, SubstCtx X A Σ Σ' -> wf_exp Σ e ->
  subst_typ_in_exp A X e = e.
Proof.
  intros X A Σ Σ' e HC H. destruct HC as [Hb _ _ _ _]. apply subst_exp_fresh. eapply wf_exp_binds_noX; eauto.
Qed.

Lemma sc_exp : forall X A Σ Σ' e, SubstCtx X A Σ Σ' -> wf_exp Σ e ->
  wf_exp Σ' (subst_typ_in_exp A X e).
Proof.
  intros X A Σ Σ' e HC H. rewrite (sc_exp_eq _ _ _ _ _ HC H).
  destruct HC as [Hb HR HE _ _]. eapply wf_exp_rel; eauto.
  eapply wf_exp_binds_noX; eauto.
Qed.

Scheme W5_conts_ind2 := Induction for conts Sort Prop
  with W5_contd_ind2 := Induction for contd Sort Prop.
Combined Scheme W5_conts_contd_ind from W5_conts_ind2, W5_contd_ind2.

Ltac wf_split :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split.

Lemma wf_cc_subst :
  (forall cs, forall X A Σ Σ', SubstCtx X A Σ Σ' -> wf_conts Σ cs ->
     wf_conts Σ' (subst_typ_in_conts A X cs)) /\
  (forall cd, forall X A Σ Σ', SubstCtx X A Σ Σ' -> wf_contd Σ cd ->
     wf_contd Σ' (subst_typ_in_contd A X cd)).
Proof.
  apply W5_conts_contd_ind; simpl; intros; wf_split;
    first [ eapply sc_typ; eauto; fail | eapply sc_exp; eauto; fail
      | match goal with IH : forall _ _ _ _, _ |- _ => eapply IH; eauto; fail end ].
Qed.

Lemma wf_conts_subst : forall cs X A Σ Σ', SubstCtx X A Σ Σ' -> wf_conts Σ cs ->
  wf_conts Σ' (subst_typ_in_conts A X cs).
Proof. exact (proj1 wf_cc_subst). Qed.
Lemma wf_contd_subst : forall cd X A Σ Σ', SubstCtx X A Σ Σ' -> wf_contd Σ cd ->
  wf_contd Σ' (subst_typ_in_contd A X cd).
Proof. exact (proj2 wf_cc_subst). Qed.

Lemma wf_work_subst : forall w X A Σ Σ', SubstCtx X A Σ Σ' -> wf_work Σ w ->
  wf_work Σ' (subst_typ_in_work A X w).
Proof.
  intros w X A Σ Σ' HC H.
  destruct w; simpl in *; wf_split;
    first [ eapply sc_typ; eauto; fail | eapply sc_exp; eauto; fail
          | eapply wf_conts_subst; eauto; fail | eapply wf_contd_subst; eauto; fail ].
Qed.

Lemma is_sub_subst : forall A X w, is_sub (subst_typ_in_work A X w) <-> is_sub w.
Proof. intros. destruct w; simpl; tauto. Qed.

(* ---------- inclusion (weakening by a bigger environment, same data) ---------- *)
Record InclCtx (Σ Σ':aenv) : Prop := mkIC {
  ic_incl : forall Z b, binds Z b Σ -> binds Z b Σ';
  ic_etv : EtvOK Σ Σ' }.

Lemma ic_exp : forall Σ Σ' e, InclCtx Σ Σ' -> wf_exp Σ e -> wf_exp Σ' e.
Proof. intros Σ Σ' e [H1 H2] H. eapply wf_exp_incl; eauto. Qed.

Lemma ic_typ : forall Σ Σ' B, InclCtx Σ Σ' -> a_wf_typ Σ B -> a_wf_typ Σ' B.
Proof. intros Σ Σ' B [H1 H2] H. eapply a_wf_typ_incl; eauto. Qed.

Lemma wf_cc_incl :
  (forall cs, forall Σ Σ', InclCtx Σ Σ' -> wf_conts Σ cs -> wf_conts Σ' cs) /\
  (forall cd, forall Σ Σ', InclCtx Σ Σ' -> wf_contd Σ cd -> wf_contd Σ' cd).
Proof.
  apply W5_conts_contd_ind; simpl; intros; wf_split;
    first [ eapply ic_typ; eauto; fail | eapply ic_exp; eauto; fail
      | match goal with IH : forall _ _, _ |- _ => eapply IH; eauto; fail end ].
Qed.

Lemma wf_work_incl : forall w Σ Σ', InclCtx Σ Σ' -> wf_work Σ w -> wf_work Σ' w.
Proof.
  intros w Σ Σ' HC H.
  destruct w; simpl in *; wf_split;
    first [ eapply ic_typ; eauto; fail | eapply ic_exp; eauto; fail
          | eapply (proj1 wf_cc_incl); eauto; fail | eapply (proj2 wf_cc_incl); eauto; fail ].
Qed.

(* ---------- apply and substitution ---------- *)
Lemma ap_cc_subst :
  (forall cs, forall X A Σ θ1 θ2, (forall B, apply θ1 B = apply θ2 (subst_typ_in_typ A X B)) ->
     binds X abind_etvar_empty Σ -> wf_conts Σ cs ->
     ap_conts θ1 cs = ap_conts θ2 (subst_typ_in_conts A X cs)) /\
  (forall cd, forall X A Σ θ1 θ2, (forall B, apply θ1 B = apply θ2 (subst_typ_in_typ A X B)) ->
     binds X abind_etvar_empty Σ -> wf_contd Σ cd ->
     ap_contd θ1 cd = ap_contd θ2 (subst_typ_in_contd A X cd)).
Proof.
  apply W5_conts_contd_ind; simpl; intros; wf_split; f_equal;
    first [ match goal with HT : forall B, apply _ B = apply _ _ |- _ => apply HT end
          | (unfold apply_exp; symmetry; apply subst_exp_fresh; eapply wf_exp_binds_noX; eassumption; fail)
          | match goal with IH : forall _ _ _ _ _, _ |- _ => eapply IH; eassumption end ].
Qed.

Lemma ap_conts_subst : forall cs X A Σ θ1 θ2, (forall B, apply θ1 B = apply θ2 (subst_typ_in_typ A X B)) ->
  binds X abind_etvar_empty Σ -> wf_conts Σ cs ->
  ap_conts θ1 cs = ap_conts θ2 (subst_typ_in_conts A X cs).
Proof. exact (proj1 ap_cc_subst). Qed.
Lemma ap_contd_subst : forall cd X A Σ θ1 θ2, (forall B, apply θ1 B = apply θ2 (subst_typ_in_typ A X B)) ->
  binds X abind_etvar_empty Σ -> wf_contd Σ cd ->
  ap_contd θ1 cd = ap_contd θ2 (subst_typ_in_contd A X cd).
Proof. exact (proj2 ap_cc_subst). Qed.

Lemma apply_work_subst : forall w X A Σ θ1 θ2, (forall B, apply θ1 B = apply θ2 (subst_typ_in_typ A X B)) ->
  binds X abind_etvar_empty Σ -> wf_work Σ w ->
  apply_work θ1 w = apply_work θ2 (subst_typ_in_work A X w).
Proof.
  intros w X A Σ θ1 θ2 HT Hb H.
  destruct w; simpl in *; wf_split; f_equal;
    first [ apply HT
          | (unfold apply_exp; symmetry; apply subst_exp_fresh; eapply wf_exp_binds_noX; eassumption; fail)
          | eapply ap_conts_subst; eauto; fail | eapply ap_contd_subst; eauto; fail ].
Qed.

(* ---------- environments of the result of aworklist_subst ---------- *)
Definition Bwd (Σ' Σ : aenv) : Prop :=
  forall Z b', binds Z b' Σ' -> exists b, compat b b' /\ binds Z b Σ.

Definition Equiv (Σ1 Σ2 : aenv) : Prop := forall Z b, binds Z b Σ1 <-> binds Z b Σ2.

Lemma Rel_equiv : forall X Σ1 Σ2 Σ', Equiv Σ1 Σ2 -> Rel X Σ2 Σ' -> Rel X Σ1 Σ'.
Proof. intros X Σ1 Σ2 Σ' He HR Z b Hb Hn. apply He in Hb. apply HR; auto. Qed.

Lemma Bwd_equiv : forall Σ' Σ1 Σ2, Equiv Σ1 Σ2 -> Bwd Σ' Σ2 -> Bwd Σ' Σ1.
Proof.
  intros Σ' Σ1 Σ2 He HB Z b' Hb. destruct (HB _ _ Hb) as [b [? ?]].
  exists b. split; auto. apply He; auto.
Qed.

Lemma Rel_Bwd_cons : forall X Σ Σ' Y b b', Rel X Σ Σ' -> Bwd Σ' Σ -> compat b b' ->
  Rel X ((Y,b)::Σ) ((Y,b')::Σ') /\ Bwd ((Y,b')::Σ') ((Y,b)::Σ).
Proof.
  intros X Σ Σ' Y b b' HR HB Hc. split; [apply Rel_cons; auto|].
  intros Z b0 Hb. destruct Hb as [Hb|Hb].
  - injection Hb as <- <-. exists b. split; [exact Hc|left; reflexivity].
  - destruct (HB _ _ Hb) as [b1 [? ?]]. exists b1. split; [auto|right; auto].
Qed.

Lemma Bwd_EtvOK : forall Σ Σ', Bwd Σ' Σ -> EtvOK Σ Σ'.
Proof.
  intros Σ Σ' HB Z Hb. left. destruct (HB _ _ Hb) as [b [Hc Hb']].
  destruct Hc as [E|[B [B' [E1 E2]]]]; [subst; auto|discriminate].
Qed.

Lemma subst_binds_X : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  binds X abind_etvar_empty (awl_to_aenv Γ).
Proof.
  induction 1; simpl; try (right; assumption); try (left; reflexivity).
  - assumption.
  - rewrite aenv_app. simpl. right. apply binds_app_iff. right. left. reflexivity.
Qed.

Lemma subst_rel : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  Rel X (awl_to_aenv Γ) (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)) /\
  Bwd (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)) (awl_to_aenv Γ).
Proof.
  induction 1.
  - simpl. split.
    + intros Z b Hb Hn. destruct Hb as [Hb|Hb].
      * injection Hb as <- <-. exfalso. apply Hn. auto.
      * exists b. split; [apply compat_refl|exact Hb].
    + intros Z b' Hb. exists b'. split; [apply compat_refl|right; exact Hb].
  - simpl. destruct IHaworklist_subst as [HR HB].
    apply Rel_Bwd_cons; auto. right. exists B, (subst_typ_in_typ A X B). auto.
  - simpl. destruct IHaworklist_subst as [HR HB].
    apply Rel_Bwd_cons; auto using compat_refl.
  - simpl. destruct IHaworklist_subst as [HR HB].
    apply Rel_Bwd_cons; auto using compat_refl.
  - simpl. exact IHaworklist_subst.
  - simpl. destruct IHaworklist_subst as [HR HB].
    apply Rel_Bwd_cons; auto using compat_refl.
  - destruct IHaworklist_subst as [HR HB]. split.
    + eapply Rel_equiv; [|exact HR].
      intros Z b. simpl. repeat rewrite aenv_app. unfold binds. simpl. rewrite !in_app_iff. simpl.
      tauto.
    + eapply Bwd_equiv; [|exact HB].
      intros Z b. simpl. repeat rewrite aenv_app. unfold binds. simpl. rewrite !in_app_iff. simpl.
      tauto.
Qed.

(* ---------- no_stvar ---------- *)
Lemma no_stvar_iff : forall Σ, no_stvar Σ <-> forall Z, ~ binds Z abind_stvar_empty Σ.
Proof.
  induction Σ as [|[x b] Σ IH]; simpl; split; intros H.
  - intros Z []. 
  - auto.
  - intros Z HZ. destruct HZ as [HZ|HZ].
    + injection HZ as Hx Hb. subst. simpl in H. contradiction.
    + destruct b; simpl in H; try contradiction; exact (proj1 IH H Z HZ).
  - destruct b; try (simpl; apply IH; intros Z HZ; apply (H Z); right; exact HZ).
    simpl. exfalso. apply (H x). left. reflexivity.
Qed.

(* ---------- the "move" reordering preserves well-formedness ---------- *)
Lemma aenv_move_iff : forall D G1 X Y,
  Equiv (awl_to_aenv (aworklist_cons_var (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) Y abind_etvar_empty))
        (awl_to_aenv (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros D G1 X Y Z b. simpl. repeat rewrite aenv_app. unfold binds. simpl. rewrite !in_app_iff. simpl. tauto.
Qed.

Lemma mv_old_new : forall D G1 X Y Z b,
  binds Z b (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))) ->
  binds Z b (awl_to_aenv (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros. rewrite aenv_app in *. unfold binds in *. simpl in *. rewrite in_app_iff in *. simpl in *. tauto.
Qed.

Lemma mv_new_old : forall D G1 X Y Z b,
  binds Z b (awl_to_aenv (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))) ->
  binds Z b (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))) \/ (Z = Y /\ b = abind_etvar_empty).
Proof.
  intros. rewrite aenv_app in *. unfold binds in *. simpl in *. rewrite in_app_iff in *. simpl in *.
  destruct H as [H|[H|[H|H]]]; try tauto. injection H as <- <-. tauto.
Qed.

Lemma mv_dom : forall D G1 X Y Z,
  Z `notin` dom (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))) -> Z <> Y ->
  Z `notin` dom (awl_to_aenv (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros D G1 X Y Z H1 H2 H3. apply in_dom_binds in H3. destruct H3 as [b Hb].
  apply mv_new_old in Hb. destruct Hb as [Hb|[Hb _]].
  - apply H1. eapply binds_dom; eauto.
  - congruence.
Qed.

Lemma mv_no_stvar : forall D G1 X Y,
  no_stvar (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))) ->
  no_stvar (awl_to_aenv (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros D G1 X Y H. rewrite no_stvar_iff in *. intros Z HZ. apply mv_new_old in HZ.
  destruct HZ as [HZ|[_ HZ]]; [apply (H Z); auto|discriminate].
Qed.

Lemma mv_inclctx : forall D G1 X Y,
  Y `notin` dom (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))) ->
  InclCtx (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)))
          (awl_to_aenv (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros D G1 X Y H. constructor.
  - apply mv_old_new.
  - intros Z HZ. apply mv_new_old in HZ. destruct HZ as [HZ|[-> _]]; [left; auto|right; auto].
Qed.

Lemma wf_awl_move : forall D G1 XX YY,
  wf_awl (aworklist_cons_var (awl_app D (aworklist_cons_var G1 XX abind_etvar_empty)) YY abind_etvar_empty) ->
  wf_awl (awl_app D (aworklist_cons_var (aworklist_cons_var G1 YY abind_etvar_empty) XX abind_etvar_empty)).
Proof.
  induction D as [|D' IH Z b|D' IH w]; intros G1 XX YY H.
  - simpl in *. destruct H as [[H1 [H2 _]] [H3 _]]. repeat split; auto; try fsetdec.
  - simpl in H. destruct H as [[Hw [Hz Hb]] [HY _]].
    assert (HY' : YY `notin` dom (awl_to_aenv (awl_app D' (aworklist_cons_var G1 XX abind_etvar_empty)))) by (simpl in HY; fsetdec).
    assert (Hold : wf_awl (aworklist_cons_var (awl_app D' (aworklist_cons_var G1 XX abind_etvar_empty)) YY abind_etvar_empty))
      by (simpl; auto).
    specialize (IH _ _ _ Hold).
    simpl. split; [exact IH|]. split.
    + apply mv_dom; [exact Hz | simpl in HY; fsetdec].
    + destruct b; auto using mv_no_stvar.
      destruct Hb as [Ha Hs]. split; auto using mv_no_stvar.
      eapply a_wf_typ_incl; [exact Ha|]. apply mv_old_new.
  - simpl in H. destruct H as [[Hw [Hwk Hs]] [HY _]].
    assert (Hold : wf_awl (aworklist_cons_var (awl_app D' (aworklist_cons_var G1 XX abind_etvar_empty)) YY abind_etvar_empty))
      by (simpl; auto).
    specialize (IH _ _ _ Hold).
    simpl. split; [exact IH|]. split.
    + eapply wf_work_incl; [|exact Hwk]. apply mv_inclctx; auto.
    + intros Hn. apply mv_no_stvar. auto.
Qed.

(* ---------- helper lemmas for Group D ---------- *)
Lemma Bwd_no_stvar : forall Σ Σ', Bwd Σ' Σ -> no_stvar Σ -> no_stvar Σ'.
Proof.
  intros Σ Σ' HB H. rewrite no_stvar_iff in *. intros Z HZ.
  destruct (HB _ _ HZ) as [b [Hc Hb]].
  destruct Hc as [E|[B [B' [E1 E2]]]]; [subst; apply (H Z); auto|discriminate].
Qed.

Lemma Bwd_dom : forall Σ Σ' Y, Bwd Σ' Σ -> Y `notin` dom Σ -> Y `notin` dom Σ'.
Proof.
  intros Σ Σ' Y HB Hn HI. apply in_dom_binds in HI. destruct HI as [b Hb].
  destruct (HB _ _ Hb) as [b0 [_ Hb0]]. apply Hn. eapply binds_dom; eauto.
Qed.

Lemma subst_ctx : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  a_mono_typ (awl_to_aenv Γ) A -> X `notin` ftvar_in_typ A ->
  SubstCtx X A (awl_to_aenv Γ) (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)).
Proof.
  intros Γ X A Γ1 Γ2 H Hm HX.
  destruct (subst_rel _ _ _ _ _ H) as [HR HB].
  constructor.
  - eapply subst_binds_X; eauto.
  - exact HR.
  - apply Bwd_EtvOK; auto.
  - eapply a_mono_lcn; eauto.
  - apply a_mono_wf. eapply a_mono_rel; eauto.
Qed.

(* ---------- subst_wf_awl ---------- *)
Lemma subst_wf_awl_aux : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  X `notin` ftvar_in_typ A -> wf_awl Γ -> a_mono_typ (awl_to_aenv Γ) A ->
  wf_awl (awl_app (subst_typ_in_aworklist A X Γ2) Γ1).
Proof.
  induction 1; intros HX Hwf Hm.
  - simpl in *. destruct Hwf as [? _]; auto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn [Hb Hs]]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_nv; [exact Hm|exact Hn|discriminate|discriminate]).
    pose proof (IHaworklist_subst HX Hw Hm') as IH.
    pose proof (subst_ctx _ _ _ _ _ H Hm' HX) as HC.
    destruct (subst_rel _ _ _ _ _ H) as [HR HB].
    simpl. split; [exact IH|]. split; [|split].
    + eapply Bwd_dom; eauto.
    + eapply sc_typ; eauto.
    + eapply Bwd_no_stvar; eauto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    pose proof (IHaworklist_subst HX Hw Hm') as IH.
    destruct (subst_rel _ _ _ _ _ H) as [HR HB].
    simpl. split; [exact IH|]. split.
    + eapply Bwd_dom; eauto.
    + eapply Bwd_no_stvar; eauto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn _]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    pose proof (IHaworklist_subst HX Hw Hm') as IH.
    destruct (subst_rel _ _ _ _ _ H) as [HR HB].
    simpl. split; [exact IH|]. split; [|auto].
    eapply Bwd_dom; eauto.
  - simpl in Hwf. destruct Hwf as [Hw [Hwk Hs]].
    pose proof (IHaworklist_subst HX Hw Hm) as IH.
    pose proof (subst_ctx _ _ _ _ _ H Hm HX) as HC.
    destruct (subst_rel _ _ _ _ _ H) as [HR HB].
    simpl. split; [exact IH|]. split.
    + eapply wf_work_subst; eauto.
    + rewrite is_sub_subst. intros Hn. eapply Bwd_no_stvar; eauto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn _]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    pose proof (IHaworklist_subst HX Hw Hm') as IH.
    destruct (subst_rel _ _ _ _ _ H) as [HR HB].
    simpl. split; [exact IH|]. split; [|auto].
    eapply Bwd_dom; eauto.
  - apply IHaworklist_subst; auto.
    + apply wf_awl_move; auto.
    + eapply a_mono_incl; [exact Hm|]. apply aenv_move_iff.
Qed.

Lemma subst_wf_awl : forall Γ X A Γ1 Γ2, wf_awl Γ -> a_mono_typ (awl_to_aenv Γ) A ->
  X `notin` ftvar_in_typ A ->
  aworklist_subst Γ X A Γ1 Γ2 -> wf_awl (awl_app (subst_typ_in_aworklist A X Γ2) Γ1).
Proof. intros. eapply subst_wf_awl_aux; eauto. Qed.

(* the hypothesis X `notin` ftvar_in_typ A cannot be dropped *)
Example subst_wf_awl_counterexample : exists Γ X A Γ1 Γ2,
  wf_awl Γ /\ a_mono_typ (awl_to_aenv Γ) A /\ aworklist_subst Γ X A Γ1 Γ2 /\
  ~ wf_awl (awl_app (subst_typ_in_aworklist A X Γ2) Γ1).
Proof.
  destruct (atom_fresh empty) as [X _].
  exists (aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
            (work_sub (typ_var_f X) typ_unit)), X, (typ_var_f X), aworklist_empty,
         (aworklist_cons_work aworklist_empty (work_sub (typ_var_f X) typ_unit)).
  split; [|split; [|split]].
  - simpl. split; [|split].
    + repeat split; fsetdec.
    + split; [apply a_wf_typ__etvar; left; reflexivity | constructor].
    + intros Hn. exfalso. apply Hn. exact I.
  - simpl. apply a_mono_typ__etvar. left; reflexivity.
  - constructor. constructor.
  - assert (Hs : subst_typ_in_typ (typ_var_f X) X (typ_var_f X) = typ_var_f X)
      by (simpl; destruct (eq_var (X:typvar) X); reflexivity).
    intros Hw. cbn [awl_app subst_typ_in_aworklist wf_awl awl_to_aenv wf_work subst_typ_in_work] in Hw.
    destruct Hw as [_ [[H _] _]]. rewrite Hs in H.
    inversion H; subst; match goal with H0 : binds _ _ nil |- _ => destruct H0 end.
Qed.

(* ---------- subst_exists ---------- *)
Lemma awl_decomp : forall Γ X, binds X abind_etvar_empty (awl_to_aenv Γ) ->
  exists D G1, Γ = awl_app D (aworklist_cons_var G1 X abind_etvar_empty).
Proof.
  induction Γ as [|Γ IH Y b|Γ IH w]; simpl; intros XX H.
  - destruct H.
  - destruct H as [H|H].
    + injection H as <- <-. exists aworklist_empty, Γ. reflexivity.
    + destruct (IH _ H) as [D [G1 E]]. exists (aworklist_cons_var D Y b), G1. simpl. rewrite E. reflexivity.
  - destruct (IH _ H) as [D [G1 E]]. exists (aworklist_cons_work D w), G1. simpl. rewrite E. reflexivity.
Qed.

Lemma subst_exists_aux : forall D G1 X A,
  wf_awl (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) ->
  X `notin` ftvar_in_typ A ->
  (forall Y, Y `in` ftvar_in_typ A ->
     binds Y abind_etvar_empty (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)))) ->
  exists Γ'1 Γ'2, aworklist_subst (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) X A Γ'1 Γ'2.
Proof.
  induction D as [|D' IH Z b|D' IH w]; intros G1 X A Hwf HX Hb.
  - exists G1, aworklist_empty. simpl. constructor.
  - simpl in Hwf. destruct Hwf as [Hw [Hz Hs]].
    assert (HZX : Z <> X).
    { intros ->. apply Hz. eapply binds_dom. rewrite aenv_app. apply binds_app_iff. right. left. reflexivity. }
    assert (Hb' : forall Y, Y `in` ftvar_in_typ A -> Y <> Z ->
      binds Y abind_etvar_empty (awl_to_aenv (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty)))).
    { intros Y HY HYZ. specialize (Hb Y HY). simpl in Hb. destruct Hb as [Hb|Hb]; [|auto].
      injection Hb as <- <-. congruence. }
    assert (HZA : b <> abind_etvar_empty -> Z `notin` ftvar_in_typ A).
    { intros Hne HZ. specialize (Hb Z HZ). simpl in Hb. destruct Hb as [Hb|Hb].
      - inversion Hb as [E]. congruence.
      - apply Hz. eapply binds_dom; eauto. }
    assert (Hb'' : b <> abind_etvar_empty -> forall Y, Y `in` ftvar_in_typ A ->
      binds Y abind_etvar_empty (awl_to_aenv (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty)))).
    { intros Hne Y HY. apply Hb'; auto. intros ->. apply (HZA Hne HY). }
    destruct b.
    + destruct (IH G1 X A Hw HX (Hb'' ltac:(discriminate))) as [Γ'1 [Γ'2 H]].
      exists Γ'1, (aworklist_cons_var Γ'2 Z abind_tvar_empty). simpl. apply a_ws__tvar_stay; auto.
      apply HZA; discriminate.
    + destruct (IH G1 X A Hw HX (Hb'' ltac:(discriminate))) as [Γ'1 [Γ'2 H]].
      exists Γ'1, (aworklist_cons_var Γ'2 Z abind_stvar_empty). simpl. apply a_ws__stvar_stay; auto.
      apply HZA; discriminate.
    + destruct (AtomSetImpl.mem Z (ftvar_in_typ A)) eqn:HZm; [pose proof (proj2 (AtomSetFacts.mem_iff _ _) HZm) as HZ|pose proof (proj2 (AtomSetFacts.not_mem_iff _ _) HZm) as HZ].
      * assert (Hwf' : wf_awl (aworklist_cons_var (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty)) Z abind_etvar_empty))
          by (simpl; auto).
        pose proof (wf_awl_move _ _ _ _ Hwf') as Hwn.
        destruct (IH (aworklist_cons_var G1 Z abind_etvar_empty) X A Hwn HX) as [Γ'1 [Γ'2 H]].
        { intros Y HY. destruct (eq_var Y Z) as [->|HYZ].
          - rewrite aenv_app. apply binds_app_iff. right. simpl. right. left. reflexivity.
          - apply mv_old_new. apply Hb'; auto. }
        exists Γ'1, Γ'2. simpl. eapply a_ws__etvar_move; eauto.
      * destruct (IH G1 X A Hw HX (fun Y HY => Hb' Y HY ltac:(intros ->; contradiction))) as [Γ'1 [Γ'2 H]].
        exists Γ'1, (aworklist_cons_var Γ'2 Z abind_etvar_empty). simpl. apply a_ws__etvar_stay; auto.
    + destruct (IH G1 X A Hw HX (Hb'' ltac:(discriminate))) as [Γ'1 [Γ'2 H]].
      exists Γ'1, (aworklist_cons_var Γ'2 Z (abind_var_typ A0)). simpl. apply a_ws__var_stay; auto.
  - simpl in Hwf. destruct Hwf as [Hw [Hwk Hs]].
    destruct (IH G1 X A Hw HX Hb) as [Γ'1 [Γ'2 H]].
    exists Γ'1, (aworklist_cons_work Γ'2 w). simpl. apply a_ws__work_stay; auto.
Qed.

Lemma subst_exists : forall Γ X A, wf_awl Γ -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X `notin` ftvar_in_typ A ->
  (forall Y, Y `in` ftvar_in_typ A -> binds Y abind_etvar_empty (awl_to_aenv Γ)) ->
  exists Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2.
Proof.
  intros Γ X A Hwf Hb HX HA.
  destruct (awl_decomp _ _ Hb) as [D [G1 ->]].
  apply subst_exists_aux; auto.
Qed.

(* ---------- θ_ok / tr facts ---------- *)
Lemma d_mono_app : forall Ψ T Ψ0, d_mono_typ Ψ T -> d_mono_typ (Ψ0 ++ Ψ) T.
Proof.
  induction 1; intros.
  - constructor.
  - constructor. apply binds_app_iff. right; assumption.
  - constructor; auto.
Qed.

Lemma θ_ok_app_r : forall θ D G, θ_ok θ (awl_app D G) -> θ_ok θ G.
Proof.
  induction D as [|D IH Z b|D IH w]; simpl; intros G H.
  - exact H.
  - destruct H as [H _]. apply IH; exact H.
  - apply IH; exact H.
Qed.

Lemma θ_ok_app_congr : forall θ D G G', θ_ok θ (awl_app D G) -> θ_ok θ G' -> tr θ G = tr θ G' ->
  θ_ok θ (awl_app D G').
Proof.
  induction D; simpl; intros G G' H H' E; auto.
  - destruct H as [H1 H2]. split; [eapply IHD; eauto|].
    assert (E2 : tr θ (awl_app D G) = tr θ (awl_app D G')) by (rewrite !tr_app, E; reflexivity).
    destruct ab; auto. rewrite <- E2. auto.
  - eapply IHD; eauto.
Qed.

Lemma d_mono_sub : forall θ Ψ A Y, d_mono_typ Ψ (apply θ A) -> Y `in` ftvar_in_typ A ->
  d_mono_typ Ψ (apply θ (typ_var_f Y)).
Proof.
  induction A; simpl; intros Y H HY; try fsetdec;
    try (inversion H; fail).
  - assert (Y = X) by fsetdec. subst. simpl. exact H.
  - inversion H; subst. apply union_iff in HY. destruct HY as [HY|HY]; eauto.
Qed.

Lemma tr_move : forall θ D G1 X Y,
  tr θ (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty)) =
  tr θ (aworklist_cons_var (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) Y abind_etvar_empty).
Proof. intros. simpl. rewrite !tr_app. simpl. reflexivity. Qed.

Lemma θ_ok_move_fwd : forall θ D G1 X Y A,
  lk X θ = Some (apply θ A) -> Y `in` ftvar_in_typ A ->
  θ_ok θ (aworklist_cons_var (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) Y abind_etvar_empty) ->
  θ_ok θ (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty)).
Proof.
  intros θ D G1 X Y A HX HY H. simpl in H. destruct H as [H [TY [HTY Hm]]].
  pose proof (θ_ok_app_r _ _ _ H) as H2. simpl in H2. destruct H2 as [H2 [TX [HTX Hm2]]].
  rewrite HX in HTX. injection HTX as <-.
  eapply θ_ok_app_congr; [exact H| |].
  - simpl. split; [split; [exact H2|] | ].
    + exists TY. split; [exact HTY|]. 
      pose proof (d_mono_sub θ _ _ _ Hm2 HY) as Hs. simpl in Hs. rewrite HTY in Hs. exact Hs.
    + exists (apply θ A). split; [exact HX|]. exact Hm2.
  - simpl. reflexivity.
Qed.

Lemma θ_ok_move_bwd : forall θ D G1 X Y,
  θ_ok θ (awl_app D (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty)) ->
  θ_ok θ (aworklist_cons_var (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) Y abind_etvar_empty).
Proof.
  intros θ D G1 X Y H.
  pose proof (θ_ok_app_r _ _ _ H) as H2. simpl in H2. destruct H2 as [[H2 [TY [HTY Hm]]] [TX [HTX Hm2]]].
  assert (Hc : θ_ok θ (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))).
  { eapply θ_ok_app_congr; [exact H| |].
    - simpl. split; [exact H2|]. exists TX. split; [exact HTX|exact Hm2].
    - simpl. reflexivity. }
  simpl. split; [exact Hc|]. exists TY. split; [exact HTY|].
  rewrite tr_app, denv_app. simpl. apply d_mono_app. exact Hm.
Qed.

Lemma lk_extend_neq : forall θ (X Y:atom) T, Y <> X -> lk Y ((X,T)::θ) = lk Y θ.
Proof. intros. simpl. destruct (eq_var Y X); [congruence|reflexivity]. Qed.

Lemma lk_extend_eq : forall θ (X:atom) T, lk X ((X,T)::θ) = Some T.
Proof. intros. simpl. destruct (eq_var X X); [reflexivity|congruence]. Qed.

(* substitution of the solution *)
Lemma apply_extend : forall θ (X:typvar) A B,
  apply ((X, apply θ A)::θ) B = apply θ (subst_typ_in_typ A X B).
Proof.
  induction B; cbn [apply subst_typ_in_typ]; try reflexivity; try (rewrite IHB1, IHB2; reflexivity).
  - destruct (eq_var X0 X) as [->|n].
    + rewrite lk_extend_eq. reflexivity.
    + rewrite lk_extend_neq; auto.
  - rewrite IHB; reflexivity.
Qed.

Lemma lc_subst_extend : forall θ (X:atom) T, lc_subst θ -> lcn 0 T -> lc_subst ((X,T)::θ).
Proof.
  intros θ X T H HT Z T0 HZ. simpl in HZ. destruct (eq_var Z X).
  - injection HZ as <-. auto.
  - eapply H; eauto.
Qed.

Lemma subst_neq : forall Γ X A Γ1 Γ2 Y, aworklist_subst Γ X A Γ1 Γ2 ->
  Y `notin` dom (awl_to_aenv Γ) -> Y <> X.
Proof.
  intros Γ X A Γ1 Γ2 Y H Hn ->. apply Hn. eapply binds_dom. eapply subst_binds_X; eauto.
Qed.

(* ---------- tr_subst_C ---------- *)
Lemma tr_subst_C_aux : forall Γ X A Γ1 Γ2 θ, aworklist_subst Γ X A Γ1 Γ2 ->
  wf_awl Γ -> a_mono_typ (awl_to_aenv Γ) A -> X `notin` ftvar_in_typ A ->
  θ_ok θ Γ -> lk X θ = Some (apply θ A) ->
  θ_ok θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) /\
  tr θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) = tr θ Γ.
Proof.
  intros Γ X A Γ1 Γ2 θ H. revert θ. induction H; intros θ Hwf Hm HX Hok Hlk.
  - simpl in *. destruct Hok as [Hok _]. auto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn [Hb Hs]]]. simpl in Hok. destruct Hok as [Hok Hnone].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_nv; [exact Hm|exact Hn|discriminate|discriminate]).
    destruct (IHaworklist_subst θ Hw Hm' HX Hok Hlk) as [IH1 IH2].
    simpl. split; [split; auto|]. rewrite IH2, apply_subst_eq; auto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]]. simpl in Hok. destruct Hok as [Hok Hnone].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    destruct (IHaworklist_subst θ Hw Hm' HX Hok Hlk) as [IH1 IH2].
    simpl. split; [split; auto|]. rewrite IH2. reflexivity.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]]. simpl in Hok. destruct Hok as [Hok Hnone].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    destruct (IHaworklist_subst θ Hw Hm' HX Hok Hlk) as [IH1 IH2].
    simpl. split; [split; auto|]. rewrite IH2. reflexivity.
  - simpl in Hwf. destruct Hwf as [Hw [Hwk Hs]]. simpl in Hok.
    destruct (IHaworklist_subst θ Hw Hm HX Hok Hlk) as [IH1 IH2].
    simpl. split; [exact IH1|]. rewrite IH2.
    f_equal. symmetry. eapply apply_work_subst; [|eapply subst_binds_X; eauto|exact Hwk].
    intros B. symmetry. apply apply_subst_eq; auto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]]. simpl in Hok. destruct Hok as [Hok [T [HT Hmo]]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    destruct (IHaworklist_subst θ Hw Hm' HX Hok Hlk) as [IH1 IH2].
    simpl. split; [|exact IH2]. split; [exact IH1|]. exists T. split; [exact HT|]. rewrite IH2. exact Hmo.
  - assert (Hwn := wf_awl_move _ _ _ _ Hwf).
    assert (Hmn : a_mono_typ (awl_to_aenv (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty))) A)
      by (eapply a_mono_incl; [exact Hm|]; apply aenv_move_iff).
    assert (Hokn := θ_ok_move_fwd _ _ _ _ _ _ Hlk H1 Hok).
    destruct (IHaworklist_subst θ Hwn Hmn HX Hokn Hlk) as [IH1 IH2].
    split; [exact IH1|]. rewrite IH2. apply tr_move.
Qed.

Lemma tr_subst_C : forall Γ X A Γ1 Γ2 θ, aworklist_subst Γ X A Γ1 Γ2 ->
  wf_awl Γ -> a_mono_typ (awl_to_aenv Γ) A -> X `notin` ftvar_in_typ A ->
  lc_subst θ -> θ_ok θ Γ -> lk X θ = Some (apply θ A) ->
  θ_ok θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) /\
  tr θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) = tr θ Γ.
Proof. intros. eapply tr_subst_C_aux; eauto. Qed.

(* ---------- tr_subst_S ---------- *)
Lemma tr_subst_S_aux : forall Γ (X:atom) A Γ1 Γ2 θ, aworklist_subst Γ X A Γ1 Γ2 ->
  wf_awl Γ -> a_mono_typ (awl_to_aenv Γ) A -> X `notin` ftvar_in_typ A ->
  lc_subst θ -> θ_ok θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) ->
  θ_ok ((X, apply θ A)::θ) Γ /\
  tr ((X, apply θ A)::θ) Γ = tr θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1).
Proof.
  intros Γ X A Γ1 Γ2 θ H. induction H; intros Hwf Hm HX Hlc Hok.
  - simpl in Hwf. destruct Hwf as [Hw [Hn _]]. simpl in Hm. simpl in Hok.
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A) by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    pose proof (a_mono_lcn _ _ Hm) as HA.
    destruct (tr_extend Γ θ X (apply θ A) Hw Hlc Hn (apply_lcn θ A 0 Hlc HA)) as [E1 E2].
    simpl. split; [|exact E1]. split; [apply E2; exact Hok|].
    exists (apply θ A). split; [change (lk X ((X, apply θ A)::θ) = Some (apply θ A)); apply lk_extend_eq|]. rewrite E1.
    eapply tr_mono; eauto.
  - simpl in Hwf. destruct Hwf as [Hw [Hn [Hb Hs]]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_nv; [exact Hm|exact Hn|discriminate|discriminate]).
    simpl in Hok. destruct Hok as [Hok Hnone].
    destruct (IHaworklist_subst Hw Hm' HX Hlc Hok) as [IH1 IH2].
    pose proof (subst_neq _ _ _ _ _ _ H Hn) as HYX.
    simpl. split; [split; [exact IH1|]|].
    + exact (eq_trans (lk_extend_neq θ X Y _ ltac:(assumption)) Hnone).
    + rewrite IH2, apply_extend. reflexivity.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    simpl in Hok. destruct Hok as [Hok Hnone].
    destruct (IHaworklist_subst Hw Hm' HX Hlc Hok) as [IH1 IH2].
    simpl. split; [split; [exact IH1|]|].
    + exact (eq_trans (lk_extend_neq θ X Y _ ltac:(assumption)) Hnone).
    + rewrite IH2. reflexivity.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    simpl in Hok. destruct Hok as [Hok Hnone].
    destruct (IHaworklist_subst Hw Hm' HX Hlc Hok) as [IH1 IH2].
    simpl. split; [split; [exact IH1|]|].
    + exact (eq_trans (lk_extend_neq θ X Y _ ltac:(assumption)) Hnone).
    + rewrite IH2. reflexivity.
  - simpl in Hwf. destruct Hwf as [Hw [Hwk Hs]]. simpl in Hok.
    destruct (IHaworklist_subst Hw Hm HX Hlc Hok) as [IH1 IH2].
    simpl. split; [exact IH1|]. rewrite IH2.
    f_equal. eapply apply_work_subst; [|eapply subst_binds_X; eauto|exact Hwk].
    intros B. apply apply_extend.
  - simpl in Hwf. destruct Hwf as [Hw [Hn Hs]].
    assert (Hm' : a_mono_typ (awl_to_aenv Γ) A)
      by (eapply a_mono_strengthen_fresh; [exact Hm|assumption]).
    simpl in Hok. destruct Hok as [Hok [T [HT Hmo]]].
    destruct (IHaworklist_subst Hw Hm' HX Hlc Hok) as [IH1 IH2].
    simpl. split; [|exact IH2]. split; [exact IH1|]. exists T. split.
    + exact (eq_trans (lk_extend_neq θ X Y _ ltac:(assumption)) HT).
    + rewrite IH2. exact Hmo.
  - assert (Hwn := wf_awl_move _ _ _ _ Hwf).
    assert (Hmn : a_mono_typ (awl_to_aenv (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty))) A)
      by (eapply a_mono_incl; [exact Hm|]; apply aenv_move_iff).
    destruct (IHaworklist_subst Hwn Hmn HX Hlc Hok) as [IH1 IH2].
    split; [apply θ_ok_move_bwd; exact IH1|]. rewrite <- IH2. symmetry. apply tr_move.
Qed.

Lemma tr_subst_S : forall Γ X A Γ1 Γ2 θ, aworklist_subst Γ X A Γ1 Γ2 ->
  wf_awl Γ -> a_mono_typ (awl_to_aenv Γ) A -> X `notin` ftvar_in_typ A ->
  lc_subst θ -> θ_ok θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) ->
  exists θ', lc_subst θ' /\ θ_ok θ' Γ /\ lk X θ' = Some (apply θ' A) /\
    tr θ' Γ = tr θ (awl_app (subst_typ_in_aworklist A X Γ2) Γ1).
Proof.
  intros Γ X A Γ1 Γ2 θ H Hwf Hm HX Hlc Hok.
  destruct (tr_subst_S_aux _ _ _ _ _ _ H Hwf Hm HX Hlc Hok) as [H1 H2].
  exists ((X, apply θ A)::θ). split; [|split; [exact H1|split; [|exact H2]]].
  - apply lc_subst_extend; auto. apply apply_lcn; auto. eapply a_mono_lcn; eauto.
  - rewrite lk_extend_eq. f_equal.
    rewrite apply_extend. rewrite subst_typ_fresh; auto.
Qed.

(* ---------- C1_subst_exists: the version for the completeness direction ---------- *)
Lemma ftvar_apply_none : forall θ A Z, Z `in` ftvar_in_typ A -> lk Z θ = None ->
  Z `in` ftvar_in_typ (apply θ A).
Proof.
  induction A; simpl; intros Z HZ Hlk; try fsetdec.
  - assert (Z = X) by fsetdec. subst. rewrite Hlk. simpl. fsetdec.
  - apply union_iff in HZ. destruct HZ as [H|H]; [pose proof (IHA1 _ H Hlk)|pose proof (IHA2 _ H Hlk)]; fsetdec.
  - apply IHA; auto.
  - apply union_iff in HZ. destruct HZ as [H|H]; [pose proof (IHA1 _ H Hlk)|pose proof (IHA2 _ H Hlk)]; fsetdec.
  - apply union_iff in HZ. destruct HZ as [H|H]; [pose proof (IHA1 _ H Hlk)|pose proof (IHA2 _ H Hlk)]; fsetdec.
Qed.

Lemma d_mono_ftvar : forall Ψ T, d_mono_typ Ψ T -> forall Z, Z `in` ftvar_in_typ T ->
  binds Z dbind_tvar_empty Ψ.
Proof.
  induction 1; simpl; intros Z HZ; try fsetdec.
  - assert (Z = X) by fsetdec. subst. auto.
  - apply union_iff in HZ. destruct HZ; auto.
Qed.

Lemma denv_tr_dom : forall θ G, dom (awl_to_denv (tr θ G)) [<=] dom (awl_to_aenv G).
Proof.
  induction G as [|G IH Y b|G IH w]; simpl.
  - fsetdec.
  - destruct b; simpl; fsetdec.
  - exact IH.
Qed.

Lemma C1_aux : forall θ D G1 X A,
  wf_awl (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) ->
  θ_ok θ (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) ->
  a_mono_typ (awl_to_aenv (awl_app D (aworklist_cons_var G1 X abind_etvar_empty))) A ->
  X `notin` ftvar_in_typ A -> lk X θ = Some (apply θ A) ->
  exists Γ'1 Γ'2, aworklist_subst (awl_app D (aworklist_cons_var G1 X abind_etvar_empty)) X A Γ'1 Γ'2.
Proof.
  intros θ. induction D as [|D' IH Z b|D' IH w]; intros G1 X A Hwf Hok Hm HX Hlk.
  - exists G1, aworklist_empty. simpl. constructor.
  - simpl in Hwf. destruct Hwf as [Hw [Hz Hs]].
    simpl in Hm.
    assert (HZX : Z <> X).
    { intros ->. apply Hz. eapply binds_dom. rewrite aenv_app. apply binds_app_iff. right. left. reflexivity. }
    destruct b.
    + (* tvar *)
      simpl in Hok. destruct Hok as [Hok Hnone].
      assert (HZA : Z `notin` ftvar_in_typ A).
      { intros HZ. pose proof (θ_ok_app_r _ _ _ Hok) as H2. simpl in H2.
        destruct H2 as [_ [T [HT Hmo]]]. rewrite Hlk in HT. injection HT as <-.
        pose proof (ftvar_apply_none θ A Z HZ Hnone) as H3.
        pose proof (d_mono_ftvar _ _ Hmo _ H3) as H4.
        apply binds_In in H4. pose proof (denv_tr_dom θ G1) as H5.
        apply Hz. rewrite aenv_app. rewrite dom_app. simpl. fsetdec. }
      assert (Hm' : a_mono_typ (awl_to_aenv (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty))) A)
        by (eapply a_mono_strengthen_fresh; [exact Hm|exact HZA]).
      destruct (IH G1 X A Hw Hok Hm' HX Hlk) as [Γ'1 [Γ'2 H]].
      exists Γ'1, (aworklist_cons_var Γ'2 Z abind_tvar_empty). simpl. apply a_ws__tvar_stay; auto.
    + (* stvar *)
      simpl in Hok. destruct Hok as [Hok Hnone].
      assert (HZA : Z `notin` ftvar_in_typ A).
      { intros HZ. destruct (a_mono_ftvar _ _ Hm Z HZ) as [Hb|Hb];
          (destruct Hb as [Hb|Hb]; [discriminate|apply Hz; eapply binds_dom; eauto]). }
      assert (Hm' : a_mono_typ (awl_to_aenv (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty))) A)
        by (eapply a_mono_strengthen_fresh; [exact Hm|exact HZA]).
      destruct (IH G1 X A Hw Hok Hm' HX Hlk) as [Γ'1 [Γ'2 H]].
      exists Γ'1, (aworklist_cons_var Γ'2 Z abind_stvar_empty). simpl. apply a_ws__stvar_stay; auto.
    + (* etvar *)
      simpl in Hok. destruct Hok as [Hok [T [HT Hmo]]].
      destruct (AtomSetImpl.mem Z (ftvar_in_typ A)) eqn:HZm;
        [pose proof (proj2 (AtomSetFacts.mem_iff _ _) HZm) as HZ|pose proof (proj2 (AtomSetFacts.not_mem_iff _ _) HZm) as HZ].
      * assert (Hwf' : wf_awl (aworklist_cons_var (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty)) Z abind_etvar_empty))
          by (simpl; auto).
        pose proof (wf_awl_move _ _ _ _ Hwf') as Hwn.
        assert (Hmn : a_mono_typ (awl_to_aenv (awl_app D' (aworklist_cons_var (aworklist_cons_var G1 Z abind_etvar_empty) X abind_etvar_empty))) A)
          by (eapply a_mono_incl; [exact Hm|]; apply aenv_move_iff).
        assert (Hokn : θ_ok θ (awl_app D' (aworklist_cons_var (aworklist_cons_var G1 Z abind_etvar_empty) X abind_etvar_empty)))
          by (apply θ_ok_move_fwd with (A := A); [exact Hlk|exact HZ|simpl; split; [exact Hok|exists T; auto]]).
        destruct (IH (aworklist_cons_var G1 Z abind_etvar_empty) X A Hwn Hokn Hmn HX Hlk) as [Γ'1 [Γ'2 H]].
        exists Γ'1, Γ'2. simpl. eapply a_ws__etvar_move; eauto.
      * assert (Hm' : a_mono_typ (awl_to_aenv (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty))) A)
          by (eapply a_mono_strengthen_fresh; [exact Hm|exact HZ]).
        destruct (IH G1 X A Hw Hok Hm' HX Hlk) as [Γ'1 [Γ'2 H]].
        exists Γ'1, (aworklist_cons_var Γ'2 Z abind_etvar_empty). simpl. apply a_ws__etvar_stay; auto.
    + (* var_typ *)
      simpl in Hok. destruct Hok as [Hok Hnone].
      assert (Hm' : a_mono_typ (awl_to_aenv (awl_app D' (aworklist_cons_var G1 X abind_etvar_empty))) A)
        by (eapply a_mono_strengthen_nv; [exact Hm|exact Hz|discriminate|discriminate]).
      destruct (IH G1 X A Hw Hok Hm' HX Hlk) as [Γ'1 [Γ'2 H]].
      exists Γ'1, (aworklist_cons_var Γ'2 Z (abind_var_typ A0)). simpl. apply a_ws__var_stay; auto.
  - simpl in Hwf. destruct Hwf as [Hw [Hwk Hs]]. simpl in Hok, Hm.
    destruct (IH G1 X A Hw Hok Hm HX Hlk) as [Γ'1 [Γ'2 H]].
    exists Γ'1, (aworklist_cons_work Γ'2 w). simpl. apply a_ws__work_stay; auto.
Qed.

Lemma C1_subst_exists : forall Γ θ X A, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> a_mono_typ (awl_to_aenv Γ) A ->
  X `notin` ftvar_in_typ A -> lk X θ = Some (apply θ A) ->
  exists Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2.
Proof.
  intros Γ θ X A Hwf Hlc Hok Hb Hm HX Hlk.
  destruct (awl_decomp _ _ Hb) as [D [G1 ->]].
  eapply C1_aux; eauto.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ================= locally nameless helpers (via lcn) ================= *)

Lemma w3_lcn_mono : forall A k j, k <= j -> lcn k A -> lcn j A.
Proof.
  induction A; simpl; intros k j Hkj H; try tauto; try lia.
  - destruct H; split; eauto.
  - eapply IHA; [|exact H]; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma w3_open_closed : forall A k j C, lcn j A -> j <= k -> open_typ_wrt_typ_rec k C A = A.
Proof.
  induction A; simpl; intros k j C H Hjk; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - erewrite IHA; eauto; lia.
  - destruct H; erewrite IHA1, IHA2; eauto.
  - destruct H; erewrite IHA1, IHA2; eauto.
Qed.

Lemma w3_subst_lcn : forall A X B k, lcn k A -> lcn 0 B -> lcn k (subst_typ_in_typ B X A).
Proof.
  induction A; simpl; intros XX B k H HB; try tauto.
  - destruct (eq_var X XX); simpl; auto. eapply w3_lcn_mono; [|exact HB]. lia.
  - destruct H; split; eauto.
  - eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma w3_subst_open_var : forall A X Y B k, Y <> X -> lcn 0 B ->
  subst_typ_in_typ B X (open_typ_wrt_typ_rec k (typ_var_f Y) A)
  = open_typ_wrt_typ_rec k (typ_var_f Y) (subst_typ_in_typ B X A).
Proof.
  induction A; simpl; intros XX Y B k HY HB; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    destruct (eq_var Y XX); [congruence|reflexivity].
  - destruct (eq_var X XX); simpl.
    + symmetry. eapply w3_open_closed; [exact HB|lia].
    + reflexivity.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
Qed.

Lemma w3_subst_intro : forall A X B k, X `notin` ftvar_in_typ A ->
  open_typ_wrt_typ_rec k B A = subst_typ_in_typ B X (open_typ_wrt_typ_rec k (typ_var_f X) A).
Proof.
  induction A; simpl; intros XX B k HX; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    match goal with |- context [if ?c then _ else _] => destruct c end; [reflexivity|congruence].
  - destruct (eq_var X XX); [subst; fsetdec|reflexivity].
  - rewrite <- IHA1, <- IHA2; auto.
  - rewrite <- IHA; auto.
  - rewrite <- IHA1, <- IHA2; auto.
  - rewrite <- IHA1, <- IHA2; auto.
Qed.

(* free type variables and opening *)
Lemma w3_ftv_open_sub : forall A k Y, ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec k (typ_var_f Y) A).
Proof.
  induction A; simpl; intros k Y; try fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - apply IHA.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
Qed.

Lemma w3_ftv_open_sup : forall A k Y, ftvar_in_typ (open_typ_wrt_typ_rec k (typ_var_f Y) A) [<=] ftvar_in_typ A \u singleton Y.
Proof.
  induction A; simpl; intros k Y; try fsetdec.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - apply IHA.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
  - specialize (IHA1 k Y); specialize (IHA2 k Y); fsetdec.
Qed.

(* ================= a_wf_typ ================= *)

Lemma w3_wf_lcn : forall Σ A, a_wf_typ Σ A -> lcn 0 A.
Proof.
  induction 1; simpl; try tauto.
  destruct (atom_fresh L) as [X HX].
  apply (proj1 (lcn_open_rec A 0 X)). apply H1; auto.
Qed.

Definition w3_tmono (Σ Σ' : aenv) : Prop :=
  forall x, (binds x abind_tvar_empty Σ -> binds x abind_tvar_empty Σ') /\
            (binds x abind_stvar_empty Σ -> binds x abind_stvar_empty Σ') /\
            (binds x abind_etvar_empty Σ -> binds x abind_etvar_empty Σ').

Lemma w3_tmono_cons : forall Σ Σ' y b, w3_tmono Σ Σ' -> w3_tmono ((y,b)::Σ) ((y,b)::Σ').
Proof.
  intros Σ Σ' y b H x. destruct (H x) as [H1 [H2 H3]].
  repeat split; intros Hb; apply binds_cons_iff in Hb; apply binds_cons_iff;
    destruct Hb as [Hb|Hb]; auto.
Qed.

Lemma w3_tmono_incl : forall Σ Σ', (forall x b, binds x b Σ -> binds x b Σ') -> w3_tmono Σ Σ'.
Proof. intros Σ Σ' H x. repeat split; intros; apply H; auto. Qed.

Lemma w3_tmono_var : forall Σ1 x T Σ2 x' T',
  w3_tmono (Σ1 ++ (x, abind_var_typ T) :: Σ2) (Σ1 ++ (x', abind_var_typ T') :: Σ2).
Proof.
  intros Σ1 x T Σ2 x' T' y. repeat split; intros Hb; apply binds_app_iff in Hb; apply binds_app_iff;
    destruct Hb as [Hb|Hb]; auto; right; apply binds_cons_iff in Hb; apply binds_cons_iff;
    destruct Hb as [[? ?]|Hb]; auto; discriminate.
Qed.

Lemma w3_wf_typ_weak : forall Σ A, a_wf_typ Σ A -> forall Σ', w3_tmono Σ Σ' -> a_wf_typ Σ' A.
Proof.
  induction 1; intros Σ' Hm; try (constructor; fail).
  - apply a_wf_typ__tvar. apply (proj1 (Hm X)); auto.
  - apply a_wf_typ__stvar. apply (proj1 (proj2 (Hm X))); auto.
  - apply a_wf_typ__etvar. apply (proj2 (proj2 (Hm X))); auto.
  - constructor; auto.
  - eapply a_wf_typ__all with (L := L); auto.
    intros X HX. apply H1; auto. apply w3_tmono_cons; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma w3_wf_typ_weak_incl : forall Σ A, a_wf_typ Σ A ->
  forall Σ', (forall x b, binds x b Σ -> binds x b Σ') -> a_wf_typ Σ' A.
Proof. intros. eapply w3_wf_typ_weak; eauto using w3_tmono_incl. Qed.

Lemma w3_wf_typ_cons : forall Σ A y b, a_wf_typ Σ A -> a_wf_typ ((y,b)::Σ) A.
Proof.
  intros. eapply w3_wf_typ_weak_incl; [eassumption|].
  intros. apply binds_cons_iff. auto.
Qed.

Lemma w3_ftv_wf : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] dom Σ.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - destruct (atom_fresh (L \u ftvar_in_typ A)) as [X HX].
    assert (H2 := H1 X ltac:(fsetdec)).
    assert (H3 := w3_ftv_open_sub A 0 X).
    unfold open_typ_wrt_typ in H2. simpl in H2. fsetdec.
Qed.

Lemma w3_s_in_subst : forall Y D, s_in Y D -> forall X B, lcn 0 B -> Y <> X ->
  s_in Y (subst_typ_in_typ B X D).
Proof.
  induction 1; intros XX B HB HY; simpl.
  - destruct (eq_var X XX); [congruence|constructor].
  - constructor; auto. apply (proj2 (lc_typ_iff_lcn _)). apply w3_subst_lcn; auto. apply (proj1 (lc_typ_iff_lcn _)); auto.
  - apply s_in__arrow2; auto. apply (proj2 (lc_typ_iff_lcn _)). apply w3_subst_lcn; auto. apply (proj1 (lc_typ_iff_lcn _)); auto.
  - apply s_in__all with (L := L \u singleton XX). intros Y0 HY0.
    unfold open_typ_wrt_typ; rewrite <- w3_subst_open_var; auto.
    apply H0; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma w3_wf_subst : forall Σ0 D, a_wf_typ Σ0 D ->
  forall Σ1 X Σ2 B, Σ0 = Σ1 ++ (X, abind_tvar_empty) :: Σ2 ->
  a_wf_typ (Σ1 ++ Σ2) B -> a_wf_typ (Σ1 ++ Σ2) (subst_typ_in_typ B X D).
Proof.
  induction 1; intros Σ1 XX Σ2 B Heq HB; subst; simpl; try (constructor; fail).
  - destruct (eq_var X XX); auto.
    apply a_wf_typ__tvar. apply binds_app_iff in H. apply binds_app_iff.
    destruct H as [H|H]; [left; auto|right].
    apply binds_cons_iff in H. destruct H as [[? ?]|H]; [congruence|auto].
  - destruct (eq_var X XX); auto.
    apply a_wf_typ__stvar. apply binds_app_iff in H. apply binds_app_iff.
    destruct H as [H|H]; [left; auto|right].
    apply binds_cons_iff in H. destruct H as [[? ?]|H]; [congruence|auto].
  - destruct (eq_var X XX); auto.
    apply a_wf_typ__etvar. apply binds_app_iff in H. apply binds_app_iff.
    destruct H as [H|H]; [left; auto|right].
    apply binds_cons_iff in H. destruct H as [[? ?]|H]; [congruence|auto].
  - constructor; eauto.
  - assert (Hl : lcn 0 B) by (eapply w3_wf_lcn; eauto).
    apply a_wf_typ__all with (L := L \u singleton XX).
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- w3_subst_open_var; try fsetdec; auto.
      apply w3_s_in_subst; try fsetdec; auto.
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- w3_subst_open_var; try fsetdec; auto.
      apply (H1 Y ltac:(fsetdec) ((Y, abind_tvar_empty) :: Σ1) XX Σ2 B); auto.
      apply w3_wf_typ_cons; auto.
  - constructor; eauto.
  - constructor; eauto.
Qed.

Lemma w3_wf_open : forall Σ A B, a_wf_typ Σ (typ_all A) -> a_wf_typ Σ B ->
  a_wf_typ Σ (open_typ_wrt_typ A B).
Proof.
  intros Σ A B H HB. inversion H; subst.
  destruct (atom_fresh (L \u ftvar_in_typ A \u dom Σ)) as [X HX].
  assert (Hw := w3_wf_subst _ _ (H3 X ltac:(fsetdec)) nil X Σ B eq_refl HB).
  simpl in Hw. unfold open_typ_wrt_typ.
  rewrite (w3_subst_intro A X B 0) by fsetdec. auto.
Qed.

(* instantiate with a variable bound by b in the extended environment *)
Lemma w3_wf_open_var : forall Σ A X b, a_wf_typ Σ (typ_all A) ->
  a_wf_typ ((X,b)::Σ) (typ_var_f X) ->
  a_wf_typ ((X,b)::Σ) (open_typ_wrt_typ A (typ_var_f X)).
Proof.
  intros Σ A X b H HB.
  eapply w3_wf_open; [|exact HB].
  apply w3_wf_typ_cons with (y := X) (b := b) in H. auto.
Qed.

(* ================= expressions: renaming / substitution helpers ================= *)

Fixpoint w3_fv (e:exp) : atoms :=
  match e with
  | exp_unit | exp_var_b _ => {}
  | exp_var_f x => singleton x
  | exp_abs e1 | exp_tabs e1 | exp_tapp e1 _ | exp_anno e1 _ => w3_fv e1
  | exp_app e1 e2 => w3_fv e1 \u w3_fv e2
  end.

(* rename the term variable x to x' *)
Fixpoint w3_rn (x' x:atom) (e:exp) : exp :=
  match e with
  | exp_unit => exp_unit
  | exp_var_b n => exp_var_b n
  | exp_var_f y => if @eq_dec atom _ y x then exp_var_f x' else exp_var_f y
  | exp_abs e1 => exp_abs (w3_rn x' x e1)
  | exp_app e1 e2 => exp_app (w3_rn x' x e1) (w3_rn x' x e2)
  | exp_tabs e1 => exp_tabs (w3_rn x' x e1)
  | exp_tapp e1 A => exp_tapp (w3_rn x' x e1) A
  | exp_anno e1 A => exp_anno (w3_rn x' x e1) A
  end.

Lemma w3_rn_open_exp : forall e k x' x y, y <> x ->
  w3_rn x' x (open_exp_wrt_exp_rec k (exp_var_f y) e) = open_exp_wrt_exp_rec k (exp_var_f y) (w3_rn x' x e).
Proof.
  induction e; simpl; intros k x' xx y Hy; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    destruct (@eq_dec atom _ y xx); [congruence|reflexivity].
  - destruct (@eq_dec atom _ x xx); reflexivity.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
  - rewrite IHe; auto.
  - rewrite IHe; auto.
Qed.

Lemma w3_rn_open_typ : forall e k x' x A,
  w3_rn x' x (open_exp_wrt_typ_rec k A e) = open_exp_wrt_typ_rec k A (w3_rn x' x e).
Proof.
  induction e; simpl; intros k x' xx AA; try reflexivity;
    try (rewrite IHe; reflexivity).
  - destruct (@eq_dec atom _ x xx); reflexivity.
  - rewrite IHe1, IHe2; reflexivity.
Qed.

Lemma w3_rn_intro : forall e k x' x, x `notin` w3_fv e ->
  open_exp_wrt_exp_rec k (exp_var_f x') e = w3_rn x' x (open_exp_wrt_exp_rec k (exp_var_f x) e).
Proof.
  induction e; simpl; intros k x' xx Hx; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    destruct (@eq_dec atom _ xx xx); [reflexivity|congruence].
  - destruct (@eq_dec atom _ x xx); [subst; fsetdec|reflexivity].
  - rewrite <- IHe; auto.
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe; auto.
  - rewrite <- IHe; auto.
  - rewrite <- IHe; auto.
Qed.

Lemma w3_tsub_open_exp : forall e k B X y,
  subst_typ_in_exp B X (open_exp_wrt_exp_rec k (exp_var_f y) e)
  = open_exp_wrt_exp_rec k (exp_var_f y) (subst_typ_in_exp B X e).
Proof.
  induction e; simpl; intros k B X y; try reflexivity;
    try (rewrite IHe; reflexivity).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - rewrite IHe1, IHe2; reflexivity.
Qed.

Lemma w3_tsub_open_typ : forall e k B X Y, Y <> X -> lcn 0 B ->
  subst_typ_in_exp B X (open_exp_wrt_typ_rec k (typ_var_f Y) e)
  = open_exp_wrt_typ_rec k (typ_var_f Y) (subst_typ_in_exp B X e).
Proof.
  induction e; simpl; intros k B X Y HY HB; try reflexivity;
    try (rewrite IHe; auto; reflexivity).
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe, w3_subst_open_var; auto.
  - rewrite IHe, w3_subst_open_var; auto.
Qed.

Lemma w3_tsub_intro_exp : forall e k B X, X `notin` ftvar_in_exp e ->
  open_exp_wrt_typ_rec k B e = subst_typ_in_exp B X (open_exp_wrt_typ_rec k (typ_var_f X) e).
Proof.
  induction e; simpl; intros k B X HX; try reflexivity;
    try (rewrite <- IHe; auto; reflexivity).
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe, <- w3_subst_intro; auto.
  - rewrite <- IHe, <- w3_subst_intro; auto.
Qed.

Lemma w3_ftv_exp_open_exp : forall e k y,
  ftvar_in_exp (open_exp_wrt_exp_rec k (exp_var_f y) e) = ftvar_in_exp e.
Proof.
  induction e; simpl; intros k y; try reflexivity; try (rewrite IHe; reflexivity).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - rewrite IHe1, IHe2; reflexivity.
Qed.

Lemma w3_ftv_exp_open_typ_sub : forall e k Y,
  ftvar_in_exp e [<=] ftvar_in_exp (open_exp_wrt_typ_rec k (typ_var_f Y) e).
Proof.
  induction e; simpl; intros k Y; try fsetdec.
  - apply IHe.
  - specialize (IHe1 k Y); specialize (IHe2 k Y); fsetdec.
  - apply IHe.
  - specialize (IHe k Y); specialize (w3_ftv_open_sub A k Y); fsetdec.
  - specialize (IHe k Y); specialize (w3_ftv_open_sub A k Y); fsetdec.
Qed.

Lemma w3_ftv_exp_open_typ_sup : forall e k Y,
  ftvar_in_exp (open_exp_wrt_typ_rec k (typ_var_f Y) e) [<=] ftvar_in_exp e \u singleton Y.
Proof.
  induction e; simpl; intros k Y; try fsetdec.
  - apply IHe.
  - specialize (IHe1 k Y); specialize (IHe2 k Y); fsetdec.
  - apply IHe.
  - specialize (IHe k Y); specialize (w3_ftv_open_sup A k Y); fsetdec.
  - specialize (IHe k Y); specialize (w3_ftv_open_sup A k Y); fsetdec.
Qed.

(* ================= a_wf_exp ================= *)

Lemma w3_wf_exp_ftv : forall Σ e, a_wf_exp Σ e -> ftvar_in_exp e [<=] dom Σ.
Proof.
  induction 1; simpl; try fsetdec.
  - destruct (atom_fresh (L \u ftvar_in_exp e)) as [x Hx].
    assert (H2 := H1 x ltac:(fsetdec)).
    unfold open_exp_wrt_exp in H2. rewrite w3_ftv_exp_open_exp in H2. simpl in H2. fsetdec.
  - destruct (atom_fresh (L \u ftvar_in_exp e \u ftvar_in_typ A)) as [X HX].
    assert (H2 := H1 X ltac:(fsetdec)).
    assert (H3 := w3_ftv_exp_open_typ_sub e 0 X).
    assert (H4 := w3_ftv_open_sub A 0 X).
    unfold open_exp_wrt_typ, open_typ_wrt_typ in *. simpl in H2. fsetdec.
  - pose proof (w3_ftv_wf _ _ H). fsetdec.
  - pose proof (w3_ftv_wf _ _ H). fsetdec.
Qed.

Definition w3_emono (Σ Σ' : aenv) : Prop :=
  w3_tmono Σ Σ' /\ forall x A, binds x (abind_var_typ A) Σ -> exists A', binds x (abind_var_typ A') Σ'.

Lemma w3_emono_cons : forall Σ Σ' y b, w3_emono Σ Σ' -> w3_emono ((y,b)::Σ) ((y,b)::Σ').
Proof.
  intros Σ Σ' y b [H1 H2]. split; [apply w3_tmono_cons; auto|].
  intros x A Hb. apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
  - subst. exists A. apply binds_cons_iff. left; auto.
  - destruct (H2 _ _ Hb) as [A' HA']. exists A'. apply binds_cons_iff. right; auto.
Qed.

Lemma w3_emono_cons_var : forall Σ Σ' y T T', w3_emono Σ Σ' ->
  w3_emono ((y, abind_var_typ T)::Σ) ((y, abind_var_typ T')::Σ').
Proof.
  intros Σ Σ' y T T' [H1 H2]. split.
  - intros x. destruct (H1 x) as [A [B C]].
    repeat split; intros Hb; apply binds_cons_iff in Hb; apply binds_cons_iff;
      destruct Hb as [Hb|Hb]; try (right; auto; fail); destruct Hb; discriminate.
  - intros x A Hb. apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
    + exists T'. apply binds_cons_iff. left; auto.
    + destruct (H2 _ _ Hb) as [A' HA']. exists A'. apply binds_cons_iff. right; auto.
Qed.

Lemma w3_emono_incl : forall Σ Σ', (forall x b, binds x b Σ -> binds x b Σ') -> w3_emono Σ Σ'.
Proof.
  intros Σ Σ' H. split; [apply w3_tmono_incl; auto|].
  intros x A Hb. exists A. apply H; auto.
Qed.

Lemma w3_emono_var : forall Σ1 x T Σ2 T',
  w3_emono (Σ1 ++ (x, abind_var_typ T) :: Σ2) (Σ1 ++ (x, abind_var_typ T') :: Σ2).
Proof.
  intros Σ1 x T Σ2 T'. split.
  - intros y. repeat split; intros Hb; apply binds_app_iff in Hb; apply binds_app_iff;
    destruct Hb as [Hb|Hb]; auto; right; apply binds_cons_iff in Hb; apply binds_cons_iff;
    destruct Hb as [[? ?]|Hb]; auto; discriminate.
  - intros y A Hb. apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
    + exists A. apply binds_app_iff. left; auto.
    + apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
      * exists T'. apply binds_app_iff. right. apply binds_cons_iff. left; auto.
      * exists A. apply binds_app_iff. right. apply binds_cons_iff. right; auto.
Qed.

Lemma w3_wf_exp_weak_em : forall Σ e, a_wf_exp Σ e ->
  forall Σ', w3_emono Σ Σ' -> a_wf_exp Σ' e.
Proof.
  induction 1; intros Σ' Hm; try (constructor; fail).
  - destruct Hm as [_ Hm]. destruct (Hm _ _ H) as [A' HA']. eapply a_wf_exp__var; eauto.
  - eapply a_wf_exp__abs with (L := L).
    + eapply w3_wf_typ_weak; [eassumption|]. apply Hm.
    + intros x Hx. apply H1; auto. apply w3_emono_cons; auto.
  - constructor; auto.
  - eapply a_wf_exp__tabs with (L := L); auto.
    intros X Hx. apply H1; auto. apply w3_emono_cons; auto.
  - constructor; auto. eapply w3_wf_typ_weak; [eassumption|]. apply Hm.
  - constructor; auto. eapply w3_wf_typ_weak; [eassumption|]. apply Hm.
Qed.

Lemma w3_wf_exp_weak : forall Σ e, a_wf_exp Σ e ->
  forall Σ', (forall x b, binds x b Σ -> binds x b Σ') -> a_wf_exp Σ' e.
Proof. intros. eapply w3_wf_exp_weak_em; eauto using w3_emono_incl. Qed.

Lemma w3_wf_exp_cons : forall Σ e y b, a_wf_exp Σ e -> a_wf_exp ((y,b)::Σ) e.
Proof.
  intros. eapply w3_wf_exp_weak; [eassumption|].
  intros. apply binds_cons_iff. auto.
Qed.

(* renaming (and retyping) of a term variable in the environment *)
Lemma w3_wf_exp_rn : forall Σ0 E, a_wf_exp Σ0 E ->
  forall Σ1 x T Σ2 x' T', Σ0 = Σ1 ++ (x, abind_var_typ T) :: Σ2 ->
  x `notin` dom (Σ1 ++ Σ2) -> x' `notin` dom (Σ1 ++ Σ2) ->
  a_wf_exp (Σ1 ++ (x', abind_var_typ T') :: Σ2) (w3_rn x' x E).
Proof.
  induction 1; intros Σ1 XX T0 Σ2 x' T' Heq Hn Hn'; subst; simpl; try (constructor; fail).
  - destruct (@eq_dec atom _ x XX).
    + subst. eapply a_wf_exp__var. apply binds_app_iff. right. apply binds_cons_iff. left; auto.
    + eapply a_wf_exp__var. apply binds_app_iff in H. apply binds_app_iff.
      destruct H as [H|H]; [left; exact H|right].
      apply binds_cons_iff in H. apply binds_cons_iff. destruct H as [[? ?]|H]; [congruence|right; exact H].
  - eapply a_wf_exp__abs with (L := L \u singleton XX \u singleton x').
    + eapply w3_wf_typ_weak; [eassumption|]. apply w3_tmono_var.
    + intros y Hy. unfold open_exp_wrt_exp. rewrite <- w3_rn_open_exp by fsetdec.
      apply (H1 y ltac:(fsetdec) ((y, abind_var_typ T) :: Σ1) XX T0 Σ2 x' T'); auto; simpl; fsetdec.
  - constructor; eauto.
  - eapply a_wf_exp__tabs with (L := L \u singleton XX \u singleton x'); auto.
    + intros y Hy. unfold open_exp_wrt_typ. simpl. rewrite <- w3_rn_open_typ.
      apply (H1 y ltac:(fsetdec) ((y, abind_tvar_empty) :: Σ1) XX T0 Σ2 x' T'); auto; simpl; fsetdec.
  - constructor; eauto. eapply w3_wf_typ_weak; [eassumption|]. apply w3_tmono_var.
  - constructor; eauto. eapply w3_wf_typ_weak; [eassumption|]. apply w3_tmono_var.
Qed.

(* substitution of a type for a type variable in an expression *)
Lemma w3_wf_exp_tsubst : forall Σ0 E, a_wf_exp Σ0 E ->
  forall Σ1 X Σ2 B, Σ0 = Σ1 ++ (X, abind_tvar_empty) :: Σ2 ->
  a_wf_typ (Σ1 ++ Σ2) B -> a_wf_exp (Σ1 ++ Σ2) (subst_typ_in_exp B X E).
Proof.
  induction 1; intros Σ1 XX Σ2 B Heq HB; subst; simpl; try (constructor; fail).
  - eapply a_wf_exp__var. apply binds_app_iff in H. apply binds_app_iff.
    destruct H as [H|H]; [left; exact H|right].
    apply binds_cons_iff in H. destruct H as [[? ?]|H]; [discriminate|exact H].
  - assert (Hl : lcn 0 B) by (eapply w3_wf_lcn; eauto).
    eapply a_wf_exp__abs with (L := L) (T := subst_typ_in_typ B XX T).
    + exact (w3_wf_subst _ _ H Σ1 XX Σ2 B eq_refl HB).
    + intros y Hy. unfold open_exp_wrt_exp. rewrite <- w3_tsub_open_exp.
      eapply w3_wf_exp_weak_em.
      * apply (H1 y Hy ((y, abind_var_typ T) :: Σ1) XX Σ2 B); [reflexivity|].
        apply w3_wf_typ_cons; auto.
      * exact (w3_emono_cons_var (Σ1 ++ Σ2) (Σ1 ++ Σ2) y T (subst_typ_in_typ B XX T) (w3_emono_incl _ _ (fun _ _ h => h))).
  - constructor; eauto.
  - assert (Hl : lcn 0 B) by (eapply w3_wf_lcn; eauto).
    eapply a_wf_exp__tabs with (L := L \u singleton XX).
    + intros Y HY. unfold open_typ_wrt_typ; rewrite <- w3_subst_open_var; try fsetdec; auto.
      apply w3_s_in_subst; try fsetdec; auto.
    + intros Y HY. unfold open_exp_wrt_typ. simpl.
      unfold open_typ_wrt_typ; rewrite <- w3_subst_open_var; try fsetdec; auto.
      rewrite <- w3_tsub_open_typ; try fsetdec; auto.
      apply (H1 Y ltac:(fsetdec) ((Y, abind_tvar_empty) :: Σ1) XX Σ2 B); auto.
      apply w3_wf_typ_cons; auto.
  - constructor; eauto. exact (w3_wf_subst _ _ H Σ1 XX Σ2 B eq_refl HB).
  - constructor; eauto. exact (w3_wf_subst _ _ H Σ1 XX Σ2 B eq_refl HB).
Qed.

(* ================= inversion lemmas ================= *)

Lemma w3_inv_abs : forall Σ e, a_wf_exp Σ (exp_abs e) ->
  exists L T, a_wf_typ Σ T /\
    forall x, x `notin` L -> a_wf_exp ((x, abind_var_typ T) :: Σ) (open_exp_wrt_exp e (exp_var_f x)).
Proof. intros Σ e H. inversion H; subst. eauto. Qed.

Lemma w3_inv_tabs : forall Σ e A, a_wf_exp Σ (exp_tabs (exp_anno e A)) ->
  exists L, (forall X, X `notin` L -> s_in X (open_typ_wrt_typ A (typ_var_f X))) /\
    forall X, X `notin` L -> a_wf_exp ((X, abind_tvar_empty) :: Σ)
       (exp_anno (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))).
Proof. intros Σ e A H. inversion H; subst. eauto. Qed.

Lemma w3_inv_app : forall Σ e1 e2, a_wf_exp Σ (exp_app e1 e2) -> a_wf_exp Σ e1 /\ a_wf_exp Σ e2.
Proof. intros Σ e1 e2 H. inversion H; subst. auto. Qed.

Lemma w3_inv_tapp : forall Σ e A, a_wf_exp Σ (exp_tapp e A) -> a_wf_typ Σ A /\ a_wf_exp Σ e.
Proof. intros Σ e A H. inversion H; subst. auto. Qed.

Lemma w3_inv_anno : forall Σ e A, a_wf_exp Σ (exp_anno e A) -> a_wf_typ Σ A /\ a_wf_exp Σ e.
Proof. intros Σ e A H. inversion H; subst. auto. Qed.

Lemma w3_wf_exp_app : forall Σ e1 e2, wf_exp Σ (exp_app e1 e2) -> wf_exp Σ e1 /\ wf_exp Σ e2.
Proof.
  intros Σ e1 e2 [H H2]. apply w3_inv_app in H. destruct H.
  repeat split; auto; intros Z HZ; specialize (H2 Z HZ); simpl in H2; fsetdec.
Qed.

Lemma w3_wf_exp_tapp : forall Σ e A, wf_exp Σ (exp_tapp e A) -> wf_exp Σ e /\ a_wf_typ Σ A.
Proof.
  intros Σ e A [H H2]. apply w3_inv_tapp in H. destruct H.
  repeat split; auto; intros Z HZ; specialize (H2 Z HZ); simpl in H2; fsetdec.
Qed.

Lemma w3_wf_exp_anno : forall Σ e A, wf_exp Σ (exp_anno e A) -> wf_exp Σ e /\ a_wf_typ Σ A.
Proof.
  intros Σ e A [H H2]. apply w3_inv_anno in H. destruct H.
  repeat split; auto; intros Z HZ; specialize (H2 Z HZ); simpl in H2; fsetdec.
Qed.

Lemma w3_wf_exp_fresh_cons : forall Σ e y b, wf_exp Σ e -> y `notin` dom Σ -> wf_exp ((y,b)::Σ) e.
Proof.
  intros Σ e y b [H1 H2] Hy. split; [apply w3_wf_exp_cons; auto|].
  intros Z HZ. apply binds_cons_iff in HZ. destruct HZ as [[? ?]|HZ].
  - subst. pose proof (w3_wf_exp_ftv _ _ H1). intro. apply Hy. apply H; auto.
  - apply H2; auto.
Qed.

Lemma w3_wf_exp_abs_open : forall Σ e x T', wf_exp Σ (exp_abs e) -> x `notin` dom Σ ->
  wf_exp ((x, abind_var_typ T') :: Σ) (open_exp_wrt_exp e (exp_var_f x)).
Proof.
  intros Σ e x T' [H H2] Hx.
  destruct (w3_inv_abs _ _ H) as [L [T [HT Hb]]].
  split.
  - destruct (atom_fresh (L \u dom Σ \u singleton x \u w3_fv e)) as [y Hy].
    assert (H3 := Hb y ltac:(fsetdec)).
    pose proof (w3_wf_exp_rn _ _ H3 nil y T Σ x T' eq_refl ltac:(simpl; fsetdec) ltac:(simpl; fsetdec)) as H4.
    unfold open_exp_wrt_exp in *.
    rewrite (w3_rn_intro e 0 x y ltac:(fsetdec)). exact H4.
  - intros Z HZ. apply binds_cons_iff in HZ. destruct HZ as [[? ?]|HZ]; [discriminate|].
    specialize (H2 Z HZ). simpl in H2. unfold open_exp_wrt_exp. rewrite w3_ftv_exp_open_exp. auto.
Qed.

Lemma w3_wf_exp_tabs_open : forall Σ e A X, wf_exp Σ (exp_tabs (exp_anno e A)) -> X `notin` dom Σ ->
  a_wf_typ Σ (typ_all A) /\
  a_wf_typ ((X, abind_tvar_empty) :: Σ) (open_typ_wrt_typ A (typ_var_f X)) /\
  wf_exp ((X, abind_tvar_empty) :: Σ) (open_exp_wrt_typ e (typ_var_f X)).
Proof.
  intros Σ e A X [H H2] HX.
  destruct (w3_inv_tabs _ _ _ H) as [L [Hs Hb]].
  assert (Hall : a_wf_typ Σ (typ_all A)).
  { apply a_wf_typ__all with (L := L); auto.
    intros Y HY. exact (proj1 (w3_inv_anno _ _ _ (Hb Y HY))). }
  assert (HXv : a_wf_typ ((X, abind_tvar_empty) :: Σ) (typ_var_f X)).
  { apply a_wf_typ__tvar. apply binds_cons_iff. left; auto. }
  split; [exact Hall|]. split.
  - apply w3_wf_open_var; auto.
  - split.
    + destruct (atom_fresh (L \u dom Σ \u singleton X \u ftvar_in_exp e \u ftvar_in_typ A)) as [Y HY].
      assert (H3 := proj2 (w3_inv_anno _ _ _ (Hb Y ltac:(fsetdec)))).
      assert (H4 : a_wf_exp ((Y, abind_tvar_empty) :: (X, abind_tvar_empty) :: Σ) (open_exp_wrt_typ e (typ_var_f Y))).
      { eapply w3_wf_exp_weak; [exact H3|].
        intros z b Hb'. apply binds_cons_iff in Hb'. apply binds_cons_iff.
        destruct Hb' as [Hb'|Hb']; [left; auto|right; apply binds_cons_iff; right; auto]. }
      pose proof (w3_wf_exp_tsubst _ _ H4 nil Y ((X, abind_tvar_empty) :: Σ) (typ_var_f X) eq_refl HXv) as H5.
      unfold open_exp_wrt_typ in *. rewrite (w3_tsub_intro_exp e 0 (typ_var_f X) Y ltac:(fsetdec)). exact H5.
    + intros Z HZ. apply binds_cons_iff in HZ. destruct HZ as [[? ?]|HZ]; [discriminate|].
      specialize (H2 Z HZ). simpl in H2.
      pose proof (w3_ftv_exp_open_typ_sup e 0 X) as H6.
      apply binds_In in HZ. unfold open_exp_wrt_typ. fsetdec.
Qed.

(* free variables of the types of an environment-bound variable *)
Lemma w3_wf_awl_binds : forall Γ, wf_awl Γ -> forall x A,
  binds x (abind_var_typ A) (awl_to_aenv Γ) -> a_wf_typ (awl_to_aenv Γ) A.
Proof.
  induction Γ; simpl; intros H x0 A Hb.
  - inversion Hb.
  - destruct H as [H1 [H2 H3]]. apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
    + subst. destruct H3 as [H3 _]. apply w3_wf_typ_cons; auto.
    + apply w3_wf_typ_cons. eapply IHΓ; eauto.
  - destruct H as [H1 [H2 H3]]. eapply IHΓ; eauto.
Qed.

(* ================= continuations ================= *)

Scheme W3_conts_ind2 := Induction for conts Sort Prop
  with W3_contd_ind2 := Induction for contd Sort Prop.
Combined Scheme W3_conts_contd_ind from W3_conts_ind2, W3_contd_ind2.

Lemma w3_wf_cc_cons :
  (forall cs Σ y b, wf_conts Σ cs -> y `notin` dom Σ -> wf_conts ((y,b)::Σ) cs) /\
  (forall cd Σ y b, wf_contd Σ cd -> y `notin` dom Σ -> wf_contd ((y,b)::Σ) cd).
Proof.
  apply W3_conts_contd_ind.
  - intros cd IH Σ y b H Hy. simpl in *. apply IH; auto.
  - intros A cs IH Σ y b [H1 H2] Hy. simpl in *. split; [apply w3_wf_typ_cons; auto|apply IH; auto].
  - intros A1 A2 cs IH Σ y b [H1 [H2 H3]] Hy. simpl in *. repeat split; try (apply w3_wf_typ_cons; auto); apply IH; auto.
  - intros A2 cs IH Σ y b [H1 H2] Hy. simpl in *. split; [apply w3_wf_typ_cons; auto|apply IH; auto].
  - intros A Σ y b H Hy. simpl in *. apply w3_wf_typ_cons; auto.
  - intros A cd IH Σ y b [H1 H2] Hy. simpl in *. split; [apply w3_wf_typ_cons; auto|apply IH; auto].
  - intros e cs IH Σ y b [H1 H2] Hy. simpl in *. split; [apply w3_wf_exp_fresh_cons; auto|apply IH; auto].
  - intros A B cd IH Σ y b [H1 [H2 H3]] Hy. simpl in *. repeat split; try (apply w3_wf_typ_cons; auto); apply IH; auto.
Qed.

Lemma w3_wf_conts_cons : forall cs Σ y b, wf_conts Σ cs -> y `notin` dom Σ -> wf_conts ((y,b)::Σ) cs.
Proof. exact (proj1 w3_wf_cc_cons). Qed.

Lemma w3_wf_contd_cons : forall cd Σ y b, wf_contd Σ cd -> y `notin` dom Σ -> wf_contd ((y,b)::Σ) cd.
Proof. exact (proj2 w3_wf_cc_cons). Qed.

(* ================= the wfp lemmas ================= *)

Ltac wfinv :=
  repeat match goal with
  | H : a_wf_typ _ (typ_arrow _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_typ _ (typ_union _ _) |- _ => inversion H; subst; clear H
  | H : a_wf_typ _ (typ_intersection _ _) |- _ => inversion H; subst; clear H
  end.

Lemma wfp_gc_var : forall Γ X b,
  wf_awl (aworklist_cons_var Γ X b) ->
  wf_awl Γ.
Proof. intros Γ X b H. simpl in H. tauto. Qed.

Lemma wfp_sub_top : forall Γ B1,
  wf_awl (aworklist_cons_work Γ (work_sub B1 typ_top)) ->
  wf_awl Γ.
Proof. intros Γ B1 H. simpl in H. tauto. Qed.

Lemma wfp_sub_bot : forall Γ A,
  wf_awl (aworklist_cons_work Γ (work_sub typ_bot A)) ->
  wf_awl Γ.
Proof. intros Γ B1 H. simpl in H. tauto. Qed.

Lemma wfp_sub_unit : forall Γ,
  wf_awl (aworklist_cons_work Γ (work_sub typ_unit typ_unit)) ->
  wf_awl Γ.
Proof. intros Γ H. simpl in H. tauto. Qed.

Lemma wfp_sub_tvar : forall Γ X,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_var_f X))) ->
  wf_awl Γ.
Proof. intros Γ X H. simpl in H. tauto. Qed.

Lemma wfp_subarrow : forall Γ B1 B2 A1 A2,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2))) ->
  wf_awl (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)).
Proof.
  intros Γ B1 B2 A1 A2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto.
Qed.

Lemma w3_wfv_e : forall Σ X, a_wf_typ ((X, abind_etvar_empty) :: Σ) (typ_var_f X).
Proof. intros. apply a_wf_typ__etvar. apply binds_cons_iff. left; auto. Qed.
Lemma w3_wfv_s : forall Σ X, a_wf_typ ((X, abind_stvar_empty) :: Σ) (typ_var_f X).
Proof. intros. apply a_wf_typ__stvar. apply binds_cons_iff. left; auto. Qed.
Lemma w3_wfv_t : forall Σ X, a_wf_typ ((X, abind_tvar_empty) :: Σ) (typ_var_f X).
Proof. intros. apply a_wf_typ__tvar. apply binds_cons_iff. left; auto. Qed.
Hint Resolve w3_wf_typ_cons w3_wfv_e w3_wfv_s w3_wfv_t a_wf_typ__arrow a_wf_typ__union a_wf_typ__intersection : w3.

Lemma wfp_sub_alll : forall Γ B1 A1 X,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_all B1) A1)) ->
  a_wneq_all (awl_to_aenv Γ) A1 ->
  X `notin` dom (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty)
            (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) A1)).
Proof.
  intros Γ B1 A1 X H Hw HX. simpl in *. destruct H as [H1 [[H2 H3] H4]].
  pose proof (w3_wf_open_var _ _ X abind_etvar_empty H2 (w3_wfv_e _ _)).
  repeat split; auto with w3; tauto.
Qed.

Lemma wfp_sub_all : forall Γ B1 A1 X,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_all B1) (typ_all A1))) ->
  X `notin` dom (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
            (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X)))).
Proof.
  intros Γ B1 A1 X H HX. simpl in *. destruct H as [H1 [[H2 H3] H4]].
  pose proof (w3_wf_open_var _ _ X abind_stvar_empty H2 (w3_wfv_s _ _)).
  pose proof (w3_wf_open_var _ _ X abind_stvar_empty H3 (w3_wfv_s _ _)).
  repeat split; auto with w3; tauto.
Qed.

Lemma wfp_sub_arrow1 : forall Γ X A1 A2 X1 X2,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_arrow A1 A2))) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) ->
  X1 `notin` dom (awl_to_aenv Γ) ->
  X2 `notin` dom (awl_to_aenv Γ) `union` singleton X1 ->
  wf_awl (aworklist_cons_work
            (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
            (work_sub (typ_var_f X) (typ_arrow A1 A2))).
Proof.
  intros Γ X A1 A2 X1 X2 H Hb Hm H1' H2'. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv.
  repeat split; auto with w3; try fsetdec; tauto.
Qed.

Lemma wfp_sub_arrow2 : forall Γ A1 A2 X X1 X2,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_arrow A1 A2) (typ_var_f X))) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) ->
  X1 `notin` dom (awl_to_aenv Γ) ->
  X2 `notin` dom (awl_to_aenv Γ) `union` singleton X1 ->
  wf_awl (aworklist_cons_work
            (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
            (work_sub (typ_arrow A1 A2) (typ_var_f X))).
Proof.
  intros Γ A1 A2 X X1 X2 H Hb Hm H1' H2'. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv.
  repeat split; auto with w3; try fsetdec; tauto.
Qed.

Lemma wfp_sub_intersection1 : forall Γ A1 B1 B2,
  wf_awl (aworklist_cons_work Γ (work_sub A1 (typ_intersection B1 B2))) ->
  wf_awl (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub A1 B2)).
Proof. intros Γ A1 B1 B2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto. Qed.

Lemma wfp_sub_intersection2 : forall Γ B1 B2 A1,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1)) ->
  wf_awl (aworklist_cons_work Γ (work_sub B1 A1)).
Proof. intros Γ A1 B1 B2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto. Qed.

Lemma wfp_sub_intersection3 : forall Γ B1 B2 A1,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1)) ->
  wf_awl (aworklist_cons_work Γ (work_sub B2 A1)).
Proof. intros Γ A1 B1 B2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto. Qed.

Lemma wfp_sub_union1 : forall Γ B1 A1 A2,
  wf_awl (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2))) ->
  wf_awl (aworklist_cons_work Γ (work_sub B1 A1)).
Proof. intros Γ A1 B1 B2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto. Qed.

Lemma wfp_sub_union2 : forall Γ B1 A1 A2,
  wf_awl (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2))) ->
  wf_awl (aworklist_cons_work Γ (work_sub B1 A2)).
Proof. intros Γ A1 B1 B2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto. Qed.

Lemma wfp_sub_union3 : forall Γ B1 B2 A1,
  wf_awl (aworklist_cons_work Γ (work_sub (typ_union B1 B2) A1)) ->
  wf_awl (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A1)) (work_sub B2 A1)).
Proof. intros Γ A1 B1 B2 H. simpl in *. destruct H as [H1 [[H2 H3] H4]]. wfinv. tauto. Qed.

Hint Resolve a_wf_typ__top a_wf_typ__bot a_wf_typ__unit : w3.

Ltac wfpre :=
  simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try match goal with H : ~ False -> _ |- _ => specialize (H (fun f => f)) end.

Ltac wfend := repeat (match goal with |- _ /\ _ => split end); auto with w3; try fsetdec; try tauto.

Lemma wfp_chk_sub : forall Γ e A1,
  wf_awl (aworklist_cons_work Γ (work_check e A1)) ->
  wf_awl (aworklist_cons_work Γ (work_infer e (conts_sub A1))).
Proof. intros Γ e A1 H. wfpre. wfend. Qed.

Lemma wfp_chk_absarrow : forall Γ e A1 A2 x,
  wf_awl (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2))) ->
  x `notin` dom (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) A2)).
Proof.
  intros Γ e A1 A2 x H Hx. wfpre. wfinv.
  pose proof (w3_wf_exp_abs_open _ e x A1 ltac:(eassumption) Hx).
  wfend.
Qed.

Lemma wfp_chk_absetvar : forall Γ e X x X1 X2,
  wf_awl (aworklist_cons_work Γ (work_check (exp_abs e) (typ_var_f X))) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  x `notin` dom (awl_to_aenv Γ) ->
  X1 `notin` dom (awl_to_aenv Γ) `union` singleton x ->
  X2 `notin` dom (awl_to_aenv Γ) `union` singleton x `union` singleton X1 ->
  wf_awl (aworklist_cons_work
            (aworklist_cons_var
               (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
               x (abind_var_typ (typ_var_f X1)))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))).
Proof.
  intros Γ e X x X1 X2 H Hb Hx H1' H2'. wfpre.
  assert (H5 : wf_exp ((X2, abind_etvar_empty) :: (X1, abind_etvar_empty) :: awl_to_aenv Γ) (exp_abs e)).
  { apply w3_wf_exp_fresh_cons; [apply w3_wf_exp_fresh_cons; auto; fsetdec|simpl; fsetdec]. }
  pose proof (w3_wf_exp_abs_open _ e x (typ_var_f X1) H5 ltac:(simpl; fsetdec)).
  wfend.
Qed.

Lemma wfp_chk_abstop : forall Γ e x,
  wf_awl (aworklist_cons_work Γ (work_check (exp_abs e) typ_top)) ->
  x `notin` dom (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top)).
Proof.
  intros Γ e x H Hx. wfpre.
  pose proof (w3_wf_exp_abs_open _ e x typ_bot ltac:(eassumption) Hx).
  wfend.
Qed.

Lemma wfp_chk_inter : forall Γ e A1 A2,
  wf_awl (aworklist_cons_work Γ (work_check e (typ_intersection A1 A2))) ->
  wf_awl (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2)).
Proof. intros Γ e A1 A2 H. wfpre. wfinv. wfend. Qed.

Lemma wfp_chk_union1 : forall Γ e A1 A2,
  wf_awl (aworklist_cons_work Γ (work_check e (typ_union A1 A2))) ->
  wf_awl (aworklist_cons_work Γ (work_check e A1)).
Proof. intros Γ e A1 A2 H. wfpre. wfinv. wfend. Qed.

Lemma wfp_chk_union2 : forall Γ e A1 A2,
  wf_awl (aworklist_cons_work Γ (work_check e (typ_union A1 A2))) ->
  wf_awl (aworklist_cons_work Γ (work_check e A2)).
Proof. intros Γ e A1 A2 H. wfpre. wfinv. wfend. Qed.

Lemma wfp_inf_var : forall Γ x cs A,
  wf_awl (aworklist_cons_work Γ (work_infer (exp_var_f x) cs)) ->
  binds x (abind_var_typ A) (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work Γ (work_applys cs A)).
Proof.
  intros Γ x cs A H Hb. wfpre.
  pose proof (w3_wf_awl_binds Γ ltac:(eassumption) x A Hb).
  wfend.
Qed.

Lemma wfp_inf_anno : forall Γ e A cs,
  wf_awl (aworklist_cons_work Γ (work_infer (exp_anno e A) cs)) ->
  wf_awl (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs A)) (work_check e A)).
Proof.
  intros Γ e A cs H. wfpre.
  pose proof (w3_wf_exp_anno _ _ _ ltac:(eassumption)).
  wfend.
Qed.

Lemma wfp_inf_tabs : forall Γ e A cs X,
  wf_awl (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs)) ->
  X `notin` dom (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work
            (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
            (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
Proof.
  intros Γ e A cs X H HX. wfpre.
  destruct (w3_wf_exp_tabs_open _ e A X ltac:(eassumption) HX) as [Ha [Hb Hc]].
  wfend.
Qed.

Lemma wfp_inf_abs_mono : forall Γ e cs x X1 X2,
  wf_awl (aworklist_cons_work Γ (work_infer (exp_abs e) cs)) ->
  x `notin` dom (awl_to_aenv Γ) ->
  X1 `notin` dom (awl_to_aenv Γ) `union` singleton x ->
  X2 `notin` dom (awl_to_aenv Γ) `union` singleton x `union` singleton X1 ->
  wf_awl (aworklist_cons_work
            (aworklist_cons_var
               (aworklist_cons_work
                  (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                  (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2))))
               x (abind_var_typ (typ_var_f X1)))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))).
Proof.
  intros Γ e cs x X1 X2 H Hx H1' H2'. wfpre.
  assert (H5 : wf_exp ((X2, abind_etvar_empty) :: (X1, abind_etvar_empty) :: awl_to_aenv Γ) (exp_abs e)).
  { apply w3_wf_exp_fresh_cons; [apply w3_wf_exp_fresh_cons; auto; fsetdec|simpl; fsetdec]. }
  pose proof (w3_wf_exp_abs_open _ e x (typ_var_f X1) H5 ltac:(simpl; fsetdec)).
  assert (H6 : wf_conts ((X2, abind_etvar_empty) :: (X1, abind_etvar_empty) :: awl_to_aenv Γ) cs).
  { apply w3_wf_conts_cons; [apply w3_wf_conts_cons; auto; fsetdec|simpl; fsetdec]. }
  wfend.
Qed.

Lemma wfp_inf_unit : forall Γ cs,
  wf_awl (aworklist_cons_work Γ (work_infer exp_unit cs)) ->
  wf_awl (aworklist_cons_work Γ (work_applys cs typ_unit)).
Proof. intros Γ cs H. wfpre. wfend. Qed.

Lemma wfp_inf_app : forall Γ e1 e2 cs,
  wf_awl (aworklist_cons_work Γ (work_infer (exp_app e1 e2) cs)) ->
  wf_awl (aworklist_cons_work Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs)))).
Proof.
  intros Γ e1 e2 cs H. wfpre.
  pose proof (w3_wf_exp_app _ _ _ ltac:(eassumption)).
  wfend.
Qed.

Lemma wfp_infapp : forall Γ A B e cs,
  wf_awl (aworklist_cons_work Γ (work_infapp A B e cs)) ->
  wf_awl (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e A)).
Proof. intros Γ A B e cs H. wfpre. wfend. Qed.

Lemma wfp_infabs_arr : forall Γ A B cd,
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_arrow A B) cd)) ->
  wf_awl (aworklist_cons_work Γ (work_applyd cd A B)).
Proof. intros Γ A B cd H. wfpre. wfinv. wfend. Qed.

Lemma wfp_infabs_bot : forall Γ cd,
  wf_awl (aworklist_cons_work Γ (work_infabs typ_bot cd)) ->
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_arrow typ_top typ_bot) cd)).
Proof. intros Γ cd H. wfpre. wfend. Qed.

Lemma wfp_infabs_all : forall Γ A cd X,
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_all A) cd)) ->
  X `notin` dom (awl_to_aenv Γ) ->
  wf_awl (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty)
            (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)).
Proof.
  intros Γ A cd X H HX. wfpre.
  pose proof (w3_wf_open_var _ _ X abind_etvar_empty ltac:(eassumption) (w3_wfv_e _ _)).
  pose proof (w3_wf_contd_cons _ _ X abind_etvar_empty ltac:(eassumption) HX).
  wfend.
Qed.

Lemma wfp_infabs_inter1 : forall Γ A1 A2 cd,
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd)) ->
  wf_awl (aworklist_cons_work Γ (work_infabs A1 cd)).
Proof. intros Γ A1 A2 cd H. wfpre. wfinv. wfend. Qed.

Lemma wfp_infabs_inter2 : forall Γ A1 A2 cd,
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd)) ->
  wf_awl (aworklist_cons_work Γ (work_infabs A2 cd)).
Proof. intros Γ A1 A2 cd H. wfpre. wfinv. wfend. Qed.

Lemma wfp_infabs_union : forall Γ A1 A2 cd,
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_union A1 A2) cd)) ->
  wf_awl (aworklist_cons_work Γ (work_infabs A1 (contd_infabsunion A2 cd))).
Proof. intros Γ A1 A2 cd H. wfpre. wfinv. wfend. Qed.

Lemma wfp_infabsunion : forall Γ B1 C1 A2 cd,
  wf_awl (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd)) ->
  wf_awl (aworklist_cons_work Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd))).
Proof. intros Γ B1 C1 A2 cd H. wfpre. wfend. Qed.

Lemma wfp_unioninfabs : forall Γ B2 C2 B1 C1 cd,
  wf_awl (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd)) ->
  wf_awl (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2))).
Proof. intros Γ B2 C2 B1 C1 cd H. wfpre. wfend. Qed.

Lemma wfp_infabs_etvar : forall Γ X cd X1 X2,
  wf_awl (aworklist_cons_work Γ (work_infabs (typ_var_f X) cd)) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 `notin` dom (awl_to_aenv Γ) ->
  X2 `notin` dom (awl_to_aenv Γ) `union` singleton X1 ->
  wf_awl (aworklist_cons_work
            (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
            (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)).
Proof.
  intros Γ X cd X1 X2 H Hb H1' H2'. wfpre.
  assert (H5 : wf_contd ((X2, abind_etvar_empty) :: (X1, abind_etvar_empty) :: awl_to_aenv Γ) cd).
  { apply w3_wf_contd_cons; [apply w3_wf_contd_cons; auto; fsetdec|simpl; fsetdec]. }
  wfend.
Qed.

Lemma wfp_inf_tapp : forall Γ e B cs,
  wf_awl (aworklist_cons_work Γ (work_infer (exp_tapp e B) cs)) ->
  wf_awl (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs))).
Proof.
  intros Γ e B cs H. wfpre.
  pose proof (w3_wf_exp_tapp _ _ _ ltac:(eassumption)).
  wfend.
Qed.

Lemma wfp_inftapp_all : forall Γ A B cs,
  wf_awl (aworklist_cons_work Γ (work_inftapp (typ_all A) B cs)) ->
  wf_awl (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B))).
Proof.
  intros Γ A B cs H. wfpre.
  pose proof (w3_wf_open _ A B ltac:(eassumption) ltac:(eassumption)).
  wfend.
Qed.

Lemma wfp_inftapp_bot : forall Γ B cs,
  wf_awl (aworklist_cons_work Γ (work_inftapp typ_bot B cs)) ->
  wf_awl (aworklist_cons_work Γ (work_applys cs typ_bot)).
Proof. intros Γ B cs H. wfpre. wfend. Qed.

Lemma wfp_inftapp_inter1 : forall Γ A1 A2 B cs,
  wf_awl (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs)) ->
  wf_awl (aworklist_cons_work Γ (work_inftapp A1 B cs)).
Proof. intros Γ A1 A2 B cs H. wfpre. wfinv. wfend. Qed.

Lemma wfp_inftapp_inter2 : forall Γ A1 A2 B cs,
  wf_awl (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs)) ->
  wf_awl (aworklist_cons_work Γ (work_inftapp A2 B cs)).
Proof. intros Γ A1 A2 B cs H. wfpre. wfinv. wfend. Qed.

Lemma wfp_inftapp_union : forall Γ A1 A2 B cs,
  wf_awl (aworklist_cons_work Γ (work_inftapp (typ_union A1 A2) B cs)) ->
  wf_awl (aworklist_cons_work Γ (work_inftapp A1 B (conts_inftappunion A2 B cs))).
Proof. intros Γ A1 A2 B cs H. wfpre. wfinv. wfend. Qed.

Lemma wfp_inftappunion : forall Γ C1 A2 B cs,
  wf_awl (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs)) ->
  wf_awl (aworklist_cons_work Γ (work_inftapp A2 B (conts_unioninftapp C1 cs))).
Proof. intros Γ C1 A2 B cs H. wfpre. wfend. Qed.

Lemma wfp_unioninftapp : forall Γ C2 C1 cs,
  wf_awl (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs)) ->
  wf_awl (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2))).
Proof. intros Γ C2 C1 cs H. wfpre. wfend. Qed.

Lemma wfp_applys : forall Γ w A cs,
  wf_awl (aworklist_cons_work Γ (work_applys cs A)) ->
  apply_conts cs A w ->
  wf_awl (aworklist_cons_work Γ w).
Proof. intros Γ w A cs H Hac. inversion Hac; subst; wfpre; wfend. Qed.

Lemma wfp_applyd : forall Γ w A B cd,
  wf_awl (aworklist_cons_work Γ (work_applyd cd A B)) ->
  apply_contd cd A B w ->
  wf_awl (aworklist_cons_work Γ w).
Proof. intros Γ w A B cd H Hac. inversion Hac; subst; wfpre; wfend. Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* motive for soundness S: induction on a_wl_red *)
Definition PS (Γ:aworklist) : Prop :=
  wf_awl Γ -> exists θ, lc_subst θ /\ θ_ok θ Γ /\ d_wl_red (tr θ Γ).

(* motive for completeness C: induction on d_wl_red *)
Definition PC (Ω:aworklist) : Prop :=
  forall Γ θ, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ -> tr θ Γ = Ω -> a_wl_red Γ.

Definition not_etv_head (Γ:aworklist) : Prop :=
  match Γ with
  | aworklist_cons_var _ _ abind_etvar_empty => False
  | _ => True
  end.

(* variant used for the conclusion of the C case lemmas: head is not an existential variable *)
Definition PC' (Ω:aworklist) : Prop :=
  forall Γ θ, not_etv_head Γ -> wf_awl Γ -> lc_subst θ -> θ_ok θ Γ -> tr θ Γ = Ω -> a_wl_red Γ.

Lemma PC'_PC : forall Ω, PC' Ω -> PC Ω.
Proof.
  intros Ω H Γ. induction Γ; intros θ Hwf Hlc Hok Htr.
  - eapply H; eauto; try exact I.
  - destruct ab.
    + eapply H; eauto; try exact I.
    + eapply H; eauto; try exact I.
    + simpl in Hwf, Hok, Htr. constructor. eapply IHΓ; eauto; tauto.
    + eapply H; eauto; try exact I.
  - eapply H; eauto; try exact I.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ---------- auxiliary facts ---------- *)

(* a monotype stays a monotype in any extension of the environment *)
Lemma W7_mono_weaken : forall Ψ T, d_mono_typ Ψ T -> forall Ψ0, d_mono_typ (Ψ0 ++ Ψ) T.
Proof.
  intros Ψ T H. induction H; intros Ψ0.
  - constructor.
  - constructor. apply binds_app_3. auto.
  - constructor; auto.
Qed.

(* monotypes are never top / bot / union / intersection / all *)
Lemma W7_mono_not_top : forall Ψ, ~ d_mono_typ Ψ typ_top.
Proof. intros Ψ H. inversion H. Qed.
Lemma W7_mono_not_bot : forall Ψ, ~ d_mono_typ Ψ typ_bot.
Proof. intros Ψ H. inversion H. Qed.
Lemma W7_mono_not_union : forall Ψ A B, ~ d_mono_typ Ψ (typ_union A B).
Proof. intros Ψ A B H. inversion H. Qed.
Lemma W7_mono_not_inter : forall Ψ A B, ~ d_mono_typ Ψ (typ_intersection A B).
Proof. intros Ψ A B H. inversion H. Qed.
Lemma W7_mono_not_all : forall Ψ A, ~ d_mono_typ Ψ (typ_all A).
Proof. intros Ψ A H. inversion H. Qed.

(* values of etvars *)
Lemma W7_etv_sol : forall Γ θ X, θ_ok θ Γ -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  exists T, lk X θ = Some T /\ d_mono_typ (awl_to_denv (tr θ Γ)) T.
Proof.
  induction Γ as [|Γ IHΓ x ab|Γ IHΓ w]; intros θ Y Hok Hb; simpl in *.
  - inversion Hb.
  - destruct ab; simpl in *; destruct Hok as [Hok Hx].
    + (* tvar *)
      apply binds_cons_iff in Hb as [[-> Hb] | Hb]; [discriminate|].
      destruct (IHΓ θ Y Hok Hb) as [T [H1 H2]]. exists T; split; auto.
      apply (W7_mono_weaken _ _ H2 (x ~ dbind_tvar_empty)).
    + apply binds_cons_iff in Hb as [[-> Hb] | Hb]; [discriminate|].
      destruct (IHΓ θ Y Hok Hb) as [T [H1 H2]]. exists T; split; auto.
      apply (W7_mono_weaken _ _ H2 (x ~ dbind_stvar_empty)).
    + apply binds_cons_iff in Hb as [[-> Hb] | Hb].
      * exact Hx.
      * destruct (IHΓ θ Y Hok Hb) as [T [H1 H2]]. exists T; split; auto.
    + apply binds_cons_iff in Hb as [[-> Hb] | Hb]; [discriminate|].
      destruct (IHΓ θ Y Hok Hb) as [T [H1 H2]]. exists T; split; auto.
      apply (W7_mono_weaken _ _ H2 (x ~ dbind_typ (apply θ A))).
  - exact (IHΓ θ Y Hok Hb).
Qed.

(* rigid names are not in θ *)
Lemma W7_rigid_lk : forall Γ θ X b, θ_ok θ Γ -> b <> abind_etvar_empty ->
  binds X b (awl_to_aenv Γ) -> lk X θ = None.
Proof.
  induction Γ as [|Γ IHΓ x ab|Γ IHΓ w]; intros θ Y b Hok Hne Hb; simpl in *.
  - inversion Hb.
  - destruct Hok as [Hok Hx].
    apply binds_cons_iff in Hb as [[-> Hb] | Hb].
    + destruct ab; try exact Hx. 
      exfalso; apply Hne; congruence.
    + eapply IHΓ; eauto.
  - eapply IHΓ; eauto.
Qed.

(* classification of a free variable of a well-formed type *)
Lemma W7_var_cases : forall Γ θ X, θ_ok θ Γ -> a_wf_typ (awl_to_aenv Γ) (typ_var_f X) ->
  ((binds X abind_tvar_empty (awl_to_aenv Γ) \/ binds X abind_stvar_empty (awl_to_aenv Γ)) /\ lk X θ = None) \/
  (binds X abind_etvar_empty (awl_to_aenv Γ) /\ exists T, lk X θ = Some T /\ d_mono_typ (awl_to_denv (tr θ Γ)) T).
Proof.
  intros Γ θ X Hok HA. inversion HA; subst.
  - left. split; [auto|]. eapply W7_rigid_lk; eauto. discriminate.
  - left. split; [auto|]. eapply W7_rigid_lk; eauto. discriminate.
  - right. split; auto. eapply W7_etv_sol; eauto.
Qed.

(* ---------- the lemmas ---------- *)

Section Inv.
Variables (Γ:aworklist) (θ:subst_ty) (A:typ).
Hypothesis Hwf : wf_awl Γ.
Hypothesis Hlc : lc_subst θ.
Hypothesis Hok : θ_ok θ Γ.
Hypothesis HA : a_wf_typ (awl_to_aenv Γ) A.

Lemma inv_top : apply θ A = typ_top -> A = typ_top.
Proof using Hwf Hlc Hok HA.
  intros H. destruct A; simpl in H; try discriminate; auto.
  destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
  subst. exfalso. eapply W7_mono_not_top; eauto.
Qed.

Lemma inv_bot : apply θ A = typ_bot -> A = typ_bot.
Proof using Hwf Hlc Hok HA.
  intros H. destruct A; simpl in H; try discriminate; auto.
  destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
  subst. exfalso. eapply W7_mono_not_bot; eauto.
Qed.

Lemma inv_inter : forall B1 B2, apply θ A = typ_intersection B1 B2 ->
  exists A1 A2, A = typ_intersection A1 A2 /\ apply θ A1 = B1 /\ apply θ A2 = B2.
Proof using Hwf Hlc Hok HA.
  intros B1 B2 H. destruct A; simpl in H; try discriminate.
  - destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
    subst. exfalso. eapply W7_mono_not_inter; eauto.
  - inversion H; subst. eauto.
Qed.

Lemma inv_union : forall B1 B2, apply θ A = typ_union B1 B2 ->
  exists A1 A2, A = typ_union A1 A2 /\ apply θ A1 = B1 /\ apply θ A2 = B2.
Proof using Hwf Hlc Hok HA.
  intros B1 B2 H. destruct A; simpl in H; try discriminate.
  - destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
    subst. exfalso. eapply W7_mono_not_union; eauto.
  - inversion H; subst. eauto.
Qed.

Lemma inv_all : forall B, apply θ A = typ_all B ->
  exists A', A = typ_all A' /\ apply θ A' = B.
Proof using Hwf Hlc Hok HA.
  intros B H. destruct A; simpl in H; try discriminate.
  - destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
    subst. exfalso. eapply W7_mono_not_all; eauto.
  - inversion H; subst. eauto.
Qed.

Lemma inv_arrow : forall B1 B2, apply θ A = typ_arrow B1 B2 ->
  (exists A1 A2, A = typ_arrow A1 A2 /\ apply θ A1 = B1 /\ apply θ A2 = B2) \/
  (exists X, A = typ_var_f X /\ binds X abind_etvar_empty (awl_to_aenv Γ) /\ lk X θ = Some (typ_arrow B1 B2)).
Proof using Hwf Hlc Hok HA.
  intros B1 B2 H. destruct A; simpl in H; try discriminate.
  - destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
    subst. right. eauto.
  - inversion H; subst. left. eauto.
Qed.

Lemma inv_unit : apply θ A = typ_unit ->
  A = typ_unit \/
  (exists X, A = typ_var_f X /\ binds X abind_etvar_empty (awl_to_aenv Γ) /\ lk X θ = Some typ_unit).
Proof using Hwf Hlc Hok HA.
  intros H. destruct A; simpl in H; try discriminate; auto.
  destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H; try discriminate.
  subst. right. eauto.
Qed.

Lemma inv_var : forall Z, apply θ A = typ_var_f Z ->
  (A = typ_var_f Z /\ (binds Z abind_tvar_empty (awl_to_aenv Γ) \/ binds Z abind_stvar_empty (awl_to_aenv Γ))) \/
  (exists X, A = typ_var_f X /\ binds X abind_etvar_empty (awl_to_aenv Γ) /\ lk X θ = Some (typ_var_f Z)).
Proof using Hwf Hlc Hok HA.
  intros Z H. destruct A; simpl in H; try discriminate.
  destruct (W7_var_cases Γ θ _ Hok HA) as [[Hr Hl] | [Hb [T [Hl Hm]]]]; rewrite Hl in H.
  - inversion H; subst. left. auto.
  - subst. right. eauto.
Qed.
End Inv.

Lemma etv_sol : forall Γ θ X, wf_awl Γ -> θ_ok θ Γ -> binds X abind_etvar_empty (awl_to_aenv Γ) ->
  exists T, lk X θ = Some T /\ d_mono_typ (awl_to_denv (tr θ Γ)) T.
Proof. intros Γ θ X _ Hok Hb. eapply W7_etv_sol; eauto. Qed.

(* a reflexive subtyping job on a monotype can be dropped *)
Lemma W7_sub_refl_gen : forall Ψ T, d_mono_typ Ψ T -> forall Ω, Ψ = awl_to_denv Ω ->
  d_wl_red (work_sub T T ⫤ᵃ Ω) -> d_wl_red Ω.
Proof.
  intros Ψ T H. induction H; intros Ω HΩ Hr.
  - inversion Hr; subst; auto.
  - inversion Hr; subst; auto.
  - inversion Hr; subst.
    eapply IHd_mono_typ1; [reflexivity|].
    eapply IHd_mono_typ2; [reflexivity|]. assumption.
Qed.

Lemma d_wl_red_sub_refl_mono : forall Ω T, d_mono_typ (awl_to_denv Ω) T ->
  d_wl_red (work_sub T T ⫤ᵃ Ω) -> d_wl_red Ω.
Proof. intros Ω T H Hr. eapply W7_sub_refl_gen; eauto. Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ===== swapping two atoms everywhere: used to rename the fresh variable of cofinite d_wl_red rules ===== *)
Definition sw_atom (X Y Z:atom) : atom := if eq_var Z X then Y else if eq_var Z Y then X else Z.

Fixpoint sw_typ (X Y:atom) (A:typ) : typ :=
  match A with
  | typ_unit => typ_unit | typ_top => typ_top | typ_bot => typ_bot
  | typ_var_b n => typ_var_b n
  | typ_var_f Z => typ_var_f (sw_atom X Y Z)
  | typ_arrow A1 A2 => typ_arrow (sw_typ X Y A1) (sw_typ X Y A2)
  | typ_all A1 => typ_all (sw_typ X Y A1)
  | typ_union A1 A2 => typ_union (sw_typ X Y A1) (sw_typ X Y A2)
  | typ_intersection A1 A2 => typ_intersection (sw_typ X Y A1) (sw_typ X Y A2)
  end.

Fixpoint sw_exp (X Y:atom) (e:exp) : exp :=
  match e with
  | exp_unit => exp_unit
  | exp_var_b n => exp_var_b n
  | exp_var_f x => exp_var_f (sw_atom X Y x)
  | exp_abs e1 => exp_abs (sw_exp X Y e1)
  | exp_app e1 e2 => exp_app (sw_exp X Y e1) (sw_exp X Y e2)
  | exp_tabs e1 => exp_tabs (sw_exp X Y e1)
  | exp_tapp e1 A => exp_tapp (sw_exp X Y e1) (sw_typ X Y A)
  | exp_anno e1 A => exp_anno (sw_exp X Y e1) (sw_typ X Y A)
  end.

Fixpoint sw_conts (X Y:atom) (cs:conts) : conts :=
  match cs with
  | conts_infabs cd => conts_infabs (sw_contd X Y cd)
  | conts_inftapp A cs' => conts_inftapp (sw_typ X Y A) (sw_conts X Y cs')
  | conts_inftappunion A1 A2 cs' => conts_inftappunion (sw_typ X Y A1) (sw_typ X Y A2) (sw_conts X Y cs')
  | conts_unioninftapp A2 cs' => conts_unioninftapp (sw_typ X Y A2) (sw_conts X Y cs')
  | conts_sub A => conts_sub (sw_typ X Y A)
  end
with sw_contd (X Y:atom) (cd:contd) : contd :=
  match cd with
  | contd_infabsunion A cd' => contd_infabsunion (sw_typ X Y A) (sw_contd X Y cd')
  | contd_infapp e cs => contd_infapp (sw_exp X Y e) (sw_conts X Y cs)
  | contd_unioninfabs A B cd' => contd_unioninfabs (sw_typ X Y A) (sw_typ X Y B) (sw_contd X Y cd')
  end.

Definition sw_work (X Y:atom) (w:work) : work :=
  match w with
  | work_infer e cs => work_infer (sw_exp X Y e) (sw_conts X Y cs)
  | work_check e A => work_check (sw_exp X Y e) (sw_typ X Y A)
  | work_infabs A cd => work_infabs (sw_typ X Y A) (sw_contd X Y cd)
  | work_infabsunion A1 B1 A2 cd => work_infabsunion (sw_typ X Y A1) (sw_typ X Y B1) (sw_typ X Y A2) (sw_contd X Y cd)
  | work_infapp A B e cs => work_infapp (sw_typ X Y A) (sw_typ X Y B) (sw_exp X Y e) (sw_conts X Y cs)
  | work_inftapp A1 A2 cs => work_inftapp (sw_typ X Y A1) (sw_typ X Y A2) (sw_conts X Y cs)
  | work_sub A1 A2 => work_sub (sw_typ X Y A1) (sw_typ X Y A2)
  | work_inftappunion A1 A2 B cs => work_inftappunion (sw_typ X Y A1) (sw_typ X Y A2) (sw_typ X Y B) (sw_conts X Y cs)
  | work_unioninftapp A1 A2 cs => work_unioninftapp (sw_typ X Y A1) (sw_typ X Y A2) (sw_conts X Y cs)
  | work_unioninfabs A1 B1 A2 B2 cd => work_unioninfabs (sw_typ X Y A1) (sw_typ X Y B1) (sw_typ X Y A2) (sw_typ X Y B2) (sw_contd X Y cd)
  | work_applys cs A => work_applys (sw_conts X Y cs) (sw_typ X Y A)
  | work_applyd cd A B => work_applyd (sw_contd X Y cd) (sw_typ X Y A) (sw_typ X Y B)
  end.

Definition sw_abind (X Y:atom) (b:abind) : abind :=
  match b with abind_var_typ A => abind_var_typ (sw_typ X Y A) | _ => b end.

Fixpoint sw_awl (X Y:atom) (Γ:aworklist) : aworklist :=
  match Γ with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_var Γ' Z b => aworklist_cons_var (sw_awl X Y Γ') (sw_atom X Y Z) (sw_abind X Y b)
  | aworklist_cons_work Γ' w => aworklist_cons_work (sw_awl X Y Γ') (sw_work X Y w)
  end.

Fixpoint sw_subst (X Y:atom) (θ:subst_ty) : subst_ty :=
  match θ with
  | nil => nil
  | (Z,T)::θ' => (sw_atom X Y Z, sw_typ X Y T) :: sw_subst X Y θ'
  end.

(* all atoms occurring (free names, binder names, annotations) *)
Fixpoint names_exp (e:exp) : atoms :=
  match e with
  | exp_unit | exp_var_b _ => {}
  | exp_var_f x => {{x}}
  | exp_abs e1 | exp_tabs e1 => names_exp e1
  | exp_app e1 e2 => names_exp e1 \u names_exp e2
  | exp_tapp e1 A | exp_anno e1 A => names_exp e1 \u ftvar_in_typ A
  end.
Fixpoint names_conts (cs:conts) : atoms :=
  match cs with
  | conts_infabs cd => names_contd cd
  | conts_inftapp A cs' => ftvar_in_typ A \u names_conts cs'
  | conts_inftappunion A1 A2 cs' => ftvar_in_typ A1 \u ftvar_in_typ A2 \u names_conts cs'
  | conts_unioninftapp A2 cs' => ftvar_in_typ A2 \u names_conts cs'
  | conts_sub A => ftvar_in_typ A
  end
with names_contd (cd:contd) : atoms :=
  match cd with
  | contd_infabsunion A cd' => ftvar_in_typ A \u names_contd cd'
  | contd_infapp e cs => names_exp e \u names_conts cs
  | contd_unioninfabs A B cd' => ftvar_in_typ A \u ftvar_in_typ B \u names_contd cd'
  end.
Definition names_work (w:work) : atoms :=
  match w with
  | work_infer e cs => names_exp e \u names_conts cs
  | work_check e A => names_exp e \u ftvar_in_typ A
  | work_infabs A cd => ftvar_in_typ A \u names_contd cd
  | work_infabsunion A1 B1 A2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u names_contd cd
  | work_infapp A B e cs => ftvar_in_typ A \u ftvar_in_typ B \u names_exp e \u names_conts cs
  | work_inftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u names_conts cs
  | work_sub A1 A2 => ftvar_in_typ A1 \u ftvar_in_typ A2
  | work_inftappunion A1 A2 B cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftvar_in_typ B \u names_conts cs
  | work_unioninftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u names_conts cs
  | work_unioninfabs A1 B1 A2 B2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u ftvar_in_typ B2 \u names_contd cd
  | work_applys cs A => names_conts cs \u ftvar_in_typ A
  | work_applyd cd A B => names_contd cd \u ftvar_in_typ A \u ftvar_in_typ B
  end.
Fixpoint names_awl (Γ:aworklist) : atoms :=
  match Γ with
  | aworklist_empty => {}
  | aworklist_cons_var Γ' Z b => {{Z}} \u names_awl Γ' \u (match b with abind_var_typ A => ftvar_in_typ A | _ => {} end)
  | aworklist_cons_work Γ' w => names_awl Γ' \u names_work w
  end.


(* ===================== proofs ===================== *)

Lemma sw_atom_invol : forall X Y Z, sw_atom X Y (sw_atom X Y Z) = Z.
Proof.
  intros. unfold sw_atom at 2.
  destruct (eq_var Z X), (eq_var Z Y); subst; unfold sw_atom;
  repeat (match goal with |- context [eq_var ?a ?b] => destruct (eq_var a b) end); subst; try congruence.
Qed.

Lemma sw_atom_notin : forall X Y Z, Z <> X -> Z <> Y -> sw_atom X Y Z = Z.
Proof.
  intros. unfold sw_atom. destruct (eq_var Z X); [congruence|].
  destruct (eq_var Z Y); congruence.
Qed.

Lemma sw_atom_inj : forall X Y Z W, sw_atom X Y Z = sw_atom X Y W -> Z = W.
Proof.
  intros. rewrite <- (sw_atom_invol X Y Z), H. apply sw_atom_invol.
Qed.

(* ---- types ---- *)
Lemma sw_typ_open_rec : forall A B k X Y,
  sw_typ X Y (open_typ_wrt_typ_rec k B A) = open_typ_wrt_typ_rec k (sw_typ X Y B) (sw_typ X Y A).
Proof.
  induction A; intros; simpl; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
Qed.

Lemma sw_typ_open : forall A B X Y, sw_typ X Y (open_typ_wrt_typ A B) = open_typ_wrt_typ (sw_typ X Y A) (sw_typ X Y B).
Proof. intros. unfold open_typ_wrt_typ. apply sw_typ_open_rec. Qed.

Lemma sw_typ_open_var : forall A Z X Y, Z <> X -> Z <> Y ->
  sw_typ X Y (open_typ_wrt_typ A (typ_var_f Z)) = open_typ_wrt_typ (sw_typ X Y A) (typ_var_f Z).
Proof. intros. rewrite sw_typ_open. simpl. rewrite sw_atom_notin; auto. Qed.

Lemma sw_typ_invol : forall A X Y, sw_typ X Y (sw_typ X Y A) = A.
Proof.
  induction A; intros; simpl; auto; try (rewrite IHA1, IHA2; auto); try (rewrite IHA; auto).
  rewrite sw_atom_invol; auto.
Qed.

Lemma sw_typ_fresh : forall A X Y, X `notin` ftvar_in_typ A -> Y `notin` ftvar_in_typ A -> sw_typ X Y A = A.
Proof.
  induction A; intros; simpl in *; auto.
  - rewrite sw_atom_notin; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
Qed.

Lemma lc_typ_sw : forall A, lc_typ A -> forall X Y, lc_typ (sw_typ X Y A).
Proof.
  induction 1; intros a b; simpl; try constructor; auto.
  intros Z. specialize (H0 (sw_atom a b Z) a b).
  rewrite sw_typ_open in H0. simpl in H0. rewrite sw_atom_invol in H0. auto.
Qed.

(* ---- expressions ---- *)
Lemma sw_exp_open_exp_rec : forall e e1 k X Y,
  sw_exp X Y (open_exp_wrt_exp_rec k e1 e) = open_exp_wrt_exp_rec k (sw_exp X Y e1) (sw_exp X Y e).
Proof.
  induction e; intros; simpl; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
  - rewrite IHe; auto.
  - rewrite IHe; auto.
Qed.

Lemma sw_exp_open_typ_rec : forall e A k X Y,
  sw_exp X Y (open_exp_wrt_typ_rec k A e) = open_exp_wrt_typ_rec k (sw_typ X Y A) (sw_exp X Y e).
Proof.
  induction e; intros; simpl; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
  - rewrite IHe, sw_typ_open_rec; auto.
  - rewrite IHe, sw_typ_open_rec; auto.
Qed.

Lemma sw_exp_open_exp : forall e x X Y, sw_exp X Y (open_exp_wrt_exp e (exp_var_f x)) = open_exp_wrt_exp (sw_exp X Y e) (exp_var_f (sw_atom X Y x)).
Proof. intros. unfold open_exp_wrt_exp. apply sw_exp_open_exp_rec. Qed.

Lemma sw_exp_open_typ : forall e Z X Y, sw_exp X Y (open_exp_wrt_typ e (typ_var_f Z)) = open_exp_wrt_typ (sw_exp X Y e) (typ_var_f (sw_atom X Y Z)).
Proof. intros. unfold open_exp_wrt_typ. rewrite sw_exp_open_typ_rec. reflexivity. Qed.

Lemma sw_exp_open_exp_var : forall e z X Y, z <> X -> z <> Y ->
  sw_exp X Y (open_exp_wrt_exp e (exp_var_f z)) = open_exp_wrt_exp (sw_exp X Y e) (exp_var_f z).
Proof. intros. rewrite sw_exp_open_exp, sw_atom_notin; auto. Qed.

Lemma sw_exp_open_typ_var : forall e Z X Y, Z <> X -> Z <> Y ->
  sw_exp X Y (open_exp_wrt_typ e (typ_var_f Z)) = open_exp_wrt_typ (sw_exp X Y e) (typ_var_f Z).
Proof. intros. rewrite sw_exp_open_typ, sw_atom_notin; auto. Qed.

Lemma sw_exp_fresh : forall e X Y, X `notin` names_exp e -> Y `notin` names_exp e -> sw_exp X Y e = e.
Proof.
  induction e; intros; simpl in *; auto.
  - rewrite sw_atom_notin; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
  - rewrite IHe, sw_typ_fresh; auto.
  - rewrite IHe, sw_typ_fresh; auto.
Qed.

Scheme W8_conts_ind' := Induction for conts Sort Prop
with W8_contd_ind' := Induction for contd Sort Prop.
Combined Scheme W8_conts_contd_ind from W8_conts_ind', W8_contd_ind'.

Lemma sw_cc_fresh : forall X Y,
  (forall cs, X `notin` names_conts cs -> Y `notin` names_conts cs -> sw_conts X Y cs = cs) /\
  (forall cd, X `notin` names_contd cd -> Y `notin` names_contd cd -> sw_contd X Y cd = cd).
Proof.
  intros X Y. apply W8_conts_contd_ind; intros; simpl in *;
    repeat (first [rewrite sw_typ_fresh | rewrite sw_exp_fresh]; [|auto..]); try (rewrite H; auto); auto.
Qed.

Lemma sw_conts_fresh : forall cs X Y, X `notin` names_conts cs -> Y `notin` names_conts cs -> sw_conts X Y cs = cs.
Proof. intros. apply (proj1 (sw_cc_fresh X Y)); auto. Qed.
Lemma sw_contd_fresh : forall cd X Y, X `notin` names_contd cd -> Y `notin` names_contd cd -> sw_contd X Y cd = cd.
Proof. intros. apply (proj2 (sw_cc_fresh X Y)); auto. Qed.

Lemma sw_work_fresh : forall w X Y, X `notin` names_work w -> Y `notin` names_work w -> sw_work X Y w = w.
Proof.
  destruct w; intros; simpl in *;
    repeat first [rewrite sw_typ_fresh | rewrite sw_exp_fresh | rewrite sw_conts_fresh | rewrite sw_contd_fresh]; auto.
Qed.

Lemma sw_awl_fresh : forall Ω X Y, X `notin` names_awl Ω -> Y `notin` names_awl Ω -> sw_awl X Y Ω = Ω.
Proof.
  induction Ω; intros; simpl in *; auto.
  - destruct ab; simpl in *; rewrite IHΩ, sw_atom_notin; auto; try (f_equal; rewrite sw_typ_fresh; auto).
  - rewrite IHΩ, sw_work_fresh; auto.
Qed.

(* ---- apply / tr ---- *)
Lemma sw_lk : forall θ Z X Y, lk (sw_atom X Y Z) (sw_subst X Y θ) = option_map (sw_typ X Y) (lk Z θ).
Proof.
  induction θ as [|[W T] θ IH]; intros Z X Y; simpl; auto.
  destruct (eq_var Z W) as [e|n]; destruct (eq_var (sw_atom X Y Z) (sw_atom X Y W)) as [h|h]; simpl; auto.
  - subst; congruence.
  - apply sw_atom_inj in h; congruence.
Qed.

Lemma sw_apply : forall θ A X Y, sw_typ X Y (apply θ A) = apply (sw_subst X Y θ) (sw_typ X Y A).
Proof.
  induction A; intros; simpl; auto.
  - rewrite sw_lk. destruct (lk X θ); simpl; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto.
  - rewrite IHA1, IHA2; auto.
Qed.

Lemma sw_ap_cc : forall θ X Y,
  (forall cs, sw_conts X Y (ap_conts θ cs) = ap_conts (sw_subst X Y θ) (sw_conts X Y cs)) /\
  (forall cd, sw_contd X Y (ap_contd θ cd) = ap_contd (sw_subst X Y θ) (sw_contd X Y cd)).
Proof.
  intros. apply W8_conts_contd_ind; intros; simpl; try rewrite H; try rewrite H0; try rewrite !sw_apply; auto.
Qed.

Lemma sw_tr : forall θ Γ X Y, sw_awl X Y (tr θ Γ) = tr (sw_subst X Y θ) (sw_awl X Y Γ).
Proof.
  induction Γ; intros; simpl; auto.
  - destruct ab; simpl; try rewrite IHΓ; auto.
    rewrite sw_apply. auto.
  - rewrite IHΓ. f_equal.
    destruct w; simpl; unfold apply_exp; 
      rewrite ?(proj1 (sw_ap_cc θ X Y)), ?(proj2 (sw_ap_cc θ X Y)), ?sw_apply; auto.
Qed.

(* ---- swap on declarative environments ---- *)
Definition sw_dbind (X Y:atom) (b:dbind) : dbind :=
  match b with dbind_typ A => dbind_typ (sw_typ X Y A) | _ => b end.

Fixpoint sw_denv (X Y:atom) (Ψ:denv) : denv :=
  match Ψ with
  | nil => nil
  | (Z,b)::Ψ' => (sw_atom X Y Z, sw_dbind X Y b) :: sw_denv X Y Ψ'
  end.

Lemma sw_denv_cons : forall X Y x b Ψ, sw_denv X Y (x ~ b ++ Ψ) = sw_atom X Y x ~ sw_dbind X Y b ++ sw_denv X Y Ψ.
Proof. reflexivity. Qed.

Lemma sw_awl_denv : forall Γ X Y, awl_to_denv (sw_awl X Y Γ) = sw_denv X Y (awl_to_denv Γ).
Proof.
  induction Γ; intros; simpl; auto.
  destruct ab; simpl; rewrite IHΓ; auto.
Qed.

Lemma sw_binds : forall Ψ x b X Y, binds x b Ψ -> binds (sw_atom X Y x) (sw_dbind X Y b) (sw_denv X Y Ψ).
Proof.
  induction Ψ as [|[z c] Ψ IH]; intros x b X Y H.
  - inversion H.
  - unfold binds in *. simpl in *. destruct H as [H|H].
    + inversion H; subst. left; reflexivity.
    + right. apply IH; auto.
Qed.

Lemma sw_notin_dom : forall Ψ Z X Y, Z `notin` dom Ψ -> sw_atom X Y Z `notin` dom (sw_denv X Y Ψ).
Proof.
  induction Ψ as [|[x b] Ψ IH]; simpl; intros Z X Y H; [fsetdec|].
  assert (Z <> x) by fsetdec.
  assert (Z `notin` dom Ψ) by fsetdec.
  apply IH with (X:=X) (Y:=Y) in H1.
  assert (sw_atom X Y Z <> sw_atom X Y x) by (intro; apply H0; eapply sw_atom_inj; eauto).
  fsetdec.
Qed.

Lemma s_in_sw : forall Z A, s_in Z A -> forall a b, s_in (sw_atom a b Z) (sw_typ a b A).
Proof.
  induction 1; intros a b; simpl.
  - constructor.
  - constructor; auto using lc_typ_sw.
  - apply s_in__arrow2; auto using lc_typ_sw.
  - apply s_in__all with (L := L \u {{a}} \u {{b}}). intros Y HY.
    rewrite <- sw_typ_open_var by fsetdec. apply H0; fsetdec.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma d_wf_typ_sw : forall Ψ A, d_wf_typ Ψ A -> forall a b, d_wf_typ (sw_denv a b Ψ) (sw_typ a b A).
Proof.
  induction 1; intros a b; simpl.
  - constructor.
  - constructor.
  - constructor.
  - apply d_wf_typ__tvar. apply (sw_binds _ _ _ a b) in H. exact H.
  - apply d_wf_typ__stvar. apply (sw_binds _ _ _ a b) in H. exact H.
  - constructor; auto.
  - apply d_wf_typ__all with (L := L \u {{a}} \u {{b}}).
    + intros Y HY. pose proof (s_in_sw _ _ (H Y ltac:(fsetdec)) a b) as H2.
      rewrite sw_typ_open_var in H2 by fsetdec. simpl in H2. rewrite sw_atom_notin in H2 by fsetdec. auto.
    + intros Y HY. rewrite <- sw_typ_open_var by fsetdec.
      specialize (H1 Y ltac:(fsetdec) a b). rewrite sw_denv_cons in H1. simpl in H1.
      rewrite sw_atom_notin in H1 by fsetdec. auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma d_wf_tenv_sw : forall Ψ, d_wf_tenv Ψ -> forall a b, d_wf_tenv (sw_denv a b Ψ).
Proof.
  induction 1; intros a b.
  - constructor.
  - rewrite sw_denv_cons. simpl. constructor; auto using sw_notin_dom.
  - rewrite sw_denv_cons. simpl. constructor; auto using sw_notin_dom, d_wf_typ_sw.
Qed.

Lemma d_wf_env_sw : forall Ψ, d_wf_env Ψ -> forall a b, d_wf_env (sw_denv a b Ψ).
Proof.
  induction 1; intros a b.
  - constructor. apply d_wf_tenv_sw; auto.
  - rewrite sw_denv_cons. simpl. apply d_wf_env__stvar; auto using sw_notin_dom.
Qed.

Lemma d_mono_typ_sw : forall Ψ A, d_mono_typ Ψ A -> forall a b, d_mono_typ (sw_denv a b Ψ) (sw_typ a b A).
Proof.
  induction 1; intros a b; simpl; try constructor; auto.
  apply (sw_binds _ _ _ a b) in H. exact H.
Qed.

Lemma d_wneq_all_sw : forall Ψ A, d_wneq_all Ψ A -> forall a b, d_wneq_all (sw_denv a b Ψ) (sw_typ a b A).
Proof.
  induction 1; intros a b; simpl.
  - constructor.
  - constructor.
  - constructor. apply (sw_binds _ _ _ a b) in H. exact H.
  - constructor; auto using lc_typ_sw.
  - apply d_wneq_all__union1; auto using lc_typ_sw.
  - apply d_wneq_all__union2; auto using lc_typ_sw.
  - constructor; auto.
Qed.

(* versions phrased on worklists *)
Section AwlSw.
Variables (a b : atom).
Local Notation sA := (sw_typ a b).

Lemma wf_typ_awl : forall Γ A, d_wf_typ (awl_to_denv Γ) A -> d_wf_typ (awl_to_denv (sw_awl a b Γ)) (sA A).
Proof. intros. rewrite sw_awl_denv. apply d_wf_typ_sw; auto. Qed.
Lemma wf_env_awl : forall Γ, d_wf_env (awl_to_denv Γ) -> d_wf_env (awl_to_denv (sw_awl a b Γ)).
Proof. intros. rewrite sw_awl_denv. apply d_wf_env_sw; auto. Qed.
Lemma wf_tenv_awl : forall Γ, d_wf_tenv (awl_to_denv Γ) -> d_wf_tenv (awl_to_denv (sw_awl a b Γ)).
Proof. intros. rewrite sw_awl_denv. apply d_wf_tenv_sw; auto. Qed.
Lemma mono_awl : forall Γ A, d_mono_typ (awl_to_denv Γ) A -> d_mono_typ (awl_to_denv (sw_awl a b Γ)) (sA A).
Proof. intros. rewrite sw_awl_denv. apply d_mono_typ_sw; auto. Qed.
Lemma wneq_awl : forall Γ A, d_wneq_all (awl_to_denv Γ) A -> d_wneq_all (awl_to_denv (sw_awl a b Γ)) (sA A).
Proof. intros. rewrite sw_awl_denv. apply d_wneq_all_sw; auto. Qed.
Lemma binds_awl : forall Γ x A, binds x (dbind_typ A) (awl_to_denv Γ) ->
  binds (sw_atom a b x) (dbind_typ (sA A)) (awl_to_denv (sw_awl a b Γ)).
Proof. intros. rewrite sw_awl_denv. apply (sw_binds _ _ _ a b) in H. exact H. Qed.
End AwlSw.

Lemma apply_conts_sw : forall cs A w, apply_conts cs A w -> forall a b, apply_conts (sw_conts a b cs) (sw_typ a b A) (sw_work a b w).
Proof. induction 1; intros a b; simpl; constructor. Qed.
Lemma apply_contd_sw : forall cd A B w, apply_contd cd A B w -> forall a b, apply_contd (sw_contd a b cd) (sw_typ a b A) (sw_typ a b B) (sw_work a b w).
Proof. induction 1; intros a b; simpl; constructor. Qed.

Lemma s_in_open_sw : forall (L:atoms) A p q,
  (forall Z, Z `notin` L -> s_in Z (open_typ_wrt_typ A (typ_var_f Z))) ->
  forall Z, Z `notin` L \u {{p}} \u {{q}} -> s_in Z (open_typ_wrt_typ (sw_typ p q A) (typ_var_f Z)).
Proof.
  intros L A p q H Z HZ.
  pose proof (s_in_sw _ _ (H Z ltac:(fsetdec)) p q) as H2.
  rewrite sw_typ_open_var in H2 by fsetdec. simpl in H2. rewrite sw_atom_notin in H2 by fsetdec. auto.
Qed.

Local Hint Resolve wf_typ_awl wf_env_awl wf_tenv_awl mono_awl wneq_awl binds_awl : swh.
Local Hint Extern 1 (d_wf_typ _ (typ_var_f _)) => refine (wf_typ_awl _ _ _ (typ_var_f _) _) : swh.
Local Hint Extern 1 (d_wf_typ _ (typ_all _)) => refine (wf_typ_awl _ _ _ (typ_all _) _) : swh.

(* use the premise of a cofinite rule at a fresh Z, renaming back *)
Ltac cofin_use H Z p q :=
  specialize (H Z ltac:(fsetdec) p q);
  rewrite ?(sw_atom_notin p q Z) in H by fsetdec;
  rewrite ?sw_typ_open_var, ?sw_exp_open_exp_var, ?sw_exp_open_typ_var in H by fsetdec;
  exact H.

Ltac cofin L p q :=
  intros ?Z ?HZ;
  match goal with
  | H : forall Z, Z `notin` L -> forall p' q', d_wl_red _ |- _ => 
    match goal with Z : atom |- _ => cofin_use H Z p q end
  end.

Lemma d_wl_red_swap : forall Ω, d_wl_red Ω -> forall X Y, d_wl_red (sw_awl X Y Ω).
Proof.
  induction 1; intros p q; simpl in *.
  all: try solve [econstructor; eauto with swh].
  - (* sub_alll *)
    eapply d_wl_red__sub_alll with (L := L \u {{p}} \u {{q}}) (T := sw_typ p q T).
    + eauto with swh.
    + apply (s_in_open_sw L); assumption.
    + eauto with swh.
    + specialize (IHd_wl_red p q); rewrite sw_typ_open in IHd_wl_red; exact IHd_wl_red.
  - (* sub_all *)
    eapply d_wl_red__sub_all with (L := L \u {{p}} \u {{q}}).
    + apply (s_in_open_sw L); assumption.
    + apply (s_in_open_sw L); assumption.
    + cofin L p q.
  - (* chk_absarrow *)
    eapply d_wl_red__chk_absarrow with (L := L \u {{p}} \u {{q}}).
    + eauto with swh.
    + cofin L p q.
  - (* chk_abstop *)
    eapply d_wl_red__chk_abstop with (L := L \u {{p}} \u {{q}}).
    cofin L p q.
  - (* inf_tabs *)
    eapply d_wl_red__inf_tabs with (L := L \u {{p}} \u {{q}}).
    + apply (s_in_open_sw L); assumption.
    + cofin L p q.
  - (* inf_abs_mono *)
    eapply d_wl_red__inf_abs_mono with (L := L \u {{p}} \u {{q}}) (T1 := sw_typ p q T1) (T2 := sw_typ p q T2).
    + match goal with H : d_mono_typ _ (typ_arrow _ _) |- _ => exact (mono_awl p q _ _ H) end.
    + cofin L p q.
  - (* infabs_all *)
    eapply d_wl_red__infabs_all; [eauto with swh | eauto with swh |].
    specialize (IHd_wl_red p q); rewrite sw_typ_open in IHd_wl_red; exact IHd_wl_red.
  - (* inftapp_all *)
    eapply d_wl_red__inftapp_all; [eauto with swh | eauto with swh | eauto with swh |].
    specialize (IHd_wl_red p q); rewrite sw_typ_open in IHd_wl_red; exact IHd_wl_red.
  - (* applys *)
    eapply d_wl_red__applys; [eapply apply_conts_sw; eauto |].
    exact (IHd_wl_red p q).
  - (* applyd *)
    eapply d_wl_red__applyd; [eapply apply_contd_sw; eauto |].
    exact (IHd_wl_red p q).
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ===================== helpers ===================== *)

Fixpoint S1_dom (θ:subst_ty) : atoms :=
  match θ with
  | nil => {}
  | (X,_) :: θ' => {{X}} \u S1_dom θ'
  end.

Lemma S1_dom_notin : forall θ X, X `notin` S1_dom θ -> lk X θ = None.
Proof.
  induction θ as [|[Y T] θ IH]; simpl; intros X H; auto.
  destruct (eq_var X Y); [subst; fsetdec|]. apply IH. fsetdec.
Qed.

(* a non-existential binding of X in Γ forces θ X = None *)
Lemma S1_ok_none : forall Γ θ X b, θ_ok θ Γ -> binds X b (awl_to_aenv Γ) ->
  b <> abind_etvar_empty -> lk X θ = None.
Proof.
  intro Γ; induction Γ as [|Γ IH Y ab|Γ IH w]; intros θ X b Hok Hb Hne; simpl in Hok, Hb.
  - inversion Hb.
  - destruct Hok as [Hok1 Hok2].
    change (binds X b ((Y, ab) :: awl_to_aenv Γ)) in Hb.
    apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb].
    + subst. destruct ab; try exact Hok2; congruence.
    + eauto.
  - eauto.
Qed.

Fixpoint S1_rm (X:atom) (θ:subst_ty) : subst_ty :=
  match θ with
  | nil => nil
  | (Y,T) :: θ' => if eq_var Y X then S1_rm X θ' else (Y,T) :: S1_rm X θ'
  end.

Lemma S1_rm_lk : forall θ X Y, lk Y (S1_rm X θ) = if eq_var Y X then None else lk Y θ.
Proof.
  induction θ as [|[Z T] θ IH]; intros X Y; simpl.
  - destruct (eq_var Y X); auto.
  - destruct (eq_var Z X) as [e|ne]; [rewrite IH|simpl; rewrite IH];
    repeat (destruct (eq_var Y X); destruct (eq_var Y Z); subst; simpl; auto; try congruence).
Qed.

Lemma S1_rm_lk_same : forall θ X, lk X (S1_rm X θ) = None.
Proof. intros. rewrite S1_rm_lk. destruct (X == X); [reflexivity|congruence]. Qed.

Lemma S1_rm_lc : forall θ X, lc_subst θ -> lc_subst (S1_rm X θ).
Proof.
  intros θ X Hlc Y T H. rewrite S1_rm_lk in H.
  destruct (eq_var Y X); [discriminate|]. eapply Hlc; eauto.
Qed.

Lemma S1_lc_cons : forall θ X T, lc_subst θ -> lcn 0 T -> lc_subst ((X,T)::θ).
Proof.
  intros θ X T Hlc HT Y T' H. simpl in H. destruct (eq_var Y X).
  - inversion H; subst; auto.
  - eauto.
Qed.

Lemma S1_lk_hd : forall θ X T, lk X ((X,T)::θ) = Some T.
Proof. intros. simpl. destruct (eq_var X X); [reflexivity|congruence]. Qed.

(* reflexive subtyping on monotypes can be introduced *)
Lemma S1_sub_refl_mono : forall Ψ T, d_mono_typ Ψ T -> forall Ω,
  Ψ = awl_to_denv Ω -> d_wf_env Ψ -> d_wl_red Ω ->
  d_wl_red (aworklist_cons_work Ω (work_sub T T)).
Proof.
  induction 1; intros Ω HΨ Henv Hd.
  - constructor; [rewrite <- HΨ; auto | auto].
  - constructor; [rewrite <- HΨ; auto | rewrite <- HΨ; constructor; auto | auto].
  - constructor.
    assert (Hd1 := IHd_mono_typ1 Ω HΨ Henv Hd).
    apply (IHd_mono_typ2 (aworklist_cons_work Ω (work_sub A1 A1))); auto.
Qed.

Lemma S1_wf_all_inv : forall Σ B, a_wf_typ Σ (typ_all B) ->
  exists L, forall X, X `notin` L -> s_in X (open_typ_wrt_typ B (typ_var_f X)).
Proof. intros Σ B H. inversion H; subst. eauto. Qed.

Lemma S1_wf_inter_inv : forall Σ B1 B2, a_wf_typ Σ (typ_intersection B1 B2) ->
  a_wf_typ Σ B1 /\ a_wf_typ Σ B2.
Proof. intros Σ B1 B2 H. inversion H; subst. auto. Qed.

Lemma S1_wf_union_inv : forall Σ B1 B2, a_wf_typ Σ (typ_union B1 B2) ->
  a_wf_typ Σ B1 /\ a_wf_typ Σ B2.
Proof. intros Σ B1 B2 H. inversion H; subst. auto. Qed.

(* ---- names of transferred worklists are contained in dom Σ ---- *)
Lemma S1_ftvar_open_lower : forall A n B,
  ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec n B A).
Proof.
  induction A; intros m B; simpl; try fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - apply IHA.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
Qed.

Lemma S1_wf_ftvar : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] dom Σ.
Proof.
  intros Σ A H. induction H; simpl.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - pick fresh X for (L `union` ftvar_in_typ A).
    assert (HX : X `notin` L) by auto.
    specialize (H1 X HX).
    pose proof (S1_ftvar_open_lower A 0 (typ_var_f X)) as Hl. unfold open_typ_wrt_typ in H1.
    intros y Hy0. pose proof Hy0 as Hy. apply Hl in Hy. apply H1 in Hy.
    simpl in Hy. apply AtomSetImpl.add_3 in Hy.
    + exact Hy.
    + intro Heq. subst. apply Fr. auto.
  - fsetdec.
  - fsetdec.
Qed.

Lemma S1_names_open_exp : forall e k v,
  names_exp e [<=] names_exp (open_exp_wrt_exp_rec k v e).
Proof.
  induction e; intros k v; simpl; try fsetdec.
  - apply IHe.
  - specialize (IHe1 k v); specialize (IHe2 k v); fsetdec.
  - apply IHe.
  - specialize (IHe k v); fsetdec.
  - specialize (IHe k v); fsetdec.
Qed.

Lemma S1_names_open_typ : forall e k B,
  names_exp e [<=] names_exp (open_exp_wrt_typ_rec k B e).
Proof.
  induction e; intros k v; simpl; try fsetdec.
  - apply IHe.
  - specialize (IHe1 k v); specialize (IHe2 k v); fsetdec.
  - apply IHe.
  - specialize (IHe k v); pose proof (S1_ftvar_open_lower A k v); fsetdec.
  - specialize (IHe k v); pose proof (S1_ftvar_open_lower A k v); fsetdec.
Qed.

Lemma S1_wf_exp_names : forall Σ e, a_wf_exp Σ e -> names_exp e [<=] dom Σ.
Proof.
  induction 1; simpl.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - destruct (atom_fresh (L `union` names_exp e)) as [x Hx].
    assert (Hn : x `notin` L) by fsetdec.
    specialize (H1 x Hn). unfold open_exp_wrt_exp in H1.
    pose proof (S1_names_open_exp e 0 (exp_var_f x)) as Hlow. simpl in H1.
    intros z Hz. assert (Hz2 : z `in` names_exp (open_exp_wrt_exp_rec 0 (exp_var_f x) e)) by (apply Hlow; auto).
    apply H1 in Hz2. assert (z <> x) by (intro; subst; fsetdec). fsetdec.
  - fsetdec.
  - destruct (atom_fresh (L `union` names_exp e `union` ftvar_in_typ A)) as [x Hx].
    assert (Hn : x `notin` L) by fsetdec.
    specialize (H1 x Hn). unfold open_exp_wrt_typ in H1. unfold open_typ_wrt_typ in H1.
    pose proof (S1_names_open_typ e 0 (typ_var_f x)) as Hl1.
    pose proof (S1_ftvar_open_lower A 0 (typ_var_f x)) as Hl2.
    simpl in H1.
    intros z Hz. assert (z <> x) by (intro; subst; fsetdec).
    assert (z `in` names_exp (open_exp_wrt_typ_rec 0 (typ_var_f x) e) \/ z `in` ftvar_in_typ (open_typ_wrt_typ_rec 0 (typ_var_f x) A))
      by (apply AtomSetImpl.union_1 in Hz; destruct Hz as [Hz|Hz]; [left; apply Hl1; auto | right; apply Hl2; auto]).
    assert (Hu : z `in` names_exp (open_exp_wrt_typ_rec 0 (typ_var_f x) e) `union` ftvar_in_typ (open_typ_wrt_typ_rec 0 (typ_var_f x) A)) by fsetdec.
    apply H1 in Hu. fsetdec.
  - pose proof (S1_wf_ftvar _ _ H). fsetdec.
  - pose proof (S1_wf_ftvar _ _ H). fsetdec.
Qed.

Definition S1_clo (θ:subst_ty) (D:atoms) : Prop :=
  forall Z T, Z `in` D -> lk Z θ = Some T -> ftvar_in_typ T [<=] D.

Lemma S1_ftv_apply : forall θ D A, S1_clo θ D -> ftvar_in_typ A [<=] D ->
  ftvar_in_typ (apply θ A) [<=] D.
Proof.
  intros θ D A Hc. induction A; simpl; intros H; try fsetdec.
  - match goal with |- context[lk ?z θ] => destruct (lk z θ) as [T|] eqn:Hlk end.
    + eapply Hc; [|exact Hlk]. fsetdec.
    + simpl. exact H.
  - assert (ftvar_in_typ A1 [<=] D) by fsetdec. assert (ftvar_in_typ A2 [<=] D) by fsetdec.
    specialize (IHA1 H0). specialize (IHA2 H1). fsetdec.
  - auto.
  - assert (ftvar_in_typ A1 [<=] D) by fsetdec. assert (ftvar_in_typ A2 [<=] D) by fsetdec.
    specialize (IHA1 H0). specialize (IHA2 H1). fsetdec.
  - assert (ftvar_in_typ A1 [<=] D) by fsetdec. assert (ftvar_in_typ A2 [<=] D) by fsetdec.
    specialize (IHA1 H0). specialize (IHA2 H1). fsetdec.
Qed.

Lemma S1_ftv_apply_wf : forall θ Σ A, S1_clo θ (dom Σ) -> a_wf_typ Σ A ->
  ftvar_in_typ (apply θ A) [<=] dom Σ.
Proof. intros. apply S1_ftv_apply; auto. apply S1_wf_ftvar; auto. Qed.

Fixpoint S1_nconts (θ:subst_ty) (Σ:aenv) (cs:conts) {struct cs} :
  S1_clo θ (dom Σ) -> wf_conts Σ cs -> names_conts (ap_conts θ cs) [<=] dom Σ
with S1_ncontd (θ:subst_ty) (Σ:aenv) (cd:contd) {struct cd} :
  S1_clo θ (dom Σ) -> wf_contd Σ cd -> names_contd (ap_contd θ cd) [<=] dom Σ.
Proof.
  - destruct cs; simpl; intros Hc Hw.
    + exact (S1_ncontd θ Σ _ Hc Hw).
    + destruct Hw as [H1 H2]. pose proof (S1_ftv_apply_wf _ _ _ Hc H1).
      pose proof (S1_nconts θ Σ _ Hc H2). fsetdec.
    + destruct Hw as [H1 [H2 H3]]. pose proof (S1_ftv_apply_wf _ _ _ Hc H1).
      pose proof (S1_ftv_apply_wf _ _ _ Hc H2).
      pose proof (S1_nconts θ Σ _ Hc H3). fsetdec.
    + destruct Hw as [H1 H2]. pose proof (S1_ftv_apply_wf _ _ _ Hc H1).
      pose proof (S1_nconts θ Σ _ Hc H2). fsetdec.
    + exact (S1_ftv_apply_wf _ _ _ Hc Hw).
  - destruct cd; simpl; intros Hc Hw.
    + destruct Hw as [H1 H2]. pose proof (S1_ftv_apply_wf _ _ _ Hc H1).
      pose proof (S1_ncontd θ Σ _ Hc H2). fsetdec.
    + destruct Hw as [H1 H2]. unfold apply_exp.
      pose proof (S1_wf_exp_names _ _ (proj1 H1)).
      pose proof (S1_nconts θ Σ _ Hc H2). fsetdec.
    + destruct Hw as [H1 [H2 H3]]. pose proof (S1_ftv_apply_wf _ _ _ Hc H1).
      pose proof (S1_ftv_apply_wf _ _ _ Hc H2).
      pose proof (S1_ncontd θ Σ _ Hc H3). fsetdec.
Qed.

Lemma S1_nwork : forall θ Σ w, S1_clo θ (dom Σ) -> wf_work Σ w ->
  names_work (apply_work θ w) [<=] dom Σ.
Proof.
  intros θ Σ w Hc Hw.
  assert (Ht : forall A, a_wf_typ Σ A -> ftvar_in_typ (apply θ A) [<=] dom Σ) by (intros; apply S1_ftv_apply_wf; auto).
  assert (He : forall e, wf_exp Σ e -> names_exp (apply_exp θ e) [<=] dom Σ)
    by (intros e He; unfold apply_exp; apply S1_wf_exp_names; exact (proj1 He)).
  destruct w; simpl in Hw |- *.
  - destruct Hw as [H1 H2]. pose proof (He _ H1). pose proof (S1_nconts θ Σ _ Hc H2). fsetdec.
  - destruct Hw as [H1 H2]. pose proof (He _ H1). pose proof (Ht _ H2). fsetdec.
  - destruct Hw as [H1 H2]. pose proof (Ht _ H1). pose proof (S1_ncontd θ Σ _ Hc H2). fsetdec.
  - destruct Hw as [H1 [H2 [H3 H4]]]. pose proof (Ht _ H1). pose proof (Ht _ H2). pose proof (Ht _ H3).
    pose proof (S1_ncontd θ Σ _ Hc H4). fsetdec.
  - destruct Hw as [H1 [H2 [H3 H4]]]. pose proof (Ht _ H1). pose proof (Ht _ H2). pose proof (He _ H3).
    pose proof (S1_nconts θ Σ _ Hc H4). fsetdec.
  - destruct Hw as [H1 [H2 H3]]. pose proof (Ht _ H1). pose proof (Ht _ H2).
    pose proof (S1_nconts θ Σ _ Hc H3). fsetdec.
  - destruct Hw as [H1 H2]. pose proof (Ht _ H1). pose proof (Ht _ H2). fsetdec.
  - destruct Hw as [H1 [H2 [H3 H4]]]. pose proof (Ht _ H1). pose proof (Ht _ H2). pose proof (Ht _ H3).
    pose proof (S1_nconts θ Σ _ Hc H4). fsetdec.
  - destruct Hw as [H1 [H2 H3]]. pose proof (Ht _ H1). pose proof (Ht _ H2).
    pose proof (S1_nconts θ Σ _ Hc H3). fsetdec.
  - destruct Hw as [H1 [H2 [H3 [H4 H5]]]]. pose proof (Ht _ H1). pose proof (Ht _ H2). pose proof (Ht _ H3). pose proof (Ht _ H4).
    pose proof (S1_ncontd θ Σ _ Hc H5). fsetdec.
  - destruct Hw as [H1 H2]. pose proof (S1_nconts θ Σ _ Hc H1). pose proof (Ht _ H2). fsetdec.
  - destruct Hw as [H1 [H2 H3]]. pose proof (S1_ncontd θ Σ _ Hc H1). pose proof (Ht _ H2). pose proof (Ht _ H3). fsetdec.
Qed.

Lemma S1_mono_ftvar : forall Ψ T, d_mono_typ Ψ T -> ftvar_in_typ T [<=] dom Ψ.
Proof.
  induction 1; simpl.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
Qed.

Lemma S1_dom_tr : forall θ Γ Z, Z `in` dom (awl_to_denv (tr θ Γ)) -> Z `in` dom (awl_to_aenv Γ).
Proof.
  intros θ.
  induction Γ; simpl; intros Z H.
  - fsetdec.
  - destruct ab; simpl in H |- *; try (apply IHΓ in H; fsetdec);
      (rewrite AtomSetFacts.add_iff in H; destruct H as [H|H]; [fsetdec | apply IHΓ in H; fsetdec]).
  - apply IHΓ in H. auto.
Qed.

(* values of θ on names of Γ only mention names of Γ *)
Lemma S1_clo_awl : forall Γ θ, wf_awl Γ -> θ_ok θ Γ -> S1_clo θ (dom (awl_to_aenv Γ)).
Proof.
  intros Γ θ. induction Γ as [|Γ IHΓ a ab|Γ IHΓ w]; simpl; intros Hwf Hok Z T HZ Hlk.
  - fsetdec.
  - destruct Hwf as [Hwf [HX _]]. destruct Hok as [Hok Hok2].
    pose proof (IHΓ Hwf Hok) as IH.
    destruct (eq_var Z a) as [e|ne].
    + subst. destruct ab; simpl in Hok2; try (rewrite Hok2 in Hlk; discriminate).
      destruct Hok2 as [T0 [Hl0 Hm0]]. rewrite Hlk in Hl0. inversion Hl0; subst.
      pose proof (S1_mono_ftvar _ _ Hm0). intros z Hz. apply H in Hz.
      apply S1_dom_tr in Hz. fsetdec.
    + assert (Z `in` dom (awl_to_aenv Γ)) by fsetdec.
      pose proof (IH _ _ H Hlk). fsetdec.
  - destruct Hwf as [Hwf _]. exact (IHΓ Hwf Hok Z T HZ Hlk).
Qed.

Lemma S1_names_tr : forall Γ θ, wf_awl Γ -> θ_ok θ Γ ->
  names_awl (tr θ Γ) [<=] dom (awl_to_aenv Γ).
Proof.
  intros Γ θ. induction Γ; simpl; intros Hwf Hok.
  - fsetdec.
  - destruct Hwf as [Hwf [HX Hb]]. destruct Hok as [Hok Hok2].
    pose proof (IHΓ Hwf Hok) as IH.
    pose proof (S1_clo_awl _ _ Hwf Hok) as Hc.
    destruct ab; simpl; try fsetdec.
    destruct Hb as [Hb _]. pose proof (S1_ftv_apply_wf _ _ _ Hc Hb). fsetdec.
  - destruct Hwf as [Hwf [Hw _]].
    pose proof (IHΓ Hwf Hok) as IH.
    pose proof (S1_clo_awl _ _ Hwf Hok) as Hc.
    pose proof (S1_nwork _ _ _ Hc Hw). fsetdec.
Qed.

Lemma S1_sw_l : forall X Y, sw_atom X Y X = Y.
Proof. intros. unfold sw_atom. destruct (eq_var X X); [reflexivity|congruence]. Qed.

(* renaming of the bound rigid variable in a ground worklist reduction:
   the cofinite premise of d_wl_red__sub_all follows from one instance (via Part10 swapping). *)
Lemma S1_rename_sub_all : forall Γ θ B A X Y,
  wf_awl Γ -> θ_ok θ Γ ->
  a_wf_typ (awl_to_aenv Γ) (typ_all B) -> a_wf_typ (awl_to_aenv Γ) (typ_all A) ->
  X `notin` dom (awl_to_aenv Γ) -> Y `notin` dom (awl_to_aenv Γ) ->
  d_wl_red (aworklist_cons_work (aworklist_cons_var (tr θ Γ) X abind_stvar_empty)
     (work_sub (open_typ_wrt_typ (apply θ B) (typ_var_f X)) (open_typ_wrt_typ (apply θ A) (typ_var_f X)))) ->
  d_wl_red (aworklist_cons_work (aworklist_cons_var (tr θ Γ) Y abind_stvar_empty)
     (work_sub (open_typ_wrt_typ (apply θ B) (typ_var_f Y)) (open_typ_wrt_typ (apply θ A) (typ_var_f Y)))).
Proof.
  intros Γ θ B A X Y Hwf Hok HB HA HX HY Hd.
  pose proof (d_wl_red_swap _ Hd X Y) as Hsw. simpl in Hsw.
  rewrite S1_sw_l in Hsw.
  pose proof (S1_names_tr _ _ Hwf Hok) as Hn.
  pose proof (S1_clo_awl _ _ Hwf Hok) as Hc.
  rewrite (sw_awl_fresh (tr θ Γ) X Y) in Hsw by fsetdec.
  rewrite !sw_typ_open in Hsw. simpl in Hsw. rewrite S1_sw_l in Hsw.
  pose proof (S1_ftv_apply_wf _ _ _ Hc HB) as HfB. simpl in HfB.
  pose proof (S1_ftv_apply_wf _ _ _ Hc HA) as HfA. simpl in HfA.
  rewrite (sw_typ_fresh (apply θ B) X Y) in Hsw by fsetdec.
  rewrite (sw_typ_fresh (apply θ A) X Y) in Hsw by fsetdec.
  exact Hsw.
Qed.


(* ===================== case lemmas ===================== *)

Lemma S_empty : PS aworklist_empty.
Proof.
  intros _. exists nil. repeat split; try constructor.
  intros X T H. discriminate.
Qed.

Lemma S_gc_var : forall (Γ:aworklist) (X:typvar) (b:abind),
  PS Γ -> PS (aworklist_cons_var Γ X b).
Proof.
  intros Γ X b IH Hwf.
  pose proof (wfp_gc_var _ _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [_ [HX _]].
  destruct b.
  - (* tvar *)
    assert (Hag : forall Y, Y `in` dom (awl_to_aenv Γ) -> lk Y θ = lk Y (S1_rm X θ)).
    { intros Y HY. rewrite S1_rm_lk. destruct (eq_var Y X); [subst; contradiction|auto]. }
    destruct (tr_agree Γ θ (S1_rm X θ) Hwf0 Hlc (S1_rm_lc _ _ Hlc) Hag) as [Htr Hiff].
    exists (S1_rm X θ). split; [apply S1_rm_lc; auto|]. split.
    + simpl. split; [apply Hiff; auto|]. apply S1_rm_lk_same.
    + simpl. constructor. rewrite <- Htr. auto.
  - (* stvar *)
    assert (Hag : forall Y, Y `in` dom (awl_to_aenv Γ) -> lk Y θ = lk Y (S1_rm X θ)).
    { intros Y HY. rewrite S1_rm_lk. destruct (eq_var Y X); [subst; contradiction|auto]. }
    destruct (tr_agree Γ θ (S1_rm X θ) Hwf0 Hlc (S1_rm_lc _ _ Hlc) Hag) as [Htr Hiff].
    exists (S1_rm X θ). split; [apply S1_rm_lc; auto|]. split.
    + simpl. split; [apply Hiff; auto|]. apply S1_rm_lk_same.
    + simpl. constructor. rewrite <- Htr. auto.
  - (* etvar *)
    destruct (tr_extend Γ θ X typ_unit Hwf0 Hlc HX I) as [Htr Hext].
    exists ((X,typ_unit)::θ). split; [apply S1_lc_cons; auto; exact I|]. split.
    + simpl. split; [apply Hext; auto|]. exists typ_unit. split; [apply S1_lk_hd|constructor].
    + simpl. rewrite <- Htr in Hd. exact Hd.
  - (* var_typ *)
    assert (Hag : forall Y, Y `in` dom (awl_to_aenv Γ) -> lk Y θ = lk Y (S1_rm X θ)).
    { intros Y HY. rewrite S1_rm_lk. destruct (eq_var Y X); [subst; contradiction|auto]. }
    destruct (tr_agree Γ θ (S1_rm X θ) Hwf0 Hlc (S1_rm_lc _ _ Hlc) Hag) as [Htr Hiff].
    exists (S1_rm X θ). split; [apply S1_rm_lc; auto|]. split.
    + simpl. split; [apply Hiff; auto|]. apply S1_rm_lk_same.
    + simpl. constructor. rewrite <- Htr. auto.
Qed.

Lemma S_sub_top : forall (Γ:aworklist) (B1:typ),
  PS Γ -> PS (aworklist_cons_work Γ (work_sub B1 typ_top)).
Proof.
  intros Γ B1 IH Hwf.
  pose proof (wfp_sub_top _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [_ [[Hw1 Hw2] _]].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl.
  constructor; [exact (proj1 (tr_wf_env _ _ Hwf0 Hlc Hok)) | exact (tr_wf_typ _ _ _ Hwf0 Hlc Hok Hw1) | exact Hd].
Qed.

Lemma S_sub_bot : forall (Γ:aworklist) (A:typ),
  PS Γ -> PS (aworklist_cons_work Γ (work_sub typ_bot A)).
Proof.
  intros Γ A IH Hwf.
  pose proof (wfp_sub_bot _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [_ [[Hw1 Hw2] _]].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl.
  constructor; [exact (proj1 (tr_wf_env _ _ Hwf0 Hlc Hok)) | exact (tr_wf_typ _ _ _ Hwf0 Hlc Hok Hw2) | exact Hd].
Qed.

Lemma S_sub_unit : forall (Γ:aworklist),
  PS Γ -> PS (aworklist_cons_work Γ (work_sub typ_unit typ_unit)).
Proof.
  intros Γ IH Hwf.
  pose proof (wfp_sub_unit _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl.
  constructor; [exact (proj1 (tr_wf_env _ _ Hwf0 Hlc Hok)) | exact Hd].
Qed.

Lemma S_sub_tvar : forall (Γ:aworklist) (X:typvar),
  PS Γ -> PS (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_var_f X))).
Proof.
  intros Γ X IH Hwf.
  pose proof (wfp_sub_tvar _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [_ [[Hw1 Hw2] _]].
  exists θ. split; [auto|]. split; [exact Hok|].
  assert (Henv := proj1 (tr_wf_env _ _ Hwf0 Hlc Hok)).
  assert (Hwt := tr_wf_typ _ _ _ Hwf0 Hlc Hok Hw1).
  simpl. simpl in Hwt.
  destruct (lk X θ) as [T|] eqn:Hlk.
  - inversion Hw1 as [ | | | X0 Hb0 | X0 Hb0 | X0 Hb0 | | | | ]; subst.
    + rewrite (S1_ok_none Γ θ X abind_tvar_empty Hok H) in Hlk; [discriminate|congruence].
    + rewrite (S1_ok_none Γ θ X abind_stvar_empty Hok H) in Hlk; [discriminate|congruence].
    + destruct (etv_sol Γ θ X Hwf0 Hok H) as [T' [Hlk' Hm]].
      rewrite Hlk in Hlk'. inversion Hlk'; subst.
      apply S1_sub_refl_mono with (Ψ := awl_to_denv (tr θ Γ)); auto.
  - constructor; auto.
Qed.

Lemma S_subarrow : forall (Γ:aworklist) (B1 B2 A1 A2:typ),
  PS (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)) ->
  PS (aworklist_cons_work Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2))).
Proof.
  intros Γ B1 B2 A1 A2 IH Hwf.
  pose proof (wfp_subarrow _ _ _ _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor. exact Hd.
Qed.

Lemma S_sub_intersection1 : forall (Γ:aworklist) (A1 B1 B2:typ),
  PS (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub A1 B2)) ->
  PS (aworklist_cons_work Γ (work_sub A1 (typ_intersection B1 B2))).
Proof.
  intros Γ A1 B1 B2 IH Hwf.
  pose proof (wfp_sub_intersection1 _ _ _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor. exact Hd.
Qed.

Lemma S_sub_intersection2 : forall (Γ:aworklist) (B1 B2 A1:typ),
  PS (aworklist_cons_work Γ (work_sub B1 A1)) ->
  PS (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1)).
Proof.
  intros Γ B1 B2 A1 IH Hwf.
  pose proof (wfp_sub_intersection2 _ _ _ _ Hwf) as Hwf1.
  destruct (IH Hwf1) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [Hwf0 [[Hw1 Hw2] _]].
  destruct (S1_wf_inter_inv _ _ _ Hw1) as [_ HB2].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor; [exact (tr_wf_typ _ _ _ Hwf0 Hlc Hok HB2) | exact Hd].
Qed.

Lemma S_sub_intersection3 : forall (Γ:aworklist) (B1 B2 A1:typ),
  PS (aworklist_cons_work Γ (work_sub B2 A1)) ->
  PS (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1)).
Proof.
  intros Γ B1 B2 A1 IH Hwf.
  pose proof (wfp_sub_intersection3 _ _ _ _ Hwf) as Hwf1.
  destruct (IH Hwf1) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [Hwf0 [[Hw1 Hw2] _]].
  destruct (S1_wf_inter_inv _ _ _ Hw1) as [HB1 _].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor; [exact (tr_wf_typ _ _ _ Hwf0 Hlc Hok HB1) | exact Hd].
Qed.

Lemma S_sub_union1 : forall (Γ:aworklist) (B1 A1 A2:typ),
  PS (aworklist_cons_work Γ (work_sub B1 A1)) ->
  PS (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2))).
Proof.
  intros Γ B1 A1 A2 IH Hwf.
  pose proof (wfp_sub_union1 _ _ _ _ Hwf) as Hwf1.
  destruct (IH Hwf1) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [Hwf0 [[Hw1 Hw2] _]].
  destruct (S1_wf_union_inv _ _ _ Hw2) as [_ HA2].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor; [exact (tr_wf_typ _ _ _ Hwf0 Hlc Hok HA2) | exact Hd].
Qed.

Lemma S_sub_union2 : forall (Γ:aworklist) (B1 A1 A2:typ),
  PS (aworklist_cons_work Γ (work_sub B1 A2)) ->
  PS (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2))).
Proof.
  intros Γ B1 A1 A2 IH Hwf.
  pose proof (wfp_sub_union2 _ _ _ _ Hwf) as Hwf1.
  destruct (IH Hwf1) as [θ [Hlc [Hok Hd]]].
  simpl in Hwf. destruct Hwf as [Hwf0 [[Hw1 Hw2] _]].
  destruct (S1_wf_union_inv _ _ _ Hw2) as [HA1 _].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor; [exact (tr_wf_typ _ _ _ Hwf0 Hlc Hok HA1) | exact Hd].
Qed.

Lemma S_sub_union3 : forall (Γ:aworklist) (B1 B2 A1:typ),
  PS (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A1)) (work_sub B2 A1)) ->
  PS (aworklist_cons_work Γ (work_sub (typ_union B1 B2) A1)).
Proof.
  intros Γ B1 B2 A1 IH Hwf.
  pose proof (wfp_sub_union3 _ _ _ _ Hwf) as Hwf0.
  destruct (IH Hwf0) as [θ [Hlc [Hok Hd]]].
  exists θ. split; [auto|]. split; [exact Hok|]. simpl in Hd |- *.
  constructor. exact Hd.
Qed.

Lemma S_sub_alll : forall (L:vars) (Γ:aworklist) (B1 A1:typ),
  a_wneq_all (awl_to_aenv Γ) A1 ->
  (forall X, X `notin` L -> PS (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty)
                                 (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) A1))) ->
  PS (aworklist_cons_work Γ (work_sub (typ_all B1) A1)).
Proof.
  intros L Γ B1 A1 Hneq IH Hwf.
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X HX].
  assert (Hwfp := wfp_sub_alll Γ B1 A1 X Hwf Hneq ltac:(fsetdec)).
  destruct (IH X ltac:(fsetdec) Hwfp) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. destruct Hok as [Hok [T [HlkT HmT]]].
  simpl in Hwf. destruct Hwf as [Hwf0 [[Hw1 Hw2] _]].
  destruct (S1_wf_all_inv _ _ Hw1) as [L1 HL1].
  exists θ. split; [auto|]. split; [exact Hok|].
  simpl in Hd |- *.
  rewrite apply_open in Hd by auto. simpl in Hd. rewrite HlkT in Hd.
  refine (d_wl_red__sub_alll (L1 `union` S1_dom θ) _ _ _ T (tr_wneq _ _ _ Hwf0 Hlc Hok Hneq) _ HmT Hd).
  intros Y HY.
    assert (HlY : lk Y θ = None) by (apply S1_dom_notin; fsetdec).
    rewrite <- apply_open_var by auto.
    apply apply_s_in; auto.
Qed.

Lemma S_sub_all : forall (L:vars) (Γ:aworklist) (B1 A1:typ),
  (forall X, X `notin` L -> PS (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
        (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X))))) ->
  PS (aworklist_cons_work Γ (work_sub (typ_all B1) (typ_all A1))).
Proof.
  intros L Γ B1 A1 IH Hwf.
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` ftvar_in_typ B1 `union` ftvar_in_typ A1)) as [X HX].
  assert (Hwfp := wfp_sub_all Γ B1 A1 X Hwf ltac:(fsetdec)).
  destruct (IH X ltac:(fsetdec) Hwfp) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. destruct Hok as [Hok HlX].
  simpl in Hwf. destruct Hwf as [Hwf0 [[Hw1 Hw2] _]].
  destruct (S1_wf_all_inv _ _ Hw1) as [L1 HL1].
  destruct (S1_wf_all_inv _ _ Hw2) as [L2 HL2].
  exists θ. split; [auto|]. split; [exact Hok|].
  simpl in Hd |- *.
  rewrite apply_open_var in Hd by auto.
  rewrite apply_open_var in Hd by auto.
  eapply d_wl_red__sub_all with (L := L1 `union` L2 `union` L `union` dom (awl_to_aenv Γ)
      `union` ftvar_in_typ B1 `union` ftvar_in_typ A1 `union` S1_dom θ).
  - intros Y HY.
    assert (HlY : lk Y θ = None) by (apply S1_dom_notin; fsetdec).
    rewrite <- apply_open_var by auto.
    apply apply_s_in; auto.
  - intros Y HY.
    assert (HlY : lk Y θ = None) by (apply S1_dom_notin; fsetdec).
    rewrite <- apply_open_var by auto.
    apply apply_s_in; auto.
  - intros Y HY.
    assert (HlY : lk Y θ = None) by (apply S1_dom_notin; fsetdec).
    eapply S1_rename_sub_all with (X := X); eauto; try fsetdec.
Qed.

Lemma S_sub_etvarmono1 : forall (Γ Γ1 Γ2:aworklist) (X:typvar) (A:typ),
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  a_mono_typ (awl_to_aenv Γ) A ->
  X `notin` ftvar_in_typ A ->
  aworklist_subst Γ X A Γ1 Γ2 ->
  PS (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) ->
  PS (aworklist_cons_work Γ (work_sub A (typ_var_f X))).
Proof.
  intros Γ Γ1 Γ2 X A Hb Hm Hn Hs IH Hwf.
  simpl in Hwf. destruct Hwf as [Hwf0 _].
  destruct (IH (subst_wf_awl _ _ _ _ _ Hwf0 Hm Hn Hs)) as [θ [Hlc [Hok Hd]]].
  destruct (tr_subst_S Γ X A Γ1 Γ2 θ Hs Hwf0 Hm Hn Hlc Hok) as [θ' [Hlc' [Hok' [Hlk Htr]]]].
  exists θ'. split; [auto|]. split; [exact Hok'|].
  rewrite <- Htr in Hd. simpl. rewrite Hlk.
  apply S1_sub_refl_mono with (Ψ := awl_to_denv (tr θ' Γ)); auto.
  - exact (tr_mono _ _ _ Hwf0 Hlc' Hok' Hm).
  - exact (proj1 (tr_wf_env _ _ Hwf0 Hlc' Hok')).
Qed.

Lemma S_sub_etvarmono2 : forall (Γ Γ1 Γ2:aworklist) (X:typvar) (B:typ),
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  a_mono_typ (awl_to_aenv Γ) B ->
  X `notin` ftvar_in_typ B ->
  aworklist_subst Γ X B Γ1 Γ2 ->
  PS (awl_app (subst_typ_in_aworklist B X Γ2) Γ1) ->
  PS (aworklist_cons_work Γ (work_sub (typ_var_f X) B)).
Proof.
  intros Γ Γ1 Γ2 X B Hb Hm Hn Hs IH Hwf.
  simpl in Hwf. destruct Hwf as [Hwf0 _].
  destruct (IH (subst_wf_awl _ _ _ _ _ Hwf0 Hm Hn Hs)) as [θ [Hlc [Hok Hd]]].
  destruct (tr_subst_S Γ X B Γ1 Γ2 θ Hs Hwf0 Hm Hn Hlc Hok) as [θ' [Hlc' [Hok' [Hlk Htr]]]].
  exists θ'. split; [auto|]. split; [exact Hok'|].
  rewrite <- Htr in Hd. simpl. rewrite Hlk.
  apply S1_sub_refl_mono with (Ψ := awl_to_denv (tr θ' Γ)); auto.
  - exact (tr_mono _ _ _ Hwf0 Hlc' Hok' Hm).
  - exact (proj1 (tr_wf_env _ _ Hwf0 Hlc' Hok')).
Qed.

(* shared proof of sub_arrow1 / sub_arrow2 *)
Lemma S1_arrow_core : forall (Γ:aworklist) (X X1 X2:typvar) (w:work) (Γ1 Γ2 Γp:aworklist),
  Γp = aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) w ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` dom (awl_to_aenv Γ) `union` singleton X1 ->
  wf_awl Γp ->
  aworklist_subst Γp X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
  PS (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1) ->
  exists θ, lc_subst θ /\ θ_ok θ Γ /\ d_wl_red (tr θ Γp).
Proof.
  intros Γ X X1 X2 w Γ1 Γ2 Γp HΓp Hb H1 H2 Hwfp Hs IH.
  assert (Hmono : a_mono_typ (awl_to_aenv Γp) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { rewrite HΓp. constructor; apply a_mono_typ__etvar; unfold binds; simpl; [right; left; reflexivity | left; reflexivity]. }
  assert (HXin : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
  assert (Hnot : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { simpl. fsetdec. }
  destruct (IH (subst_wf_awl _ _ _ _ _ Hwfp Hmono Hnot Hs)) as [θ [Hlc [Hok Hd]]].
  destruct (tr_subst_S Γp X _ Γ1 Γ2 θ Hs Hwfp Hmono Hnot Hlc Hok) as [θ' [Hlc' [Hok' [Hlk Htr]]]].
  exists θ'. split; [auto|]. split.
  - subst Γp. simpl in Hok'. destruct Hok' as [[Hok'' _] _]. exact Hok''.
  - rewrite Htr. exact Hd.
Qed.

Lemma S_sub_arrow1 : forall (L:vars) (Γ:aworklist) (X:typvar) (A1 A2:typ),
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) ->
  (forall X1, X1 `notin` L -> forall X2, X2 `notin` (L `union` singleton X1) -> forall Γ1 Γ2,
     aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_var_f X) (typ_arrow A1 A2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
     PS (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1)) ->
  PS (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_arrow A1 A2))).
Proof.
  intros L Γ X A1 A2 Hb Hnm IH Hwf.
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X1 HX1].
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
  assert (Hwfp := wfp_sub_arrow1 Γ X A1 A2 X1 X2 Hwf Hb Hnm ltac:(fsetdec) ltac:(fsetdec)).
  assert (Hmono : a_mono_typ (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_var_f X) (typ_arrow A1 A2)))) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { constructor; apply a_mono_typ__etvar; unfold binds; simpl; [right; left; reflexivity | left; reflexivity]. }
  assert (HXin : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
  assert (Hnot : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))) by (simpl; fsetdec).
  assert (Hbp : binds X abind_etvar_empty (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_var_f X) (typ_arrow A1 A2))))).
  { unfold binds in *. simpl. right. right. exact Hb. }
  assert (HX1in : forall Y, Y `in` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) ->
     binds Y abind_etvar_empty (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_var_f X) (typ_arrow A1 A2))))).
  { intros Y HY. simpl in HY. assert (Y = X1 \/ Y = X2) by fsetdec.
    unfold binds; simpl. destruct H as [H1|H1]; subst; [right; left; reflexivity | left; reflexivity]. }
  destruct (subst_exists _ X _ Hwfp Hbp Hnot HX1in) as [Γ1 [Γ2 Hs]].
  destruct (S1_arrow_core Γ X X1 X2 _ Γ1 Γ2 _ eq_refl Hb ltac:(fsetdec) ltac:(fsetdec) Hwfp Hs
              (IH X1 ltac:(fsetdec) X2 ltac:(fsetdec) Γ1 Γ2 Hs)) as [θ [Hlc [Hok Hd]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|]. exact Hd.
Qed.

Lemma S_sub_arrow2 : forall (L:vars) (Γ:aworklist) (A1 A2:typ) (X:typvar),
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) ->
  (forall X1, X1 `notin` L -> forall X2, X2 `notin` (L `union` singleton X1) -> forall Γ1 Γ2,
     aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_arrow A1 A2) (typ_var_f X))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
     PS (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1)) ->
  PS (aworklist_cons_work Γ (work_sub (typ_arrow A1 A2) (typ_var_f X))).
Proof.
  intros L Γ A1 A2 X Hb Hnm IH Hwf.
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X1 HX1].
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
  assert (Hwfp := wfp_sub_arrow2 Γ A1 A2 X X1 X2 Hwf Hb Hnm ltac:(fsetdec) ltac:(fsetdec)).
  assert (Hmono : a_mono_typ (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_arrow A1 A2) (typ_var_f X)))) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { constructor; apply a_mono_typ__etvar; unfold binds; simpl; [right; left; reflexivity | left; reflexivity]. }
  assert (HXin : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
  assert (Hnot : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))) by (simpl; fsetdec).
  assert (Hbp : binds X abind_etvar_empty (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_arrow A1 A2) (typ_var_f X))))).
  { unfold binds in *. simpl. right. right. exact Hb. }
  assert (HX1in : forall Y, Y `in` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) ->
     binds Y abind_etvar_empty (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_sub (typ_arrow A1 A2) (typ_var_f X))))).
  { intros Y HY. simpl in HY. assert (Y = X1 \/ Y = X2) by fsetdec.
    unfold binds; simpl. destruct H as [H1|H1]; subst; [right; left; reflexivity | left; reflexivity]. }
  destruct (subst_exists _ X _ Hwfp Hbp Hnot HX1in) as [Γ1 [Γ2 Hs]].
  destruct (S1_arrow_core Γ X X1 X2 _ Γ1 Γ2 _ eq_refl Hb ltac:(fsetdec) ltac:(fsetdec) Hwfp Hs
              (IH X1 ltac:(fsetdec) X2 ltac:(fsetdec) Γ1 Γ2 Hs)) as [θ [Hlc [Hok Hd]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|]. exact Hd.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ===================== auxiliary lemmas (prefix S2_) ===================== *)

Lemma S2_mono_wf : forall Ψ T, d_mono_typ Ψ T -> d_wf_typ Ψ T.
Proof. intros Ψ T H; induction H; constructor; auto. Qed.

Lemma S2_inv_arrow : forall Σ A B, a_wf_typ Σ (typ_arrow A B) -> a_wf_typ Σ A /\ a_wf_typ Σ B.
Proof. intros Σ A B H; inversion H; auto. Qed.
Lemma S2_inv_union : forall Σ A B, a_wf_typ Σ (typ_union A B) -> a_wf_typ Σ A /\ a_wf_typ Σ B.
Proof. intros Σ A B H; inversion H; auto. Qed.
Lemma S2_inv_inter : forall Σ A B, a_wf_typ Σ (typ_intersection A B) -> a_wf_typ Σ A /\ a_wf_typ Σ B.
Proof. intros Σ A B H; inversion H; auto. Qed.
Lemma S2_inv_anno : forall Σ e A, a_wf_exp Σ (exp_anno e A) -> a_wf_typ Σ A.
Proof. intros Σ e A H; inversion H; auto. Qed.

Fixpoint S2_dθ (θ:subst_ty) : atoms :=
  match θ with
  | nil => {}
  | (X,_) :: θ' => singleton X \u S2_dθ θ'
  end.

Lemma S2_dθ_notin : forall θ X, X \notin S2_dθ θ -> lk X θ = None.
Proof.
  induction θ as [|[Y T] θ IH]; simpl; intros X H; auto.
  destruct (eq_var X Y).
  - subst. exfalso. apply H. fsetdec.
  - apply IH. fsetdec.
Qed.


Lemma S2_ftvar_open : forall A k B XX, XX `in` ftvar_in_typ A -> XX `in` ftvar_in_typ (open_typ_wrt_typ_rec k B A).
Proof.
  induction A; simpl; intros k B XX H; try fsetdec.
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
  - eauto.
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
Qed.

Lemma S2_a_wf_ftvar : forall Σ A, a_wf_typ Σ A -> forall XX, XX `in` ftvar_in_typ A -> XX `in` dom Σ.
Proof.
  induction 1; simpl; intros XX HX; try fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - destruct (atom_fresh (L \u singleton XX)) as [Y HY].
    assert (Hin : XX `in` ftvar_in_typ (open_typ_wrt_typ A (typ_var_f Y))).
    { unfold open_typ_wrt_typ. apply S2_ftvar_open. auto. }
    specialize (H1 Y ltac:(fsetdec) XX Hin). simpl in H1. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - apply union_iff in HX. destruct HX; auto.
Qed.

Lemma S2_apply_no_ftvar : forall A θ,
  (forall Y, Y `in` ftvar_in_typ A -> lk Y θ = None) -> apply θ A = A.
Proof.
  induction A; intros θ H; simpl in *; auto.
  - rewrite H; [reflexivity | fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma S2_rigid_none : forall Γ θ Y, θ_ok θ Γ -> Y `in` dom (awl_to_aenv Γ) ->
  ~ binds Y abind_etvar_empty (awl_to_aenv Γ) -> lk Y θ = None.
Proof.
  induction Γ as [|Γ IH Z b|Γ IH w]; intros θ Y Hok Hin Hnb; simpl in *.
  - fsetdec.
  - destruct Hok as [Hok Hb].
    destruct (eq_var Y Z).
    + subst. destruct b; auto. exfalso. apply Hnb. apply binds_cons_2; reflexivity.
    + apply IH; [exact Hok| fsetdec | intro Hb'; apply Hnb; apply binds_cons_3; exact Hb'].
  - eauto.
Qed.

(* types annotating (well-formed, etvar-free) expressions are untouched by apply *)
Lemma S2_apply_id : forall Γ θ A, θ_ok θ Γ ->
  (forall Y, Y `in` ftvar_in_typ A -> Y `in` dom (awl_to_aenv Γ)) ->
  (forall X, binds X abind_etvar_empty (awl_to_aenv Γ) -> X `notin` ftvar_in_typ A) -> apply θ A = A.
Proof.
  intros Γ θ A Hok Hd Hne. apply S2_apply_no_ftvar. intros Y HY.
  eapply S2_rigid_none; eauto.
  intro Hb. apply (Hne Y Hb). exact HY.
Qed.

Lemma S2_d_wf_ftvar : forall Ψ A, d_wf_typ Ψ A -> forall XX, XX `in` ftvar_in_typ A -> XX `in` dom Ψ.
Proof.
  induction 1; simpl; intros XX HX; try fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - destruct (atom_fresh (L \u singleton XX)) as [Y HY].
    assert (Hin : XX `in` ftvar_in_typ (open_typ_wrt_typ A (typ_var_f Y))).
    { unfold open_typ_wrt_typ. apply S2_ftvar_open. auto. }
    specialize (H1 Y ltac:(fsetdec) XX Hin). simpl in H1. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - apply union_iff in HX. destruct HX; auto.
Qed.

Lemma S2_dom_tr : forall Γ θ Z, Z `in` dom (awl_to_denv (tr θ Γ)) -> Z `in` dom (awl_to_aenv Γ).
Proof.
  induction Γ as [|Γ IH X b|Γ IH w]; intros θ Z H; simpl in *; auto.
  - destruct b; simpl in H;
    try (assert (Z = X \/ Z `in` dom (awl_to_denv (tr θ Γ))) as [Hc|Hc] by fsetdec;
         [ fsetdec | apply IH in Hc; fsetdec ]).
  - apply IH in H. exact H.
Qed.

Lemma S2_names_open_exp : forall e k z a, a `in` names_exp e -> a `in` names_exp (open_exp_wrt_exp_rec k (exp_var_f z) e).
Proof.
  induction e; simpl; intros k z a H; try fsetdec.
  - eapply IHe; eauto.
  - apply union_iff in H. apply union_iff. destruct H; [left; eauto | right; eauto].
  - eapply IHe; eauto.
  - apply union_iff in H. apply union_iff. destruct H; [left; eauto | right; eauto].
  - apply union_iff in H. apply union_iff. destruct H; [left; eauto | right; eauto].
Qed.

Lemma S2_names_open_typ : forall e k X a, a `in` names_exp e -> a `in` names_exp (open_exp_wrt_typ_rec k (typ_var_f X) e).
Proof.
  induction e; simpl; intros k X a H; try fsetdec.
  - eapply IHe; eauto.
  - apply union_iff in H. apply union_iff. destruct H; [left; eauto | right; eauto].
  - eapply IHe; eauto.
  - apply union_iff in H. apply union_iff. destruct H; [left; eauto | right; eauto].
    apply S2_ftvar_open; auto.
  - apply union_iff in H. apply union_iff. destruct H; [left; eauto | right; eauto].
    apply S2_ftvar_open; auto.
Qed.

Lemma S2_names_exp : forall Σ e, a_wf_exp Σ e -> forall a, a `in` names_exp e -> a `in` dom Σ.
Proof.
  induction 1; simpl; intros a Ha; try fsetdec.
  - apply binds_In in H. fsetdec.
  - destruct (atom_fresh (L \u singleton a)) as [x Hx].
    assert (Hin : a `in` names_exp (open_exp_wrt_exp e (exp_var_f x))).
    { unfold open_exp_wrt_exp. apply S2_names_open_exp. exact Ha. }
    specialize (H1 x ltac:(fsetdec) a Hin). simpl in H1. fsetdec.
  - apply union_iff in Ha. destruct Ha; auto.
  - destruct (atom_fresh (L \u singleton a)) as [X HX].
    assert (Hin : a `in` names_exp (exp_anno (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
    { simpl. apply union_iff in Ha. apply union_iff. destruct Ha.
      - left. unfold open_exp_wrt_typ. apply S2_names_open_typ. exact H2.
      - right. unfold open_typ_wrt_typ. apply S2_ftvar_open. exact H2. }
    specialize (H1 X ltac:(fsetdec) a Hin). simpl in H1. fsetdec.
  - apply union_iff in Ha. destruct Ha; auto. eapply S2_a_wf_ftvar; eauto.
  - apply union_iff in Ha. destruct Ha; auto. eapply S2_a_wf_ftvar; eauto.
Qed.

Lemma S2_sw_atom_l : forall X Y, sw_atom X Y X = Y.
Proof. intros. unfold sw_atom. destruct (eq_var X X); [reflexivity | congruence]. Qed.

(* ASSUMED: all atoms occurring in the transferred worklist are bound in the algorithmic worklist
   (types in tr θ Γ are apply θ of well-formed types, whose etvar images are monotypes of older environments;
   expressions are well formed, so their names are bound). *)
Lemma S2_names_tr : forall Γ θ, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  forall Z, Z `in` names_awl (tr θ Γ) -> Z `in` dom (awl_to_aenv Γ).
Proof. intros Γ θ Hwf Hlc Hok Z HZ. exact (S1_names_tr _ _ Hwf Hok Z HZ). Qed.

Lemma S2_tr_fresh : forall Γ θ X Y, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  X `notin` dom (awl_to_aenv Γ) -> Y `notin` dom (awl_to_aenv Γ) -> sw_awl X Y (tr θ Γ) = tr θ Γ.
Proof.
  intros. apply sw_awl_fresh; intro HH; apply S2_names_tr in HH; auto; contradiction.
Qed.

Lemma S2_dwf_fresh : forall Γ θ A X Y, d_wf_typ (awl_to_denv (tr θ Γ)) A ->
  X `notin` dom (awl_to_aenv Γ) -> Y `notin` dom (awl_to_aenv Γ) -> sw_typ X Y A = A.
Proof.
  intros Γ θ A X Y H HX HY. apply sw_typ_fresh; intro HH;
    pose proof (S2_dom_tr _ _ _ (S2_d_wf_ftvar _ _ H _ HH)); contradiction.
Qed.

Lemma S2_exp_fresh : forall Σ e X Y, a_wf_exp Σ e -> X `notin` dom Σ -> Y `notin` dom Σ -> sw_exp X Y e = e.
Proof.
  intros. apply sw_exp_fresh; intro HH; apply S2_names_exp with (Σ := Σ) in HH; auto; contradiction.
Qed.

Lemma S2_rename_tm : forall Γ θ Σ0 e A B x y,
  wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_wf_exp Σ0 (exp_abs e) ->
  d_wf_typ (awl_to_denv (tr θ Γ)) A -> d_wf_typ (awl_to_denv (tr θ Γ)) B ->
  x `notin` dom Σ0 -> y `notin` dom Σ0 ->
  x `notin` dom (awl_to_aenv Γ) -> y `notin` dom (awl_to_aenv Γ) ->
  d_wl_red (work_check (open_exp_wrt_exp e (exp_var_f x)) A ⫤ᵃ aworklist_cons_var (tr θ Γ) x (abind_var_typ B)) ->
  d_wl_red (work_check (open_exp_wrt_exp e (exp_var_f y)) A ⫤ᵃ aworklist_cons_var (tr θ Γ) y (abind_var_typ B)).
Proof.
  intros Γ θ Σ0 e A B x y Hwf Hlc Hok Hwe HA HB Hx0 Hy0 Hx Hy Hred.
  pose proof (d_wl_red_swap _ Hred x y) as Hs.
  cbn [sw_awl sw_work sw_abind] in Hs.
  rewrite sw_exp_open_exp, S2_sw_atom_l in Hs.
  assert (He : sw_exp x y (exp_abs e) = exp_abs e) by (eapply S2_exp_fresh; eauto).
  simpl in He. injection He as He1. rewrite He1 in Hs.
  rewrite (S2_dwf_fresh Γ θ A x y HA Hx Hy), (S2_dwf_fresh Γ θ B x y HB Hx Hy) in Hs.
  rewrite (S2_tr_fresh Γ θ x y Hwf Hlc Hok Hx Hy) in Hs.
  exact Hs.
Qed.

Lemma S2_rename_tv : forall Γ θ Σ0 e A0 A' X Y,
  wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  a_wf_exp Σ0 (exp_tabs (exp_anno e A0)) ->
  d_wf_typ (awl_to_denv (tr θ Γ)) (typ_all A') ->
  X `notin` dom Σ0 -> Y `notin` dom Σ0 ->
  X `notin` dom (awl_to_aenv Γ) -> Y `notin` dom (awl_to_aenv Γ) ->
  d_wl_red (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A' (typ_var_f X))
              ⫤ᵃ aworklist_cons_var (tr θ Γ) X abind_tvar_empty) ->
  d_wl_red (work_check (open_exp_wrt_typ e (typ_var_f Y)) (open_typ_wrt_typ A' (typ_var_f Y))
              ⫤ᵃ aworklist_cons_var (tr θ Γ) Y abind_tvar_empty).
Proof.
  intros Γ θ Σ0 e A0 A' X Y Hwf Hlc Hok Hwe HA HX0 HY0 HX HY Hred.
  pose proof (d_wl_red_swap _ Hred X Y) as Hs.
  cbn [sw_awl sw_work sw_abind] in Hs.
  rewrite sw_exp_open_typ, sw_typ_open, S2_sw_atom_l in Hs.
  assert (He : sw_exp X Y (exp_tabs (exp_anno e A0)) = exp_tabs (exp_anno e A0))
    by (eapply S2_exp_fresh; eauto).
  simpl in He. injection He as He1.
  rewrite He1 in Hs.
  pose proof (S2_dwf_fresh Γ θ (typ_all A') X Y HA HX HY) as HA'. simpl in HA'.
  injection HA' as HA'. rewrite HA' in Hs.
  simpl in Hs. rewrite S2_sw_atom_l in Hs.
  rewrite (S2_tr_fresh Γ θ X Y Hwf Hlc Hok HX HY) in Hs.
  exact Hs.
Qed.

(* ===================== case lemmas ===================== *)

Lemma S_chk_sub : forall Γ e A1,
  PS (work_infer e (conts_sub A1) ⫤ᵃ Γ) -> PS (work_check e A1 ⫤ᵃ Γ).
Proof.
  intros Γ e A1 IH Hwf.
  destruct (IH (wfp_chk_sub _ _ _ Hwf)) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *. apply d_wl_red__chk_sub; auto.
Qed.

Lemma S_chk_absarrow : forall (L:vars) Γ e A1 A2,
  (forall x, x \notin L -> PS (work_check (open_exp_wrt_exp e (exp_var_f x)) A2 ⫤ᵃ aworklist_cons_var Γ x (abind_var_typ A1))) ->
  PS (work_check (exp_abs e) (typ_arrow A1 A2) ⫤ᵃ Γ).
Proof.
  intros L Γ e A1 A2 IH Hwf.
  pose proof Hwf as Hwf0.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe HwA] Hns]].
  apply S2_inv_arrow in HwA. destruct HwA as [HA1 HA2].
  destruct (atom_fresh (L \u dom (awl_to_aenv Γ))) as [x0 Hx0].
  destruct (IH x0 ltac:(fsetdec) (wfp_chk_absarrow Γ e A1 A2 x0 Hwf0 ltac:(fsetdec))) as [θ [Hlc [Hok Hred]]].
  simpl in Hok. destruct Hok as [HokΓ Hlk].
  simpl in Hred. unfold apply_exp in Hred.
  pose proof (tr_wf_typ _ _ _ HwfΓ Hlc HokΓ HA1) as HA1'.
  pose proof (tr_wf_typ _ _ _ HwfΓ Hlc HokΓ HA2) as HA2'.
  exists θ. split; [exact Hlc|]. split; [exact HokΓ|].
  simpl. unfold apply_exp.
  apply d_wl_red__chk_absarrow with (L := dom (awl_to_aenv Γ) \u singleton x0); [exact HA1'|].
  intros y Hy.
  eapply S2_rename_tm with (x := x0) (Σ0 := awl_to_aenv Γ); try eassumption; try (exact (proj1 Hwe)); try fsetdec.
Qed.

Lemma S_chk_abstop : forall (L:vars) Γ e,
  (forall x, x \notin L -> PS (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top ⫤ᵃ aworklist_cons_var Γ x (abind_var_typ typ_bot))) ->
  PS (work_check (exp_abs e) typ_top ⫤ᵃ Γ).
Proof.
  intros L Γ e IH Hwf.
  pose proof Hwf as Hwf0.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe HwA] Hns]].
  destruct (atom_fresh (L \u dom (awl_to_aenv Γ))) as [x0 Hx0].
  destruct (IH x0 ltac:(fsetdec) (wfp_chk_abstop Γ e x0 Hwf0 ltac:(fsetdec))) as [θ [Hlc [Hok Hred]]].
  simpl in Hok. destruct Hok as [HokΓ Hlk].
  simpl in Hred. unfold apply_exp in Hred.
  exists θ. split; [exact Hlc|]. split; [exact HokΓ|].
  simpl. unfold apply_exp.
  apply d_wl_red__chk_abstop with (L := dom (awl_to_aenv Γ) \u singleton x0).
  intros y Hy.
  eapply S2_rename_tm with (x := x0) (Σ0 := awl_to_aenv Γ); try eassumption; try (exact (proj1 Hwe)); try (constructor); try fsetdec.
Qed.

Lemma S_chk_inter : forall Γ e A1 A2,
  PS (work_check e A2 ⫤ᵃ work_check e A1 ⫤ᵃ Γ) -> PS (work_check e (typ_intersection A1 A2) ⫤ᵃ Γ).
Proof.
  intros Γ e A1 A2 IH Hwf.
  destruct (IH (wfp_chk_inter _ _ _ _ Hwf)) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *. apply d_wl_red__chk_inter; auto.
Qed.

Lemma S_chk_union1 : forall Γ e A1 A2,
  PS (work_check e A1 ⫤ᵃ Γ) -> PS (work_check e (typ_union A1 A2) ⫤ᵃ Γ).
Proof.
  intros Γ e A1 A2 IH Hwf.
  pose proof (wfp_chk_union1 _ _ _ _ Hwf) as Hwp.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe HwA] Hns]].
  apply S2_inv_union in HwA. destruct HwA as [HA1 HA2].
  destruct (IH Hwp) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *. apply d_wl_red__chk_union1; auto.
  eapply tr_wf_typ; eauto.
Qed.

Lemma S_chk_union2 : forall Γ e A1 A2,
  PS (work_check e A2 ⫤ᵃ Γ) -> PS (work_check e (typ_union A1 A2) ⫤ᵃ Γ).
Proof.
  intros Γ e A1 A2 IH Hwf.
  pose proof (wfp_chk_union2 _ _ _ _ Hwf) as Hwp.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe HwA] Hns]].
  apply S2_inv_union in HwA. destruct HwA as [HA1 HA2].
  destruct (IH Hwp) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *. apply d_wl_red__chk_union2; auto.
  eapply tr_wf_typ; eauto.
Qed.

Lemma S_inf_var : forall Γ x cs A,
  binds x (abind_var_typ A) (awl_to_aenv Γ) ->
  PS (work_applys cs A ⫤ᵃ Γ) -> PS (work_infer (exp_var_f x) cs ⫤ᵃ Γ).
Proof.
  intros Γ x cs A Hb IH Hwf.
  pose proof (wfp_inf_var _ _ _ _ Hwf Hb) as Hwp.
  simpl in Hwf. destruct Hwf as [HwfΓ [Hwk Hns]].
  destruct (IH Hwp) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *.
  destruct (tr_wf_env _ _ HwfΓ Hlc Hok) as [_ Htenv].
  refine (d_wl_red__inf_var _ _ _ (apply θ A) _ _ Hred).
  - apply Htenv. apply Hns. intro H. exact H.
  - eapply tr_binds_var; eauto.
Qed.

Lemma S_inf_anno : forall Γ e A cs,
  PS (work_check e A ⫤ᵃ work_applys cs A ⫤ᵃ Γ) -> PS (work_infer (exp_anno e A) cs ⫤ᵃ Γ).
Proof.
  intros Γ e A cs IH Hwf.
  pose proof (wfp_inf_anno _ _ _ _ Hwf) as Hwp.
  simpl in Hwf. destruct Hwf as [HwfΓ [[[Hwe Hne] Hwc] Hns]].
  apply S2_inv_anno in Hwe.
  destruct (IH Hwp) as [θ [Hlc [Hok Hred]]].
  assert (HAid : apply θ A = A).
  { eapply S2_apply_id; eauto using S2_a_wf_ftvar. intros X Hb. specialize (Hne X Hb). simpl in Hne. fsetdec. }
  pose proof (tr_wf_typ _ _ _ HwfΓ Hlc Hok Hwe) as Hwd. rewrite HAid in Hwd.
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in Hred. unfold apply_exp in Hred. rewrite HAid in Hred.
  simpl. unfold apply_exp.
  exact (d_wl_red__inf_anno _ _ A _ Hwd Hred).
Qed.

Lemma S2_tabs_s_in : forall Σ e A, a_wf_exp Σ (exp_tabs (exp_anno e A)) ->
  exists L, forall X, X `notin` L -> s_in X (open_typ_wrt_typ A (typ_var_f X)).
Proof. intros Σ e A H. inversion H; subst. eauto. Qed.

Lemma S_inf_tabs : forall (L:vars) Γ e A cs,
  (forall X, X \notin L -> PS (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)) ⫤ᵃ
      aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)) ->
  PS (work_infer (exp_tabs (exp_anno e A)) cs ⫤ᵃ Γ).
Proof.
  intros L Γ e A cs IH Hwf.
  pose proof Hwf as Hwf0.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe Hwc] Hns]].
  destruct (S2_tabs_s_in _ _ _ (proj1 Hwe)) as [L1 Hs1].
  destruct (atom_fresh (L \u dom (awl_to_aenv Γ))) as [X0 HX0].
  pose proof (wfp_inf_tabs Γ e A cs X0 Hwf0 ltac:(fsetdec)) as Hwp.
  destruct (IH X0 ltac:(fsetdec) Hwp) as [θ [Hlc [Hok Hred]]].
  simpl in Hwp. destruct Hwp as [[HwfR [_ _]] _].
  pose proof HwfR as HwfR0.
  simpl in HwfR. destruct HwfR as [_ [[_ HAll] _]].
  simpl in Hok. destruct Hok as [HokΓ Hlk].
  assert (HAid : apply θ A = A).
  { eapply S2_apply_id with (Γ := Γ); eauto.
    - intros Y HY. eapply S2_a_wf_ftvar; [exact HAll|]. simpl. exact HY.
    - intros X Hb. destruct Hwe as [_ Hne]. specialize (Hne X Hb). simpl in Hne. fsetdec. }
  pose proof (tr_wf_typ (aworklist_cons_work Γ (work_applys cs (typ_all A))) θ (typ_all A) HwfR0 Hlc HokΓ HAll) as HAll'.
  cbn [apply] in HAll'. rewrite HAid in HAll'.
  cbn [tr apply_work ap_conts] in Hred.
  rewrite apply_open_var in Hred by assumption.
  unfold apply_exp in Hred. cbn [apply] in Hred. rewrite HAid in Hred.
  exists θ. split; [exact Hlc|]. split; [exact HokΓ|].
  simpl. unfold apply_exp.
  apply d_wl_red__inf_tabs with (L := L \u L1 \u dom (awl_to_aenv Γ) \u S2_dθ θ \u singleton X0).
  - intros X HX. apply Hs1. fsetdec.
  - intros X HX.
    assert (HtrR : tr θ (aworklist_cons_work Γ (work_applys cs (typ_all A))) = aworklist_cons_work (tr θ Γ) (work_applys (ap_conts θ cs) (typ_all A))).
    { simpl. rewrite HAid. reflexivity. }
    pose proof (S2_rename_tv (aworklist_cons_work Γ (work_applys cs (typ_all A))) θ (awl_to_aenv Γ) e A A X0 X HwfR0 Hlc HokΓ (proj1 Hwe) HAll') as HR.
    rewrite HtrR in HR.
    apply HR; [fsetdec|fsetdec|simpl; fsetdec|simpl; fsetdec|exact Hred].
Qed.

Lemma S_inf_abs_mono : forall (L:vars) Γ e cs,
  (forall x, x \notin L -> forall X1, X1 \notin (L \u singleton x) -> forall X2, X2 \notin (L \u singleton x \u singleton X1) ->
     PS (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2) ⫤ᵃ
         aworklist_cons_var (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
            (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)))) ->
  PS (work_infer (exp_abs e) cs ⫤ᵃ Γ).
Proof.
  intros L Γ e cs IH Hwf.
  pose proof Hwf as Hwf0.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe Hwc] Hns]].
  destruct (atom_fresh (L \u dom (awl_to_aenv Γ))) as [x Hx].
  destruct (atom_fresh (L \u singleton x \u dom (awl_to_aenv Γ))) as [X1 HX1].
  destruct (atom_fresh (L \u singleton x \u singleton X1 \u dom (awl_to_aenv Γ))) as [X2 HX2].
  pose proof (wfp_inf_abs_mono Γ e cs x X1 X2 Hwf0 ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec)) as Hwp.
  destruct (IH x ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec) Hwp) as [θ [Hlc [Hok Hred]]].
  simpl in Hwp. destruct Hwp as [[HwfR [_ _]] _].
  pose proof HwfR as HwfR0.
  simpl in HwfR. destruct HwfR as [HwfR1 _].
  simpl in Hok. destruct Hok as [[[HokΓ [T1 [Hl1 Hm1]]] [T2 [Hl2 Hm2]]] Hlx].
  simpl in Hred. unfold apply_exp in Hred. rewrite Hl1, Hl2 in Hred.
  simpl in Hm2.
  assert (HokR : θ_ok θ (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
            (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2))))).
  { simpl. split; [split; [exact HokΓ|exists T1; auto]|exists T2; auto]. }
  assert (Htr : tr θ (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
            (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2))))
         = aworklist_cons_work (tr θ Γ) (work_applys (ap_conts θ cs) (typ_arrow T1 T2))).
  { simpl. rewrite Hl1, Hl2. reflexivity. }
  exists θ. split; [exact Hlc|]. split; [exact HokΓ|].
  simpl. unfold apply_exp.
  apply d_wl_red__inf_abs_mono with (L := dom (awl_to_aenv Γ) \u singleton x \u singleton X1 \u singleton X2)
    (T1 := T1) (T2 := T2).
  - apply d_mono_typ__arrow; assumption.
  - intros y Hy.
    pose proof (S2_rename_tm (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
       (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) θ (awl_to_aenv Γ) e T2 T1 x y HwfR0 Hlc HokR (proj1 Hwe)) as HR.
    rewrite Htr in HR.
    apply HR; try (apply S2_mono_wf; assumption); try fsetdec.
    + simpl. fsetdec.
    + simpl. fsetdec.
    + exact Hred.
Qed.

Lemma S_inf_unit : forall Γ cs,
  PS (work_applys cs typ_unit ⫤ᵃ Γ) -> PS (work_infer exp_unit cs ⫤ᵃ Γ).
Proof.
  intros Γ cs IH Hwf.
  pose proof (wfp_inf_unit _ _ Hwf) as Hwp.
  simpl in Hwf. destruct Hwf as [HwfΓ [Hwk Hns]].
  destruct (IH Hwp) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *.
  destruct (tr_wf_env _ _ HwfΓ Hlc Hok) as [_ Htenv].
  refine (d_wl_red__inf_unit _ _ _ Hred).
  apply Htenv. apply Hns. intro H. exact H.
Qed.

Lemma S_inf_app : forall Γ e1 e2 cs,
  PS (work_infer e1 (conts_infabs (contd_infapp e2 cs)) ⫤ᵃ Γ) -> PS (work_infer (exp_app e1 e2) cs ⫤ᵃ Γ).
Proof.
  intros Γ e1 e2 cs IH Hwf.
  destruct (IH (wfp_inf_app _ _ _ _ Hwf)) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *. apply d_wl_red__inf_app; auto.
Qed.

Lemma S_infapp : forall Γ A B e cs,
  PS (work_check e A ⫤ᵃ work_applys cs B ⫤ᵃ Γ) -> PS (work_infapp A B e cs ⫤ᵃ Γ).
Proof.
  intros Γ A B e cs IH Hwf.
  destruct (IH (wfp_infapp _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hred]]].
  exists θ. split; [exact Hlc|]. split; [exact Hok|].
  simpl in *. unfold apply_exp in *. apply d_wl_red__infapp; auto.
Qed.

Lemma S_chk_absetvar : forall (L:vars) Γ e X,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (forall x, x \notin L -> forall X1, X1 \notin (L \u singleton x) -> forall X2, X2 \notin (L \u singleton x \u singleton X1) ->
     forall Γ1 Γ2,
     aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1)))
                        (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))) X
                     (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
     PS (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1)) ->
  PS (work_check (exp_abs e) (typ_var_f X) ⫤ᵃ Γ).
Proof.
  intros L Γ e X Hb IH Hwf.
  pose proof Hwf as Hwf0.
  simpl in Hwf. destruct Hwf as [HwfΓ [[Hwe HwA] Hns]].
  assert (HXdom : X `in` dom (awl_to_aenv Γ)) by (eapply binds_In; eauto).
  destruct (atom_fresh (L \u dom (awl_to_aenv Γ))) as [x Hx].
  destruct (atom_fresh (L \u singleton x \u dom (awl_to_aenv Γ))) as [X1 HX1].
  destruct (atom_fresh (L \u singleton x \u singleton X1 \u dom (awl_to_aenv Γ))) as [X2 HX2].
  pose proof (wfp_chk_absetvar Γ e X x X1 X2 Hwf0 Hb ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec)) as HwfG0.
  pose (Γ0 := aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1)))
                        (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))).
  assert (Hb1 : binds X1 abind_etvar_empty (awl_to_aenv Γ0)).
  { subst Γ0. simpl. apply binds_cons_3. apply binds_cons_3. apply binds_cons_2; reflexivity. }
  assert (Hb2 : binds X2 abind_etvar_empty (awl_to_aenv Γ0)).
  { subst Γ0. simpl. apply binds_cons_3. apply binds_cons_2; reflexivity. }
  assert (HbX : binds X abind_etvar_empty (awl_to_aenv Γ0)).
  { subst Γ0. simpl. apply binds_cons_3. apply binds_cons_3. apply binds_cons_3. exact Hb. }
  assert (Hmono : a_mono_typ (awl_to_aenv Γ0) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { apply a_mono_typ__arrow; apply a_mono_typ__etvar; assumption. }
  assert (HXnot : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { simpl. fsetdec. }
  assert (Hall : forall Y, Y `in` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) -> binds Y abind_etvar_empty (awl_to_aenv Γ0)).
  { intros Y HY. simpl in HY. assert (Y = X1 \/ Y = X2) as HH by fsetdec. destruct HH; subst; assumption. }
  destruct (subst_exists Γ0 X (typ_arrow (typ_var_f X1) (typ_var_f X2)) HwfG0 HbX HXnot Hall) as [Γ1 [Γ2 Hsub]].
  pose proof (subst_wf_awl Γ0 X _ Γ1 Γ2 HwfG0 Hmono HXnot Hsub) as HwfS.
  destruct (IH x ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec) Γ1 Γ2 Hsub HwfS) as [θ [Hlc [Hok Hred]]].
  destruct (tr_subst_S Γ0 X _ Γ1 Γ2 θ Hsub HwfG0 Hmono HXnot Hlc Hok) as [θ' [Hlc' [Hok' [Hlk Htr]]]].
  rewrite <- Htr in Hred.
  assert (Hok'' : θ_ok θ' Γ0) by exact Hok'.
  simpl in Hok'. destruct Hok' as [[[HokΓ [T1 [Hl1 Hm1]]] [T2 [Hl2 Hm2]]] Hlx].
  simpl in Hm2.
  simpl in Hlk. rewrite Hl1, Hl2 in Hlk.
  subst Γ0. simpl in Hred. unfold apply_exp in Hred. rewrite Hl1, Hl2 in Hred.
  exists θ'. split; [exact Hlc'|]. split; [exact HokΓ|].
  simpl. rewrite Hlk.
  apply d_wl_red__chk_absarrow with (L := dom (awl_to_aenv Γ) \u singleton x).
  - apply S2_mono_wf. exact Hm1.
  - intros y Hy.
    eapply S2_rename_tm with (x := x) (Σ0 := awl_to_aenv Γ) (Γ := Γ); try eassumption.
    + exact (proj1 Hwe).
    + apply S2_mono_wf. exact Hm2.
    + apply S2_mono_wf. exact Hm1.
    + fsetdec.
    + fsetdec.
    + fsetdec.
    + fsetdec.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ===================== helpers ===================== *)

Lemma S3_inv_arrow : forall Σ A B, a_wf_typ Σ (typ_arrow A B) -> a_wf_typ Σ A /\ a_wf_typ Σ B.
Proof. intros. inversion H; auto. Qed.
Lemma S3_inv_union : forall Σ A B, a_wf_typ Σ (typ_union A B) -> a_wf_typ Σ A /\ a_wf_typ Σ B.
Proof. intros. inversion H; auto. Qed.
Lemma S3_inv_inter : forall Σ A B, a_wf_typ Σ (typ_intersection A B) -> a_wf_typ Σ A /\ a_wf_typ Σ B.
Proof. intros. inversion H; auto. Qed.

Lemma S3_tenv : forall Γ θ w, wf_awl (w ⫤ᵃ Γ) -> ~ is_sub w -> lc_subst θ -> θ_ok θ Γ ->
  d_wf_tenv (awl_to_denv (tr θ Γ)).
Proof.
  intros Γ θ w Hwf Hns Hlc Hok.
  destruct Hwf as [H0 [Hw Hn]].
  exact (proj2 (tr_wf_env _ _ H0 Hlc Hok) (Hn Hns)).
Qed.

Lemma S3_ap_conts : forall θ cs A w, apply_conts cs A w ->
  apply_conts (ap_conts θ cs) (apply θ A) (apply_work θ w).
Proof. intros. inversion H; subst; simpl; constructor. Qed.
Lemma S3_ap_contd : forall θ cd A B w, apply_contd cd A B w ->
  apply_contd (ap_contd θ cd) (apply θ A) (apply θ B) (apply_work θ w).
Proof. intros. inversion H; subst; simpl; constructor. Qed.

Lemma S3_ftvar_open_rec_lower : forall A n B,
  ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec n B A).
Proof.
  induction A; intros m B; simpl; try fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - apply IHA.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
Qed.

Lemma S3_a_wf_typ_ftvar : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] dom Σ.
Proof.
  intros Σ A H. induction H; simpl.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - pick fresh X for (L \u ftvar_in_typ A).
    assert (HX : X \notin L) by auto.
    specialize (H1 X HX).
    pose proof (S3_ftvar_open_rec_lower A 0 (typ_var_f X)) as Hl. unfold open_typ_wrt_typ in H1.
    intros y Hy0. pose proof Hy0 as Hy. apply Hl in Hy. apply H1 in Hy.
    simpl in Hy. apply AtomSetImpl.add_3 in Hy.
    + exact Hy.
    + intro Heq. subst. apply Fr. auto.
  - fsetdec.
  - fsetdec.
Qed.

Lemma S3_apply_no_ftvar : forall A θ,
  (forall Y, Y `in` ftvar_in_typ A -> lk Y θ = None) -> apply θ A = A.
Proof.
  induction A; intros θ H; simpl in *; auto.
  - rewrite H; [reflexivity | fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma S3_ok_none : forall Γ θ, θ_ok θ Γ -> forall Y b, binds Y b (awl_to_aenv Γ) ->
  b <> abind_etvar_empty -> lk Y θ = None.
Proof.
  induction Γ; simpl; intros θ Hok Y b Hb Hne.
  - apply binds_In in Hb. simpl in Hb. fsetdec.
  - destruct ab; simpl in Hok; destruct Hok as [Hok Hc];
      apply binds_cons_1 in Hb; destruct Hb as [[? ?]|Hb]; subst; eauto;
      try congruence.
  - eapply IHΓ; eauto.
Qed.

Lemma S3_apply_id : forall Γ θ B, θ_ok θ Γ -> a_wf_typ (awl_to_aenv Γ) B ->
  (forall X, binds X abind_etvar_empty (awl_to_aenv Γ) -> X `notin` ftvar_in_typ B) ->
  apply θ B = B.
Proof.
  intros Γ θ B Hok HB Hn. apply S3_apply_no_ftvar. intros Y HY.
  pose proof (S3_a_wf_typ_ftvar _ _ HB Y HY) as Hd.
  destruct (binds_In_inv _ _ _ Hd) as [b Hb].
  eapply S3_ok_none; eauto.
  intro. subst. specialize (Hn Y Hb). contradiction.
Qed.

(* ===================== cases ===================== *)

Ltac S3_start Hwf :=
  let H0 := fresh "H0" in let Hw := fresh "Hw" in let Hns := fresh "Hns" in
  let Hw0 := fresh "Hw0" in
  pose proof Hwf as Hw0;
  destruct Hw0 as [H0 [Hw Hns]]; simpl in Hw.

Lemma S_infabs_arr : forall Γ A B cd,
  PS (work_applyd cd A B ⫤ᵃ Γ) -> PS (work_infabs (typ_arrow A B) cd ⫤ᵃ Γ).
Proof.
  intros Γ A B cd IH Hwf. S3_start Hwf.
  destruct Hw as [Hat Hcd]. destruct (S3_inv_arrow _ _ _ Hat) as [HA HB].
  destruct (IH (wfp_infabs_arr _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__infabs_arr; [|apply (tr_wf_typ _ _ _ H0 Hlc Hok HA)|apply (tr_wf_typ _ _ _ H0 Hlc Hok HB)|exact Hd].
  - eapply S3_tenv; eauto.
Qed.

Lemma S_infabs_bot : forall Γ cd,
  PS (work_infabs (typ_arrow typ_top typ_bot) cd ⫤ᵃ Γ) -> PS (work_infabs typ_bot cd ⫤ᵃ Γ).
Proof.
  intros Γ cd IH Hwf. S3_start Hwf.
  destruct (IH (wfp_infabs_bot _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  inversion Hd; subst.
  constructor; auto.
Qed.

Lemma S_infabs_all : forall (L:vars) Γ A cd,
  (forall X, X \notin L -> PS (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd ⫤ᵃ (aworklist_cons_var Γ X abind_etvar_empty))) ->
  PS (work_infabs (typ_all A) cd ⫤ᵃ Γ).
Proof.
  intros L Γ A cd IH Hwf. S3_start Hwf.
  destruct Hw as [Hat Hcd].
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X HX].
  assert (HXL : X `notin` L) by fsetdec; assert (HXd : X `notin` dom (awl_to_aenv Γ)) by fsetdec;
  destruct (IH X HXL (wfp_infabs_all _ _ _ _ Hwf HXd))
    as [θ [Hlc [Hok Hd]]].
  simpl in Hok. destruct Hok as [Hok [T [HT Hmono]]].
  exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  rewrite apply_open in Hd by auto. simpl in Hd. rewrite HT in Hd.
  apply d_wl_red__infabs_all with (T := T); auto.
  apply (tr_wf_typ _ _ _ H0 Hlc Hok Hat).
Qed.

Lemma S_infabs_inter1 : forall Γ A1 A2 cd,
  PS (work_infabs A1 cd ⫤ᵃ Γ) -> PS (work_infabs (typ_intersection A1 A2) cd ⫤ᵃ Γ).
Proof.
  intros Γ A1 A2 cd IH Hwf. S3_start Hwf.
  destruct Hw as [Hat Hcd]. destruct (S3_inv_inter _ _ _ Hat) as [HA1 HA2].
  destruct (IH (wfp_infabs_inter1 _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__infabs_inter1; auto.
  apply (tr_wf_typ _ _ _ H0 Hlc Hok HA2).
Qed.

Lemma S_infabs_inter2 : forall Γ A1 A2 cd,
  PS (work_infabs A2 cd ⫤ᵃ Γ) -> PS (work_infabs (typ_intersection A1 A2) cd ⫤ᵃ Γ).
Proof.
  intros Γ A1 A2 cd IH Hwf. S3_start Hwf.
  destruct Hw as [Hat Hcd]. destruct (S3_inv_inter _ _ _ Hat) as [HA1 HA2].
  destruct (IH (wfp_infabs_inter2 _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__infabs_inter2; auto.
  apply (tr_wf_typ _ _ _ H0 Hlc Hok HA1).
Qed.

Lemma S_infabs_union : forall Γ A1 A2 cd,
  PS (work_infabs A1 (contd_infabsunion A2 cd) ⫤ᵃ Γ) -> PS (work_infabs (typ_union A1 A2) cd ⫤ᵃ Γ).
Proof.
  intros Γ A1 A2 cd IH Hwf. S3_start Hwf.
  destruct (IH (wfp_infabs_union _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__infabs_union; auto.
Qed.

Lemma S_infabsunion : forall Γ B1 C1 A2 cd,
  PS (work_infabs A2 (contd_unioninfabs B1 C1 cd) ⫤ᵃ Γ) -> PS (work_infabsunion B1 C1 A2 cd ⫤ᵃ Γ).
Proof.
  intros Γ B1 C1 A2 cd IH Hwf. S3_start Hwf.
  destruct (IH (wfp_infabsunion _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__infabsunion; auto.
Qed.

Lemma S_unioninfabs : forall Γ B2 C2 B1 C1 cd,
  PS (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2) ⫤ᵃ Γ) ->
  PS (work_unioninfabs B1 C1 B2 C2 cd ⫤ᵃ Γ).
Proof.
  intros Γ B2 C2 B1 C1 cd IH Hwf. S3_start Hwf.
  destruct (IH (wfp_unioninfabs _ _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__unioninfabs; auto.
Qed.

Lemma S_infabs_etvar : forall (L:vars) Γ X cd,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (forall X1, X1 `notin` L -> forall X2, X2 `notin` (L `union` singleton X1) -> forall Γ1 Γ2,
     aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)) X
                     (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
     PS (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1)) ->
  PS (work_infabs (typ_var_f X) cd ⫤ᵃ Γ).
Proof.
  intros L Γ X cd Hb IH Hwf.
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ))) as [X1 HX1].
  destruct (atom_fresh (L `union` dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
  assert (HX1L : X1 `notin` L) by fsetdec.
  assert (HX1d : X1 `notin` dom (awl_to_aenv Γ)) by fsetdec.
  assert (HX2L : X2 `notin` (L `union` singleton X1)) by fsetdec.
  assert (HX2d : X2 `notin` dom (awl_to_aenv Γ) `union` singleton X1) by fsetdec.
  set (A := typ_arrow (typ_var_f X1) (typ_var_f X2)).
  set (Γ' := aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                        (work_infabs A cd)).
  assert (Hwf' : wf_awl Γ') by exact (wfp_infabs_etvar Γ X cd X1 X2 Hwf Hb HX1d HX2d).
  assert (HXd : X `in` dom (awl_to_aenv Γ)) by (apply binds_In in Hb; auto).
  assert (Hb1 : binds X1 abind_etvar_empty (awl_to_aenv Γ')).
  { simpl. apply binds_cons. apply binds_cons_2; auto. }
  assert (Hb2 : binds X2 abind_etvar_empty (awl_to_aenv Γ')).
  { simpl. apply binds_cons_2; auto. }
  assert (Hbx : binds X abind_etvar_empty (awl_to_aenv Γ')).
  { simpl. apply binds_cons. apply binds_cons. auto. }
  assert (Hmono : a_mono_typ (awl_to_aenv Γ') A).
  { subst A. apply a_mono_typ__arrow; apply a_mono_typ__etvar; auto. }
  assert (HXA : X `notin` ftvar_in_typ A).
  { subst A. simpl. fsetdec. }
  destruct (subst_exists Γ' X A Hwf' Hbx HXA) as [Γ1 [Γ2 Hsub]].
  { intros Y HY. subst A. simpl in HY.
    apply AtomSetFacts.union_iff in HY. destruct HY as [HY|HY];
      apply AtomSetFacts.singleton_iff in HY; subst; auto. }
  pose proof (subst_wf_awl _ _ _ _ _ Hwf' Hmono HXA Hsub) as Hwf2.
  destruct (IH X1 HX1L X2 HX2L Γ1 Γ2 Hsub Hwf2) as [θ [Hlc [Hok Hd]]].
  destruct (tr_subst_S _ _ _ _ _ _ Hsub Hwf' Hmono HXA Hlc Hok) as [θ' [Hlc' [Hok' [Hlk Htr]]]].
  exists θ'. split; [auto|split].
  - simpl in Hok'. destruct Hok' as [[Hok' _] _]. simpl. exact Hok'.
  - assert (Hd' : d_wl_red (tr θ' Γ')) by (rewrite Htr; exact Hd).
    assert (Heq : tr θ' (work_infabs (typ_var_f X) cd ⫤ᵃ Γ) = tr θ' Γ').
    { simpl. rewrite Hlk. reflexivity. }
    rewrite Heq. exact Hd'.
Qed.

Lemma S_inf_tapp : forall Γ e B cs,
  PS (work_infer e (conts_inftapp B cs) ⫤ᵃ Γ) -> PS (work_infer (exp_tapp e B) cs ⫤ᵃ Γ).
Proof.
  intros Γ e B cs IH Hwf. S3_start Hwf.
  destruct Hw as [[Hex Hne] Hcs].
  assert (HB : a_wf_typ (awl_to_aenv Γ) B) by (inversion Hex; auto).
  assert (HnB : forall X, binds X abind_etvar_empty (awl_to_aenv Γ) -> X `notin` ftvar_in_typ B).
  { intros X HX. specialize (Hne X HX). simpl in Hne. fsetdec. }
  destruct (IH (wfp_inf_tapp _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  rewrite (S3_apply_id _ _ _ Hok HB HnB) in Hd.
  apply d_wl_red__inf_tapp; auto.
  rewrite <- (S3_apply_id _ _ _ Hok HB HnB) at 1.
  apply (tr_wf_typ _ _ _ H0 Hlc Hok HB).
Qed.

Lemma S_inftapp_all : forall Γ A B cs,
  PS (work_applys cs (open_typ_wrt_typ A B) ⫤ᵃ Γ) -> PS (work_inftapp (typ_all A) B cs ⫤ᵃ Γ).
Proof.
  intros Γ A B cs IH Hwf. S3_start Hwf.
  destruct Hw as [HA [HB Hcs]].
  destruct (IH (wfp_inftapp_all _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  rewrite apply_open in Hd by auto.
  apply d_wl_red__inftapp_all; auto.
  - eapply S3_tenv; eauto.
  - apply (tr_wf_typ _ _ _ H0 Hlc Hok HA).
  - apply (tr_wf_typ _ _ _ H0 Hlc Hok HB).
Qed.

Lemma S_inftapp_bot : forall Γ B cs,
  PS (work_applys cs typ_bot ⫤ᵃ Γ) -> PS (work_inftapp typ_bot B cs ⫤ᵃ Γ).
Proof.
  intros Γ B cs IH Hwf. S3_start Hwf.
  destruct Hw as [HA [HB Hcs]].
  destruct (IH (wfp_inftapp_bot _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__inftapp_bot; auto.
  - eapply S3_tenv; eauto.
  - apply (tr_wf_typ _ _ _ H0 Hlc Hok HB).
Qed.

Lemma S_inftapp_inter1 : forall Γ A1 A2 B cs,
  PS (work_inftapp A1 B cs ⫤ᵃ Γ) -> PS (work_inftapp (typ_intersection A1 A2) B cs ⫤ᵃ Γ).
Proof.
  intros Γ A1 A2 B cs IH Hwf. S3_start Hwf.
  destruct Hw as [Hat [HB Hcs]]. destruct (S3_inv_inter _ _ _ Hat) as [HA1 HA2].
  destruct (IH (wfp_inftapp_inter1 _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__inftapp_inter1; auto.
  apply (tr_wf_typ _ _ _ H0 Hlc Hok HA2).
Qed.

Lemma S_inftapp_inter2 : forall Γ A1 A2 B cs,
  PS (work_inftapp A2 B cs ⫤ᵃ Γ) -> PS (work_inftapp (typ_intersection A1 A2) B cs ⫤ᵃ Γ).
Proof.
  intros Γ A1 A2 B cs IH Hwf. S3_start Hwf.
  destruct Hw as [Hat [HB Hcs]]. destruct (S3_inv_inter _ _ _ Hat) as [HA1 HA2].
  destruct (IH (wfp_inftapp_inter2 _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__inftapp_inter2; auto.
  apply (tr_wf_typ _ _ _ H0 Hlc Hok HA1).
Qed.

Lemma S_inftapp_union : forall Γ A1 A2 B cs,
  PS (work_inftapp A1 B (conts_inftappunion A2 B cs) ⫤ᵃ Γ) -> PS (work_inftapp (typ_union A1 A2) B cs ⫤ᵃ Γ).
Proof.
  intros Γ A1 A2 B cs IH Hwf. S3_start Hwf.
  destruct (IH (wfp_inftapp_union _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__inftapp_union; auto.
Qed.

Lemma S_inftappunion : forall Γ C1 A2 B cs,
  PS (work_inftapp A2 B (conts_unioninftapp C1 cs) ⫤ᵃ Γ) -> PS (work_inftappunion C1 A2 B cs ⫤ᵃ Γ).
Proof.
  intros Γ C1 A2 B cs IH Hwf. S3_start Hwf.
  destruct (IH (wfp_inftappunion _ _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__inftappunion; auto.
Qed.

Lemma S_unioninftapp : forall Γ C2 C1 cs,
  PS (work_applys cs (typ_union C1 C2) ⫤ᵃ Γ) -> PS (work_unioninftapp C1 C2 cs ⫤ᵃ Γ).
Proof.
  intros Γ C2 C1 cs IH Hwf. S3_start Hwf.
  destruct (IH (wfp_unioninftapp _ _ _ _ Hwf)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  apply d_wl_red__unioninftapp; auto.
Qed.

Lemma S_applys : forall Γ w A cs, apply_conts cs A w ->
  PS (w ⫤ᵃ Γ) -> PS (work_applys cs A ⫤ᵃ Γ).
Proof.
  intros Γ w A cs Hap IH Hwf.
  destruct (IH (wfp_applys _ _ _ _ Hwf Hap)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  eapply d_wl_red__applys; [|exact Hd].
  apply S3_ap_conts; auto.
Qed.

Lemma S_applyd : forall Γ w A B cd, apply_contd cd A B w ->
  PS (w ⫤ᵃ Γ) -> PS (work_applyd cd A B ⫤ᵃ Γ).
Proof.
  intros Γ w A B cd Hap IH Hwf.
  destruct (IH (wfp_applyd _ _ _ _ _ Hwf Hap)) as [θ [Hlc [Hok Hd]]].
  simpl in Hok. exists θ. split; [auto|split; [simpl; auto|]].
  simpl in Hd |- *.
  eapply d_wl_red__applyd; [|exact Hd].
  apply S3_ap_contd; auto.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ===================================================================== *)
(* ASSUMED: existence of the substitution split, usable also with rigid   *)
(* variables in A (Part7's subst_exists forces every ftvar of A to be an  *)
(* etvar).  The solution hypothesis (lk X θ = Some (apply θ A) and θ_ok)  *)
(* says that all rigid variables of A are bound before X.                 *)
(* ===================================================================== *)

(* ===================== small generic helpers ===================== *)

Fixpoint C1_dom (θ:subst_ty) : atoms :=
  match θ with
  | nil => {}
  | (X,_) :: θ' => {{X}} \u C1_dom θ'
  end.

Lemma C1_dom_notin : forall θ X, X `notin` C1_dom θ -> lk X θ = None.
Proof.
  induction θ as [|[Y T] θ IH]; simpl; intros X H; auto.
  destruct (eq_var X Y); [subst; fsetdec|]. apply IH. fsetdec.
Qed.

Lemma C1_lc_cons : forall θ X T, lc_subst θ -> lcn 0 T -> lc_subst ((X,T)::θ).
Proof.
  intros θ X T Hlc HT Y U H. simpl in H. destruct (eq_var Y X).
  - inversion H; subst; auto.
  - eauto.
Qed.

Lemma C1_wf_uniq : forall Γ, wf_awl Γ -> uniq (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; intros H; auto.
  - destruct H as [H1 [H2 _]]. apply uniq_push; auto.
  - destruct H as [H1 _]. auto.
Qed.

Lemma C1_in_dec : forall (X:atom) S, X `in` S \/ X `notin` S.
Proof.
  intros X S. destruct (AtomSetImpl.mem X S) eqn:E.
  - left. apply AtomSetImpl.mem_2; auto.
  - right. intro H. apply AtomSetImpl.mem_1 in H. congruence.
Qed.

(* shapes *)
Fixpoint C1_flat (T:typ) : Prop :=
  match T with
  | typ_unit => True
  | typ_var_f _ => True
  | typ_arrow A B => C1_flat A /\ C1_flat B
  | _ => False
  end.

Fixpoint C1_sz (T:typ) : nat :=
  match T with
  | typ_arrow A B => S (C1_sz A + C1_sz B)
  | _ => 1
  end.

Lemma C1_d_mono_flat : forall Ψ T, d_mono_typ Ψ T -> C1_flat T.
Proof. induction 1; simpl; auto. Qed.

Lemma C1_a_mono_flat : forall Σ T, a_mono_typ Σ T -> C1_flat T.
Proof. induction 1; simpl; auto. Qed.

Lemma C1_typ_dec : forall a b : typ, sumbool (a = b) (a <> b).
Proof. decide equality; try apply eq_nat_dec; try apply eq_var. Defined.

Lemma C1_flat_apply_sz : forall θ X T M, C1_flat M -> X `in` ftvar_in_typ M -> M <> typ_var_f X ->
  lk X θ = Some T -> C1_sz T < C1_sz (apply θ M).
Proof.
  intros θ X T M. revert T. induction M; simpl; intros T0 Hf Hin Hne Hl; try contradiction.
  - exfalso. simpl in Hin. fsetdec.
  - exfalso. apply Hne. apply AtomSetImpl.singleton_1 in Hin. congruence.
  - destruct Hf as [F1 F2].
    apply AtomSetImpl.union_1 in Hin. destruct Hin as [Hin|Hin].
    + destruct (C1_typ_dec M1 (typ_var_f X)) as [->|Hn].
      * simpl. rewrite Hl. lia.
      * pose proof (IHM1 T0 F1 Hin Hn Hl). lia.
    + destruct (C1_typ_dec M2 (typ_var_f X)) as [->|Hn].
      * simpl. rewrite Hl. lia.
      * pose proof (IHM2 T0 F2 Hin Hn Hl). lia.
Qed.

(* ===================== inversion of tr at the head ===================== *)

Lemma C1_pre : forall Γ θ Ω B A, not_etv_head Γ -> wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  tr θ Γ = aworklist_cons_work Ω (work_sub B A) ->
  exists Γ' C1 C2, Γ = aworklist_cons_work Γ' (work_sub C1 C2) /\
    apply θ C1 = B /\ apply θ C2 = A /\ tr θ Γ' = Ω /\
    wf_awl Γ' /\ a_wf_typ (awl_to_aenv Γ') C1 /\ a_wf_typ (awl_to_aenv Γ') C2 /\ θ_ok θ Γ'.
Proof.
  intros Γ θ Ω B A Hne Hwf Hlc Hok Htr.
  destruct Γ as [|Γ' X b|Γ' w]; simpl in Htr; try discriminate.
  - destruct b; simpl in Hne, Htr; try contradiction; discriminate.
  - destruct w; simpl in Htr; try discriminate. inversion Htr; subst.
    simpl in Hwf, Hok. destruct Hwf as [Hwf' [[H1 H2] _]].
    exists Γ', A1, A2. repeat split; auto.
Qed.

(* ===================== algorithmic reflexivity peel ===================== *)

Lemma C1_a_refl_var : forall Γ X,
  a_wl_red (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_var_f X))) -> a_wl_red Γ.
Proof.
  intros Γ X H. inversion H; subst; auto; simpl in *; try fsetdec.
Qed.

Lemma C1_a_gc_etvar : forall Γ X b, a_wl_red (aworklist_cons_var Γ X b) -> a_wl_red Γ.
Proof. intros Γ X b H. inversion H; subst; auto. Qed.

Definition C1_th2 (X1 X2:atom) (T1 T2:typ) (θ:subst_ty) : subst_ty := (X1,T1)::(X2,T2)::θ.
Arguments C1_th2 : simpl never.

Lemma C1_th2_lk1 : forall X1 X2 T1 T2 θ, lk X1 (C1_th2 X1 X2 T1 T2 θ) = Some T1.
Proof. intros. unfold C1_th2. simpl. destruct (eq_var X1 X1); [reflexivity|congruence]. Qed.

Lemma C1_th2_lk2 : forall X1 X2 T1 T2 θ, X2 <> X1 -> lk X2 (C1_th2 X1 X2 T1 T2 θ) = Some T2.
Proof.
  intros. unfold C1_th2. simpl. destruct (eq_var X2 X1); [congruence|].
  destruct (eq_var X2 X2); [reflexivity|congruence].
Qed.

Lemma C1_th2_lkY : forall X1 X2 T1 T2 θ Y, Y <> X1 -> Y <> X2 -> lk Y (C1_th2 X1 X2 T1 T2 θ) = lk Y θ.
Proof.
  intros. unfold C1_th2. simpl. destruct (eq_var Y X1); [congruence|].
  destruct (eq_var Y X2); [congruence|]. reflexivity.
Qed.

Lemma C1_th2_ok : forall Γ θ X1 X2 T1 T2, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` dom (awl_to_aenv Γ) `union` singleton X1 ->
  lcn 0 T1 -> lcn 0 T2 ->
  lc_subst (C1_th2 X1 X2 T1 T2 θ) /\ tr (C1_th2 X1 X2 T1 T2 θ) Γ = tr θ Γ /\ θ_ok (C1_th2 X1 X2 T1 T2 θ) Γ.
Proof.
  intros Γ θ X1 X2 T1 T2 Hwf Hlc Hok H1 H2 L1 L2.
  assert (Hlc2 : lc_subst ((X2,T2)::θ)) by (apply C1_lc_cons; auto).
  destruct (tr_extend Γ θ X2 T2 Hwf Hlc ltac:(fsetdec) L2) as [E2 K2].
  destruct (tr_extend Γ ((X2,T2)::θ) X1 T1 Hwf Hlc2 ltac:(fsetdec) L1) as [E3 K3].
  unfold C1_th2. repeat split.
  - apply C1_lc_cons; auto.
  - rewrite E3, E2; auto.
  - apply K3. apply K2. auto.
Qed.

Global Opaque C1_th2.

(* Peel two reflexive jobs on monotypes: PC on a premise implies PC on the tail *)
Lemma C1_PC_peel : forall Ω A1 A2,
  d_mono_typ (awl_to_denv Ω) A1 -> d_mono_typ (awl_to_denv Ω) A2 ->
  PC (aworklist_cons_work (aworklist_cons_work Ω (work_sub A1 A1)) (work_sub A2 A2)) -> PC Ω.
Proof.
  intros Ω A1 A2 M1 M2 IH Γ θ Hwf Hlc Hok Htr.
  destruct (atom_fresh (dom (awl_to_aenv Γ))) as [X1 HX1].
  destruct (atom_fresh (dom (awl_to_aenv Γ) `union` singleton X1)) as [X2 HX2].
  assert (HlcA1 : lcn 0 A1) by (eapply d_mono_lcn; eauto).
  assert (HlcA2 : lcn 0 A2) by (eapply d_mono_lcn; eauto).
  destruct (C1_th2_ok Γ θ X1 X2 A1 A2 Hwf Hlc Hok HX1 HX2 HlcA1 HlcA2) as [Hlc3 [E3 Hok3]].
  assert (Hne : X2 <> X1) by fsetdec.
  pose proof (C1_th2_lk1 X1 X2 A1 A2 θ) as Hl1.
  pose proof (C1_th2_lk2 X1 X2 A1 A2 θ Hne) as Hl2.
  assert (Etr : tr (C1_th2 X1 X2 A1 A2 θ) Γ = Ω) by (rewrite E3; auto).
  assert (Hx : a_wl_red (aworklist_cons_work (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
      (work_sub (typ_var_f X1) (typ_var_f X1))) (work_sub (typ_var_f X2) (typ_var_f X2)))).
  { eapply (IH _ (C1_th2 X1 X2 A1 A2 θ)).
    - simpl. repeat split; auto; try (intros; contradiction); try fsetdec.
      all: apply a_wf_typ__etvar; unfold binds; simpl; auto.
    - auto.
    - simpl. repeat split; auto.
      + exists A1. split; auto. rewrite Etr; auto.
      + exists A2. split; auto. rewrite Etr; auto.
    - simpl. rewrite Etr, Hl1, Hl2. reflexivity. }
  apply C1_a_refl_var in Hx. apply C1_a_refl_var in Hx.
  apply C1_a_gc_etvar in Hx. apply C1_a_gc_etvar in Hx. exact Hx.
Qed.

(* ===================== instantiate an etvar ===================== *)

Lemma C1_inst2 : forall Γ θ X M, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> a_wf_typ (awl_to_aenv Γ) M ->
  X `notin` ftvar_in_typ M -> lk X θ = Some (apply θ M) -> PC (tr θ Γ) ->
  a_wl_red (aworklist_cons_work Γ (work_sub (typ_var_f X) M)).
Proof.
  intros Γ θ X M Hwf Hlc Hok Hb HM HX Hl IH.
  destruct (etv_sol Γ θ X Hwf Hok Hb) as [T [Hl' Hm]].
  rewrite Hl in Hl'. inversion Hl'; subst T.
  assert (Hmono : a_mono_typ (awl_to_aenv Γ) M) by (eapply tr_mono_rev; eauto).
  destruct (C1_subst_exists Γ θ X M Hwf Hlc Hok Hb Hmono HX Hl) as [Γ1 [Γ2 Hs]].
  destruct (tr_subst_C Γ X M Γ1 Γ2 θ Hs Hwf Hmono HX Hlc Hok Hl) as [Hok' Htr'].
  eapply a_wl_red__sub_etvarmono2; eauto.
  refine (IH _ θ (subst_wf_awl _ _ _ _ _ Hwf Hmono HX Hs) Hlc Hok' Htr').
Qed.

Lemma C1_inst1 : forall Γ θ X M, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> a_wf_typ (awl_to_aenv Γ) M ->
  X `notin` ftvar_in_typ M -> lk X θ = Some (apply θ M) -> PC (tr θ Γ) ->
  a_wl_red (aworklist_cons_work Γ (work_sub M (typ_var_f X))).
Proof.
  intros Γ θ X M Hwf Hlc Hok Hb HM HX Hl IH.
  destruct (etv_sol Γ θ X Hwf Hok Hb) as [T [Hl' Hm]].
  rewrite Hl in Hl'. inversion Hl'; subst T.
  assert (Hmono : a_mono_typ (awl_to_aenv Γ) M) by (eapply tr_mono_rev; eauto).
  destruct (C1_subst_exists Γ θ X M Hwf Hlc Hok Hb Hmono HX Hl) as [Γ1 [Γ2 Hs]].
  destruct (tr_subst_C Γ X M Γ1 Γ2 θ Hs Hwf Hmono HX Hlc Hok Hl) as [Hok' Htr'].
  eapply a_wl_red__sub_etvarmono1; eauto.
  refine (IH _ θ (subst_wf_awl _ _ _ _ _ Hwf Hmono HX Hs) Hlc Hok' Htr').
Qed.

(* ===================== declarative: subtyping of flat types is equality ===================== *)

Lemma C1_flat_eq_n : forall n T1 T2 Ω0, C1_sz T1 + C1_sz T2 <= n -> C1_flat T1 -> C1_flat T2 ->
  d_wl_red (aworklist_cons_work Ω0 (work_sub T1 T2)) -> T1 = T2 /\ d_wl_red Ω0.
Proof.
  induction n; intros T1 T2 Ω0 Hs F1 F2 Hd.
  - destruct T1; destruct T2; simpl in Hs; lia.
  - destruct T1; try (simpl in F1; contradiction); destruct T2; try (simpl in F2; contradiction);
      inversion Hd; subst; try (split; [reflexivity|assumption]).
    simpl in F1, F2, Hs. destruct F1 as [F11 F12]. destruct F2 as [F21 F22].
    match goal with Hd1 : d_wl_red (aworklist_cons_work (aworklist_cons_work _ _) _) |- _ =>
      destruct (IHn T1_2 T2_2 _ ltac:(lia) F12 F22 Hd1) as [E1 H1]; subst;
      destruct (IHn T2_1 T1_1 _ ltac:(lia) F21 F11 H1) as [E2 H2]; subst; split; auto end.
Qed.

Lemma C1_arrow_eq : forall Ω B1 B2 A1 A2,
  C1_flat (typ_arrow B1 B2) -> C1_flat (typ_arrow A1 A2) ->
  d_wl_red (aworklist_cons_work (aworklist_cons_work Ω (work_sub A1 B1)) (work_sub B2 A2)) ->
  B1 = A1 /\ B2 = A2.
Proof.
  intros Ω B1 B2 A1 A2 [F1 F2] [G1 G2] Hd.
  destruct (C1_flat_eq_n _ B2 A2 _ (le_n _) F2 G2 Hd) as [E1 H]. subst.
  destruct (C1_flat_eq_n _ A1 B1 _ (le_n _) G1 F1 H) as [E2 H']. subst. auto.
Qed.

(* ===================== atomic (unit / variable) subtyping jobs ===================== *)

Lemma C1_inv_atom : forall Γ θ A T, wf_awl Γ -> lc_subst θ -> θ_ok θ Γ -> a_wf_typ (awl_to_aenv Γ) A ->
  (T = typ_unit \/ exists Z, T = typ_var_f Z) -> apply θ A = T ->
  (A = T /\ forall Y, T = typ_var_f Y -> ~ binds Y abind_etvar_empty (awl_to_aenv Γ)) \/
  (exists Y, A = typ_var_f Y /\ binds Y abind_etvar_empty (awl_to_aenv Γ) /\ lk Y θ = Some T).
Proof.
  intros Γ θ A T Hwf Hlc Hok HA [->|[Z ->]] Ha.
  - destruct (inv_unit Γ θ A Hwf Hlc Hok HA Ha) as [->|[Y [? [? ?]]]].
    + left. split; auto. intros Y H. discriminate.
    + right. eauto.
  - destruct (inv_var Γ θ A Hwf Hlc Hok HA Z Ha) as [[-> Hb]|[Y [? [? ?]]]].
    + left. split; auto. intros Y H Hy. inversion H; subst Y.
      pose proof (C1_wf_uniq Γ Hwf) as Hu.
      destruct Hb as [Hb|Hb]; pose proof (binds_unique _ _ _ _ _ Hb Hy Hu); discriminate.
    + right. eauto.
Qed.

Lemma C1_sub_atom : forall Γ' θ C1 C2 T,
  wf_awl (aworklist_cons_work Γ' (work_sub C1 C2)) -> lc_subst θ -> θ_ok θ Γ' ->
  (T = typ_unit \/ exists Z, T = typ_var_f Z) ->
  apply θ C1 = T -> apply θ C2 = T -> PC (tr θ Γ') ->
  a_wl_red (aworklist_cons_work Γ' (work_sub C1 C2)).
Proof.
  intros Γ' θ C1 C2 T Hwf Hlc Hok HT H1 H2 IH.
  simpl in Hwf. destruct Hwf as [Hwf' [[W1 W2] _]].
  assert (IH' : a_wl_red Γ') by (eapply IH; eauto).
  destruct (C1_inv_atom Γ' θ C1 T Hwf' Hlc Hok W1 HT H1) as [[E1 N1]|[Y1 [E1 [B1 L1]]]];
  destruct (C1_inv_atom Γ' θ C2 T Hwf' Hlc Hok W2 HT H2) as [[E2 N2]|[Y2 [E2 [B2 L2]]]].
  - subst C1 C2. destruct HT as [->|[Z ->]].
    + constructor; auto.
    + constructor; auto.
  - subst C1 C2. refine (C1_inst1 Γ' θ Y2 _ Hwf' Hlc Hok B2 W1 _ _ IH).
    + simpl. destruct HT as [->|[Z ->]]; [fsetdec|].
      intro Hin. apply AtomSetImpl.singleton_1 in Hin. subst. eapply N1; eauto.
    + rewrite H1; auto.
  - subst C1 C2. refine (C1_inst2 Γ' θ Y1 _ Hwf' Hlc Hok B1 W2 _ _ IH).
    + simpl. destruct HT as [->|[Z ->]]; [fsetdec|].
      intro Hin. apply AtomSetImpl.singleton_1 in Hin. subst. eapply N2; eauto.
    + rewrite H2; auto.
  - subst C1 C2. destruct (eq_var Y1 Y2).
    + subst. constructor; auto.
    + refine (C1_inst2 Γ' θ Y1 _ Hwf' Hlc Hok B1 W2 _ _ IH).
      * simpl. fsetdec.
      * rewrite H2; auto.
Qed.

(* =========================== case lemmas =========================== *)

Lemma C_empty : PC' aworklist_empty.
Proof.
  intros Γ θ Hne Hwf Hlc Hok Htr.
  destruct Γ as [|Γ' X b|Γ' w]; simpl in Htr; try discriminate.
  - constructor.
  - destruct b; simpl in Hne, Htr; try contradiction; discriminate.
Qed.

Lemma C_gc_var : forall Γ X b, PC Γ -> PC' (aworklist_cons_var Γ X b).
Proof.
  intros Γ X b IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct Γ0 as [|Γ' X0 b0|Γ' w]; simpl in Htr; try discriminate.
  destruct b0; simpl in Hne, Htr; try contradiction; inversion Htr; subst;
    simpl in Hwf, Hok; destruct Hwf as [Hwf' _]; destruct Hok as [Hok' _];
    constructor; eapply IH; eauto.
Qed.

Lemma C_sub_top : forall Γ B1, d_wf_env (awl_to_denv Γ) -> d_wf_typ (awl_to_denv Γ) B1 -> PC Γ ->
  PC' (aworklist_cons_work Γ (work_sub B1 typ_top)).
Proof.
  intros Γ B1 _ _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  pose proof (inv_top Γ' θ C2 Hwf' Hlc Hok' W2 H2) as ->.
  constructor. eapply IH; eauto.
Qed.

Lemma C_sub_bot : forall Γ A, d_wf_env (awl_to_denv Γ) -> d_wf_typ (awl_to_denv Γ) A -> PC Γ ->
  PC' (aworklist_cons_work Γ (work_sub typ_bot A)).
Proof.
  intros Γ A _ _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  pose proof (inv_bot Γ' θ C1 Hwf' Hlc Hok' W1 H1) as ->.
  constructor. eapply IH; eauto.
Qed.

Lemma C_sub_unit : forall Γ, d_wf_env (awl_to_denv Γ) -> PC Γ ->
  PC' (aworklist_cons_work Γ (work_sub typ_unit typ_unit)).
Proof.
  intros Γ _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  refine (C1_sub_atom Γ' θ C1 C2 typ_unit Hwf Hlc Hok' (or_introl eq_refl) H1 H2 _).
  rewrite H3; exact IH.
Qed.

Lemma C_sub_tvar : forall Γ X, d_wf_env (awl_to_denv Γ) -> d_wf_typ (awl_to_denv Γ) (typ_var_f X) -> PC Γ ->
  PC' (aworklist_cons_work Γ (work_sub (typ_var_f X) (typ_var_f X))).
Proof.
  intros Γ X _ _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  refine (C1_sub_atom Γ' θ C1 C2 (typ_var_f X) Hwf Hlc Hok' (or_intror (ex_intro _ X eq_refl)) H1 H2 _).
  rewrite H3; exact IH.
Qed.

Lemma C_sub_intersection1 : forall Γ A1 B1 B2,
  PC (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub A1 B2)) ->
  PC' (aworklist_cons_work Γ (work_sub A1 (typ_intersection B1 B2))).
Proof.
  intros Γ A1 B1 B2 IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_inter Γ' θ C2 Hwf' Hlc Hok' W2 B1 B2 H2) as (C21 & C22 & -> & E1 & E2).
  constructor.
  refine (IH _ θ (wfp_sub_intersection1 _ _ _ _ Hwf) Hlc _ _).
  - simpl. auto.
  - simpl. rewrite H3, H1, E1, E2. reflexivity.
Qed.

Lemma C_sub_intersection2 : forall Γ B1 B2 A1, d_wf_typ (awl_to_denv Γ) B2 ->
  PC (aworklist_cons_work Γ (work_sub B1 A1)) ->
  PC' (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1)).
Proof.
  intros Γ B1 B2 A1 _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_inter Γ' θ C1 Hwf' Hlc Hok' W1 B1 B2 H1) as (C11 & C12 & -> & E1 & E2).
  apply a_wl_red__sub_intersection2.
  refine (IH _ θ (wfp_sub_intersection2 _ _ _ _ Hwf) Hlc _ _).
  - simpl. auto.
  - simpl. rewrite H3, H2, E1. reflexivity.
Qed.

Lemma C_sub_intersection3 : forall Γ B1 B2 A1, d_wf_typ (awl_to_denv Γ) B1 ->
  PC (aworklist_cons_work Γ (work_sub B2 A1)) ->
  PC' (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A1)).
Proof.
  intros Γ B1 B2 A1 _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_inter Γ' θ C1 Hwf' Hlc Hok' W1 B1 B2 H1) as (C11 & C12 & -> & E1 & E2).
  apply a_wl_red__sub_intersection3.
  refine (IH _ θ (wfp_sub_intersection3 _ _ _ _ Hwf) Hlc _ _).
  - simpl. auto.
  - simpl. rewrite H3, H2, E2. reflexivity.
Qed.

Lemma C_sub_union1 : forall Γ B1 A1 A2, d_wf_typ (awl_to_denv Γ) A2 ->
  PC (aworklist_cons_work Γ (work_sub B1 A1)) ->
  PC' (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2))).
Proof.
  intros Γ B1 A1 A2 _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_union Γ' θ C2 Hwf' Hlc Hok' W2 A1 A2 H2) as (C21 & C22 & -> & E1 & E2).
  apply a_wl_red__sub_union1.
  refine (IH _ θ (wfp_sub_union1 _ _ _ _ Hwf) Hlc _ _).
  - simpl. auto.
  - simpl. rewrite H3, H1, E1. reflexivity.
Qed.

Lemma C_sub_union2 : forall Γ B1 A1 A2, d_wf_typ (awl_to_denv Γ) A1 ->
  PC (aworklist_cons_work Γ (work_sub B1 A2)) ->
  PC' (aworklist_cons_work Γ (work_sub B1 (typ_union A1 A2))).
Proof.
  intros Γ B1 A1 A2 _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_union Γ' θ C2 Hwf' Hlc Hok' W2 A1 A2 H2) as (C21 & C22 & -> & E1 & E2).
  apply a_wl_red__sub_union2.
  refine (IH _ θ (wfp_sub_union2 _ _ _ _ Hwf) Hlc _ _).
  - simpl. auto.
  - simpl. rewrite H3, H1, E2. reflexivity.
Qed.

Lemma C_sub_union3 : forall Γ B1 B2 A1,
  PC (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A1)) (work_sub B2 A1)) ->
  PC' (aworklist_cons_work Γ (work_sub (typ_union B1 B2) A1)).
Proof.
  intros Γ B1 B2 A1 IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_union Γ' θ C1 Hwf' Hlc Hok' W1 B1 B2 H1) as (C11 & C12 & -> & E1 & E2).
  constructor.
  refine (IH _ θ (wfp_sub_union3 _ _ _ _ Hwf) Hlc _ _).
  - simpl. auto.
  - simpl. rewrite H3, H2, E1, E2. reflexivity.
Qed.

Lemma C_sub_alll : forall (L:vars) Γ B1 A1 T,
  d_wneq_all (awl_to_denv Γ) A1 ->
  (forall X, X \notin L -> s_in X (open_typ_wrt_typ B1 (typ_var_f X))) ->
  d_mono_typ (awl_to_denv Γ) T ->
  PC (aworklist_cons_work Γ (work_sub (open_typ_wrt_typ B1 T) A1)) ->
  PC' (aworklist_cons_work Γ (work_sub (typ_all B1) A1)).
Proof.
  intros L Γ B1 A1 T Hwn _ Hm IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_all Γ' θ C1 Hwf' Hlc Hok' W1 B1 H1) as (C1' & -> & E1).
  assert (Hwn' : a_wneq_all (awl_to_aenv Γ') C2).
  { eapply tr_wneq_rev; eauto. rewrite H2, H3. auto. }
  apply a_wl_red__sub_alll with (L := dom (awl_to_aenv Γ')); [exact Hwn'|].
  intros X HX.
  assert (HlcT : lcn 0 T) by (eapply d_mono_lcn; eauto).
  assert (Hlc' : lc_subst ((X,T)::θ)) by (apply C1_lc_cons; auto).
  destruct (tr_extend _ θ X T Hwf Hlc HX HlcT) as [E K].
  simpl in E. injection E as Ea Eb1 Eb2.
  refine (IH _ ((X,T)::θ) (wfp_sub_alll Γ' C1' C2 X Hwf Hwn' HX) Hlc' _ _).
  - simpl. split.
    + exact (K Hok).
    + exists T. split.
      * simpl. destruct (eq_var X X); [reflexivity|congruence].
      * rewrite Ea, H3. exact Hm.
  - simpl. rewrite Ea, H3, apply_open by exact Hlc'.
    rewrite Eb1, Eb2, E1, H2. simpl. destruct (eq_var X X); [reflexivity|congruence].
Qed.

Lemma C_sub_all : forall (L:vars) Γ B1 A1,
  (forall X, X \notin L -> s_in X (open_typ_wrt_typ B1 (typ_var_f X))) ->
  (forall X, X \notin L -> s_in X (open_typ_wrt_typ A1 (typ_var_f X))) ->
  (forall X, X \notin L -> PC (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
      (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X))))) ->
  PC' (aworklist_cons_work Γ (work_sub (typ_all B1) (typ_all A1))).
Proof.
  intros L Γ B1 A1 _ _ IH Γ0 θ Hne Hwf Hlc Hok Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf Hlc Hok Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  destruct (inv_all Γ' θ C1 Hwf' Hlc Hok' W1 B1 H1) as (C1' & -> & E1).
  destruct (inv_all Γ' θ C2 Hwf' Hlc Hok' W2 A1 H2) as (C2' & -> & E2).
  apply a_wl_red__sub_all with (L := L `union` dom (awl_to_aenv Γ') `union` C1_dom θ).
  intros X HX.
  assert (Hl : lk X θ = None) by (apply C1_dom_notin; fsetdec).
  refine (IH X _ _ θ (wfp_sub_all Γ' C1' C2' X Hwf _) Hlc _ _); try fsetdec.
  - simpl. split; auto.
  - simpl. rewrite H3, apply_open_var, apply_open_var by auto.
    rewrite E1, E2. reflexivity.
Qed.

(* ===================== subtyping with an arrow: splitting an etvar ===================== *)

Lemma C1_inj_cw : forall Γ Γ2 w w2,
  aworklist_cons_work Γ w = aworklist_cons_work Γ2 w2 -> Γ = Γ2 /\ w = w2.
Proof. intros. inversion H; auto. Qed.

Lemma C1_mono_arrow_inv : forall Ψ A B, d_mono_typ Ψ (typ_arrow A B) -> d_mono_typ Ψ A /\ d_mono_typ Ψ B.
Proof. intros. inversion H; auto. Qed.

Lemma C1_subst_var_eq : forall A X, subst_typ_in_typ A X (typ_var_f X) = A.
Proof. intros. simpl. destruct (eq_var X X); [reflexivity|congruence]. Qed.

Lemma C1_shape1 : forall A X Γ3 Γ1 M,
  awl_app (subst_typ_in_aworklist A X (aworklist_cons_work Γ3 (work_sub (typ_var_f X) M))) Γ1 =
  aworklist_cons_work (awl_app (subst_typ_in_aworklist A X Γ3) Γ1) (work_sub A (subst_typ_in_typ A X M)).
Proof. intros. simpl. destruct (eq_var X X); [reflexivity|congruence]. Qed.

Lemma C1_shape2 : forall A X Γ3 Γ1 M,
  awl_app (subst_typ_in_aworklist A X (aworklist_cons_work Γ3 (work_sub M (typ_var_f X)))) Γ1 =
  aworklist_cons_work (awl_app (subst_typ_in_aworklist A X Γ3) Γ1) (work_sub (subst_typ_in_typ A X M) A).
Proof. intros. simpl. destruct (eq_var X X); [reflexivity|congruence]. Qed.

Lemma C1_split1 : forall Γ' θ X C21 C22 B1 B2 A1 A2,
  wf_awl (aworklist_cons_work Γ' (work_sub (typ_var_f X) (typ_arrow C21 C22))) -> lc_subst θ -> θ_ok θ Γ' ->
  binds X abind_etvar_empty (awl_to_aenv Γ') -> lk X θ = Some (typ_arrow B1 B2) ->
  apply θ C21 = A1 -> apply θ C22 = A2 ->
  (a_mono_typ (awl_to_aenv Γ') (typ_arrow C21 C22) -> False) ->
  PC (aworklist_cons_work (aworklist_cons_work (tr θ Γ') (work_sub A1 B1)) (work_sub B2 A2)) ->
  a_wl_red (aworklist_cons_work Γ' (work_sub (typ_var_f X) (typ_arrow C21 C22))).
Proof.
  intros Γ' θ X C21 C22 B1 B2 A1 A2 Hwf0 Hlc Hok HX Hlk E21 E22 Hnm IH.
  pose proof Hwf0 as Hwf. simpl in Hwf. destruct Hwf as [Hwf' _].
  apply a_wl_red__sub_arrow1 with (L := dom (awl_to_aenv Γ')); [exact HX | exact Hnm |].
  intros X1 HX1 X2 HX2 Γ1 Γ2 Hs.
  destruct (etv_sol Γ' θ X Hwf' Hok HX) as [T [HlT HmT]]. rewrite Hlk in HlT. inversion HlT; subst T. clear HlT.
  destruct (C1_mono_arrow_inv _ _ _ HmT) as [Mb1 Mb2].
  assert (Hl2 : lcn 0 (typ_arrow B1 B2)) by (eapply Hlc; eauto).
  simpl in Hl2. destruct Hl2 as [Lb1 Lb2].
  assert (HXd : X `in` dom (awl_to_aenv Γ')) by (eapply binds_In; eauto).
  destruct (C1_th2_ok _ θ X1 X2 B1 B2 Hwf0 Hlc Hok HX1 HX2 Lb1 Lb2) as [Hlc3 [E3 Hok3]].
  pose proof (C1_th2_lk1 X1 X2 B1 B2 θ) as Hl1.
  pose proof (C1_th2_lk2 X1 X2 B1 B2 θ ltac:(fsetdec)) as Hl2.
  pose proof (C1_th2_lkY X1 X2 B1 B2 θ X ltac:(fsetdec) ltac:(fsetdec)) as HlX.
  assert (Ea : tr (C1_th2 X1 X2 B1 B2 θ) Γ' = tr θ Γ') by exact (proj1 (C1_inj_cw _ _ _ _ E3)).
  assert (Ew : apply_work (C1_th2 X1 X2 B1 B2 θ) (work_sub (typ_var_f X) (typ_arrow C21 C22)) = apply_work θ (work_sub (typ_var_f X) (typ_arrow C21 C22))) by exact (proj2 (C1_inj_cw _ _ _ _ E3)).
  simpl in Ew. injection Ew as Eb1 Eb2 Eb3.
  pose proof (wfp_sub_arrow1 Γ' X C21 C22 X1 X2 Hwf0 HX Hnm HX1 HX2) as Hwfp.
  assert (Hmono : a_mono_typ (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_sub (typ_var_f X) (typ_arrow C21 C22)))) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { simpl. constructor; apply a_mono_typ__etvar; unfold binds; simpl; auto. }
  assert (Hnin : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))) by (simpl; fsetdec).
  assert (Hlk3 : lk X (C1_th2 X1 X2 B1 B2 θ) = Some (apply (C1_th2 X1 X2 B1 B2 θ) (typ_arrow (typ_var_f X1) (typ_var_f X2)))).
  { simpl. rewrite Hl1, Hl2, HlX. exact Hlk. }
  assert (Hd1 : d_mono_typ (awl_to_denv (tr (C1_th2 X1 X2 B1 B2 θ) Γ')) B1) by (rewrite Ea; auto).
  assert (Hd2 : d_mono_typ (awl_to_denv (tr (C1_th2 X1 X2 B1 B2 θ) Γ')) B2) by (rewrite Ea; auto).
  assert (Hokp : θ_ok (C1_th2 X1 X2 B1 B2 θ) (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_sub (typ_var_f X) (typ_arrow C21 C22)))).
  { simpl. repeat split.
    - exact Hok3.
    - exists B1. split; [exact Hl1|]. exact Hd1.
    - exists B2. split; [exact Hl2|]. exact Hd2. }
  destruct (tr_subst_C _ _ _ _ _ _ Hs Hwfp Hmono Hnin Hlc3 Hokp Hlk3) as [Hokc Htrc].
  pose proof (subst_wf_awl _ _ _ _ _ Hwfp Hmono Hnin Hs) as Hwfc.
  inversion Hs; subst.
  match goal with Hs' : aworklist_subst _ _ _ _ _ |- _ => clear Hs' end.
  remember (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ3) Γ1) as Γb eqn:HΓb.
  assert (Hshape : awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X
                      (work_sub (typ_var_f X) (typ_arrow C21 C22) ⫤ᵃ Γ3)) Γ1 =
     aworklist_cons_work Γb (work_sub (typ_arrow (typ_var_f X1) (typ_var_f X2))
        (typ_arrow (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C21)
                   (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C22)))).
  { rewrite HΓb. rewrite C1_shape1. reflexivity. }
  rewrite Hshape in Hwfc, Htrc, Hokc |- *.
  assert (Hb : tr (C1_th2 X1 X2 B1 B2 θ) Γb = tr θ Γ') by (rewrite <- Ea; exact (proj1 (C1_inj_cw _ _ _ _ Htrc))).
  apply a_wl_red__subarrow.
  pose proof (apply_subst_eq (C1_th2 X1 X2 B1 B2 θ) (typ_arrow (typ_var_f X1) (typ_var_f X2)) C21 X Hlk3) as S1.
  pose proof (apply_subst_eq (C1_th2 X1 X2 B1 B2 θ) (typ_arrow (typ_var_f X1) (typ_var_f X2)) C22 X Hlk3) as S2.
  refine (IH _ (C1_th2 X1 X2 B1 B2 θ) (wfp_subarrow _ _ _ _ _ Hwfc) Hlc3 _ _).
  - exact Hokc.
  - simpl. rewrite Hb, S1, S2, Eb2, Eb3, Hl1, Hl2. reflexivity.
Qed.

Lemma C1_split2 : forall Γ' θ Y C11 C12 B1 B2 A1 A2,
  wf_awl (aworklist_cons_work Γ' (work_sub (typ_arrow C11 C12) (typ_var_f Y))) -> lc_subst θ -> θ_ok θ Γ' ->
  binds Y abind_etvar_empty (awl_to_aenv Γ') -> lk Y θ = Some (typ_arrow A1 A2) ->
  apply θ C11 = B1 -> apply θ C12 = B2 ->
  (a_mono_typ (awl_to_aenv Γ') (typ_arrow C11 C12) -> False) ->
  PC (aworklist_cons_work (aworklist_cons_work (tr θ Γ') (work_sub A1 B1)) (work_sub B2 A2)) ->
  a_wl_red (aworklist_cons_work Γ' (work_sub (typ_arrow C11 C12) (typ_var_f Y))).
Proof.
  intros Γ' θ X C21 C22 B1 B2 A1 A2 Hwf0 Hlc Hok HX Hlk E21 E22 Hnm IH.
  pose proof Hwf0 as Hwf. simpl in Hwf. destruct Hwf as [Hwf' _].
  apply a_wl_red__sub_arrow2 with (L := dom (awl_to_aenv Γ')); [exact HX | exact Hnm |].
  intros X1 HX1 X2 HX2 Γ1 Γ2 Hs.
  destruct (etv_sol Γ' θ X Hwf' Hok HX) as [T [HlT HmT]]. rewrite Hlk in HlT. inversion HlT; subst T. clear HlT.
  destruct (C1_mono_arrow_inv _ _ _ HmT) as [Mb1 Mb2].
  assert (Hl2 : lcn 0 (typ_arrow A1 A2)) by (eapply Hlc; eauto).
  simpl in Hl2. destruct Hl2 as [Lb1 Lb2].
  assert (HXd : X `in` dom (awl_to_aenv Γ')) by (eapply binds_In; eauto).
  destruct (C1_th2_ok _ θ X1 X2 A1 A2 Hwf0 Hlc Hok HX1 HX2 Lb1 Lb2) as [Hlc3 [E3 Hok3]].
  pose proof (C1_th2_lk1 X1 X2 A1 A2 θ) as Hl1.
  pose proof (C1_th2_lk2 X1 X2 A1 A2 θ ltac:(fsetdec)) as Hl2.
  pose proof (C1_th2_lkY X1 X2 A1 A2 θ X ltac:(fsetdec) ltac:(fsetdec)) as HlX.
  assert (Ea : tr (C1_th2 X1 X2 A1 A2 θ) Γ' = tr θ Γ') by exact (proj1 (C1_inj_cw _ _ _ _ E3)).
  assert (Ew : apply_work (C1_th2 X1 X2 A1 A2 θ) (work_sub (typ_arrow C21 C22) (typ_var_f X)) = apply_work θ (work_sub (typ_arrow C21 C22) (typ_var_f X))) by exact (proj2 (C1_inj_cw _ _ _ _ E3)).
  simpl in Ew. injection Ew as Eb2 Eb3 Eb1.
  pose proof (wfp_sub_arrow2 Γ' C21 C22 X X1 X2 Hwf0 HX Hnm HX1 HX2) as Hwfp.
  assert (Hmono : a_mono_typ (awl_to_aenv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_sub (typ_arrow C21 C22) (typ_var_f X)))) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { simpl. constructor; apply a_mono_typ__etvar; unfold binds; simpl; auto. }
  assert (Hnin : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))) by (simpl; fsetdec).
  assert (Hlk3 : lk X (C1_th2 X1 X2 A1 A2 θ) = Some (apply (C1_th2 X1 X2 A1 A2 θ) (typ_arrow (typ_var_f X1) (typ_var_f X2)))).
  { simpl. rewrite Hl1, Hl2, HlX. exact Hlk. }
  assert (Hd1 : d_mono_typ (awl_to_denv (tr (C1_th2 X1 X2 A1 A2 θ) Γ')) A1) by (rewrite Ea; auto).
  assert (Hd2 : d_mono_typ (awl_to_denv (tr (C1_th2 X1 X2 A1 A2 θ) Γ')) A2) by (rewrite Ea; auto).
  assert (Hokp : θ_ok (C1_th2 X1 X2 A1 A2 θ) (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                    (work_sub (typ_arrow C21 C22) (typ_var_f X)))).
  { simpl. repeat split.
    - exact Hok3.
    - exists A1. split; [exact Hl1|]. exact Hd1.
    - exists A2. split; [exact Hl2|]. exact Hd2. }
  destruct (tr_subst_C _ _ _ _ _ _ Hs Hwfp Hmono Hnin Hlc3 Hokp Hlk3) as [Hokc Htrc].
  pose proof (subst_wf_awl _ _ _ _ _ Hwfp Hmono Hnin Hs) as Hwfc.
  inversion Hs; subst.
  match goal with Hs' : aworklist_subst _ _ _ _ _ |- _ => clear Hs' end.
  remember (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ3) Γ1) as Γb eqn:HΓb.
  assert (Hshape : awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X
                      (work_sub (typ_arrow C21 C22) (typ_var_f X) ⫤ᵃ Γ3)) Γ1 =
     aworklist_cons_work Γb (work_sub 
        (typ_arrow (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C21)
                   (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X C22))
        (typ_arrow (typ_var_f X1) (typ_var_f X2)))).
  { rewrite HΓb. simpl. destruct (eq_var X X); [|congruence]. reflexivity. }
  rewrite Hshape in Hwfc, Htrc, Hokc |- *.
  assert (Hb : tr (C1_th2 X1 X2 A1 A2 θ) Γb = tr θ Γ') by (rewrite <- Ea; exact (proj1 (C1_inj_cw _ _ _ _ Htrc))).
  apply a_wl_red__subarrow.
  pose proof (apply_subst_eq (C1_th2 X1 X2 A1 A2 θ) (typ_arrow (typ_var_f X1) (typ_var_f X2)) C21 X Hlk3) as S1.
  pose proof (apply_subst_eq (C1_th2 X1 X2 A1 A2 θ) (typ_arrow (typ_var_f X1) (typ_var_f X2)) C22 X Hlk3) as S2.
  refine (IH _ (C1_th2 X1 X2 A1 A2 θ) (wfp_subarrow _ _ _ _ _ Hwfc) Hlc3 _ _).
  - exact Hokc.
  - simpl. rewrite Hb, S1, S2, Eb2, Eb3, Hl1, Hl2. reflexivity.
Qed.

Lemma C1_abind_dec : forall a b : abind, sumbool (a = b) (a <> b).
Proof. decide equality; apply C1_typ_dec. Defined.

Lemma C1_mono_dec : forall Σ A, a_mono_typ Σ A \/ ~ a_mono_typ Σ A.
Proof.
  intros Σ. induction A.
  - left. constructor.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - rename X into x. destruct (binds_dec _ x abind_tvar_empty Σ C1_abind_dec) as [B|B].
    + left. constructor. auto.
    + destruct (binds_dec _ x abind_etvar_empty Σ C1_abind_dec) as [B'|B'].
      * left. apply a_mono_typ__etvar. auto.
      * right. intro H. inversion H; contradiction.
  - destruct IHA1 as [H1|H1]; [|right; intro H; inversion H; contradiction].
    destruct IHA2 as [H2|H2]; [|right; intro H; inversion H; contradiction].
    left. constructor; auto.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
Qed.

Lemma C1_not_in : forall θ X C21 C22 A1 A2,
  lk X θ = Some (typ_arrow A1 A2) -> C1_flat (typ_arrow C21 C22) ->
  apply θ (typ_arrow C21 C22) = typ_arrow A1 A2 ->
  X `notin` ftvar_in_typ (typ_arrow C21 C22).
Proof.
  intros θ X C21 C22 A1 A2 Hl F Ha.
  destruct (C1_in_dec X (ftvar_in_typ (typ_arrow C21 C22))) as [Hin|Hin]; [exfalso|exact Hin].
  pose proof (C1_flat_apply_sz θ X (typ_arrow A1 A2) (typ_arrow C21 C22) F Hin ltac:(discriminate) Hl) as Hs.
  rewrite Ha in Hs. lia.
Qed.

(* Extra hypothesis (Hd) compared with the CASES.md contract: the derivation of the premise,
   needed to know that subtyping between two monotypes forces equality. *)
Lemma C_subarrow : forall Γ B1 B2 A1 A2,
  d_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)) ->
  PC (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)) ->
  PC' (aworklist_cons_work Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2))).
Proof.
  intros Γ B1 B2 A1 A2 Hd IH Γ0 θ Hne Hwf0 Hlc Hok0 Htr.
  destruct (C1_pre _ _ _ _ _ Hne Hwf0 Hlc Hok0 Htr) as (Γ' & C1 & C2 & -> & H1 & H2 & H3 & Hwf' & W1 & W2 & Hok').
  subst Γ.
  destruct (inv_arrow Γ' θ C1 Hwf' Hlc Hok' W1 B1 B2 H1) as [(C11 & C12 & -> & E11 & E12) | (X & -> & HX & Hl1)];
  destruct (inv_arrow Γ' θ C2 Hwf' Hlc Hok' W2 A1 A2 H2) as [(C21 & C22 & -> & E21 & E22) | (Y & -> & HY & Hl2)].
  - (* arrow, arrow *)
    apply a_wl_red__subarrow.
    refine (IH _ θ (wfp_subarrow _ _ _ _ _ Hwf0) Hlc _ _).
    + simpl. auto.
    + simpl. rewrite E11, E12, E21, E22. reflexivity.
  - (* arrow, etvar *)
    destruct (C1_mono_dec (awl_to_aenv Γ') (typ_arrow C11 C12)) as [Hm|Hnm].
    + assert (Dm1 : d_mono_typ (awl_to_denv (tr θ Γ')) (typ_arrow B1 B2)).
      { rewrite <- H1. eapply tr_mono; eauto. }
      destruct (etv_sol Γ' θ Y Hwf' Hok' HY) as [T [HlT Dm2]]. rewrite Hl2 in HlT. inversion HlT; subst T. clear HlT.
      destruct (C1_arrow_eq _ B1 B2 A1 A2 (C1_d_mono_flat _ _ Dm1) (C1_d_mono_flat _ _ Dm2) Hd) as [-> ->].
      destruct (C1_mono_arrow_inv _ _ _ Dm2) as [M1 M2].
      pose proof (C1_PC_peel _ A1 A2 M1 M2 IH) as IHt.
      refine (C1_inst1 Γ' θ Y (typ_arrow C11 C12) Hwf' Hlc Hok' HY W1 _ _ IHt).
      * eapply C1_not_in; [exact Hl2 | exact (C1_a_mono_flat _ _ Hm) | exact H1].
      * rewrite H1. exact Hl2.
    + eapply C1_split2; eauto.
  - (* etvar, arrow *)
    destruct (C1_mono_dec (awl_to_aenv Γ') (typ_arrow C21 C22)) as [Hm|Hnm].
    + assert (Dm2 : d_mono_typ (awl_to_denv (tr θ Γ')) (typ_arrow A1 A2)).
      { rewrite <- H2. eapply tr_mono; eauto. }
      destruct (etv_sol Γ' θ X Hwf' Hok' HX) as [T [HlT Dm1]]. rewrite Hl1 in HlT. inversion HlT; subst T. clear HlT.
      destruct (C1_arrow_eq _ B1 B2 A1 A2 (C1_d_mono_flat _ _ Dm1) (C1_d_mono_flat _ _ Dm2) Hd) as [-> ->].
      destruct (C1_mono_arrow_inv _ _ _ Dm2) as [M1 M2].
      pose proof (C1_PC_peel _ A1 A2 M1 M2 IH) as IHt.
      refine (C1_inst2 Γ' θ X (typ_arrow C21 C22) Hwf' Hlc Hok' HX W2 _ _ IHt).
      * eapply C1_not_in; [exact Hl1 | exact (C1_a_mono_flat _ _ Hm) | exact H2].
      * rewrite H2. exact Hl1.
    + eapply C1_split1; eauto.
  - (* etvar, etvar *)
    destruct (etv_sol Γ' θ X Hwf' Hok' HX) as [T [HlT Dm1]]. rewrite Hl1 in HlT. inversion HlT; subst T. clear HlT.
    destruct (etv_sol Γ' θ Y Hwf' Hok' HY) as [T [HlT Dm2]]. rewrite Hl2 in HlT. inversion HlT; subst T. clear HlT.
    destruct (eq_var X Y) as [->|Hne'].
    + rewrite Hl1 in Hl2. inversion Hl2; subst.
      destruct (C1_mono_arrow_inv _ _ _ Dm1) as [M1 M2].
      pose proof (C1_PC_peel _ A1 A2 M1 M2 IH) as IHt.
      apply a_wl_red__sub_tvar. eapply IHt; eauto.
    + destruct (C1_arrow_eq _ B1 B2 A1 A2 (C1_d_mono_flat _ _ Dm1) (C1_d_mono_flat _ _ Dm2) Hd) as [-> ->].
      destruct (C1_mono_arrow_inv _ _ _ Dm2) as [M1 M2].
      pose proof (C1_PC_peel _ A1 A2 M1 M2 IH) as IHt.
      refine (C1_inst2 Γ' θ X (typ_var_f Y) Hwf' Hlc Hok' HX W2 _ _ IHt).
      * simpl. fsetdec.
      * simpl. rewrite Hl2. exact Hl1.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ======================= helpers ======================= *)

Fixpoint C2_dth (θ:subst_ty) : atoms :=
  match θ with
  | nil => {}
  | (X,_) :: θ' => singleton X `union` C2_dth θ'
  end.

Lemma C2_lk_dom : forall X θ, X `notin` C2_dth θ -> lk X θ = None.
Proof.
  induction θ as [|[Y T] θ IH]; simpl; intros H; auto.
  destruct (eq_var X Y); [ subst; exfalso; apply H; fsetdec | apply IH; fsetdec ].
Qed.

Lemma C2_inv_work : forall Γ θ w' Ω, not_etv_head Γ -> tr θ Γ = (w' ⫤ᵃ Ω) ->
  exists Γ' w, Γ = (w ⫤ᵃ Γ') /\ apply_work θ w = w' /\ tr θ Γ' = Ω.
Proof.
  intros Γ θ w' Ω Hne Htr. destruct Γ as [|Γ X b|Γ w].
  - discriminate Htr.
  - destruct b; simpl in Hne, Htr; try contradiction; discriminate Htr.
  - simpl in Htr. injection Htr as H1 H2. exists Γ, w. auto.
Qed.

Lemma C2_wf_work : forall Γ w, wf_awl (w ⫤ᵃ Γ) -> wf_awl Γ /\ wf_work (awl_to_aenv Γ) w.
Proof. intros Γ w H. simpl in H. tauto. Qed.

Lemma C2_ftvar_open_lower : forall A n B, ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec n B A).
Proof.
  induction A; intros m B; simpl; try fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - apply IHA.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
  - specialize (IHA1 m B); specialize (IHA2 m B); fsetdec.
Qed.

Lemma C2_a_wf_typ_ftvar : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] dom Σ.
Proof.
  intros Σ A H. induction H; simpl.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - pick fresh X for (L `union` ftvar_in_typ A).
    assert (HX : X `notin` L) by auto.
    specialize (H1 X HX).
    pose proof (C2_ftvar_open_lower A 0 (typ_var_f X)) as Hl. unfold open_typ_wrt_typ in H1.
    intros y Hy0. pose proof Hy0 as Hy. apply Hl in Hy. apply H1 in Hy.
    simpl in Hy. apply AtomSetImpl.add_3 in Hy.
    + exact Hy.
    + intro Heq. subst. apply Fr. auto.
  - fsetdec.
  - fsetdec.
Qed.

Lemma C2_apply_no_ftvar : forall A θ,
  (forall Y, Y `in` ftvar_in_typ A -> lk Y θ = None) -> apply θ A = A.
Proof.
  induction A; intros θ H; simpl in *; auto.
  - rewrite H; [reflexivity | fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma C2_lk_rigid : forall Γ θ Y b, θ_ok θ Γ -> binds Y b (awl_to_aenv Γ) ->
  b <> abind_etvar_empty -> lk Y θ = None.
Proof.
  induction Γ as [|Γ IH X b0|Γ IH w]; intros θ Y b Hok Hb Hne; simpl in *.
  - inversion Hb.
  - destruct Hok as [Hok1 Hok2].
    apply binds_cons_iff in Hb. destruct Hb as [[? ?]|?].
    + subst. destruct b0; try congruence; auto.
    + eapply IH; eauto.
  - eapply IH; eauto.
Qed.

(* an annotation without existential variables is fixed by θ *)
Lemma C2_apply_anno : forall Γ θ A, θ_ok θ Γ ->
  ftvar_in_typ A [<=] dom (awl_to_aenv Γ) ->
  (forall X, binds X abind_etvar_empty (awl_to_aenv Γ) -> X `notin` ftvar_in_typ A) ->
  apply θ A = A.
Proof.
  intros Γ θ A Hok Hdom Hetv. apply C2_apply_no_ftvar. intros Y HY.
  pose proof (Hdom _ HY) as HYd.
  apply binds_In_inv in HYd. destruct HYd as [b Hb].
  destruct b; try (eapply C2_lk_rigid; eauto; discriminate).
  exfalso. apply (Hetv Y Hb). auto.
Qed.

(* ======================= case lemmas ======================= *)

Lemma C_chk_sub : forall Γ e A1,
  PC (work_infer e (conts_sub A1) ⫤ᵃ Γ) -> PC' (work_check e A1 ⫤ᵃ Γ).
Proof.
  intros Ω e A1 IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  constructor. apply wfp_chk_sub in Hwf.
  eapply IH; [exact Hwf | exact Hlc | exact Hok | simpl; reflexivity].
Qed.

Lemma C2_ext : forall Γ' w θ X1 X2 T1 T2,
  wf_awl (w ⫤ᵃ Γ') -> lc_subst θ -> θ_ok θ Γ' ->
  X1 `notin` dom (awl_to_aenv Γ') -> X2 `notin` dom (awl_to_aenv Γ') `union` singleton X1 ->
  d_mono_typ (awl_to_denv (tr θ Γ')) T1 -> d_mono_typ (awl_to_denv (tr θ Γ')) T2 ->
  lc_subst ((X1,T1)::(X2,T2)::θ) /\
  θ_ok ((X1,T1)::(X2,T2)::θ)
    (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty) /\
  tr ((X1,T1)::(X2,T2)::θ)
    (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty) = tr θ Γ' /\
  tr ((X1,T1)::(X2,T2)::θ) Γ' = tr θ Γ' /\
  apply_work ((X1,T1)::(X2,T2)::θ) w = apply_work θ w /\
  lk X1 ((X1,T1)::(X2,T2)::θ) = Some T1 /\ lk X2 ((X1,T1)::(X2,T2)::θ) = Some T2 /\
  (forall Y, Y <> X1 -> Y <> X2 -> lk Y ((X1,T1)::(X2,T2)::θ) = lk Y θ).
Proof.
  intros Γ' w θ X1 X2 T1 T2 Hwf Hlc Hok HX1 HX2 Hm1 Hm2.
  assert (HL1 : lcn 0 T1) by (eapply d_mono_lcn; eauto).
  assert (HL2 : lcn 0 T2) by (eapply d_mono_lcn; eauto).
  assert (Hlc2 : lc_subst ((X2,T2)::θ)).
  { intros Y T H. simpl in H. destruct (eq_var Y X2).
    - inversion H; subst; auto.
    - eapply Hlc; eauto. }
  assert (Hlc1 : lc_subst ((X1,T1)::(X2,T2)::θ)).
  { intros Y T H. simpl in H. destruct (eq_var Y X1).
    - inversion H; subst; auto.
    - eapply Hlc2; eauto. }
  assert (Hd : dom (awl_to_aenv (w ⫤ᵃ Γ')) = dom (awl_to_aenv Γ')) by reflexivity.
  destruct (tr_extend (w ⫤ᵃ Γ') θ X2 T2 Hwf Hlc ltac:(rewrite Hd; fsetdec) HL2) as [E2 K2].
  destruct (tr_extend (w ⫤ᵃ Γ') ((X2,T2)::θ) X1 T1 Hwf Hlc2 ltac:(rewrite Hd; fsetdec) HL1) as [E1 K1].
  rewrite E2 in E1. simpl in E1. injection E1 as Ew Ec.
  assert (Hok' : θ_ok ((X1,T1)::(X2,T2)::θ) Γ').
  { apply (K1 (K2 Hok)). }
  assert (Hk1 : lk X1 ((X1,T1)::(X2,T2)::θ) = Some T1).
  { simpl. destruct (eq_var X1 X1); [reflexivity | congruence]. }
  assert (Hk2 : lk X2 ((X1,T1)::(X2,T2)::θ) = Some T2).
  { simpl. destruct (eq_var X2 X1); [exfalso; fsetdec | ].
    destruct (eq_var X2 X2); [reflexivity | congruence]. }
  refine (conj Hlc1 (conj _ (conj _ (conj Ew (conj Ec (conj Hk1 (conj Hk2 _))))))).
  3: { intros Y H1 H2. simpl. destruct (eq_var Y X1); [congruence|]. destruct (eq_var Y X2); [congruence|]. reflexivity. }
  - simpl. split; [ split; [exact Hok' | ] | ].
    + exists T1. split; [exact Hk1 | rewrite Ew; exact Hm1].
    + exists T2. split; [exact Hk2 | simpl; rewrite Ew; exact Hm2].
  - simpl. exact Ew.
Qed.

Lemma C2_mono_arrow_inv : forall Ψ A B, d_mono_typ Ψ (typ_arrow A B) -> d_mono_typ Ψ A /\ d_mono_typ Ψ B.
Proof. intros Ψ A B H. inversion H; auto. Qed.

Lemma C2_fresh3 : forall (L D S:atoms) x X1 X2,
  x `notin` L `union` D `union` S ->
  X1 `notin` (L `union` D `union` S) `union` singleton x ->
  X2 `notin` (L `union` D `union` S) `union` singleton x `union` singleton X1 ->
  x `notin` L /\ x `notin` D /\ x `notin` S /\ X1 `notin` D /\ X2 `notin` D /\
  X1 `notin` D `union` singleton x /\ X2 `notin` D `union` singleton x `union` singleton X1 /\
  X2 `notin` D `union` singleton X1 /\ x <> X1 /\ x <> X2 /\ X1 <> X2.
Proof. intros. repeat split; fsetdec. Qed.

Lemma C2_fresh1 : forall (L D S:atoms) x,
  x `notin` L `union` D `union` S -> x `notin` L /\ x `notin` D /\ x `notin` S.
Proof. intros. repeat split; fsetdec. Qed.

Lemma C2_in_ne : forall (D:atoms) X Y, X `in` D -> Y `notin` D -> X <> Y.
Proof. intros. intro; subst; contradiction. Qed.

Lemma C_chk_absarrow : forall (L:vars) Γ e A1 A2,
  d_wf_typ (awl_to_denv Γ) A1 ->
  (forall x, x `notin` L -> PC (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1))
                   (work_check (open_exp_wrt_exp e (exp_var_f x)) A2))) ->
  PC' (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2))).
Proof.
  intros L Ω e A1 A2 HwfA IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  destruct (inv_arrow _ _ _ Hwf' Hlc Hok HwA _ _ HA) as [(B1 & B2 & -> & H1 & H2) | (X & -> & HbX & Hlk)].
  - apply a_wl_red__chk_absarrow with (L := L `union` dom (awl_to_aenv Γ') `union` C2_dth θ).
    intros x Hx.
    destruct (C2_fresh1 _ _ _ _ Hx) as [Hx1 [Hx2 Hx3']].
    assert (Hx3 : lk x θ = None) by (apply C2_lk_dom; exact Hx3').
    pose proof (wfp_chk_absarrow _ _ _ _ _ Hwf Hx2) as Hwf2.
    eapply IH; [exact Hx1 | exact Hwf2 | exact Hlc | | ].
    + simpl. split; assumption.
    + simpl. rewrite H1, H2. reflexivity.
  - destruct (etv_sol _ _ _ Hwf' Hok HbX) as (T & HlkT & Hm). rewrite Hlk in HlkT. injection HlkT as <-.
    apply C2_mono_arrow_inv in Hm. destruct Hm as [Hm1 Hm2].
    apply a_wl_red__chk_absetvar with (L := L `union` dom (awl_to_aenv Γ') `union` C2_dth θ); [exact HbX | ].
    intros x Hx X1 HX1 X2 HX2 Γ1 Γ2 Hsub.
    destruct (C2_fresh3 _ _ _ _ _ _ Hx HX1 HX2) as (Hx1 & Hx2 & Hx3' & HX1d' & HX2d' & HX1e & HX2e & HX2d & Hxn1 & Hxn2 & Hn12).
    assert (HX1d := HX1d').
    assert (Hxd : lk x θ = None) by (apply C2_lk_dom; exact Hx3').
    destruct (C2_ext Γ' _ θ X1 X2 A1 A2 Hwf Hlc Hok HX1d HX2d Hm1 Hm2)
      as (Hlc'' & Hok'' & Htr1 & Htr2 & Hw2 & Hk1 & Hk2 & Hk3).
    pose proof (wfp_chk_absetvar Γ' e X x X1 X2 Hwf HbX Hx2 HX1e HX2e) as Hwf0.
    remember ((X1,A1)::(X2,A2)::θ) as θ'' eqn:Eθ'' in *.
    assert (HXd : X `in` dom (awl_to_aenv Γ')) by (apply binds_In in HbX; exact HbX).
    assert (HXne1 : X <> X1) by (eapply C2_in_ne; [exact HXd | exact HX1d]).
    assert (HXne2 : X <> X2) by (eapply C2_in_ne; [exact HXd | exact HX2d']).
    assert (HXft : X `notin` ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))) by (simpl; fsetdec).
    assert (Hmono : a_mono_typ (awl_to_aenv (aworklist_cons_work
              (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                 x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))))
              (typ_arrow (typ_var_f X1) (typ_var_f X2))).
    { apply a_mono_typ__arrow; apply a_mono_typ__etvar; simpl.
      - apply binds_cons_iff. right. apply binds_cons_iff. right. apply binds_cons_iff. left. auto.
      - apply binds_cons_iff. right. apply binds_cons_iff. left. auto. }
    assert (Hlkx : lk x θ'' = None).
    { rewrite Hk3; [exact Hxd | congruence | congruence]. }
    assert (Hok0 : θ_ok θ'' (aworklist_cons_work
              (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                 x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2)))).
    { simpl. split; [exact Hok'' | exact Hlkx]. }
    assert (HlkX : lk X θ'' = Some (apply θ'' (typ_arrow (typ_var_f X1) (typ_var_f X2)))).
    { simpl. rewrite Hk1, Hk2. rewrite Hk3; [exact Hlk | exact HXne1 | exact HXne2]. }
    destruct (tr_subst_C _ _ _ _ _ θ'' Hsub Hwf0 Hmono HXft Hlc'' Hok0 HlkX) as [Hok3 Htr3].
    assert (Hwf3 := subst_wf_awl _ _ _ _ _ Hwf0 Hmono HXft Hsub).
    eapply IH; [exact Hx1 | exact Hwf3 | exact Hlc'' | exact Hok3 | ].
    rewrite Htr3. simpl. rewrite Hk1, Hk2. rewrite Htr2. reflexivity.
Qed.

Lemma C_chk_abstop : forall (L:vars) Γ e,
  (forall x, x `notin` L -> PC (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot))
                   (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top))) ->
  PC' (aworklist_cons_work Γ (work_check (exp_abs e) typ_top)).
Proof.
  intros L Ω e IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  apply (inv_top _ _ _ Hwf' Hlc Hok HwA) in HA. subst.
  apply a_wl_red__chk_abstop with (L := L `union` dom (awl_to_aenv Γ') `union` C2_dth θ).
  intros x Hx.
  assert (Hx1 : x `notin` L) by fsetdec.
  assert (Hx2 : x `notin` dom (awl_to_aenv Γ')) by fsetdec.
  assert (Hx3 : lk x θ = None) by (apply C2_lk_dom; fsetdec).
  pose proof (wfp_chk_abstop _ _ _ Hwf Hx2) as Hwf2.
  eapply IH; [exact Hx1 | exact Hwf2 | exact Hlc | | ].
  - simpl. split; assumption.
  - simpl. reflexivity.
Qed.

Lemma C_chk_inter : forall Γ e A1 A2,
  PC (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2)) ->
  PC' (aworklist_cons_work Γ (work_check e (typ_intersection A1 A2))).
Proof.
  intros Ω e A1 A2 IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  destruct (inv_inter _ _ _ Hwf' Hlc Hok HwA _ _ HA) as (B1 & B2 & -> & H1 & H2).
  apply a_wl_red__chk_inter. apply wfp_chk_inter in Hwf.
  eapply IH; [exact Hwf | exact Hlc | exact Hok | ].
  simpl. rewrite H1, H2. reflexivity.
Qed.

Lemma C_chk_union1 : forall Γ e A1 A2,
  d_wf_typ (awl_to_denv Γ) A2 ->
  PC (aworklist_cons_work Γ (work_check e A1)) ->
  PC' (aworklist_cons_work Γ (work_check e (typ_union A1 A2))).
Proof.
  intros Ω e A1 A2 HwfA IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  destruct (inv_union _ _ _ Hwf' Hlc Hok HwA _ _ HA) as (B1 & B2 & -> & H1 & H2).
  apply a_wl_red__chk_union1. apply wfp_chk_union1 in Hwf.
  eapply IH; [exact Hwf | exact Hlc | exact Hok | ].
  simpl. rewrite H1. reflexivity.
Qed.

Lemma C_chk_union2 : forall Γ e A1 A2,
  d_wf_typ (awl_to_denv Γ) A1 ->
  PC (aworklist_cons_work Γ (work_check e A2)) ->
  PC' (aworklist_cons_work Γ (work_check e (typ_union A1 A2))).
Proof.
  intros Ω e A1 A2 HwfA IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  destruct (inv_union _ _ _ Hwf' Hlc Hok HwA _ _ HA) as (B1 & B2 & -> & H1 & H2).
  apply a_wl_red__chk_union2. apply wfp_chk_union2 in Hwf.
  eapply IH; [exact Hwf | exact Hlc | exact Hok | ].
  simpl. rewrite H2. reflexivity.
Qed.

Lemma C_inf_var : forall Γ x cs A,
  d_wf_tenv (awl_to_denv Γ) -> binds x (dbind_typ A) (awl_to_denv Γ) ->
  PC (aworklist_cons_work Γ (work_applys cs A)) ->
  PC' (aworklist_cons_work Γ (work_infer (exp_var_f x) cs)).
Proof.
  intros Ω x cs A Htenv Hb IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  destruct (tr_binds_var_rev _ _ _ _ Hwf' Hlc Hok Hb) as (A0 & Hb0 & ->).
  apply a_wl_red__inf_var with (A := A0); [exact Hb0 | ].
  pose proof (wfp_inf_var _ _ _ _ Hwf Hb0) as Hwf2.
  eapply IH; [exact Hwf2 | exact Hlc | exact Hok | ].
  simpl. reflexivity.
Qed.

Lemma C2_wf_anno_inv : forall Σ e A, a_wf_exp Σ (exp_anno e A) -> a_wf_typ Σ A.
Proof. intros Σ e A H. inversion H; subst; auto. Qed.

Lemma C_inf_anno : forall Γ e A cs,
  d_wf_typ (awl_to_denv Γ) A ->
  PC (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs A)) (work_check e A)) ->
  PC' (aworklist_cons_work Γ (work_infer (exp_anno e A) cs)).
Proof.
  intros Ω e A cs HwfA IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [[Hwe1 Hwe2] HwA]].
  simpl in Hok.
  apply C2_wf_anno_inv in Hwe1.
  assert (Hid : apply θ A = A).
  { apply C2_apply_anno with (Γ := Γ'); [exact Hok | apply C2_a_wf_typ_ftvar; exact Hwe1 | ].
    intros X HX. specialize (Hwe2 X HX). simpl in Hwe2. fsetdec. }
  apply a_wl_red__inf_anno.
  pose proof (wfp_inf_anno _ _ _ _ Hwf) as Hwf2.
  eapply IH; [exact Hwf2 | exact Hlc | exact Hok | ].
  simpl. rewrite Hid. reflexivity.
Qed.

Lemma C2_tabs_dom : forall Σ e A, a_wf_exp Σ (exp_tabs (exp_anno e A)) -> ftvar_in_typ A [<=] dom Σ.
Proof.
  intros Σ e A H. inversion H; subst.
  pick fresh X for (L `union` ftvar_in_typ A).
  assert (HX : X `notin` L) by auto.
  assert (HXA : X `notin` ftvar_in_typ A) by auto.

  pose proof (H4 X HX) as H6. apply C2_wf_anno_inv in H6.
  apply C2_a_wf_typ_ftvar in H6.
  pose proof (C2_ftvar_open_lower A 0 (typ_var_f X)) as Hl. unfold open_typ_wrt_typ in H6.
  intros y Hy. pose proof (Hl _ Hy) as Hy2. apply H6 in Hy2. simpl in Hy2.
  apply AtomSetImpl.add_3 in Hy2; [exact Hy2 | intro; subst; contradiction].
Qed.

Lemma C_inf_tabs : forall (L:vars) Γ e A cs,
  (forall X, X `notin` L -> s_in X (open_typ_wrt_typ A (typ_var_f X))) ->
  (forall X, X `notin` L -> PC (aworklist_cons_work
          (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
          (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))))) ->
  PC' (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs)).
Proof.
  intros L Ω e A cs Hs IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [[Hwe1 Hwe2] HwA]].
  simpl in Hok.
  assert (Hid : apply θ A = A).
  { apply C2_apply_anno with (Γ := Γ'); [exact Hok | eapply C2_tabs_dom; exact Hwe1 | ].
    intros X HX. specialize (Hwe2 X HX). simpl in Hwe2. fsetdec. }
  apply a_wl_red__inf_tabs with (L := L `union` dom (awl_to_aenv Γ') `union` C2_dth θ).
  intros X HXn.
  destruct (C2_fresh1 _ _ _ _ HXn) as [HX1 [HX2 HX3']].
  assert (HX3 : lk X θ = None) by (apply C2_lk_dom; exact HX3').
  pose proof (wfp_inf_tabs _ _ _ _ _ Hwf HX2) as Hwf2.
  eapply IH; [exact HX1 | exact Hwf2 | exact Hlc | | ].
  - simpl. split; assumption.
  - simpl. rewrite (apply_open_var θ A X Hlc HX3), Hid. reflexivity.
Qed.

Lemma C_inf_abs_mono : forall (L:vars) Γ e cs T1 T2,
  d_mono_typ (awl_to_denv Γ) (typ_arrow T1 T2) ->
  (forall x, x `notin` L -> PC (aworklist_cons_work
          (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_arrow T1 T2))) x (abind_var_typ T1))
          (work_check (open_exp_wrt_exp e (exp_var_f x)) T2))) ->
  PC' (aworklist_cons_work Γ (work_infer (exp_abs e) cs)).
Proof.
  intros L Ω e cs T1 T2 Hm IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  pose proof (C2_wf_work _ _ Hwf) as [Hwf' [Hwe HwA]].
  simpl in Hok.
  apply C2_mono_arrow_inv in Hm. destruct Hm as [Hm1 Hm2].
  apply a_wl_red__inf_abs_mono with (L := L `union` dom (awl_to_aenv Γ') `union` C2_dth θ).
  intros x Hx X1 HX1 X2 HX2.
  destruct (C2_fresh3 _ _ _ _ _ _ Hx HX1 HX2) as (Hx1 & Hx2 & Hx3' & HX1d' & HX2d' & HX1e & HX2e & HX2d & Hxn1 & Hxn2 & Hn12).
  assert (Hxd : lk x θ = None) by (apply C2_lk_dom; exact Hx3').
  destruct (C2_ext Γ' _ θ X1 X2 T1 T2 Hwf Hlc Hok HX1d' HX2d Hm1 Hm2)
    as (Hlc'' & Hok'' & Htr1 & Htr2 & Hw2 & Hk1 & Hk2 & Hk3).
  pose proof (wfp_inf_abs_mono Γ' e _ x X1 X2 Hwf Hx2 HX1e HX2e) as Hwf0.
  cbn in Hw2. unfold apply_exp in Hw2. injection Hw2 as Hcs.
  assert (Hlkx : lk x ((X1,T1)::(X2,T2)::θ) = None).
  { rewrite Hk3; [exact Hxd | congruence | congruence]. }
  remember ((X1,T1)::(X2,T2)::θ) as θ'' eqn:Eθ in *.
  eapply IH; [exact Hx1 | exact Hwf0 | exact Hlc'' | | ].
  - simpl. split; [exact Hok'' | exact Hlkx].
  - simpl. rewrite Hk1, Hk2, Hcs, Htr2. reflexivity.
Qed.

Lemma C_inf_unit : forall Γ cs,
  d_wf_tenv (awl_to_denv Γ) ->
  PC (aworklist_cons_work Γ (work_applys cs typ_unit)) ->
  PC' (aworklist_cons_work Γ (work_infer exp_unit cs)).
Proof.
  intros Ω cs Htenv IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  simpl in Hok.
  apply a_wl_red__inf_unit.
  pose proof (wfp_inf_unit _ _ Hwf) as Hwf2.
  eapply IH; [exact Hwf2 | exact Hlc | exact Hok | ].
  simpl. reflexivity.
Qed.

Lemma C_inf_app : forall Γ e1 e2 cs,
  PC (aworklist_cons_work Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs)))) ->
  PC' (aworklist_cons_work Γ (work_infer (exp_app e1 e2) cs)).
Proof.
  intros Ω e1 e2 cs IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as He HA. subst.
  simpl in Hok.
  apply a_wl_red__inf_app.
  pose proof (wfp_inf_app _ _ _ _ Hwf) as Hwf2.
  eapply IH; [exact Hwf2 | exact Hlc | exact Hok | ].
  simpl. reflexivity.
Qed.

Lemma C_infapp : forall Γ A B e cs,
  PC (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e A)) ->
  PC' (aworklist_cons_work Γ (work_infapp A B e cs)).
Proof.
  intros Ω A B e cs IH Γ θ Hne Hwf Hlc Hok Htr.
  destruct (C2_inv_work _ _ _ _ Hne Htr) as (Γ' & w & -> & Hw & Htr').
  destruct w; try discriminate Hw. cbn in Hw. unfold apply_exp in Hw. injection Hw as H1 H2 H3 H4. subst.
  simpl in Hok.
  apply a_wl_red__infapp.
  pose proof (wfp_infapp _ _ _ _ _ Hwf) as Hwf2.
  eapply IH; [exact Hwf2 | exact Hlc | exact Hok | ].
  simpl. reflexivity.
Qed.
Open Scope aworklist_scope.
Open Scope list_scope.

(* ===================== C3 infrastructure ===================== *)

Lemma C3_ftvar_open : forall A k B XX, XX `in` ftvar_in_typ A -> XX `in` ftvar_in_typ (open_typ_wrt_typ_rec k B A).
Proof.
  induction A; simpl; intros k B XX H; try fsetdec.
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
  - eauto.
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
  - apply union_iff in H. destruct H; [apply union_iff; left; eauto | apply union_iff; right; eauto].
Qed.

Lemma C3_a_wf_ftvar : forall Σ A, a_wf_typ Σ A -> forall XX, XX `in` ftvar_in_typ A -> XX `in` dom Σ.
Proof.
  induction 1; simpl; intros XX HX; try fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply binds_In in H. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - destruct (atom_fresh (L \u singleton XX)) as [Y HY].
    assert (Hin : XX `in` ftvar_in_typ (open_typ_wrt_typ A (typ_var_f Y))).
    { unfold open_typ_wrt_typ. apply C3_ftvar_open. auto. }
    specialize (H1 Y ltac:(fsetdec) XX Hin). simpl in H1. fsetdec.
  - apply union_iff in HX. destruct HX; auto.
  - apply union_iff in HX. destruct HX; auto.
Qed.

Lemma C3_apply_agree_typ : forall θ1 θ2 A,
  (forall X, X `in` ftvar_in_typ A -> lk X θ1 = lk X θ2) -> apply θ1 A = apply θ2 A.
Proof.
  intros θ1 θ2. induction A; simpl; intros H; try reflexivity.
  - rewrite (H X); [reflexivity|fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma C3_agree_wf_typ : forall θ1 θ2 Σ A,
  (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> a_wf_typ Σ A -> apply θ1 A = apply θ2 A.
Proof.
  intros. apply C3_apply_agree_typ. intros X HX. apply H. eapply C3_a_wf_ftvar; eauto.
Qed.

Scheme C3_conts_ind' := Induction for conts Sort Prop
  with C3_contd_ind' := Induction for contd Sort Prop.
Combined Scheme C3_conts_contd_ind from C3_conts_ind', C3_contd_ind'.

Lemma C3_agree_conts_contd : forall θ1 θ2,
  (forall cs, forall Σ, (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_conts Σ cs -> ap_conts θ1 cs = ap_conts θ2 cs) /\
  (forall cd, forall Σ, (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_contd Σ cd -> ap_contd θ1 cd = ap_contd θ2 cd).
Proof.
  intros θ1 θ2. apply C3_conts_contd_ind; simpl.
  - intros cd IH Σ Hag Hw. erewrite IH; eauto.
  - intros A cs IH Σ Hag [Hw1 Hw2]. erewrite IH, C3_agree_wf_typ; eauto.
  - intros A1 A2 cs IH Σ Hag [Hw1 [Hw2 Hw3]]. erewrite IH, (C3_agree_wf_typ _ _ _ A1), (C3_agree_wf_typ _ _ _ A2); eauto.
  - intros A cs IH Σ Hag [Hw1 Hw2]. erewrite IH, C3_agree_wf_typ; eauto.
  - intros A Σ Hag Hw. erewrite C3_agree_wf_typ; eauto.
  - intros A cd IH Σ Hag [Hw1 Hw2]. erewrite IH, C3_agree_wf_typ; eauto.
  - intros e cs IH Σ Hag [Hw1 Hw2]. erewrite IH; eauto.
  - intros A B cd IH Σ Hag [Hw1 [Hw2 Hw3]]. erewrite IH, (C3_agree_wf_typ _ _ _ A), (C3_agree_wf_typ _ _ _ B); eauto.
Qed.

Lemma C3_agree_conts : forall θ1 θ2 Σ cs,
  (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_conts Σ cs -> ap_conts θ1 cs = ap_conts θ2 cs.
Proof. intros. eapply (proj1 (C3_agree_conts_contd θ1 θ2)); eauto. Qed.
Lemma C3_agree_contd : forall θ1 θ2 Σ cd,
  (forall Y, Y `in` dom Σ -> lk Y θ1 = lk Y θ2) -> wf_contd Σ cd -> ap_contd θ1 cd = ap_contd θ2 cd.
Proof. intros. eapply (proj2 (C3_agree_conts_contd θ1 θ2)); eauto. Qed.

Lemma C3_apply_no_ftvar : forall A θ,
  (forall Y, Y `in` ftvar_in_typ A -> lk Y θ = None) -> apply θ A = A.
Proof.
  induction A; intros θ H; simpl in *; auto.
  - rewrite H; [reflexivity | fsetdec].
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA; auto.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
  - rewrite IHA1, IHA2; auto; intros; apply H; fsetdec.
Qed.

Lemma C3_lk_eq : forall X T θ, lk X ((X,T)::θ) = Some T.
Proof. intros. simpl. destruct (eq_var X X); congruence. Qed.
Lemma C3_apply_var_eq : forall X T θ, apply ((X,T)::θ) (typ_var_f X) = T.
Proof. intros. simpl. destruct (eq_var X X); congruence. Qed.
Lemma C3_lk_ne : forall Y X T θ, Y <> X -> lk Y ((X,T)::θ) = lk Y θ.
Proof. intros. simpl. destruct (eq_var Y X); congruence. Qed.

(* a rigid name of Γ is not in θ *)
Lemma C3_lk_none : forall Γ θ, wf_awl Γ -> θ_ok θ Γ -> forall Y,
  Y `in` dom (awl_to_aenv Γ) -> ~ binds Y abind_etvar_empty (awl_to_aenv Γ) -> lk Y θ = None.
Proof.
  induction Γ; intros θ Hwf Hok Y HY Hne; simpl in *.
  - fsetdec.
  - destruct Hwf as (Hwf & Hfr & _). destruct Hok as (Hok & Hb).
    destruct (Y == X).
    + subst. destruct ab; try exact Hb.
      exfalso. apply Hne. left. reflexivity. 
    + assert (Y `in` dom (awl_to_aenv Γ)) by (simpl in HY; fsetdec).
      eapply IHΓ; [exact Hwf|exact Hok|exact H|]. intro Hbd. apply Hne. right. exact Hbd.
  - destruct Hwf as (Hwf & _). eapply IHΓ; eauto.
Qed.

Lemma C3_apply_wf_noetv : forall Γ θ B, wf_awl Γ -> θ_ok θ Γ -> a_wf_typ (awl_to_aenv Γ) B ->
  (forall X, binds X abind_etvar_empty (awl_to_aenv Γ) -> X `notin` ftvar_in_typ B) -> apply θ B = B.
Proof.
  intros. apply C3_apply_no_ftvar. intros Y HY.
  eapply C3_lk_none; eauto.
  - eapply C3_a_wf_ftvar; eauto.
  - intro Hb. specialize (H2 _ Hb). contradiction.
Qed.

Lemma C3_head : forall Γ θ Ω w0, not_etv_head Γ -> tr θ Γ = aworklist_cons_work Ω w0 ->
  exists Γ' w, Γ = aworklist_cons_work Γ' w /\ tr θ Γ' = Ω /\ apply_work θ w = w0.
Proof.
  intros Γ θ Ω w0 Hne H. destruct Γ; simpl in H.
  - discriminate.
  - destruct ab; simpl in H; try discriminate; simpl in Hne; try contradiction.
  - injection H as H1 H2. eauto.
Qed.

Lemma C3_apply_conts : forall cs A w, apply_conts cs A w -> forall θ cs0 A0,
  ap_conts θ cs0 = cs -> apply θ A0 = A ->
  exists w0, apply_conts cs0 A0 w0 /\ apply_work θ w0 = w.
Proof.
  intros cs A w H. destruct H; intros θ cs0 A0 H1 H2;
  destruct cs0; simpl in H1; inversion H1; subst; eexists; split; try constructor; simpl; reflexivity.
Qed.

Lemma C3_apply_contd : forall cd A B w, apply_contd cd A B w -> forall θ cd0 A0 B0,
  ap_contd θ cd0 = cd -> apply θ A0 = A -> apply θ B0 = B ->
  exists w0, apply_contd cd0 A0 B0 w0 /\ apply_work θ w0 = w.
Proof.
  intros cd A B w H. destruct H; intros θ cd0 A0 B0 H1 H2 H3;
  destruct cd0; simpl in H1; inversion H1; subst; eexists; split; try constructor; simpl; reflexivity.
Qed.

Lemma C3_lc_cons : forall θ X T, lc_subst θ -> lcn 0 T -> lc_subst ((X,T)::θ).
Proof.
  intros θ X T Hlc HT Y S HY. simpl in HY. destruct (eq_var Y X).
  - inversion HY; subst; exact HT.
  - eapply Hlc; eauto.
Qed.

Lemma C3_ext_agree : forall θ X T (Σ:aenv), X `notin` dom Σ ->
  forall Y, Y `in` dom Σ -> lk Y ((X,T)::θ) = lk Y θ.
Proof. intros. apply C3_lk_ne. intro; subst. contradiction. Qed.

Lemma C3_subst_work_inv : forall Γ w X A Γ1 Γ2, aworklist_subst (aworklist_cons_work Γ w) X A Γ1 Γ2 ->
  exists Γ2', Γ2 = aworklist_cons_work Γ2' w /\ aworklist_subst Γ X A Γ1 Γ2'.
Proof. intros. inversion H; subst. eauto. Qed.

Ltac C3_destw x := destruct x as [ez csz | ez Az | Az cdz | Az Bz Cz cdz | Az Bz ez csz | Az Bz csz | Az Bz | Az Bz Cz csz | Az Bz csz | Az Bz Cz Dz cdz | csz Az | cdz Az Bz ].

Ltac C3_unpack :=
  match goal with
  | Hne : not_etv_head _, Htr : tr _ _ = _ |- _ =>
    destruct (C3_head _ _ _ _ Hne Htr) as (Γ' & w1 & -> & Htr' & Hw0);
    clear Hne Htr
  end.

(* ===================== case lemmas ===================== *)

Lemma C_infabs_bot : forall Γ cd,
  d_wf_tenv (awl_to_denv Γ) ->
  PC (aworklist_cons_work Γ (work_applyd cd typ_top typ_bot)) ->
  PC' (aworklist_cons_work Γ (work_infabs typ_bot cd)).
Proof.
  intros Ω cd _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwd) & _).
  pose proof (inv_bot Γ' θ Az Hwf' Hlc Hok Hwa H1) as ->.
  apply a_wl_red__infabs_bot. apply a_wl_red__infabs_arr.
  eapply IH; [ eapply wfp_infabs_arr; eapply wfp_infabs_bot; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H2. reflexivity.
Qed.

Lemma C_infabs_inter1 : forall Γ A1 A2 cd,
  d_wf_typ (awl_to_denv Γ) A2 ->
  PC (aworklist_cons_work Γ (work_infabs A1 cd)) ->
  PC' (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd)).
Proof.
  intros Ω A1 A2 cd _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwd) & _).
  destruct (inv_inter Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as (B1 & B2 & -> & e1 & e2).
  apply a_wl_red__infabs_inter1.
  eapply IH; [ eapply wfp_infabs_inter1; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', e1, H2. reflexivity.
Qed.

Lemma C_infabs_inter2 : forall Γ A1 A2 cd,
  d_wf_typ (awl_to_denv Γ) A1 ->
  PC (aworklist_cons_work Γ (work_infabs A2 cd)) ->
  PC' (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd)).
Proof.
  intros Ω A1 A2 cd _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwd) & _).
  destruct (inv_inter Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as (B1 & B2 & -> & e1 & e2).
  apply a_wl_red__infabs_inter2.
  eapply IH; [ eapply wfp_infabs_inter2; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', e2, H2. reflexivity.
Qed.

Lemma C_infabs_union : forall Γ A1 A2 cd,
  PC (aworklist_cons_work Γ (work_infabs A1 (contd_infabsunion A2 cd))) ->
  PC' (aworklist_cons_work Γ (work_infabs (typ_union A1 A2) cd)).
Proof.
  intros Ω A1 A2 cd IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwd) & _).
  destruct (inv_union Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as (B1 & B2 & -> & e1 & e2).
  apply a_wl_red__infabs_union.
  eapply IH; [ eapply wfp_infabs_union; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', e1, e2, H2. reflexivity.
Qed.

Lemma C_infabsunion : forall Γ B1 C1 A2 cd,
  PC (aworklist_cons_work Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd))) ->
  PC' (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd)).
Proof.
  intros Ω B1 C1 A2 cd IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3 H4.
  pose proof Hwfa as Hwfa0. simpl in Hok.
  apply a_wl_red__infabsunion.
  eapply IH; [ eapply wfp_infabsunion; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H3, H1, H2, H4. reflexivity.
Qed.

Lemma C_unioninfabs : forall Γ B2 C2 B1 C1 cd,
  PC (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2))) ->
  PC' (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd)).
Proof.
  intros Ω B2 C2 B1 C1 cd IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3 H4 H5.
  pose proof Hwfa as Hwfa0. simpl in Hok.
  apply a_wl_red__unioninfabs.
  eapply IH; [ eapply wfp_unioninfabs; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H5, H1, H2, H3, H4. reflexivity.
Qed.

Lemma C_infabs_all : forall Γ A cd T,
  d_mono_typ (awl_to_denv Γ) T -> d_wf_typ (awl_to_denv Γ) (typ_all A) ->
  PC (aworklist_cons_work Γ (work_infabs (open_typ_wrt_typ A T) cd)) ->
  PC' (aworklist_cons_work Γ (work_infabs (typ_all A) cd)).
Proof.
  intros Ω A cd T Hm _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwd) & _).
  destruct (inv_all Γ' θ Az Hwf' Hlc Hok Hwa _ H1) as (A0 & -> & e1).
  apply a_wl_red__infabs_all with (L := dom (awl_to_aenv Γ')).
  intros X HX.
  assert (HT : lcn 0 T) by (eapply d_mono_lcn; eauto).
  assert (Hlc' : lc_subst ((X,T)::θ)) by (apply C3_lc_cons; auto).
  destruct (tr_extend Γ' θ X T Hwf' Hlc HX HT) as (Htr1 & Hok1).
  assert (Hag : forall Y, Y `in` dom (awl_to_aenv Γ') -> lk Y ((X,T)::θ) = lk Y θ)
    by (apply C3_ext_agree; auto).
  assert (Ha1 : apply ((X,T)::θ) (typ_all A0) = apply θ (typ_all A0))
    by (eapply C3_agree_wf_typ; eauto).
  simpl in Ha1. injection Ha1 as Ha1. rewrite e1 in Ha1.
  eapply IH.
  - eapply wfp_infabs_all; eauto.
  - exact Hlc'.
  - simpl. refine (conj (Hok1 Hok) _). exists T. split; [apply C3_lk_eq | rewrite Htr1, Htr'; exact Hm].
  - simpl. rewrite Htr1, Htr'.
    rewrite (C3_agree_contd ((X,T)::θ) θ _ _ Hag Hwd), H2.
    rewrite apply_open by exact Hlc'.
    rewrite Ha1, C3_apply_var_eq. reflexivity.
Qed.

Lemma C3_subst_arrow_vars : forall X X1 X2 B, X1 <> X -> X2 <> X ->
  subst_typ_in_typ B X (typ_arrow (typ_var_f X1) (typ_var_f X2)) = typ_arrow (typ_var_f X1) (typ_var_f X2).
Proof.
  intros. simpl. destruct (eq_var X1 X); [congruence|]. destruct (eq_var X2 X); [congruence|]. reflexivity.
Qed.

Lemma C_infabs_arr : forall Γ A B cd,
  d_wf_tenv (awl_to_denv Γ) -> d_wf_typ (awl_to_denv Γ) A -> d_wf_typ (awl_to_denv Γ) B ->
  PC (aworklist_cons_work Γ (work_applyd cd A B)) ->
  PC' (aworklist_cons_work Γ (work_infabs (typ_arrow A B) cd)).
Proof.
  intros Ω A B cd _ _ _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwd) & _).
  destruct (inv_arrow Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as [(A1 & A2 & -> & e1 & e2) | (X & -> & Hb & Hlk)].
  - apply a_wl_red__infabs_arr.
    eapply IH; [ eapply wfp_infabs_arr; exact Hwfa0 | exact Hlc | exact Hok | ].
    simpl. rewrite Htr', e1, e2, H2. reflexivity.
  - destruct (etv_sol Γ' θ X Hwf' Hok Hb) as (T & HlkT & HmT).
    rewrite Hlk in HlkT. injection HlkT as <-.
    inversion HmT as [| | ? A' B' HmA HmB].
    assert (HlcA : lcn 0 A) by (eapply d_mono_lcn; eauto).
    assert (HlcB : lcn 0 B) by (eapply d_mono_lcn; eauto).
    assert (HXin : X `in` dom (awl_to_aenv Γ')) by (eapply binds_In; eauto).
    apply a_wl_red__infabs_etvar with (L := dom (awl_to_aenv Γ')); [exact Hb |].
    intros X1 HX1 X2 HX2 Γ1 Γ2 Hsub.
    assert (HX2' : X2 `notin` dom (awl_to_aenv Γ')) by fsetdec.
    assert (HX21 : X2 <> X1) by fsetdec.
    assert (HXX1 : X1 <> X) by fsetdec.
    assert (HXX2 : X2 <> X) by fsetdec.
    (* the solution *)
    assert (Hθ : exists θ'', lc_subst θ'' /\ lk X1 θ'' = Some A /\ lk X2 θ'' = Some B /\
                 lk X θ'' = Some (typ_arrow A B) /\ tr θ'' Γ' = Ω /\ θ_ok θ'' Γ' /\
                 (forall Y, Y `in` dom (awl_to_aenv Γ') -> lk Y θ'' = lk Y θ)).
    { exists ((X1,A)::(X2,B)::θ).
      pose proof (C3_lc_cons θ X2 B Hlc HlcB) as Hl0.
      pose proof (C3_lc_cons _ X1 A Hl0 HlcA) as Hl1.
      destruct (tr_extend Γ' θ X2 B Hwf' Hlc HX2' HlcB) as (Ht0 & Hk0).
      destruct (tr_extend Γ' ((X2,B)::θ) X1 A Hwf' Hl0 HX1 HlcA) as (Ht1 & Hk1).
      repeat split.
      - exact Hl1.
      - apply C3_lk_eq.
      - rewrite C3_lk_ne by exact HX21. apply C3_lk_eq.
      - rewrite C3_lk_ne by exact (not_eq_sym HXX1). rewrite C3_lk_ne by exact (not_eq_sym HXX2). exact Hlk.
      - rewrite Ht1, Ht0. exact Htr'.
      - apply Hk1. apply Hk0. exact Hok.
      - intros Y HY. rewrite C3_lk_ne by (intro; subst; contradiction).
        rewrite C3_lk_ne by (intro; subst; contradiction). reflexivity. }
    destruct Hθ as (θ'' & Hl'' & Hk1 & Hk2 & Hkx & Ht'' & Hok'' & Hag'').
    set (Aa := typ_arrow (typ_var_f X1) (typ_var_f X2)) in *.
    set (Γa := aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ' X1 abind_etvar_empty) X2 abind_etvar_empty)
                 (work_infabs Aa cdz)) in *.
    assert (HwfΓa : wf_awl Γa) by (eapply wfp_infabs_etvar; eauto).
    assert (Hmono : a_mono_typ (awl_to_aenv Γa) Aa).
    { unfold Aa, Γa. apply a_mono_typ__arrow; apply a_mono_typ__etvar; unfold binds; simpl; auto. }
    assert (Hfr : X `notin` ftvar_in_typ Aa) by (unfold Aa; simpl; fsetdec).
    assert (HapA : apply θ'' Aa = typ_arrow A B).
    { unfold Aa. simpl. rewrite Hk1, Hk2. reflexivity. }
    assert (Hokα : θ_ok θ'' Γa).
    { unfold Γa. simpl. split; [split; [exact Hok'' | exists A; split; [exact Hk1 | rewrite Ht'', <- Htr'; exact HmA]]
                              | exists B; split; [exact Hk2 | simpl; rewrite Ht'', <- Htr'; exact HmB]]. }
    destruct (tr_subst_C _ _ _ _ _ θ'' Hsub HwfΓa Hmono Hfr Hl'' Hokα (ltac:(rewrite HapA; exact Hkx)))
      as (Hok_R & Htr_R).
    pose proof (subst_wf_awl _ _ _ _ _ HwfΓa Hmono Hfr Hsub) as Hwf_R.
    destruct (C3_subst_work_inv _ _ _ _ _ _ Hsub) as (Γ2' & -> & Hsub').
    assert (HR : forall Γ2'', awl_app (subst_typ_in_aworklist Aa X (aworklist_cons_work Γ2'' (work_infabs Aa cdz))) Γ1
      = aworklist_cons_work (awl_app (subst_typ_in_aworklist Aa X Γ2'') Γ1)
          (work_infabs Aa (subst_typ_in_contd Aa X cdz))).
    { intros. cbn [awl_app subst_typ_in_aworklist subst_typ_in_work]. unfold Aa. rewrite (C3_subst_arrow_vars X X1 X2 _ HXX1 HXX2). reflexivity. }
    rewrite HR in Hok_R, Htr_R, Hwf_R. rewrite HR.
    apply a_wl_red__infabs_arr.
    eapply IH.
    + eapply wfp_infabs_arr. exact Hwf_R.
    + exact Hl''.
    + simpl in Hok_R |- *. exact Hok_R.
    + unfold Γa in Htr_R. cbn [tr apply_work] in Htr_R |- *.
      injection Htr_R as E1 E4.
      assert (HaX1 : apply θ'' (typ_var_f X1) = A) by (simpl; rewrite Hk1; reflexivity).
      assert (HaX2 : apply θ'' (typ_var_f X2) = B) by (simpl; rewrite Hk2; reflexivity).
      rewrite E1, E4, HaX1, HaX2.
      rewrite (C3_agree_contd θ'' θ _ _ Hag'' Hwd), H2.
      rewrite Ht''. reflexivity.
Qed.

Lemma C_inf_tapp : forall Γ e B cs,
  d_wf_typ (awl_to_denv Γ) B ->
  PC (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs))) ->
  PC' (aworklist_cons_work Γ (work_infer (exp_tapp e B) cs)).
Proof.
  intros Ω e B cs _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. unfold apply_exp in Hw0.
  injection Hw0 as H1 H2. subst ez.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwe & Hwc) & _).
  destruct Hwe as (Hae & Hnet).
  inversion Hae as [| | | | | ? ? ? HaB Hae1 |].
  assert (HB : apply θ B = B).
  { apply (C3_apply_wf_noetv Γ' θ B Hwf' Hok HaB). intros X HX. specialize (Hnet X HX). simpl in Hnet. fsetdec. }
  apply a_wl_red__inf_tapp.
  eapply IH; [ eapply wfp_inf_tapp; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H2, HB. reflexivity.
Qed.

Lemma C_inftapp_all : forall Γ A B cs,
  d_wf_tenv (awl_to_denv Γ) -> d_wf_typ (awl_to_denv Γ) (typ_all A) -> d_wf_typ (awl_to_denv Γ) B ->
  PC (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B))) ->
  PC' (aworklist_cons_work Γ (work_inftapp (typ_all A) B cs)).
Proof.
  intros Ω A B cs _ _ _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwb & Hwc) & _).
  destruct (inv_all Γ' θ Az Hwf' Hlc Hok Hwa _ H1) as (A0 & -> & e1).
  apply a_wl_red__inftapp_all.
  eapply IH; [ eapply wfp_inftapp_all; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H3, apply_open by exact Hlc. rewrite e1, H2. reflexivity.
Qed.

Lemma C_inftapp_bot : forall Γ B cs,
  d_wf_tenv (awl_to_denv Γ) -> d_wf_typ (awl_to_denv Γ) B ->
  PC (aworklist_cons_work Γ (work_applys cs typ_bot)) ->
  PC' (aworklist_cons_work Γ (work_inftapp typ_bot B cs)).
Proof.
  intros Ω B cs _ _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwb & Hwc) & _).
  pose proof (inv_bot Γ' θ Az Hwf' Hlc Hok Hwa H1) as ->.
  apply a_wl_red__inftapp_bot.
  eapply IH; [ eapply wfp_inftapp_bot; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H3. reflexivity.
Qed.

Lemma C_inftapp_inter1 : forall Γ A1 A2 B cs,
  d_wf_typ (awl_to_denv Γ) A2 ->
  PC (aworklist_cons_work Γ (work_inftapp A1 B cs)) ->
  PC' (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs)).
Proof.
  intros Ω A1 A2 B cs _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwb & Hwc) & _).
  destruct (inv_inter Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as (B1 & B2 & -> & e1 & e2).
  apply a_wl_red__inftapp_inter1.
  eapply IH; [ eapply wfp_inftapp_inter1; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', e1, H2, H3. reflexivity.
Qed.

Lemma C_inftapp_inter2 : forall Γ A1 A2 B cs,
  d_wf_typ (awl_to_denv Γ) A1 ->
  PC (aworklist_cons_work Γ (work_inftapp A2 B cs)) ->
  PC' (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs)).
Proof.
  intros Ω A1 A2 B cs _ IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwb & Hwc) & _).
  destruct (inv_inter Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as (B1 & B2 & -> & e1 & e2).
  apply a_wl_red__inftapp_inter2.
  eapply IH; [ eapply wfp_inftapp_inter2; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', e2, H2, H3. reflexivity.
Qed.

Lemma C_inftapp_union : forall Γ A1 A2 B cs,
  PC (aworklist_cons_work Γ (work_inftapp A1 B (conts_inftappunion A2 B cs))) ->
  PC' (aworklist_cons_work Γ (work_inftapp (typ_union A1 A2) B cs)).
Proof.
  intros Ω A1 A2 B cs IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hwfa, Hok. destruct Hwfa as (Hwf' & (Hwa & Hwb & Hwc) & _).
  destruct (inv_union Γ' θ Az Hwf' Hlc Hok Hwa _ _ H1) as (B1 & B2 & -> & e1 & e2).
  apply a_wl_red__inftapp_union.
  eapply IH; [ eapply wfp_inftapp_union; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', e1, e2, H2, H3. reflexivity.
Qed.

Lemma C_inftappunion : forall Γ C1 A2 B cs,
  PC (aworklist_cons_work Γ (work_inftapp A2 B (conts_unioninftapp C1 cs))) ->
  PC' (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs)).
Proof.
  intros Ω C1 A2 B cs IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3 H4.
  pose proof Hwfa as Hwfa0. simpl in Hok.
  apply a_wl_red__inftappunion.
  eapply IH; [ eapply wfp_inftappunion; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H1, H2, H3, H4. reflexivity.
Qed.

Lemma C_unioninftapp : forall Γ C2 C1 cs,
  PC (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2))) ->
  PC' (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs)).
Proof.
  intros Ω C2 C1 cs IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hok.
  apply a_wl_red__unioninftapp.
  eapply IH; [ eapply wfp_unioninftapp; exact Hwfa0 | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', H1, H2, H3. reflexivity.
Qed.

Lemma C_applys : forall Γ w A cs,
  apply_conts cs A w ->
  PC (aworklist_cons_work Γ w) ->
  PC' (aworklist_cons_work Γ (work_applys cs A)).
Proof.
  intros Ω w A cs Hap IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2.
  pose proof Hwfa as Hwfa0. simpl in Hok.
  destruct (C3_apply_conts _ _ _ Hap θ _ _ H1 H2) as (w0 & Hap0 & Hw0e).
  eapply a_wl_red__applys; [exact Hap0 |].
  eapply IH; [ eapply wfp_applys; [exact Hwfa0 | exact Hap0] | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', Hw0e. reflexivity.
Qed.

Lemma C_applyd : forall Γ w A B cd,
  apply_contd cd A B w ->
  PC (aworklist_cons_work Γ w) ->
  PC' (aworklist_cons_work Γ (work_applyd cd A B)).
Proof.
  intros Ω w A B cd Hap IH Γ θ Hne Hwfa Hlc Hok Htr.
  C3_unpack. C3_destw w1; simpl in Hw0; try discriminate. injection Hw0 as H1 H2 H3.
  pose proof Hwfa as Hwfa0. simpl in Hok.
  destruct (C3_apply_contd _ _ _ _ Hap θ _ _ _ H1 H2 H3) as (w0 & Hap0 & Hw0e).
  eapply a_wl_red__applyd; [exact Hap0 |].
  eapply IH; [ eapply wfp_applyd; [exact Hwfa0 | exact Hap0] | exact Hlc | exact Hok | ].
  simpl. rewrite Htr', Hw0e. reflexivity.
Qed.
(* ================= assembly of the main generalised statements ================= *)
Lemma S_main : forall Γ, a_wl_red Γ -> PS Γ.
Proof.
  induction 1;
  first [
  (eapply S_empty; eauto; fail)
  |
  (eapply S_gc_var; eauto; fail)
  |
  (eapply S_sub_top; eauto; fail)
  |
  (eapply S_sub_bot; eauto; fail)
  |
  (eapply S_sub_unit; eauto; fail)
  |
  (eapply S_sub_tvar; eauto; fail)
  |
  (eapply S_subarrow; eauto; fail)
  |
  (eapply S_sub_alll; eauto; fail)
  |
  (eapply S_sub_all; eauto; fail)
  |
  (eapply S_sub_arrow1; eauto; fail)
  |
  (eapply S_sub_arrow2; eauto; fail)
  |
  (eapply S_sub_etvarmono1; eauto; fail)
  |
  (eapply S_sub_etvarmono2; eauto; fail)
  |
  (eapply S_sub_intersection1; eauto; fail)
  |
  (eapply S_sub_intersection2; eauto; fail)
  |
  (eapply S_sub_intersection3; eauto; fail)
  |
  (eapply S_sub_union1; eauto; fail)
  |
  (eapply S_sub_union2; eauto; fail)
  |
  (eapply S_sub_union3; eauto; fail)
  |
  (eapply S_chk_sub; eauto; fail)
  |
  (eapply S_chk_absarrow; eauto; fail)
  |
  (eapply S_chk_absetvar; eauto; fail)
  |
  (eapply S_chk_abstop; eauto; fail)
  |
  (eapply S_chk_inter; eauto; fail)
  |
  (eapply S_chk_union1; eauto; fail)
  |
  (eapply S_chk_union2; eauto; fail)
  |
  (eapply S_inf_var; eauto; fail)
  |
  (eapply S_inf_anno; eauto; fail)
  |
  (eapply S_inf_tabs; eauto; fail)
  |
  (eapply S_inf_abs_mono; eauto; fail)
  |
  (eapply S_inf_unit; eauto; fail)
  |
  (eapply S_inf_app; eauto; fail)
  |
  (eapply S_infapp; eauto; fail)
  |
  (eapply S_infabs_arr; eauto; fail)
  |
  (eapply S_infabs_bot; eauto; fail)
  |
  (eapply S_infabs_all; eauto; fail)
  |
  (eapply S_infabs_inter1; eauto; fail)
  |
  (eapply S_infabs_inter2; eauto; fail)
  |
  (eapply S_infabs_union; eauto; fail)
  |
  (eapply S_infabsunion; eauto; fail)
  |
  (eapply S_unioninfabs; eauto; fail)
  |
  (eapply S_infabs_etvar; eauto; fail)
  |
  (eapply S_inf_tapp; eauto; fail)
  |
  (eapply S_inftapp_all; eauto; fail)
  |
  (eapply S_inftapp_bot; eauto; fail)
  |
  (eapply S_inftapp_inter1; eauto; fail)
  |
  (eapply S_inftapp_inter2; eauto; fail)
  |
  (eapply S_inftapp_union; eauto; fail)
  |
  (eapply S_inftappunion; eauto; fail)
  |
  (eapply S_unioninftapp; eauto; fail)
  |
  (eapply S_applys; eauto; fail)
  |
  (eapply S_applyd; eauto; fail)
  ].
Qed.

Lemma C_main : forall Ω, d_wl_red Ω -> PC Ω.
Proof.
  induction 1; apply PC'_PC;
  first [
  (eapply C_empty; eauto; fail)
  |
  (eapply C_gc_var; eauto; fail)
  |
  (eapply C_sub_top; eauto; fail)
  |
  (eapply C_sub_bot; eauto; fail)
  |
  (eapply C_sub_unit; eauto; fail)
  |
  (eapply C_sub_tvar; eauto; fail)
  |
  (eapply C_subarrow; eauto; fail)
  |
  (eapply C_sub_alll; eauto; fail)
  |
  (eapply C_sub_all; eauto; fail)
  |
  (eapply C_sub_intersection1; eauto; fail)
  |
  (eapply C_sub_intersection2; eauto; fail)
  |
  (eapply C_sub_intersection3; eauto; fail)
  |
  (eapply C_sub_union1; eauto; fail)
  |
  (eapply C_sub_union2; eauto; fail)
  |
  (eapply C_sub_union3; eauto; fail)
  |
  (eapply C_chk_sub; eauto; fail)
  |
  (eapply C_chk_absarrow; eauto; fail)
  |
  (eapply C_chk_abstop; eauto; fail)
  |
  (eapply C_chk_inter; eauto; fail)
  |
  (eapply C_chk_union1; eauto; fail)
  |
  (eapply C_chk_union2; eauto; fail)
  |
  (eapply C_inf_var; eauto; fail)
  |
  (eapply C_inf_anno; eauto; fail)
  |
  (eapply C_inf_tabs; eauto; fail)
  |
  (eapply C_inf_abs_mono; eauto; fail)
  |
  (eapply C_inf_unit; eauto; fail)
  |
  (eapply C_inf_app; eauto; fail)
  |
  (eapply C_infapp; eauto; fail)
  |
  (eapply C_infabs_arr; eauto; fail)
  |
  (eapply C_infabs_bot; eauto; fail)
  |
  (eapply C_infabs_all; eauto; fail)
  |
  (eapply C_infabs_inter1; eauto; fail)
  |
  (eapply C_infabs_inter2; eauto; fail)
  |
  (eapply C_infabs_union; eauto; fail)
  |
  (eapply C_infabsunion; eauto; fail)
  |
  (eapply C_unioninfabs; eauto; fail)
  |
  (eapply C_inf_tapp; eauto; fail)
  |
  (eapply C_inftapp_all; eauto; fail)
  |
  (eapply C_inftapp_bot; eauto; fail)
  |
  (eapply C_inftapp_inter1; eauto; fail)
  |
  (eapply C_inftapp_inter2; eauto; fail)
  |
  (eapply C_inftapp_union; eauto; fail)
  |
  (eapply C_inftappunion; eauto; fail)
  |
  (eapply C_unioninftapp; eauto; fail)
  |
  (eapply C_applys; eauto; fail)
  |
  (eapply C_applyd; eauto; fail)
  ].
Qed.

Lemma apply_nil_typ : forall A, apply nil A = A.
Proof. induction A; simpl; congruence. Qed.
Lemma apply_nil_exp : forall e, apply_exp nil e = e.
Proof. reflexivity. Qed.

Lemma a_wl_red_to_d_chk : forall e A,
  nil ᵉ⊢ᵃ e -> nil ᵗ⊢ᵃ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  d_wl_red (work_check e A ⫤ᵃ aworklist_empty).
Proof.
  intros e A He HA H.
  assert (Hwf : wf_awl (work_check e A ⫤ᵃ aworklist_empty)).
  { simpl. repeat split; auto. }
  destruct (S_main _ H Hwf) as [θ [_ [_ Hd]]].
  simpl in Hd. rewrite closed_apply_typ in Hd; auto.
Qed.

Lemma a_wl_red_to_d_inf : forall e,
  nil ᵉ⊢ᵃ e ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  d_wl_red (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty).
Proof.
  intros e He H.
  assert (Hwf : wf_awl (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty)).
  { simpl. repeat split; auto. constructor. }
  destruct (S_main _ H Hwf) as [θ [_ [_ Hd]]].
  simpl in Hd. exact Hd.
Qed.

Lemma d_wl_red_to_a_chk : forall e A,
  nil ᵉ⊢ᵈ e -> nil ᵗ⊢ᵈ A ->
  d_wl_red (work_check e A ⫤ᵃ aworklist_empty) ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof.
  intros e A He HA H.
  eapply (C_main _ H) with (θ := nil).
  - simpl. repeat split; auto using d_to_a_wf_exp_nil, d_to_a_wf_typ_nil.
  - intros X T H0. discriminate.
  - exact I.
  - simpl. rewrite apply_nil_typ. reflexivity.
Qed.

Lemma d_wl_red_to_a_inf : forall e,
  nil ᵉ⊢ᵈ e ->
  d_wl_red (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof.
  intros e He H.
  eapply (C_main _ H) with (θ := nil).
  - simpl. repeat split; auto using d_to_a_wf_exp_nil. constructor.
  - intros X T H0. discriminate.
  - exact I.
  - simpl. reflexivity.
Qed.

Theorem a_wl_red_chk_soundness: forall e A,
  nil ᵉ⊢ᵃ e ->
  nil ᵗ⊢ᵃ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  nil ⊢ e ⇐ A.
Proof. intros. apply d_wl_red_sound_chk. apply a_wl_red_to_d_chk; auto. Qed.

Theorem a_wl_red_inf_soundness: forall e,
  nil ᵉ⊢ᵃ e ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅ ->
  exists A, nil ⊢ e ⇒ A.
Proof. intros. apply d_wl_red_sound_inf. apply a_wl_red_to_d_inf; auto. Qed.

Theorem a_wl_red_chk_completeness : forall e A,
  nil ᵉ⊢ᵈ e ->
  nil ᵗ⊢ᵈ A ->
  nil ⊢ e ⇐ A ->
  (work_check e A ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof. intros. apply d_wl_red_to_a_chk; auto. apply d_wl_red_complete_chk; auto. Qed.

Theorem a_wl_red_inf_completeness : forall e A,
  nil ᵉ⊢ᵈ e ->
  nil ⊢ e ⇒ A ->
  (work_infer e (conts_sub typ_top) ⫤ᵃ aworklist_empty) ⟶ᵃʷ⁎⋅.
Proof. intros. apply d_wl_red_to_a_inf; auto. eapply d_wl_red_complete_inf; eauto. Qed.
