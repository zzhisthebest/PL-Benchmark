Scheme indNS := Induction for N.conts Sort Prop with indND := Induction for N.contd Sort Prop.
Combined Scheme bothN from indNS,indND.
Lemma spell_typ : forall (e:N.typ) xs ys a rho d, usable rho -> charts xs ys a (N.names_typ e) rho ->
 N.walk_typ a rho ys d N.keep_type N.keep_term e = write_typ ys a (read_typ xs e).
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: try solve [symmetry; apply at_root_slot; eapply H0].
  all: try solve [unfold N.keep_type; match goal with |- N.typ_var_f (?rho ?x) = _ => apply chart_variable with (support:=singleton x); [assumption|fsetdec] end].
  all: f_equal; first [apply IHe | apply IHe1 | apply IHe2].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_typ : forall (e:N.typ) s, support_typ (read_typ s e) [<=] N.names_typ e.
Proof.
  induction e; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  fsetdec.
Qed.
Lemma spell_exp : forall (e:N.exp) xs ys a rho d, usable rho -> charts xs ys a (N.names_exp e) rho ->
 N.walk_exp a rho ys d N.keep_type N.keep_term e = write_exp ys a (read_exp xs e).
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall _ _ _ _ _, _ -> _ -> _ = ?f _ _ (?g _ ?e) |- _ = ?f _ _ (?g _ ?e) => apply I end | apply spell_typ].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_exp : forall (e:N.exp) s, support_exp (read_exp s e) [<=] N.names_exp e.
Proof.
  induction e; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  repeat multimatch goal with |- context [support_typ (read_typ ?s ?e)] =>
    lazymatch goal with _:support_typ (read_typ s e) [<=] _ |- _ => fail | _ => pose proof (sup_typ e s) end end;
  fsetdec.
Qed.
Lemma spell_both : (forall (e:N.conts) xs ys a rho d, usable rho -> charts xs ys a (N.names_conts e) rho ->
 N.walk_conts a rho ys d N.keep_type N.keep_term e = write_conts ys a (read_conts xs e)) /\ (forall (e:N.contd) xs ys a rho d, usable rho -> charts xs ys a (N.names_contd e) rho ->
 N.walk_contd a rho ys d N.keep_type N.keep_term e = write_contd ys a (read_contd xs e)).
Proof.
  apply bothN; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall _ _ _ _ _, _ -> _ -> _ = ?f _ _ (?g _ ?e) |- _ = ?f _ _ (?g _ ?e) => apply I end | apply spell_typ | apply spell_exp].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_both : (forall (e:N.conts) s, support_conts (read_conts s e) [<=] N.names_conts e) /\ (forall (e:N.contd) s, support_contd (read_contd s e) [<=] N.names_contd e).
Proof.
  apply bothN; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  repeat multimatch goal with |- context [support_typ (read_typ ?s ?e)] =>
    lazymatch goal with _:support_typ (read_typ s e) [<=] _ |- _ => fail | _ => pose proof (sup_typ e s) end end;
  repeat multimatch goal with |- context [support_exp (read_exp ?s ?e)] =>
    lazymatch goal with _:support_exp (read_exp s e) [<=] _ |- _ => fail | _ => pose proof (sup_exp e s) end end;
  fsetdec.
Qed.
Definition spell_conts := proj1 spell_both.
Definition sup_conts := proj1 sup_both.
Definition spell_contd := proj2 spell_both.
Definition sup_contd := proj2 sup_both.
Lemma spell_dbind : forall (e:N.dbind) xs ys a rho d, usable rho -> charts xs ys a (N.names_dbind e) rho ->
 N.walk_dbind a rho ys d N.keep_type N.keep_term e = write_dbind ys a (read_dbind xs e).
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall _ _ _ _ _, _ -> _ -> _ = ?f _ _ (?g _ ?e) |- _ = ?f _ _ (?g _ ?e) => apply I end | apply spell_typ | apply spell_exp | apply spell_conts | apply spell_contd].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_dbind : forall (e:N.dbind) s, support_dbind (read_dbind s e) [<=] N.names_dbind e.
Proof.
  induction e; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  repeat multimatch goal with |- context [support_typ (read_typ ?s ?e)] =>
    lazymatch goal with _:support_typ (read_typ s e) [<=] _ |- _ => fail | _ => pose proof (sup_typ e s) end end;
  repeat multimatch goal with |- context [support_exp (read_exp ?s ?e)] =>
    lazymatch goal with _:support_exp (read_exp s e) [<=] _ |- _ => fail | _ => pose proof (sup_exp e s) end end;
  repeat multimatch goal with |- context [support_conts (read_conts ?s ?e)] =>
    lazymatch goal with _:support_conts (read_conts s e) [<=] _ |- _ => fail | _ => pose proof (sup_conts e s) end end;
  repeat multimatch goal with |- context [support_contd (read_contd ?s ?e)] =>
    lazymatch goal with _:support_contd (read_contd s e) [<=] _ |- _ => fail | _ => pose proof (sup_contd e s) end end;
  fsetdec.
Qed.
Lemma spell_abind : forall (e:N.abind) xs ys a rho d, usable rho -> charts xs ys a (N.names_abind e) rho ->
 N.walk_abind a rho ys d N.keep_type N.keep_term e = write_abind ys a (read_abind xs e).
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall _ _ _ _ _, _ -> _ -> _ = ?f _ _ (?g _ ?e) |- _ = ?f _ _ (?g _ ?e) => apply I end | apply spell_typ | apply spell_exp | apply spell_conts | apply spell_contd | apply spell_dbind].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_abind : forall (e:N.abind) s, support_abind (read_abind s e) [<=] N.names_abind e.
Proof.
  induction e; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  repeat multimatch goal with |- context [support_typ (read_typ ?s ?e)] =>
    lazymatch goal with _:support_typ (read_typ s e) [<=] _ |- _ => fail | _ => pose proof (sup_typ e s) end end;
  repeat multimatch goal with |- context [support_exp (read_exp ?s ?e)] =>
    lazymatch goal with _:support_exp (read_exp s e) [<=] _ |- _ => fail | _ => pose proof (sup_exp e s) end end;
  repeat multimatch goal with |- context [support_conts (read_conts ?s ?e)] =>
    lazymatch goal with _:support_conts (read_conts s e) [<=] _ |- _ => fail | _ => pose proof (sup_conts e s) end end;
  repeat multimatch goal with |- context [support_contd (read_contd ?s ?e)] =>
    lazymatch goal with _:support_contd (read_contd s e) [<=] _ |- _ => fail | _ => pose proof (sup_contd e s) end end;
  repeat multimatch goal with |- context [support_dbind (read_dbind ?s ?e)] =>
    lazymatch goal with _:support_dbind (read_dbind s e) [<=] _ |- _ => fail | _ => pose proof (sup_dbind e s) end end;
  fsetdec.
Qed.
Lemma spell_work : forall (e:N.work) xs ys a rho d, usable rho -> charts xs ys a (N.names_work e) rho ->
 N.walk_work a rho ys d N.keep_type N.keep_term e = write_work ys a (read_work xs e).
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall _ _ _ _ _, _ -> _ -> _ = ?f _ _ (?g _ ?e) |- _ = ?f _ _ (?g _ ?e) => apply I end | apply spell_typ | apply spell_exp | apply spell_conts | apply spell_contd | apply spell_dbind | apply spell_abind].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_work : forall (e:N.work) s, support_work (read_work s e) [<=] N.names_work e.
Proof.
  induction e; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  repeat multimatch goal with |- context [support_typ (read_typ ?s ?e)] =>
    lazymatch goal with _:support_typ (read_typ s e) [<=] _ |- _ => fail | _ => pose proof (sup_typ e s) end end;
  repeat multimatch goal with |- context [support_exp (read_exp ?s ?e)] =>
    lazymatch goal with _:support_exp (read_exp s e) [<=] _ |- _ => fail | _ => pose proof (sup_exp e s) end end;
  repeat multimatch goal with |- context [support_conts (read_conts ?s ?e)] =>
    lazymatch goal with _:support_conts (read_conts s e) [<=] _ |- _ => fail | _ => pose proof (sup_conts e s) end end;
  repeat multimatch goal with |- context [support_contd (read_contd ?s ?e)] =>
    lazymatch goal with _:support_contd (read_contd s e) [<=] _ |- _ => fail | _ => pose proof (sup_contd e s) end end;
  repeat multimatch goal with |- context [support_dbind (read_dbind ?s ?e)] =>
    lazymatch goal with _:support_dbind (read_dbind s e) [<=] _ |- _ => fail | _ => pose proof (sup_dbind e s) end end;
  repeat multimatch goal with |- context [support_abind (read_abind ?s ?e)] =>
    lazymatch goal with _:support_abind (read_abind s e) [<=] _ |- _ => fail | _ => pose proof (sup_abind e s) end end;
  fsetdec.
Qed.
Lemma spell_aworklist : forall (e:N.aworklist) xs ys a rho d, usable rho -> charts xs ys a (N.names_aworklist e) rho ->
 N.walk_aworklist a rho ys d N.keep_type N.keep_term e = write_aworklist ys a (read_aworklist xs e).
Proof.
  induction e; intros; cbn in *; try reflexivity.
  all: f_equal; first [match goal with I:forall _ _ _ _ _, _ -> _ -> _ = ?f _ _ (?g _ ?e) |- _ = ?f _ _ (?g _ ?e) => apply I end | apply spell_typ | apply spell_exp | apply spell_conts | apply spell_contd | apply spell_dbind | apply spell_abind | apply spell_work].
  all: try assumption; try solve [apply next_usable; assumption].
  all: try (apply chart_binder; [assumption|]).
  all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma sup_aworklist : forall (e:N.aworklist) s, support_aworklist (read_aworklist s e) [<=] N.names_aworklist e.
Proof.
  induction e; intros; cbn in *;
  try (unfold read_name; destruct (whereis _ _); cbn);
  repeat match goal with I:forall s:list atom, ?f (?g s ?e) [<=] _ |- context [?f (?g ?s ?e)] => specialize (I s) end;
  repeat multimatch goal with |- context [support_typ (read_typ ?s ?e)] =>
    lazymatch goal with _:support_typ (read_typ s e) [<=] _ |- _ => fail | _ => pose proof (sup_typ e s) end end;
  repeat multimatch goal with |- context [support_exp (read_exp ?s ?e)] =>
    lazymatch goal with _:support_exp (read_exp s e) [<=] _ |- _ => fail | _ => pose proof (sup_exp e s) end end;
  repeat multimatch goal with |- context [support_conts (read_conts ?s ?e)] =>
    lazymatch goal with _:support_conts (read_conts s e) [<=] _ |- _ => fail | _ => pose proof (sup_conts e s) end end;
  repeat multimatch goal with |- context [support_contd (read_contd ?s ?e)] =>
    lazymatch goal with _:support_contd (read_contd s e) [<=] _ |- _ => fail | _ => pose proof (sup_contd e s) end end;
  repeat multimatch goal with |- context [support_dbind (read_dbind ?s ?e)] =>
    lazymatch goal with _:support_dbind (read_dbind s e) [<=] _ |- _ => fail | _ => pose proof (sup_dbind e s) end end;
  repeat multimatch goal with |- context [support_abind (read_abind ?s ?e)] =>
    lazymatch goal with _:support_abind (read_abind s e) [<=] _ |- _ => fail | _ => pose proof (sup_abind e s) end end;
  repeat multimatch goal with |- context [support_work (read_work ?s ?e)] =>
    lazymatch goal with _:support_work (read_work s e) [<=] _ |- _ => fail | _ => pose proof (sup_work e s) end end;
  fsetdec.
Qed.
Lemma alpha_typ_exact (p q:N.typ) : N.alpha_typ p q <-> read_typ nil p=read_typ nil q.
Proof.
 unfold N.alpha_typ; set (a:=union (N.names_typ p) (N.names_typ q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_typ e [<=] a -> charts nil nil a (N.names_typ e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_typ p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_typ q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_typ p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_typ q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_typ e [<=] a ->
   read_typ nil (write_typ nil a (read_typ nil e))=read_typ nil e).
 { intros e Inc; apply (round_typ); split; [constructor|].
   split; [contradiction|]. pose proof (sup_typ e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_typ nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_exp_exact (p q:N.exp) : N.alpha_exp p q <-> read_exp nil p=read_exp nil q.
Proof.
 unfold N.alpha_exp; set (a:=union (N.names_exp p) (N.names_exp q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_exp e [<=] a -> charts nil nil a (N.names_exp e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_exp p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_exp q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_exp p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_exp q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_exp e [<=] a ->
   read_exp nil (write_exp nil a (read_exp nil e))=read_exp nil e).
 { intros e Inc; apply (round_exp); split; [constructor|].
   split; [contradiction|]. pose proof (sup_exp e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_exp nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_conts_exact (p q:N.conts) : N.alpha_conts p q <-> read_conts nil p=read_conts nil q.
Proof.
 unfold N.alpha_conts; set (a:=union (N.names_conts p) (N.names_conts q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_conts e [<=] a -> charts nil nil a (N.names_conts e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_conts p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_conts q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_conts p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_conts q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_conts e [<=] a ->
   read_conts nil (write_conts nil a (read_conts nil e))=read_conts nil e).
 { intros e Inc; apply (round_single); split; [constructor|].
   split; [contradiction|]. pose proof (sup_conts e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_conts nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_contd_exact (p q:N.contd) : N.alpha_contd p q <-> read_contd nil p=read_contd nil q.
Proof.
 unfold N.alpha_contd; set (a:=union (N.names_contd p) (N.names_contd q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_contd e [<=] a -> charts nil nil a (N.names_contd e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_contd p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_contd q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_contd p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_contd q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_contd e [<=] a ->
   read_contd nil (write_contd nil a (read_contd nil e))=read_contd nil e).
 { intros e Inc; apply (round_double); split; [constructor|].
   split; [contradiction|]. pose proof (sup_contd e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_contd nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_dbind_exact (p q:N.dbind) : N.alpha_dbind p q <-> read_dbind nil p=read_dbind nil q.
Proof.
 unfold N.alpha_dbind; set (a:=union (N.names_dbind p) (N.names_dbind q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_dbind e [<=] a -> charts nil nil a (N.names_dbind e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_dbind p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_dbind q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_dbind p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_dbind q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_dbind e [<=] a ->
   read_dbind nil (write_dbind nil a (read_dbind nil e))=read_dbind nil e).
 { intros e Inc; apply (round_dbind); split; [constructor|].
   split; [contradiction|]. pose proof (sup_dbind e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_dbind nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_abind_exact (p q:N.abind) : N.alpha_abind p q <-> read_abind nil p=read_abind nil q.
Proof.
 unfold N.alpha_abind; set (a:=union (N.names_abind p) (N.names_abind q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_abind e [<=] a -> charts nil nil a (N.names_abind e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_abind p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_abind q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_abind p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_abind q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_abind e [<=] a ->
   read_abind nil (write_abind nil a (read_abind nil e))=read_abind nil e).
 { intros e Inc; apply (round_abind); split; [constructor|].
   split; [contradiction|]. pose proof (sup_abind e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_abind nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_work_exact (p q:N.work) : N.alpha_work p q <-> read_work nil p=read_work nil q.
Proof.
 unfold N.alpha_work; set (a:=union (N.names_work p) (N.names_work q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_work e [<=] a -> charts nil nil a (N.names_work e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_work p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_work q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_work p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_work q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_work e [<=] a ->
   read_work nil (write_work nil a (read_work nil e))=read_work nil e).
 { intros e Inc; apply (round_work); split; [constructor|].
   split; [contradiction|]. pose proof (sup_work e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_work nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_aworklist_exact (p q:N.aworklist) : N.alpha_aworklist p q <-> read_aworklist nil p=read_aworklist nil q.
Proof.
 unfold N.alpha_aworklist; set (a:=union (N.names_aworklist p) (N.names_aworklist q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, N.names_aworklist e [<=] a -> charts nil nil a (N.names_aworklist e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:N.names_aworklist p [<=] a) by (unfold a; fsetdec).
 assert (R:N.names_aworklist q [<=] a) by (unfold a; fsetdec).
 rewrite (spell_aworklist p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (spell_aworklist q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, N.names_aworklist e [<=] a ->
   read_aworklist nil (write_aworklist nil a (read_aworklist nil e))=read_aworklist nil e).
 { intros e Inc; apply (round_aworklist); split; [constructor|].
   split; [contradiction|]. pose proof (sup_aworklist e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_aworklist nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Print Assumptions alpha_aworklist_exact.
