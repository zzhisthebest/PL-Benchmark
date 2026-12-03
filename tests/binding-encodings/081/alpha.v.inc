Lemma same_spelling :
(forall (e:B.tm) xs ys a rho d, usable rho -> charts xs ys a (B.names_tm e) rho ->
 B.walk_tm a rho ys d B.untouched_tm B.untouched_co e =
 write_tm ys a (read_tm xs e)) /\
(forall (e:B.brs) xs ys a rho d, usable rho -> charts xs ys a (B.names_brs e) rho ->
 B.walk_brs a rho ys d B.untouched_tm B.untouched_co e =
 write_brs ys a (read_brs xs e)) /\
(forall (e:B.co) xs ys a rho d, usable rho -> charts xs ys a (B.names_co e) rho ->
 B.walk_co a rho ys d B.untouched_tm B.untouched_co e =
 write_co ys a (read_co xs e)) /\
(forall (e:B.constraint) xs ys a rho d, usable rho -> charts xs ys a (B.names_constraint e) rho ->
 B.walk_constraint a rho ys d B.untouched_tm B.untouched_co e =
 write_constraint ys a (read_constraint xs e)).
Proof.
 apply allN; intros; cbn in *; try match goal with r:B.relflag |- _=>destruct r end; try reflexivity.
 all: try solve [symmetry; apply at_root_slot; eapply H0].
 all: try solve [apply chart_variable with (support:=singleton x); [assumption|fsetdec]].
 all: f_equal; match goal with
 | IH: forall _ _ _ _ _, _ -> _ -> _ = write_tm _ _ (read_tm _ ?e)
   |- _ = write_tm _ _ (read_tm _ ?e) => apply IH
 | IH: forall _ _ _ _ _, _ -> _ -> _ = write_co _ _ (read_co _ ?e)
   |- _ = write_co _ _ (read_co _ ?e) => apply IH
 | IH: forall _ _ _ _ _, _ -> _ -> _ = write_brs _ _ (read_brs _ ?e)
   |- _ = write_brs _ _ (read_brs _ ?e) => apply IH
 | IH: forall _ _ _ _ _, _ -> _ -> _ = write_constraint _ _ (read_constraint _ ?e)
   |- _ = write_constraint _ _ (read_constraint _ ?e) => apply IH
 end.
 all: try assumption; try solve [apply next_usable; assumption].
 all: try (apply chart_binder; [assumption|]).
 all: match goal with C:charts _ _ _ _ _ |- _ => eapply charts_sub; [|exact C]; fsetdec end.
Qed.
Lemma original_support :
 (forall e xs, O.fv_tm_tm_tm (read_tm xs e) [<=] B.names_tm e) /\
 (forall e xs, O.fv_tm_tm_brs (read_brs xs e) [<=] B.names_brs e) /\
 (forall e xs, O.fv_tm_tm_co (read_co xs e) [<=] B.names_co e) /\
 (forall e xs, O.fv_tm_tm_constraint (read_constraint xs e) [<=] B.names_constraint e).
Proof. apply allN; intros; cbn in *;
 try (unfold read_name; destruct (whereis _ _); cbn);
 repeat match goal with
 | IH:forall s:list atom, O.fv_tm_tm_tm (read_tm s ?e) [<=] _ |- context [O.fv_tm_tm_tm (read_tm ?s ?e)] => specialize (IH s)
 | IH:forall s:list atom, O.fv_tm_tm_co (read_co s ?e) [<=] _ |- context [O.fv_tm_tm_co (read_co ?s ?e)] => specialize (IH s)
 | IH:forall s:list atom, O.fv_tm_tm_constraint (read_constraint s ?e) [<=] _ |- context [O.fv_tm_tm_constraint (read_constraint ?s ?e)] => specialize (IH s)
 | IH:forall s:list atom, O.fv_tm_tm_brs (read_brs s ?e) [<=] _ |- context [O.fv_tm_tm_brs (read_brs ?s ?e)] => specialize (IH s)
 end; fsetdec.
Qed.
Lemma alpha_tm_exact (p q:B.tm) : B.alpha_tm p q <-> read_tm nil p=read_tm nil q.
Proof.
 unfold B.alpha_tm; set (a:=union (B.names_tm p) (B.names_tm q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, B.names_tm e [<=] a -> charts nil nil a (B.names_tm e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:B.names_tm p [<=] a) by (unfold a; fsetdec).
 assert (R:B.names_tm q [<=] a) by (unfold a; fsetdec).
 rewrite (proj1 same_spelling p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite (proj1 same_spelling q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, B.names_tm e [<=] a ->
   read_tm nil (write_tm nil a (read_tm nil e))=read_tm nil e).
 { intros e Inc; apply (proj1 roundtrip_all); split; [constructor|].
   split; [contradiction|]. pose proof (proj1 original_support e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_tm nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_brs_exact (p q:B.brs) : B.alpha_brs p q <-> read_brs nil p=read_brs nil q.
Proof.
 unfold B.alpha_brs; set (a:=union (B.names_brs p) (B.names_brs q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, B.names_brs e [<=] a -> charts nil nil a (B.names_brs e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:B.names_brs p [<=] a) by (unfold a; fsetdec).
 assert (R:B.names_brs q [<=] a) by (unfold a; fsetdec).
 rewrite ((fun H=>proj1 (proj2 H)) same_spelling p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite ((fun H=>proj1 (proj2 H)) same_spelling q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, B.names_brs e [<=] a ->
   read_brs nil (write_brs nil a (read_brs nil e))=read_brs nil e).
 { intros e Inc; apply ((fun H=>proj1 (proj2 H)) roundtrip_all); split; [constructor|].
   split; [contradiction|]. pose proof ((fun H=>proj1 (proj2 H)) original_support e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_brs nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_co_exact (p q:B.co) : B.alpha_co p q <-> read_co nil p=read_co nil q.
Proof.
 unfold B.alpha_co; set (a:=union (B.names_co p) (B.names_co q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, B.names_co e [<=] a -> charts nil nil a (B.names_co e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:B.names_co p [<=] a) by (unfold a; fsetdec).
 assert (R:B.names_co q [<=] a) by (unfold a; fsetdec).
 rewrite ((fun H=>proj1 (proj2 (proj2 H))) same_spelling p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite ((fun H=>proj1 (proj2 (proj2 H))) same_spelling q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, B.names_co e [<=] a ->
   read_co nil (write_co nil a (read_co nil e))=read_co nil e).
 { intros e Inc; apply ((fun H=>proj1 (proj2 (proj2 H))) roundtrip_all); split; [constructor|].
   split; [contradiction|]. pose proof ((fun H=>proj1 (proj2 (proj2 H))) original_support e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_co nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Lemma alpha_constraint_exact (p q:B.constraint) : B.alpha_constraint p q <-> read_constraint nil p=read_constraint nil q.
Proof.
 unfold B.alpha_constraint; set (a:=union (B.names_constraint p) (B.names_constraint q)).
 assert (Id:usable (fun z=>z)) by (unfold usable; auto).
 assert (C:forall e, B.names_constraint e [<=] a -> charts nil nil a (B.names_constraint e) (fun z=>z)).
 { intros e Inc; split; [reflexivity|intros z M; split; [reflexivity|apply Inc; assumption]]. }
 assert (L:B.names_constraint p [<=] a) by (unfold a; fsetdec).
 assert (R:B.names_constraint q [<=] a) by (unfold a; fsetdec).
 rewrite ((fun H=>proj2 (proj2 (proj2 H))) same_spelling p nil nil a (fun z=>z) 0 Id (C p L)).
 rewrite ((fun H=>proj2 (proj2 (proj2 H))) same_spelling q nil nil a (fun z=>z) 0 Id (C q R)).
 assert (Inv:forall e, B.names_constraint e [<=] a ->
   read_constraint nil (write_constraint nil a (read_constraint nil e))=read_constraint nil e).
 { intros e Inc; apply ((fun H=>proj2 (proj2 (proj2 H))) roundtrip_all); split; [constructor|].
   split; [contradiction|]. pose proof ((fun H=>proj2 (proj2 (proj2 H))) original_support e nil) as K; fsetdec. }
 split; [intro E; apply (f_equal (read_constraint nil)) in E; rewrite (Inv p L),(Inv q R) in E; exact E |
 intro E; rewrite E; reflexivity].
Qed.
Definition read_sort (s:N.sort) := match s with
 | N.Tm t=>O.Tm (read_tm nil t)
 | N.Co p=>O.Co (read_constraint nil p) end.
Definition read_context (g:N.context) : O.context :=
 List.map (fun i=> (fst i,read_sort (snd i))) g.
Lemma alpha_sort_exact s t : N.alpha_sort s t <-> read_sort s=read_sort t.
Proof. destruct s,t; cbn; try solve [split; [contradiction|discriminate]].
 - rewrite alpha_tm_exact; split; congruence.
 - rewrite alpha_constraint_exact; split; congruence.
Qed.
Lemma alpha_context_exact g h : N.alpha_context g h <-> read_context g=read_context h.
Proof.
 revert h; induction g as [|[x t] g IH]; intros [|[y u] h]; cbn; split; intro H;
 try solve [inversion H | constructor].
 - inversion H; subst. destruct H3 as [E K]. cbn in E,K; subst.
   apply alpha_sort_exact in K. change ((y,read_sort t)::read_context g=(y,read_sort u)::read_context h).
   rewrite K, (proj1 (IH _) H5); reflexivity.
 - change ((x,read_sort t)::read_context g=(y,read_sort u)::read_context h) in H.
   injection H as E K T. constructor; [split; [exact E|apply alpha_sort_exact; exact K]|apply IH; exact T].
Qed.

(* A coercion argument has an open term slot. Under a term binder the original
   opening captures that slot, but must never capture a genuinely free atom. *)
Example raw_coercion_open_under_lambda x :
 read_tm nil (B.open_tm_wrt_co (B.a_UAbs B.Rel x (B.a_Conv B.a_Star (B.g_Var_b 0)))
                (B.g_Refl (B.a_Dangling 0))) =
 O.open_tm_wrt_co (O.a_UAbs O.Rel (O.a_Conv O.a_Star (O.g_Var_b 0))) (O.g_Refl (O.a_Var_b 0)).
Proof.
 unfold B.open_tm_wrt_co; cbn; unfold read_name; cbn;
 destruct (Atom.eq_dec _ _); [reflexivity|congruence].
Qed.
