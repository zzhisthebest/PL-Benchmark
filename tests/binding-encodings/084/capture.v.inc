(* X is solved with Y beneath a type abstraction also spelled Y.  The term
   variable X stays a term variable, and the newly inserted type Y stays free. *)
Example solve_under_same_spelling X Y : X <> Y ->
  read_exp nil (N.subst_typ_in_exp (N.typ_var_f Y) X
    (N.exp_tabs Y (N.exp_anno (N.exp_var_f X)
      (N.typ_arrow (N.typ_var_f X) (N.typ_var_f Y))))) =
  O.subst_typ_in_exp (O.typ_var_f Y) X
    (O.exp_tabs (O.exp_anno (O.exp_var_f X)
      (O.typ_arrow (O.typ_var_f X) (O.typ_var_b 0)))).
Proof.
  intro Ne. cbn [N.subst_typ_in_exp N.walk_exp N.walk_typ N.names_exp N.names_typ].
  match goal with |- context [atom_fresh ?s] => destruct (atom_fresh s) as [b F] end.
  cbn [proj1_sig O.subst_typ_in_exp O.subst_typ_in_typ read_exp read_typ].
  assert (b <> X) by (intro; subst; fsetdec).
  assert (b <> Y) by (intro; subst; fsetdec).
  match goal with |- _ = ?rhs => change (O.exp_tabs (O.exp_anno (O.exp_var_f X) (O.typ_arrow
    (read_typ (b::nil) (if eq_var (next_map Y b (fun z=>z) X) X then N.typ_var_f Y else N.typ_var_f (next_map Y b (fun z=>z) X)))
    (read_typ (b::nil) (if eq_var (next_map Y b (fun z=>z) Y) X then N.typ_var_f Y else N.typ_var_f (next_map Y b (fun z=>z) Y))))) = rhs) end.
  rewrite next_same, next_other by (first [solve [unfold usable; auto] | congruence]).
  destruct (eq_var b X), (eq_var X X); try congruence.
  cbn [read_typ read_name whereis]; unfold read_name; cbn [whereis];
    repeat match goal with |- context [if ?d then _ else _] => destruct d end; try congruence.
  all: cbn; unfold read_name; rewrite absent by (cbn; intuition congruence); reflexivity.
Qed.
Print Assumptions solve_under_same_spelling.
