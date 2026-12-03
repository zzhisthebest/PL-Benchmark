(* Compiled only by check_hoas.py, which supplies the official definitions. *)

Lemma applyE_agrees (raw:R.expr) arg :
  applyE (asBodyE raw) arg =
  R.subBV arg raw.
Proof. apply R.map_one_E. Qed.
Lemma openE_agrees (raw:R.expr) x :
  applyE (asBodyE raw) (FV x) =
  R.open_at 0 x raw.
Proof. rewrite applyE_agrees; unfold R.subBV; repeat rewrite R.open_E; reflexivity. Qed.
Lemma all_E_bodies (raw:R.expr) :
  exists b, inspectE b = raw /\ bindE (runE b) = b.
Proof. exists (asBodyE raw); split; [apply inspect_asBodyE|apply bind_runE]. Qed.
Print Assumptions openE_agrees.
Print Assumptions all_E_bodies.

Lemma applyP_agrees (raw:R.preds) arg :
  applyP (asBodyP raw) arg =
  R.psubBV arg raw.
Proof. apply R.map_one_P. Qed.
Lemma openP_agrees (raw:R.preds) x :
  applyP (asBodyP raw) (FV x) =
  R.openP_at 0 x raw.
Proof. rewrite applyP_agrees; unfold R.psubBV; repeat rewrite R.open_P; reflexivity. Qed.
Lemma all_P_bodies (raw:R.preds) :
  exists b, inspectP b = raw /\ bindP (runP b) = b.
Proof. exists (asBodyP raw); split; [apply inspect_asBodyP|apply bind_runP]. Qed.
Print Assumptions openP_agrees.
Print Assumptions all_P_bodies.

Lemma applyT_agrees (raw:R.type) arg :
  applyT (asBodyT raw) arg =
  R.tsubBV arg raw.
Proof. apply R.map_one_T. Qed.
Lemma openT_agrees (raw:R.type) x :
  applyT (asBodyT raw) (FV x) =
  R.openT_at 0 x raw.
Proof. rewrite applyT_agrees; unfold R.tsubBV; repeat rewrite R.open_T; reflexivity. Qed.
Lemma all_T_bodies (raw:R.type) :
  exists b, inspectT b = raw /\ bindT (runT b) = b.
Proof. exists (asBodyT raw); split; [apply inspect_asBodyT|apply bind_runT]. Qed.
Print Assumptions openT_agrees.
Print Assumptions all_T_bodies.

Lemma applyE2_agrees (raw:R.expr) arg receiver :
  applyE2 (asBodyE2 raw) arg receiver =
  R.subBV_at 1 receiver (R.subBV arg raw).
Proof. apply R.map_two_E. Qed.
Lemma openE2_agrees (raw:R.expr) x y :
  applyE2 (asBodyE2 raw) (FV x) (FV y) =
  R.open_at 1 y (R.open_at 0 x raw).
Proof. rewrite applyE2_agrees; unfold R.subBV; repeat rewrite R.open_E; reflexivity. Qed.
Lemma all_E2_bodies (raw:R.expr) :
  exists b, inspectE2 b = raw /\ bindE2 (runE2 b) = b.
Proof. exists (asBodyE2 raw); split; [apply inspect_asBodyE2|apply bind_runE2]. Qed.
Print Assumptions openE2_agrees.
Print Assumptions all_E2_bodies.

Lemma applyT2_agrees (raw:R.type) arg receiver :
  applyT2 (asBodyT2 raw) arg receiver =
  R.tsubBV_at 1 receiver (R.tsubBV arg raw).
Proof. apply R.map_two_T. Qed.
Lemma openT2_agrees (raw:R.type) x y :
  applyT2 (asBodyT2 raw) (FV x) (FV y) =
  R.openT_at 1 y (R.openT_at 0 x raw).
Proof. rewrite applyT2_agrees; unfold R.tsubBV; repeat rewrite R.open_T; reflexivity. Qed.
Lemma all_T2_bodies (raw:R.type) :
  exists b, inspectT2 b = raw /\ bindT2 (runT2 b) = b.
Proof. exists (asBodyT2 raw); split; [apply inspect_asBodyT2|apply bind_runT2]. Qed.
Print Assumptions openT2_agrees.
Print Assumptions all_T2_bodies.

Lemma primitive_bool b : tybc b = Original.tybc b.
Proof. reflexivity. Qed.
Lemma primitive_int n : tyic n = Original.tyic n.
Proof. reflexivity. Qed.
Lemma primitive_unop c :
  intype c = Original.intype c /\ inspectT (ty' c) = Original.ty' c.
Proof. destruct c; split; reflexivity. Qed.
Lemma primitive_binop c :
  fst (intype2 c) = fst (Original.intype2 c) /\
  inspectT (snd (intype2 c)) = snd (Original.intype2 c) /\
  inspectT2 (ty'2 c) = Original.ty'2 c.
Proof. destruct c; repeat split; reflexivity. Qed.
Lemma superclass_field f :
  inspectE (bindE (fun _ receiver => ExpFieldAccess receiver f)) =
  R.ExpFieldAccess (R.BV 0) f.
Proof. reflexivity. Qed.
Lemma superclass_argument x :
  inspectE (bindE (fun env _ => env x)) = R.FV x.
Proof. change (R.mapE R.keepB (R.decF 1) 0 (R.freeProbe 1 x) = R.keepF 0 x).
  apply R.probe_free.
Qed.
Print Assumptions primitive_bool.
Print Assumptions primitive_int.
Print Assumptions primitive_unop.
Print Assumptions primitive_binop.
Print Assumptions superclass_field.
Print Assumptions superclass_argument.

