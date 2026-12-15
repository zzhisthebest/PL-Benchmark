From Stdlib Require Import Arith Bool Lia.
From Triage Require Import types subtypes.
Fail Check Syntax.Q.
Example replace_inside_quantifier x u f : Body f ->
  exists g, Body g /\ replace x u (All f) = All g /\
    g Leaf = replace x u (f Leaf).
Proof.
  intro B. destruct (replace_all x u f B) as [g [G [E H]]].
  exists g. split; [exact G|]. split; [exact E|].
  specialize (H Leaf). rewrite (replace_node x u Leaf), view_leaf in H. exact H.
Qed.
Print Assumptions replace_inside_quantifier.
Example nested_fork_body f : Body f ->
  Body (fun a => All (fun b => Funty a (Funty b (f (Fork a b))))).
Proof.
  intro F. apply body2_all, body2_fun; [apply body2_first|].
  apply body2_fun; [apply body2_second|].
  apply body2_apply; [exact F|].
  apply body2_fork; [apply body2_first|apply body2_second].
Qed.
Print Assumptions nested_fork_body.
Example capture :
 subtype (All (fun a=>All (fun _=>a))) (All (fun _=>Var 7)).
Proof. exact (sub_inst (fun a=>All (fun _=>a)) (Var 7) (body_const_binder _ body_id)). Qed.
Example still_free : free 7 (All (fun _=>Var 7)) = true.
Proof.
 rewrite positive_free, (positive_node true 7 (Funty _ _)), view_fun; simpl.
 repeat rewrite (positive_open 7 8 (fun _=>Var 7) (body_const _) ltac:(lia)).
 repeat rewrite (positive_node _ 7 (Var 7)), view_var.
 rewrite (positive_node true 7 Leaf), view_leaf. reflexivity.
Qed.
Example negative : positive true 0 (Funty (Var 0) Leaf) = false.
Proof. rewrite positive_node, view_fun; cbn. rewrite (positive_node false 0 (Var 0)),view_var. reflexivity. Qed.
Definition ctx (u:dtype) := Fork (Var 42) u.
Example open_tree u :
 subtype (Fork (Fork (Fork (Var 42) Leaf)
                     (All (fun b=>Funty b (Fork (Var 42) (Stem b)))))
               (All (fun a=> All (fun b=>Funty a (Funty b
                      (Fork (Var 42) (Fork a b)))))))
         (Funty u (Fork (Var 42) u)).
Proof.
 assert (B:Body ctx) by (apply body_fork; [apply body_var|apply body_id]).
 set (x:=Nat.max 43 (fresh (All ctx))).
 apply (sub_tree ctx x u B); [apply fresh_bound; unfold x; lia|].
 unfold ctx. rewrite positive_node, view_fork.
 repeat rewrite (positive_node _ x (Var _)),view_var.
 destruct (x =? 42), (x =? x); reflexivity.
Qed.
Print Assumptions capture.
Print Assumptions open_tree.

(* A branch on the argument's constructor cannot be an object-language binder body. *)
Definition exotic (t:dtype) := match view t with sl=>Leaf | _=>Fork Leaf Leaf end.
Example reject_exotic : ~ Body exotic.
Proof.
 intros B. apply body_template in B as [x [t H]].
 pose proof (f_equal view (H Leaf)) as L.
 pose proof (f_equal view (H (Stem Leaf))) as S.
 unfold exotic in L,S; rewrite view_leaf in L; rewrite view_stem in S.
 rewrite view_leaf in L; rewrite view_fork in S.
 pose proof (replace_node x Leaf t) as E; pose proof (replace_node x (Stem Leaf) t) as F.
 destruct (view t) as [n|f|a b| |a|a b|a] eqn:V; cbn in E,F.
 - destruct (x =? n); rewrite F in S; [rewrite view_stem in S|rewrite view_var in S]; discriminate.
 - destruct (replace_all_shape x Leaf t f V) as [g G]; rewrite G in L; discriminate.
 - rewrite E,view_fun in L; discriminate.
 - rewrite F,view_leaf in S; discriminate.
 - rewrite E,view_stem in L; discriminate.
 - rewrite E,view_fork in L; discriminate.
 - rewrite E,view_asf in L; discriminate.
Qed.
Print Assumptions reject_exotic.

Example variance_of_outer_variable_through_quantifier :
  positive true 0 (All (fun bound => Funty (Funty (Var 0) Leaf) bound)) = true /\
  positive true 0 (All (fun bound => Funty (Var 0) bound)) = false.
Proof.
 split; rewrite (positive_open 0 1) by (first [discriminate | solve [repeat first [apply body_fun | apply body_const | apply body_id]]]);
   repeat first [rewrite positive_node | rewrite view_fun | rewrite view_leaf | rewrite view_var]; reflexivity.
Qed.
