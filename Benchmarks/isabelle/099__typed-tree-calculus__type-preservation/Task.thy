theory Task
  imports Tree_Typing
begin

inductive t_red1 :: "tree \<Rightarrow> tree \<Rightarrow> bool" where
  k_red: "t_red1 (Node \<bullet> Node \<bullet> y \<bullet> z) y"
| s_red: "t_red1 (Node \<bullet> (Node \<bullet> x) \<bullet> y \<bullet> z) (x \<bullet> z \<bullet> (y \<bullet> z))"
| leaf_red: "t_red1 (Node \<bullet> (Node \<bullet> w \<bullet> x) \<bullet> y \<bullet> Node) w"
| stem_red: "t_red1 (Node \<bullet> (Node \<bullet> w \<bullet> x) \<bullet> y \<bullet> (Node \<bullet> z)) (x \<bullet> z)"
| fork_red: "t_red1 (Node \<bullet> (Node \<bullet> w \<bullet> x) \<bullet> y \<bullet> (Node \<bullet> z1 \<bullet> z2)) (y \<bullet> z1 \<bullet> z2)"
| appl_red: "t_red1 m m' \<Longrightarrow> t_red1 (m \<bullet> n) (m' \<bullet> n)"
| appr_red: "t_red1 n n' \<Longrightarrow> t_red1 (m \<bullet> n) (m \<bullet> n')"

theorem reduction_preserves_typing:
  "derive g m t \<Longrightarrow> t_red1 m n \<Longrightarrow> derive g n t"
  sorry

end
