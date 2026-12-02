theory Task
  imports Main
begin

datatype obj_ty = Bot | Top | TInt | Arrow obj_ty obj_ty | TAnd obj_ty obj_ty | TOr obj_ty obj_ty
datatype mode = Sub | Sup

fun flip :: "mode \<Rightarrow> mode" where
  "flip Sub = Sup" | "flip Sup = Sub"
fun mode_to_sub :: "mode \<Rightarrow> obj_ty" where
  "mode_to_sub Sub = Top" | "mode_to_sub Sup = Bot"
fun mode_choose :: "mode \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> obj_ty" where
  "mode_choose Sub a b = TAnd a b" | "mode_choose Sup a b = TOr a b"

inductive R :: "mode \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  SInt: "R m TInt TInt"
| STB1: "R m a (mode_to_sub m)"
| STB2: "R m (mode_to_sub (flip m)) a"
| SFun: "R (flip m) a c \<Longrightarrow> R m b d \<Longrightarrow> R m (Arrow a b) (Arrow c d)"
| SLeft1: "R m a c \<Longrightarrow> R m (mode_choose m a b) c"
| SLeft2: "R m a b \<Longrightarrow> R m a (mode_choose (flip m) b c)"
| SRight1: "R m b c \<Longrightarrow> R m (mode_choose m a b) c"
| SRight2: "R m a c \<Longrightarrow> R m a (mode_choose (flip m) b c)"
| SBoth1: "R m a b \<Longrightarrow> R m a c \<Longrightarrow> R m a (mode_choose m b c)"
| SBoth2: "R m a c \<Longrightarrow> R m b c \<Longrightarrow> R m (mode_choose (flip m) a b) c"

inductive RS :: "mode \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  RSInt: "RS m TInt TInt"
| RSTB1: "RS m a (mode_to_sub m)"
| RSFun: "RS (flip m) a c \<Longrightarrow> RS m b d \<Longrightarrow> RS m (Arrow a b) (Arrow c d)"
| RLeft: "RS m a c \<Longrightarrow> RS m (mode_choose m a b) c"
| RRight: "RS m b c \<Longrightarrow> RS m (mode_choose m a b) c"
| RBoth: "RS m a b \<Longrightarrow> RS m a c \<Longrightarrow> RS m a (mode_choose m b c)"
| RSSym: "RS (flip m) b a \<Longrightarrow> RS m a b"

theorem sound: "R m a b \<Longrightarrow> RS m a b"
  sorry

theorem complete: "RS m a b \<Longrightarrow> R m a b"
  sorry

end
