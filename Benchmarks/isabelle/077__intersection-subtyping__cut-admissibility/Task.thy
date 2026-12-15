theory Task
  imports Main
begin

datatype comparison = Lt | Eq | Gt
datatype lform = V comparison nat | MapF lform lform | TopF | With lform lform
               | ZeroF | PlusF lform lform | OneF | Frl nat lform | Exs nat lform

primrec subs :: "nat \<Rightarrow> lform \<Rightarrow> lform \<Rightarrow> lform" where
  "subs x f (V k n) = (if k = Gt \<and> n = x then f else V k n)"
| "subs x f (MapF b c) = MapF (subs x f b) (subs x f c)"
| "subs x f TopF = TopF"
| "subs x f (With b c) = With (subs x f b) (subs x f c)"
| "subs x f ZeroF = ZeroF"
| "subs x f (PlusF b c) = PlusF (subs x f b) (subs x f c)"
| "subs x f OneF = OneF"
| "subs x f (Frl y b) = Frl y (if y = x then b else subs x f b)"
| "subs x f (Exs y b) = Exs y (if y = x then b else subs x f b)"

primrec freevars :: "lform \<Rightarrow> nat list" where
  "freevars (V k n) = (if k = Gt then [n] else [])"
| "freevars (MapF b c) = freevars b @ freevars c"
| "freevars TopF = []"
| "freevars (With b c) = freevars b @ freevars c"
| "freevars ZeroF = []"
| "freevars (PlusF b c) = freevars b @ freevars c"
| "freevars OneF = []"
| "freevars (Frl x b) = removeAll x (freevars b)"
| "freevars (Exs x b) = removeAll x (freevars b)"

primrec fup :: "nat \<Rightarrow> lform \<Rightarrow> lform" where
  "fup k (V t n) = V t (if t = Eq \<and> k \<le> n then Suc n else n)"
| "fup k (MapF b c) = MapF (fup k b) (fup k c)"
| "fup k TopF = TopF"
| "fup k (With b c) = With (fup k b) (fup k c)"
| "fup k ZeroF = ZeroF"
| "fup k (PlusF b c) = PlusF (fup k b) (fup k c)"
| "fup k OneF = OneF"
| "fup k (Frl x b) = Frl x (fup k b)"
| "fup k (Exs x b) = Exs x (fup k b)"

datatype deriv =
    IdD | TopD | WithL1 nat deriv | WithL2 nat deriv | WithR deriv deriv
  | MapL nat nat deriv deriv | MapR deriv | ZeroL nat
  | PlusL nat deriv deriv | PlusR1 deriv | PlusR2 deriv
  | OneL nat deriv | OneR | FrlL nat lform deriv | FrlR deriv
  | ExsL nat deriv | ExsR lform deriv

inductive lprove :: "bool \<Rightarrow> lform list \<Rightarrow> lform \<Rightarrow> deriv \<Rightarrow> bool" for bp where
  identity: "lprove bp [a] a IdD"
| top_right: "lprove bp l TopF TopD"
| with_left1: "lprove bp (l1 @ a # l2) c p \<Longrightarrow> lprove bp (l1 @ With a b # l2) c (WithL1 (length l1) p)"
| with_left2: "lprove bp (l1 @ a # l2) c p \<Longrightarrow> lprove bp (l1 @ With b a # l2) c (WithL2 (length l1) p)"
| with_right: "lprove bp l a p \<Longrightarrow> lprove bp l b q \<Longrightarrow> lprove bp l (With a b) (WithR p q)"
| map_left: "(bp \<longrightarrow> l1 = [] \<and> length l2 = 1) \<Longrightarrow> lprove bp l2 a p \<Longrightarrow>
    lprove bp (l1 @ b # l3) c q \<Longrightarrow> lprove bp (l1 @ MapF a b # l2 @ l3) c (MapL (length l1) (length l2) p q)"
| map_right: "lprove bp (l @ [a]) b p \<Longrightarrow> lprove bp l (MapF a b) (MapR p)"
| zero_left: "lprove bp (l1 @ ZeroF # l2) a (ZeroL (length l1))"
| plus_left: "lprove bp (l1 @ a # l2) c p \<Longrightarrow> lprove bp (l1 @ b # l2) c q \<Longrightarrow>
    lprove bp (l1 @ PlusF a b # l2) c (PlusL (length l1) p q)"
| plus_right1: "lprove bp l a p \<Longrightarrow> lprove bp l (PlusF a b) (PlusR1 p)"
| plus_right2: "lprove bp l a p \<Longrightarrow> lprove bp l (PlusF b a) (PlusR2 p)"
| one_left: "lprove bp (l1 @ l2) a p \<Longrightarrow> lprove bp (l1 @ OneF # l2) a (OneL (length l1) p)"
| one_right: "lprove bp [] OneF OneR"
| frl_left: "freevars b = [] \<Longrightarrow> lprove bp (l1 @ subs x b a # l2) c p \<Longrightarrow>
    lprove bp (l1 @ Frl x a # l2) c (FrlL (length l1) b p)"
| frl_right: "lprove bp (map (fup 0) l) (subs x (V Eq 0) (fup 0 a)) p \<Longrightarrow> lprove bp l (Frl x a) (FrlR p)"
| exs_left: "lprove bp (map (fup 0) l1 @ subs x (V Eq 0) (fup 0 a) # map (fup 0) l2) (fup 0 c) p \<Longrightarrow>
    lprove bp (l1 @ Exs x a # l2) c (ExsL (length l1) p)"
| exs_right: "freevars b = [] \<Longrightarrow> lprove bp l (subs x b a) p \<Longrightarrow> lprove bp l (Exs x a) (ExsR b p)"

primrec lweight :: "deriv \<Rightarrow> nat" where
  "lweight IdD = 1" | "lweight TopD = 1" | "lweight (ZeroL i) = 1" | "lweight OneR = 1"
| "lweight (WithL1 i p) = Suc (lweight p)" | "lweight (WithL2 i p) = Suc (lweight p)"
| "lweight (MapR p) = Suc (lweight p)" | "lweight (PlusR1 p) = Suc (lweight p)"
| "lweight (PlusR2 p) = Suc (lweight p)" | "lweight (OneL i p) = Suc (lweight p)"
| "lweight (FrlL i b p) = Suc (lweight p)" | "lweight (FrlR p) = Suc (lweight p)"
| "lweight (ExsL i p) = Suc (lweight p)" | "lweight (ExsR b p) = Suc (lweight p)"
| "lweight (WithR p q) = Suc (max (lweight p) (lweight q))"
| "lweight (PlusL i p q) = Suc (max (lweight p) (lweight q))"
| "lweight (MapL i j p q) = Suc (lweight p + lweight q)"

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition cut_transform :: "bool \<Rightarrow> lform \<Rightarrow> lform \<Rightarrow> lform list \<Rightarrow> lform list \<Rightarrow> lform list \<Rightarrow> deriv \<Rightarrow> deriv \<Rightarrow> deriv" where
  "cut_transform bp a b l1 l2 l3 p q = IdD"

theorem lprove_trans_weight:
  "lprove bp l2 a p \<Longrightarrow> lprove bp (l1 @ a # l3) b q \<Longrightarrow>
   (bp \<longrightarrow> l1 \<noteq> [] \<longrightarrow> length l2 = 1) \<Longrightarrow>
   lprove bp (l1 @ l2 @ l3) b (cut_transform bp a b l1 l2 l3 p q) \<and>
   lweight (cut_transform bp a b l1 l2 l3 p q) < lweight p + lweight q"
  sorry

export_code cut_transform checking SML

end
