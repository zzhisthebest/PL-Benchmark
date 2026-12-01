namespace Intersection

abbrev Atom := Nat
inductive Form where
  | var (x : Atom) | omega
  | inter (a b : Form) | arrow (a b : Form)

def InT (a : α) : List α → Type _
  | [] => PEmpty
  | b :: l => PSum (b = a) (InT a l)

inductive Bcd (lax : List (Atom → Form × Form)) : Form → Form → Type where
  | identity : Bcd lax a a
  | trans : Bcd lax a b → Bcd lax b c → Bcd lax a c
  | omegaRight : Bcd lax a .omega
  | interLeft1 : Bcd lax (.inter a b) a
  | interLeft2 : Bcd lax (.inter a b) b
  | interRight : Bcd lax a (.inter a a)
  | inter : Bcd lax a c → Bcd lax b d → Bcd lax (.inter a b) (.inter c d)
  | arrow : Bcd lax c a → Bcd lax b d → Bcd lax (.arrow a b) (.arrow c d)
  | arrowInter : Bcd lax (.inter (.arrow a b) (.arrow a c)) (.arrow a (.inter b c))
  | arrowOmega : Bcd lax .omega (.arrow .omega .omega)
  | ax (f : Atom → Form × Form) (x : Atom) : InT f lax → Bcd lax (f x).1 (f x).2

inductive Seq : List Form → Form → Form → Type where
  | identity : Seq [] a a
  | omegaRight : Seq l a .omega
  | interLeft1 : Seq l a c → Seq l (.inter a b) c
  | interLeft2 : Seq l a c → Seq l (.inter b a) c
  | interRight : Seq l c a → Seq l c b → Seq l c (.inter a b)
  | arrowLeft : Seq [] c a → Seq l b d → Seq (c :: l) (.arrow a b) d
  | arrowRight : Seq (l ++ [a]) c b → Seq l c (.arrow a b)

def is_bcd_equiv (a b : Form) : (Bcd [] a b → Seq [] a b) × (Seq [] a b → Bcd [] a b) := by
  sorry

end Intersection
