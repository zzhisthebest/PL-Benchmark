namespace Cut

inductive Form where
  | var (kind : Ordering) (i : Nat)
  | map (a b : Form) | top | conj (a b : Form)
  | zero | disj (a b : Form) | one
  | all (x : Nat) (body : Form) | ex (x : Nat) (body : Form)

def subs (x : Nat) (f : Form) : Form → Form
  | .var .gt y => if y = x then f else .var .gt y
  | .var .lt y => .var .lt y
  | .var .eq y => .var .eq y
  | .map a b => .map (subs x f a) (subs x f b)
  | .conj a b => .conj (subs x f a) (subs x f b)
  | .disj a b => .disj (subs x f a) (subs x f b)
  | .all y b => .all y (if y = x then b else subs x f b)
  | .ex y b => .ex y (if y = x then b else subs x f b)
  | .top => .top | .zero => .zero | .one => .one

def freevars : Form → List Nat
  | .var .gt x => [x]
  | .var .lt _ | .var .eq _ | .top | .zero | .one => []
  | .map a b | .conj a b | .disj a b => freevars a ++ freevars b
  | .all x b | .ex x b => (freevars b).filter (· != x)

def fup (k : Nat) : Form → Form
  | .var .eq i => .var .eq (if i < k then i else i+1)
  | .var .lt i => .var .lt i
  | .var .gt i => .var .gt i
  | .map a b => .map (fup k a) (fup k b)
  | .conj a b => .conj (fup k a) (fup k b)
  | .disj a b => .disj (fup k a) (fup k b)
  | .all x b => .all x (fup k b)
  | .ex x b => .ex x (fup k b)
  | .top => .top | .zero => .zero | .one => .one

inductive Deriv (bp : Bool) : List Form → Form → Type where
  | id : Deriv bp [a] a
  | top : Deriv bp l .top
  | andL₁ : Deriv bp (l ++ a :: r) c → Deriv bp (l ++ .conj a b :: r) c
  | andL₂ : Deriv bp (l ++ a :: r) c → Deriv bp (l ++ .conj b a :: r) c
  | andR : Deriv bp l a → Deriv bp l b → Deriv bp l (.conj a b)
  | mapL {l₁ l₂ l₃ : List Form} : (bp = true → l₁ = [] ∧ l₂.length = 1) →
      Deriv bp l₂ a → Deriv bp (l₁ ++ b :: l₃) c → Deriv bp (l₁ ++ .map a b :: (l₂ ++ l₃)) c
  | mapR : Deriv bp (l ++ [a]) b → Deriv bp l (.map a b)
  | zero : Deriv bp (l ++ .zero :: r) a
  | orL : Deriv bp (l ++ a :: r) c → Deriv bp (l ++ b :: r) c → Deriv bp (l ++ .disj a b :: r) c
  | orR₁ : Deriv bp l a → Deriv bp l (.disj a b)
  | orR₂ : Deriv bp l a → Deriv bp l (.disj b a)
  | oneL : Deriv bp (l ++ r) a → Deriv bp (l ++ .one :: r) a
  | oneR : Deriv bp [] .one
  | allL : freevars b = [] → Deriv bp (l ++ subs x b a :: r) c → Deriv bp (l ++ .all x a :: r) c
  | allR {l : List Form} : Deriv bp (l.map (fup 0)) (subs x (.var .eq 0) (fup 0 a)) →
      Deriv bp l (.all x a)
  | exL {l r : List Form} : Deriv bp (l.map (fup 0) ++ subs x (.var .eq 0) (fup 0 a) :: r.map (fup 0)) (fup 0 c) →
      Deriv bp (l ++ .ex x a :: r) c
  | exR : freevars b = [] → Deriv bp l (subs x b a) → Deriv bp l (.ex x a)

def weight : Deriv bp l b → Nat
  | .id | .top | .zero | .oneR => 1
  | .andL₁ p | .andL₂ p | .mapR p | .orR₁ p | .orR₂ p | .oneL p
  | .allL _ p | .allR p | .exL p | .exR _ p => (weight p) + 1
  | .andR p q | .orL p q => max (weight p) (weight q) + 1
  | .mapL _ p q => weight p + weight q + 1

def lprove_trans_weight (bp : Bool) (a b : Form) (l₁ l₂ l₃ : List Form)
    (p : Deriv bp l₂ a) (q : Deriv bp (l₁ ++ a :: l₃) b)
    (_ : bp = true → l₁ ≠ [] → l₂.length = 1) :
    { r : Deriv bp (l₁ ++ l₂ ++ l₃) b // weight r < weight p + weight q } := by
  sorry

end Cut
