namespace Duotyping

inductive typ where
  | typ_btm | typ_top | typ_int
  | typ_arrow (a b : typ) | typ_and (a b : typ) | typ_or (a b : typ)
open typ

inductive Mode where
  | sub | sup

def flip : Mode → Mode
  | .sub => .sup
  | .sup => .sub

def mode_to_sub : Mode → typ
  | .sub => typ_top
  | .sup => typ_btm

def choose : Mode → typ → typ → typ
  | .sub => typ_and
  | .sup => typ_or

inductive R : Mode → typ → typ → Prop where
  | SInt : R m typ_int typ_int
  | STB1 : R m A (mode_to_sub m)
  | STB2 : R m (mode_to_sub (flip m)) A
  | SFun : R (flip m) A C → R m B D → R m (typ_arrow A B) (typ_arrow C D)
  | SLeft1  : R m A C → R m (choose m A B) C
  | SLeft2  : R m A B → R m A (choose (flip m) B C)
  | SRight1 : R m B C → R m (choose m A B) C
  | SRight2 : R m A C → R m A (choose (flip m) B C)
  | SBoth1  : R m A B → R m A C → R m A (choose m B C)
  | SBoth2  : R m A C → R m B C → R m (choose (flip m) A B) C
inductive RS : Mode → typ → typ → Prop where
| RSInt : RS m typ_int typ_int
| RSTB1 : RS m A (mode_to_sub m)
| RSFun : RS (flip m) A C → RS m B D → RS m (typ_arrow A B) (typ_arrow C D)
| RLeft  : RS m A C → RS m (choose m A B) C
| RRight : RS m B C → RS m (choose m A B) C
| RBoth  : RS m A B → RS m A C → RS m A (choose m B C)
| RSSym : RS (flip m) B A → RS m A B


theorem sound : ∀ m A B, R m A B → RS m A B := by
  sorry

theorem complete : ∀ m A B, RS m A B → R m A B := by
  sorry

end Duotyping
