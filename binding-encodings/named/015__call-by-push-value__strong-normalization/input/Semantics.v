From CBPV Require Export Terms.
Inductive pstep : comp -> comp -> Prop :=
| pstepForce c : pstep (force (thunk c)) c
| pstepApp x c v c' : alphaC (one_sub x v c) c' -> pstep (app (lambda x c) v) c'
| pstepProj (b:bool) c1 c2 c : alphaC (if b then c1 else c2) c -> pstep (proj b (tuple c1 c2)) c
| pstepLetin x v c c' : alphaC (one_sub x v c) c' -> pstep (letin (ret v) x c) c'
| pstepCaseS (tag:bool) v x c1 y c2 c :
    alphaC (if tag then one_sub x v c1 else one_sub y v c2) c ->
    pstep (caseS (inj tag v) x c1 y c2) c
| pstepCaseP a b x y body c : alphaC (pair_sub x y a b body) c ->
    pstep (caseP (pair a b) x y body) c.
