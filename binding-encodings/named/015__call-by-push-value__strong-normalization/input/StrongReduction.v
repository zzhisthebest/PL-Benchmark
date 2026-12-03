From CBPV Require Export ProgramContexts Semantics.
Reserved Notation "C1 ↪ C2" (at level 60).
Reserved Notation "V1 ↪ᵥ V2" (at level 60).
Inductive sstep : comp -> comp -> Prop :=
| sstepForce (v v': value): v ↪ᵥ v' -> v ! ↪ v' !
| sstepLambda x (c c': comp): c ↪ c' -> lambda x c ↪ lambda x c'
| sstepAppL (c c': comp) v: c ↪ c' -> c v ↪ c' v
| sstepAppR (c: comp) (v v': value): v ↪ᵥ v' -> c v ↪ c v'
| sstepTupleL (c1 c1': comp) c2: c1 ↪ c1' -> tuple c1 c2 ↪ tuple c1' c2
| sstepTupleR c1 (c2 c2': comp): c2 ↪ c2' -> tuple c1 c2 ↪ tuple c1 c2'
| sstepRet (v v': value): v ↪ᵥ v' -> ret v ↪ ret v'
| sstepLetinL x (c1 c1': comp) c2: c1 ↪ c1' -> letin c1 x c2 ↪ letin c1' x c2
| sstepLetinR x c1 (c2 c2': comp): c2 ↪ c2' -> letin c1 x c2 ↪ letin c1 x c2'
| sstepProj (c c': comp) b: c ↪ c' -> proj b c ↪ proj b c'
| sstepCaseZ (v v': value): v ↪ᵥ v' -> caseZ v ↪ caseZ v'
| sstepCaseSV x y (v v': value) c1 c2: v ↪ᵥ v' -> caseS v x c1 y c2 ↪ caseS v' x c1 y c2
| sstepCaseSL x y (v: value) c1 c1' c2: c1 ↪ c1' -> caseS v x c1 y c2 ↪ caseS v x c1' y c2
| sstepCaseSR x y (v: value) c1 c2 c2': c2 ↪ c2' -> caseS v x c1 y c2 ↪ caseS v x c1 y c2'
| sstepCasePV x y (v v': value) c: v ↪ᵥ v' -> caseP v x y c ↪ caseP v' x y c
| sstepCasePC x y (v: value) c c': c ↪ c' -> caseP v x y c ↪ caseP v x y c'
| sstepPrimitive (c c': comp) : pstep c c' -> c ↪ c'
| sstepRepresent a b a' b' : alphaC a a' -> a' ↪ b' -> alphaC b' b -> a ↪ b
where "C1 ↪ C2" := (sstep C1 C2)
with sstep_value : value -> value -> Prop :=
| sstepValuePairL (v1 v1' v2: value) : v1 ↪ᵥ v1' -> pair v1 v2 ↪ᵥ pair v1' v2
| sstepValuePairR (v1 v2 v2': value) : v2 ↪ᵥ v2' -> pair v1 v2 ↪ᵥ pair v1 v2'
| sstepValueInj b (v v': value) : v ↪ᵥ v' -> inj b v ↪ᵥ inj b v'
| sstepValueThunk (c c': comp) : c ↪ c' -> <{ c }> ↪ᵥ <{ c' }>
| sstepValueRepresent a b a' b' : alphaV a a' -> a' ↪ᵥ b' -> alphaV b' b -> a ↪ᵥ b
where "V1 ↪ᵥ V2" := (sstep_value V1 V2).
