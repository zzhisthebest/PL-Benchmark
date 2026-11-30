Require Export autosubst2.fintype.

Definition up_ren' {n} := (up_ren (shift (n := n))).

Definition up2_ren' {n} := (up_ren (up_ren' (n := n))).
