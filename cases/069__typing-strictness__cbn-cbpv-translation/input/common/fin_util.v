Require Export strictness.autosubst2.fintype.

Fixpoint fin_eqb {n : nat} : fin n -> fin n -> bool :=
  match n return fin n -> fin n -> bool with
  | O => fun i => match i with end
  | S m => fun i j =>
      match i, j with
      | None, None => true
      | Some i', Some j' => @fin_eqb m i' j'
      | _, _ => false
      end
  end.

Definition up_ren' {n} : ren (S n) (S (S n)) := (var_zero .: shift >> shift).

Definition up2_ren' {n} : ren (S (S n)) (S (S (S n))) := (var_zero .: (shift (var_zero) .: shift >> shift >> shift)).
