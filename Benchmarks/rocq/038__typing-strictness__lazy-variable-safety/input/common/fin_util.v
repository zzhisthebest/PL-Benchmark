Require Export strictness.autosubst2.fintype.

Definition fin_eqb : forall {n : nat}, fin n -> fin n -> bool :=
fun n : nat =>
nat_rec (fun n0 : nat => fin n0 -> fin n0 -> bool)
  (fun _ H : fin 0 => False_rec bool H)
  (fun (n0 : nat) (IHn : fin n0 -> fin n0 -> bool) (i1 i2 : fin (S n0)) =>
   let f := i1 in
   let H1 : i1 = f := eq_refl in
   match f as o return (i1 = o -> bool) with
   | Some f0 =>
       (fun
          (i1' : (fix fin (n1 : nat) : Set :=
                    match n1 with
                    | 0 => False
                    | S m => option (fin m)
                    end)
                   n0)
          (_ : i1 = Some i1') =>
        let f1 := i2 in
        let H2 : i2 = f1 := eq_refl in
        match f1 as o return (i2 = o -> bool) with
        | Some f2 =>
            (fun
               (i2' : (fix fin (n1 : nat) : Set :=
                         match n1 with
                         | 0 => False
                         | S m => option (fin m)
                         end)
                        n0)
               (_ : i2 = Some i2') =>
             let b := IHn i1' i2' in
             let IHe : IHn i1' i2' = b := eq_refl in
             (if b as b0 return (IHn i1' i2' = b0 -> bool)
              then fun _ : IHn i1' i2' = true => true
              else fun _ : IHn i1' i2' = false => false) IHe) f2
        | None => fun _ : i2 = None => false
        end H2) f0
   | None =>
       fun _ : i1 = None =>
       let f0 := i2 in
       let H2 : i2 = f0 := eq_refl in
       match f0 as o return (i2 = o -> bool) with
       | Some f1 =>
           (fun
              (i2' : (fix fin (n1 : nat) : Set :=
                        match n1 with
                        | 0 => False
                        | S m => option (fin m)
                        end)
                       n0)
              (_ : i2 = Some i2') =>
            false) f1
       | None => fun _ : i2 = None => true
       end H2
   end H1)
  n.
Arguments fin_eqb {n} _ _.
