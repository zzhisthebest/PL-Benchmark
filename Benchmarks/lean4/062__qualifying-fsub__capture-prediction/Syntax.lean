namespace CaptureTrack

inductive qua where
  | qua_top : qua
  | qua_bvar : Nat → qua
  | qua_fvar : Nat → qua
  | qua_meet : qua → qua → qua
  | qua_join : qua → qua → qua
  | qua_bot : qua

mutual
inductive typ where
  | typ_top : typ
  | typ_bvar : Nat → typ
  | typ_fvar : Nat → typ
  | typ_arrow : qtyp → qtyp → typ
  | typ_all : typ → qtyp → typ
  | typ_qall : qua → qtyp → typ
  | typ_sum : qtyp → qtyp → typ
  | typ_pair : qtyp → qtyp → typ
  | typ_ref : qtyp → typ
inductive qtyp where
  | qtyp_qtyp : qua → typ → qtyp
end

inductive exp where
  | exp_bvar : Nat → exp
  | exp_fvar : Nat → exp
  | exp_abs : qua → qtyp → exp → exp
  | exp_app : exp → exp → qua → exp
  | exp_tabs : qua → typ → exp → exp
  | exp_tapp : exp → typ → exp
  | exp_qabs : qua → qua → exp → exp
  | exp_qapp : exp → qua → exp
  | exp_let : qua → exp → exp → exp
  | exp_inl : qua → exp → exp
  | exp_inr : qua → exp → exp
  | exp_case : exp → qua → exp → qua → exp → exp
  | exp_pair : qua → exp → exp → exp
  | exp_first : exp → exp
  | exp_second : exp → exp
  | exp_ref : qua → exp → exp
  | exp_ref_label : qua → Nat → exp
  | exp_deref : exp → exp
  | exp_set_ref : exp → exp → exp
  | exp_upqual : qua → exp → exp
  | exp_check : qua → exp → exp

open qua typ qtyp exp

def open_qq_rec (K : Nat) (R : qua) (Q : qua) : qua :=
  match Q with
  | qua_top => qua_top
  | qua_bvar J => if (K = J) then R else (qua_bvar J)
  | qua_fvar X => qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_join Q1 Q2 => qua_join (open_qq_rec K R Q1) (open_qq_rec K R Q2)
  | qua_bot => qua_bot


mutual
def open_tt_rec (K : Nat) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => if K = J then U else (typ_bvar J)
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (open_tqt_rec K U T1) (open_tqt_rec (Nat.succ K) U T2)
  | typ_all T1 T2 => typ_all (open_tt_rec K U T1) (open_tqt_rec (Nat.succ K) U T2)
  | typ_qall Q T => typ_qall Q (open_tqt_rec (Nat.succ K) U T)
  | typ_sum T1 T2 => typ_sum (open_tqt_rec K U T1) (open_tqt_rec K U T2)
  | typ_pair T1 T2 => typ_pair (open_tqt_rec K U T1) (open_tqt_rec K U T2)
  | typ_ref T1 => typ_ref (open_tqt_rec K U T1)
  def open_tqt_rec (K : Nat) (U : typ) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp Q (open_tt_rec K U T)
end


mutual
def open_qt_rec (K : Nat) (R : qua) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (open_qqt_rec K R T1) (open_qqt_rec (Nat.succ K) R T2)
  | typ_all T1 T2 => typ_all (open_qt_rec K R T1) (open_qqt_rec (Nat.succ K) R T2)
  | typ_qall Q T => typ_qall (open_qq_rec K R Q) (open_qqt_rec (Nat.succ K) R T)
  | typ_sum T1 T2 => typ_sum (open_qqt_rec K R T1) (open_qqt_rec K R T2)
  | typ_pair T1 T2 => typ_pair (open_qqt_rec K R T1) (open_qqt_rec K R T2)
  | typ_ref T1 => typ_ref (open_qqt_rec K R T1)
  def open_qqt_rec (K : Nat) (R : qua) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp (open_qq_rec K R Q) (open_qt_rec K R T)
end


def open_te_rec (K : Nat) (U : typ) (e : exp) : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs P (open_tqt_rec K U V)  (open_te_rec (Nat.succ K) U e1)
  | exp_app e1 e2 Q => exp_app  (open_te_rec K U e1) (open_te_rec K U e2) Q
  | exp_tabs P V e1 => exp_tabs P (open_tt_rec K U V)  (open_te_rec (Nat.succ K) U e1)
  | exp_tapp e1 V => exp_tapp (open_te_rec K U e1) (open_tt_rec K U V)
  | exp_qabs P Q e1 => exp_qabs P Q (open_te_rec (Nat.succ K) U e1)
  | exp_qapp e1 Q => exp_qapp (open_te_rec K U e1) Q
  | exp_let Q e1 e2 => exp_let Q (open_te_rec K U e1) (open_te_rec (Nat.succ K) U e2)
  | exp_inl P e1 => exp_inl P (open_te_rec K U e1)
  | exp_inr P e2 => exp_inr P (open_te_rec K U e2)
  | exp_case e1 Q1 e2 Q2 e3 =>
      exp_case (open_te_rec K U e1) Q1 (open_te_rec (Nat.succ K) U e2) Q2 (open_te_rec (Nat.succ K) U e3)
  | exp_pair P e1 e2 => exp_pair P (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_first e1 => exp_first (open_te_rec K U e1)
  | exp_second e2 => exp_second (open_te_rec K U e2)
  | exp_ref P e1 => exp_ref P (open_te_rec K U e1)
  | exp_ref_label P l => exp_ref_label P l
  | exp_deref e1 => exp_deref (open_te_rec K U e1)
  | exp_set_ref e1 e2 => exp_set_ref (open_te_rec K U e1) (open_te_rec K U e2)
  | exp_check P e1 => exp_check P (open_te_rec K U e1)
  | exp_upqual P e1 => exp_upqual P (open_te_rec K U e1)


def open_qe_rec (K : Nat) (R : qua) (e : exp) : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs (open_qq_rec K R P) (open_qqt_rec K R V)  (open_qe_rec (Nat.succ K) R e1)
  | exp_app e1 e2 Q => exp_app  (open_qe_rec K R e1) (open_qe_rec K R e2) (open_qq_rec K R Q)
  | exp_tabs P V e1 => exp_tabs (open_qq_rec K R P) (open_qt_rec K R V)  (open_qe_rec (Nat.succ K) R e1)
  | exp_tapp e1 V => exp_tapp (open_qe_rec K R e1) (open_qt_rec K R V)
  | exp_qabs P Q e1 => exp_qabs (open_qq_rec K R P) (open_qq_rec K R Q)  (open_qe_rec (Nat.succ K) R e1)
  | exp_qapp e1 Q => exp_qapp (open_qe_rec K R e1) (open_qq_rec K R Q)
  | exp_let Q e1 e2 => exp_let (open_qq_rec K R Q) (open_qe_rec K R e1) (open_qe_rec (Nat.succ K) R e2)
  | exp_inl P e1 => exp_inl (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_inr P e2 => exp_inr (open_qq_rec K R P) (open_qe_rec K R e2)
  | exp_case e1 Q1 e2 Q2 e3 =>
      exp_case (open_qe_rec K R e1) (open_qq_rec K R Q1) (open_qe_rec (Nat.succ K) R e2) (open_qq_rec K R Q2) (open_qe_rec (Nat.succ K) R e3)
  | exp_pair P e1 e2 => exp_pair  (open_qq_rec K R P) (open_qe_rec K R e1) (open_qe_rec K R e2)
  | exp_first e1 => exp_first (open_qe_rec K R e1)
  | exp_second e2 => exp_second (open_qe_rec K R e2)
  | exp_ref P e1 => exp_ref (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_ref_label P l => exp_ref_label (open_qq_rec K R P) l
  | exp_deref e1 => exp_deref (open_qe_rec K R e1)
  | exp_set_ref e1 e2 => exp_set_ref (open_qe_rec K R e1) (open_qe_rec K R e2)
  | exp_check P e1 => exp_check (open_qq_rec K R P) (open_qe_rec K R e1)
  | exp_upqual P e1 => exp_upqual (open_qq_rec K R P) (open_qe_rec K R e1)


def open_ee_rec (k : Nat) (f : exp) (R : qua) (e : exp) : exp :=
  match e with
  | exp_bvar i => if k = i then f else (exp_bvar i)
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs (open_qq_rec k R P) (open_qqt_rec k R V) (open_ee_rec (Nat.succ k) f R e1)
  | exp_app e1 e2 Q => exp_app (open_ee_rec k f R e1) (open_ee_rec k f R e2) (open_qq_rec k R Q)
  | exp_tabs P V e1 => exp_tabs (open_qq_rec k R P) (open_qt_rec k R V) (open_ee_rec (Nat.succ k) f R e1)
  | exp_tapp e1 V => exp_tapp (open_ee_rec k f R e1) (open_qt_rec k R V)
  | exp_qabs P Q e1 => exp_qabs (open_qq_rec k R P) (open_qq_rec k R Q) (open_ee_rec (Nat.succ k) f R e1)
  | exp_qapp e1 Q => exp_qapp (open_ee_rec k f R e1) (open_qq_rec k R Q)
  | exp_let Q e1 e2 => exp_let (open_qq_rec k R Q) (open_ee_rec k f R e1) (open_ee_rec (Nat.succ k) f R e2)
  | exp_inl P e1 => exp_inl (open_qq_rec k R P) (open_ee_rec k f R e1)
  | exp_inr P e2 => exp_inr (open_qq_rec k R P) (open_ee_rec k f R e2)
  | exp_case e1 Q1 e2 Q2 e3 =>
      exp_case (open_ee_rec k f R e1)
               (open_qq_rec k R Q1)
               (open_ee_rec (Nat.succ k) f R e2)
               (open_qq_rec k R Q2)
               (open_ee_rec (Nat.succ k) f R e3)
  | exp_pair P e1 e2 => exp_pair (open_qq_rec k R P) (open_ee_rec k f R e1) (open_ee_rec k f R e2)
  | exp_first e1 => exp_first (open_ee_rec k f R e1)
  | exp_second e2 => exp_second (open_ee_rec k f R e2)
  | exp_ref P e1 => exp_ref (open_qq_rec k R P) (open_ee_rec k f R e1)
  | exp_ref_label P l => exp_ref_label (open_qq_rec k R P) l
  | exp_deref e1 => exp_deref (open_ee_rec k f R e1)
  | exp_set_ref e1 e2 => exp_set_ref (open_ee_rec k f R e1) (open_ee_rec k f R e2)
  | exp_check P e1 => exp_check (open_qq_rec k R P) (open_ee_rec k f R e1)
  | exp_upqual P e1 => exp_upqual (open_qq_rec k R P) (open_ee_rec k f R e1)


def open_te e U := open_te_rec 0 U e

def open_ee e1 e2 R := open_ee_rec 0 e2 R e1

def open_qe e R := open_qe_rec 0 R e

def open_qqt T R := open_qqt_rec 0 R T

def open_tqt T R := open_tqt_rec 0 R T

end CaptureTrack

