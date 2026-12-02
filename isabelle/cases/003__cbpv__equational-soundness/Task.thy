theory Task
  imports CBPV_Observation
begin

definition Equiv where
  "Equiv n x y \<longleftrightarrow> rtranclp (\<lambda>p q. sstep n p q \<or> sstep n q p) x y"

theorem equiv_soundness_CBPV:
  "type_c g m a \<Longrightarrow> type_c g n a \<Longrightarrow> Equiv (length g) m n \<Longrightarrow> comp_obseq g a m n"
  sorry

end
