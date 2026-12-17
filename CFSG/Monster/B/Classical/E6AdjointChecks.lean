module

public import Certificates.Certificate1954

public section

namespace CFSG.Monster.B.Classical.E6Adjoint

theorem invOK_of_rows {lo n : ℕ} (h : invRows lo n = true) {a b c : ℕ} (ha : lo ≤ a)
    (ha' : a < lo + n) (hb : b < 78) (hc : c < 78) : invOK a b c = true := by
  simp only [invRows, List.all_eq_true, List.mem_range] at h
  have := h (a - lo) (by omega) b hb c hc
  rwa [Nat.add_sub_cancel' ha] at this

theorem invOK_all (a b c : Fin 78) : invOK a b c = true := by
  have ha := a.2
  have hb := b.2
  have hc := c.2
  by_cases h1 : (a : ℕ) < 13
  · exact invOK_of_rows CertificateChecks.Batch1954.invRows_0_0 (by omega) (by omega) hb hc
  by_cases h2 : (a : ℕ) < 26
  · exact invOK_of_rows CertificateChecks.Batch1954.invRows_13_1 (by omega) (by omega) hb hc
  by_cases h3 : (a : ℕ) < 39
  · exact invOK_of_rows CertificateChecks.Batch1954.invRows_26_2 (by omega) (by omega) hb hc
  by_cases h4 : (a : ℕ) < 52
  · exact invOK_of_rows CertificateChecks.Batch1954.invRows_39_3 (by omega) (by omega) hb hc
  by_cases h5 : (a : ℕ) < 65
  · exact invOK_of_rows CertificateChecks.Batch1954.invRows_52_4 (by omega) (by omega) hb hc
  · exact invOK_of_rows CertificateChecks.Batch1954.invRows_65_5 (by omega) (by omega) hb hc

theorem genRows_all : ∀ A ∈ simpleIdx, genRows A = true := by
  simp only [simpleIdx, List.mem_cons, List.not_mem_nil, or_false]
  rintro A (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [CertificateChecks.Batch1954.genRows_6_6, CertificateChecks.Batch1954.genRows_7_7, CertificateChecks.Batch1954.genRows_8_8, CertificateChecks.Batch1954.genRows_9_9, CertificateChecks.Batch1954.genRows_10_10, CertificateChecks.Batch1954.genRows_11_11, CertificateChecks.Batch1954.genRows_12_12,
    CertificateChecks.Batch1954.genRows_14_13, CertificateChecks.Batch1954.genRows_16_14, CertificateChecks.Batch1954.genRows_18_15, CertificateChecks.Batch1954.genRows_20_16, CertificateChecks.Batch1954.genRows_22_17]

theorem adSqOK_all {A : ℕ} (hA : A ∈ simpleIdx) (x : Fin 78) : adSqOK A x = true := by
  have h := genRows_all A hA
  simp only [genRows, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact (h x x.2).1

theorem genOK_all {A : ℕ} (hA : A ∈ simpleIdx) (x y : Fin 78) : genOK A x y = true := by
  have h := genRows_all A hA
  simp only [genRows, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact (h x x.2).2 y y.2

end CFSG.Monster.B.Classical.E6Adjoint
