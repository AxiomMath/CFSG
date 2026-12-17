module

public import Certificates.Certificate1953

public section

namespace CFSG.Monster.B.Classical.E6Adjoint

theorem jacOK_of_rows {lo n : ℕ} (h : jacRows lo n = true) {a b c : ℕ} (ha : lo ≤ a)
    (ha' : a < lo + n) (hb : b < 78) (hc : c < 78) : jacOK a b c = true := by
  simp only [jacRows, List.all_eq_true, List.mem_range] at h
  have := h (a - lo) (by omega) b hb c hc
  rwa [Nat.add_sub_cancel' ha] at this

theorem jacOK_all (a b c : Fin 78) : jacOK a b c = true := by
  have ha := a.2
  have hb := b.2
  have hc := c.2
  by_cases h1 : (a : ℕ) < 13
  · exact jacOK_of_rows CertificateChecks.Batch1953.jacRows_0_0 (by omega) (by omega) hb hc
  by_cases h2 : (a : ℕ) < 26
  · exact jacOK_of_rows CertificateChecks.Batch1953.jacRows_13_1 (by omega) (by omega) hb hc
  by_cases h3 : (a : ℕ) < 39
  · exact jacOK_of_rows CertificateChecks.Batch1953.jacRows_26_2 (by omega) (by omega) hb hc
  by_cases h4 : (a : ℕ) < 52
  · exact jacOK_of_rows CertificateChecks.Batch1953.jacRows_39_3 (by omega) (by omega) hb hc
  by_cases h5 : (a : ℕ) < 65
  · exact jacOK_of_rows CertificateChecks.Batch1953.jacRows_52_4 (by omega) (by omega) hb hc
  · exact jacOK_of_rows CertificateChecks.Batch1953.jacRows_65_5 (by omega) (by omega) hb hc

end CFSG.Monster.B.Classical.E6Adjoint
