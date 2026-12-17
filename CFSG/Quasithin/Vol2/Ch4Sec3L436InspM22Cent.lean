module

public import CFSG.Sporadic.Schreier.MathieuOddCoreM22Outer
public import CFSG.Sporadic.Schreier.MathieuOddCoreM23
import Certificates.Kernel.SporSch.Mathieu.M22Facts
import Certificates.Kernel.SporSch.Mathieu.M22OFacts
import Certificates.Kernel.SporSch.Mathieu.M23Facts

public section

namespace CFSG.Quasithin.H13.Ch4.I436

open CFSG.Blueprint CFSG.Certificates CFSG.Sporadic.Mathieu CFSG.Sporadic.Th
open CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Native CFSG.Sporadic.Th.Native

theorem m22_inv_centralizer_card :
    ∀ u ∈ NativeSporadic.M22, orderOf u = 2 →
      Nat.card (centralizerIn NativeSporadic.M22 u) = 384 := by
  have hn : (22 : ℕ) < 2 ^ 32 := by norm_num
  have hQ : ValidSchreier m22Certificate := m22Certificate_check
  obtain ⟨hok, hsz, -⟩ := CertificateChecks.KernelSporSch.M22OC.cover
  obtain ⟨hr1, hro1, hK1, hKc1, -⟩ := m22_rep_data1
  have hA : m22gA ∈ m22Certificate.originalSubgroup := m22_gens_mem _ (by simp)
  have hB : m22gB ∈ m22Certificate.originalSubgroup := m22_gens_mem _ (by simp)
  rw [m22InvReps_eq] at hok hsz
  simp only [repSizes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsz
  rw [← m22Certificate_originalSubgroup]
  intro u hu ho
  obtain ⟨d, hd, hdc⟩ := GH74.Generic.S45.LAlt.card_centralizerIn_of_reps hn m22Certificate hQ (pairTables_spec hn hA hB)
    1 (fun h hh => by simpa using hh) [(m22Rep1, m22CentQ1.originalSubgroup)] (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨by simpa using hr1, hro1⟩) 2000 hok (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      refine ⟨hK1, ?_⟩
      rw [hsz, hKc1, m22Certificate_originalSubgroup, CFSG.Sporadic.Mathieu.card_M22]) u (by simpa using hu) ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  rw [hdc, hKc1]

theorem m22_outer_centralizer_card :
    ∀ u, m22Delta⁻¹ * u ∈ NativeSporadic.M22 → orderOf u = 2 →
      Nat.card (centralizerIn NativeSporadic.M22 u) = 320 ∨
        Nat.card (centralizerIn NativeSporadic.M22 u) = 1344 := by
  have hn : (22 : ℕ) < 2 ^ 32 := by norm_num
  have hQ : ValidSchreier m22Certificate := m22Certificate_check
  obtain ⟨hok, hsz, -⟩ := CertificateChecks.KernelSporSch.M22OC.ocover
  obtain ⟨hr1, hro1, hK1, hKc1, -⟩ := m22_out_rep_data1
  obtain ⟨hr2, hro2, hK2, hKc2, -⟩ := m22_out_rep_data2
  have hA : m22gA ∈ m22Certificate.originalSubgroup := m22_gens_mem _ (by simp)
  have hB : m22gB ∈ m22Certificate.originalSubgroup := m22_gens_mem _ (by simp)
  rw [m22OutReps_eq] at hok hsz
  simp only [repSizes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsz
  have hg₀ : ∀ h ∈ m22Certificate.originalSubgroup,
      m22Delta⁻¹ * h * m22Delta ∈ m22Certificate.originalSubgroup := by
    rw [m22Certificate_originalSubgroup]
    exact inv_conj_mem _ m22_delta_normalizes m22_delta_sq
  rw [← m22Certificate_originalSubgroup]
  intro u hu ho
  obtain ⟨d, hd, hdc⟩ := GH74.Generic.S45.LAlt.card_centralizerIn_of_reps hn m22Certificate hQ (pairTables_spec hn hA hB)
    m22Delta hg₀
    [(m22OutRep1, m22OutCentQ1.originalSubgroup), (m22OutRep2, m22OutCentQ2.originalSubgroup)]
    (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨hr1, hro1⟩
      · exact ⟨hr2, hro2⟩) 2000 hok (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · refine ⟨hK1, ?_⟩
        rw [hsz.1, hKc1, m22Certificate_originalSubgroup, CFSG.Sporadic.Mathieu.card_M22]
      · refine ⟨hK2, ?_⟩
        rw [hsz.2, hKc2, m22Certificate_originalSubgroup, CFSG.Sporadic.Mathieu.card_M22]) u hu ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact Or.inl (hdc.trans hKc1)
  · exact Or.inr (hdc.trans hKc2)

theorem m23_inv_centralizer_card :
    ∀ u ∈ NativeSporadic.M23, orderOf u = 2 →
      Nat.card (centralizerIn NativeSporadic.M23 u) = 2688 := by
  have hn : (23 : ℕ) < 2 ^ 32 := by norm_num
  have hQ : ValidSchreier m23Certificate := m23Certificate_check
  obtain ⟨hok, hsz, -⟩ := CertificateChecks.KernelSporSch.M23OC.cover
  obtain ⟨hr1, hro1, hK1, hKc1, -⟩ := m23_rep_data1
  have hA : m23PermA ∈ m23Certificate.originalSubgroup := m23_gens_mem _ (by simp)
  have hB : m23PermB ∈ m23Certificate.originalSubgroup := m23_gens_mem _ (by simp)
  rw [m23InvReps_eq] at hok hsz
  simp only [repSizes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsz
  rw [← m23Certificate_originalSubgroup]
  intro u hu ho
  obtain ⟨d, hd, hdc⟩ := GH74.Generic.S45.LAlt.card_centralizerIn_of_reps hn m23Certificate hQ (pairTables_spec hn hA hB)
    1 (fun h hh => by simpa using hh) [(m23Rep1, m23CentQ1.originalSubgroup)] (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨by simpa using hr1, hro1⟩) 4000 hok (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      refine ⟨hK1, ?_⟩
      rw [hsz, hKc1, m23Certificate_originalSubgroup, m23_card]) u (by simpa using hu) ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  rw [hdc, hKc1]

end CFSG.Quasithin.H13.Ch4.I436
