module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC1KitGFin
public import CFSG.LargeExtraspecial.O62Span
import CFSG.Mathlib.GroupTheory.PGroup

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.LargeExtraspecial.O62 CFSG.LargeExtraspecial.O62.Code

private theorem s16c1g_okWord_omega {e : List ℕ} (hok : s16c1b_okWord e = true) :
    wordProd e ∈ Ω₀ true := by
  rw [s16c1b_okWord, Bool.and_eq_true] at hok
  exact (wordProd_mem_omegaGroup_iff (fun n hn => List.all_eq_true.mp hok.1 n hn)).mpr
    (Nat.even_iff.mpr (beq_iff_eq.mp hok.2))

private theorem s16c1g_cube_of_code {w : List ℕ}
    (h : mul (wordC w) (mul (wordC w) (wordC w)) = one) : wordProd w ^ 3 = 1 := by
  have hc : Coded (wordProd w * (wordProd w * wordProd w))
      (mul (wordC w) (mul (wordC w) (wordC w))) :=
    (coded_wordProd w).mul ((coded_wordProd w).mul (coded_wordProd w))
  rw [h] at hc
  calc wordProd w ^ 3 = wordProd w * (wordProd w * wordProd w) := pow_three _
    _ = 1 := (hc.eq_iff coded_one).mpr rfl

@[expose] noncomputable def s16c1g_E (p : List ℕ × List ℕ) :
    Subgroup (V₀ ≃ₗ[ZMod 2] V₀) :=
  Subgroup.closure {wordProd p.1, wordProd p.2}

theorem s16c1g_goodE_spec {p : List ℕ × List ℕ} (hp : s16c1g_goodE p = true) :
    wordProd p.1 ∈ Ω₀ true ∧ wordProd p.2 ∈ Ω₀ true ∧ wordProd p.1 ^ 3 = 1 ∧
      wordProd p.2 ^ 3 = 1 ∧ wordProd p.1 * wordProd p.2 = wordProd p.2 * wordProd p.1 ∧
      wordProd p.1 ≠ 1 ∧ wordProd p.2 ≠ 1 ∧ wordProd p.2 ≠ wordProd p.1 ∧
      wordProd p.2 ≠ wordProd p.1 ^ 2 := by
  simp only [s16c1g_goodE, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hc1⟩, hc2⟩, hn1⟩, hn2⟩, hcomm⟩, hne⟩, hne2⟩ := hp
  refine ⟨s16c1g_okWord_omega hok1, s16c1g_okWord_omega hok2, s16c1g_cube_of_code hc1,
    s16c1g_cube_of_code hc2, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Coded (wordProd p.1 * wordProd p.2) (mul (wordC p.1) (wordC p.2)) :=
      (coded_wordProd p.1).mul (coded_wordProd p.2)
    have h2 : Coded (wordProd p.2 * wordProd p.1) (mul (wordC p.2) (wordC p.1)) :=
      (coded_wordProd p.2).mul (coded_wordProd p.1)
    exact (h1.eq_iff h2).mpr hcomm
  · exact fun h => hn1 (((coded_wordProd p.1).eq_iff coded_one).mp h)
  · exact fun h => hn2 (((coded_wordProd p.2).eq_iff coded_one).mp h)
  · exact fun h => hne (((coded_wordProd p.2).eq_iff (coded_wordProd p.1)).mp h)
  · intro h
    have h2 : Coded (wordProd p.1 ^ 2) (mul (wordC p.1) (wordC p.1)) := by
      simpa [pow_two] using (coded_wordProd p.1).mul (coded_wordProd p.1)
    exact hne2 (((coded_wordProd p.2).eq_iff h2).mp h)

theorem s16c1g_E_spec {p : List ℕ × List ℕ} (hp : s16c1g_goodE p = true) :
    s16c1g_E p ≤ Ω₀ true ∧ IsPGroup 3 (s16c1g_E p) ∧ ¬ IsCyclic (s16c1g_E p) := by
  classical
  obtain ⟨hΩ1, hΩ2, h1, h2, hcomm, hn1, hn2, hne, hne2⟩ := s16c1g_goodE_spec hp
  have : Finite (V₀ ≃ₗ[ZMod 2] V₀) := finite_linearEquiv
  obtain ⟨hpg, hnc⟩ := s16c1g_closure_pair h1 h2 hcomm hn1 hn2 hne hne2
  refine ⟨?_, hpg, hnc⟩
  rw [s16c1g_E, Subgroup.closure_le]
  rintro x hx
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact hΩ1
  · exact hΩ2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
