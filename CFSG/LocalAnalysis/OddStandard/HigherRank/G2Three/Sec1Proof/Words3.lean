module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FactsS
public import CFSG.RankThree.PartTwo.Census.Carrier.G2ThreeCodes

public section

namespace CFSG.OddStandard.HigherRank.G2Three.Sec1Proof

open CFSG.OddStandard.HigherRank.G2Three.Sec1 CFSG.RankThree.PartTwo.Census.Carrier.G2Three

variable {G : Type} [Group G] [Finite G]

@[expose] def sGen (fr : Frame G) (s : ℕ) : G :=
  if h : s < 6 then fr.gens11 ⟨s, h⟩ else 1

omit [Finite G] in
theorem sGen_zero (fr : Frame G) : sGen fr 0 = fr.a₁ := by
  simp [sGen, Frame.gens11]

omit [Finite G] in
theorem sGen_one (fr : Frame G) : sGen fr 1 = fr.b₁ := by
  simp [sGen, Frame.gens11]

omit [Finite G] in
theorem sGen_two (fr : Frame G) : sGen fr 2 = fr.a₂ := by
  simp [sGen, Frame.gens11]

omit [Finite G] in
theorem sGen_three (fr : Frame G) : sGen fr 3 = fr.b₂ := by
  simp [sGen, Frame.gens11]

omit [Finite G] in
theorem sGen_four (fr : Frame G) : sGen fr 4 = fr.h₀ := by
  simp [sGen, Frame.gens11]

omit [Finite G] in
theorem sGen_five (fr : Frame G) : sGen fr 5 = fr.σ := by
  simp [sGen, Frame.gens11]

end CFSG.OddStandard.HigherRank.G2Three.Sec1Proof

end

namespace CFSG.KC.G2Three.Sec1T3
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open CFSG.OddStandard.HigherRank.G2Three.Sec1Proof (sGen sGen_zero sGen_one sGen_two sGen_three sGen_four)
open scoped commutatorElement
variable {Γ : Type} [Group Γ] {elt : ℕ → Γ} [Finite Γ] {fr : Frame Γ}

omit [Finite Γ] in
public theorem f14ab_gens (hg : ∀ s < 5, elt (s + 1) = sGen fr s) :
    elt 1 = fr.a₁ ∧ elt 2 = fr.b₁ ∧ elt 3 = fr.a₂ ∧ elt 4 = fr.b₂ ∧ elt 5 = fr.h₀ := by
  have h0 := hg 0 (by norm_num)
  have h1 := hg 1 (by norm_num)
  have h2 := hg 2 (by norm_num)
  have h3 := hg 3 (by norm_num)
  have h4 := hg 4 (by norm_num)
  rw [sGen_zero] at h0
  rw [sGen_one] at h1
  rw [sGen_two] at h2
  rw [sGen_three] at h3
  rw [sGen_four] at h4
  exact ⟨h0, h1, h2, h3, h4⟩

end CFSG.KC.G2Three.Sec1T3
