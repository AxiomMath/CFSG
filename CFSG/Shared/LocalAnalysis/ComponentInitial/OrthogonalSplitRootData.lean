module

public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplitRootData
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightS1T3ParO

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.ComponentInitial
open scoped Pointwise

public theorem s16t3_flag_iff_mem_flag {m : ℕ} {K : Type} [Field K] {i : ℕ}
    {v : Fin m ⊕ Fin m → K} :
    v ∈ s16t3Flag (k := m) (R := Fin m) (K := K) i ↔
      v ∈ CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit.flag m K i := by
  rw [OrthogonalSplit.mem_flag]
  constructor
  · intro hv
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_contra h
      obtain ⟨l, hl, -⟩ := hv (Sum.inr j) h
      exact absurd hl (by simp)
    · by_contra h
      obtain ⟨l, hl, hlt⟩ := hv (Sum.inl j) h
      simp only [Sum.inl.injEq] at hl
      omega
  · rintro ⟨h1, h2⟩ c hc
    rcases c with j | j
    · refine ⟨j, rfl, ?_⟩
      by_contra hlt
      exact hc (h2 j (not_lt.1 hlt))
    · exact absurd (h1 j) hc

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
