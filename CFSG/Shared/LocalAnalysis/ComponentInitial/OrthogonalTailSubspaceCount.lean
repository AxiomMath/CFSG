module

public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelCoordinates
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightS1T3ParO
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailSubspaceCount

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open scoped Pointwise Matrix

public theorem s16t3_symm_mem_tailFlag_iff {K : Type} [Field K] {r : ℕ}
    (v : Fin r ⊕ Fin r ⊕ Fin 2 → K) (i : ℕ) :
    (tailModelEquiv r K (Fin 2)).symm v ∈ tailFlag K (Fin 2 → K) r i ↔
      v ∈ s16t3Flag (k := r) (R := Fin r ⊕ Fin 2) (K := K) i := by
  rw [mem_tailFlag_iff, CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit.mem_flag]
  have c1 : ∀ j : Fin r,
      ((tailModelEquiv r K (Fin 2)).symm v).1 (Sum.inr j) = v (Sum.inr (Sum.inl j)) :=
    fun _ => rfl
  have c2 : ∀ j : Fin r,
      ((tailModelEquiv r K (Fin 2)).symm v).1 (Sum.inl j) = v (Sum.inl j) :=
    fun _ => rfl
  have c3 : ∀ j : Fin 2,
      ((tailModelEquiv r K (Fin 2)).symm v).2 j = v (Sum.inr (Sum.inr j)) :=
    fun _ => rfl
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ c hc
    rcases c with j | j
    · by_cases hj : (j : ℕ) < i
      · exact ⟨j, rfl, hj⟩
      · exact absurd (by rw [← c2 j]; exact h2 j (not_lt.1 hj)) hc
    · rcases j with j | j
      · exact absurd (by rw [← c1 j]; exact h1 j) hc
      · have h3j : ((tailModelEquiv r K (Fin 2)).symm v).2 j = 0 := by
          simpa using congrFun h3 j
        exact absurd (by rw [← c3 j]; exact h3j) hc
  · intro hv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      by_contra h
      obtain ⟨l, hl, -⟩ := hv (Sum.inr (Sum.inl j)) h
      exact absurd hl (by simp)
    · intro j hj
      by_contra h
      obtain ⟨l, hl, hlt⟩ := hv (Sum.inl j) h
      simp only [Sum.inl.injEq] at hl
      omega
    · funext j
      show ((tailModelEquiv r K (Fin 2)).symm v).2 j = 0
      by_contra hj
      have hvj : v (Sum.inr (Sum.inr j)) ≠ 0 := fun h0 => hj (by rw [c3 j, h0])
      obtain ⟨l, hl, -⟩ := hv (Sum.inr (Sum.inr j)) hvj
      exact absurd hl (by simp)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
