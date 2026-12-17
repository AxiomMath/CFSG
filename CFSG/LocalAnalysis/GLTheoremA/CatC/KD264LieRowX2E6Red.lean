module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieRowX2E6Rank0

public section

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X2E6

open CFSG.Open CFSG.HardMathSupport.Solomon.Coordinator

theorem isElemAbelian_of_mulEquiv {S : Type} [Group S] [Finite S]
    (V : Subgroup (MulAut S)) (φ : V ≃* Multiplicative (Fin 6 → ZMod 3)) :
    IsElemAbelian 3 V := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · apply φ.injective
    rw [map_mul, map_mul, mul_comm]
  · have h : (⟨x, hx⟩ : V) ^ 3 = 1 := by
      apply φ.injective
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_one]
      exact three_nsmul_eq_zero_coords _
    exact congrArg Subtype.val h

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X2E6

end
