module

public import CFSG.LocalAnalysis.ComponentClassification.HSFLitL2Model
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.ComponentClassification.HSFLit.L2KD

public theorem mem_R8_of_bits : ∀ u : (ZMod 8)ˣ, ∀ b : ZMod 8, dbit8 b = 0 → fbit8 u = 0 →
    aff8 u b ∈ R8 := by decide

end CFSG.ComponentClassification.HSFLit.L2KD

namespace CFSG.ComponentClassification.HSFLit.L2KD

public theorem fbit8_eq (u : ZMod 8) : fbit8 u = 0 ∨ fbit8 u = 1 := by
  unfold fbit8
  split_ifs <;> simp

end CFSG.ComponentClassification.HSFLit.L2KD

namespace CFSG.ComponentClassification.HSFLit.L2KD

public theorem mul_k8_mem_R8 : ∀ u : (ZMod 8)ˣ, ∀ b : ZMod 8, dbit8 b = 0 → fbit8 u = 1 →
    aff8 u b * k8 ∈ R8 := by decide

end CFSG.ComponentClassification.HSFLit.L2KD

namespace CFSG.ComponentClassification.HSFLit.KD46

public theorem conj_k8_odd : ∀ u b, dbit8 b = 1 → aff8 u b * k8 * (aff8 u b)⁻¹ ≠ k8 := by
  intro u b
  simp only [aff8_inv, aff8_mul, k8]
  revert u b
  decide

end CFSG.ComponentClassification.HSFLit.KD46
