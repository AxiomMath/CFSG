module

public import CFSG.LocalAnalysis.StandardType.GGNbrTableForms
import CFSG.Mathlib.Order.Hom.PowersetCard

namespace CFSG.StandardType
open CFSG.Assembly

public theorem ncd_one_le_of_hasLabel_twD {f : ℕ} {R : Type} [Group R]
    (h : GGHasLabel ⟨.twD, 4, f⟩ R) : 1 ≤ f := by
  unfold GGHasLabel at h
  rw [show CFSG.StandardType.LargeEvenRawDatum ⟨.twD, 4, f⟩ =
      LargeEvenRecipeOmegaMinus 3 (2 ^ f) from rfl] at h
  unfold LargeEvenRecipeOmegaMinus at h
  obtain ⟨K, hK, hKfin, hKcard, -⟩ := h
  have := hK
  have := hKfin
  exact one_le_of_card_field hKcard

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ncd_one_le_of_hasLabel_A {f : ℕ} {R : Type} [Group R]
    (h : GGHasLabel ⟨.A, 5, f⟩ R) : 1 ≤ f := by
  obtain ⟨K, hK, hKfin, hKcard, -⟩ := h
  have := hK
  have := hKfin
  exact one_le_of_card_field hKcard

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ncd_one_le_of_hasLabel_twA {f : ℕ} {R : Type} [Group R]
    (h : GGHasLabel ⟨.twA, 5, f⟩ R) : 1 ≤ f := by
  obtain ⟨K, hK, hKfin, hKcard, -⟩ := h
  have := hK
  have := hKfin
  have h2 : 1 ≤ 2 * f := by
    apply one_le_of_card_field (K := K) (n := 2 * f)
    rw [← pow_mul] at hKcard
    rw [Nat.mul_comm f 2] at hKcard
    exact hKcard
  omega

end CFSG.StandardType
