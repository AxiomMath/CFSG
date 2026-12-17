module

public import CFSG.LocalAnalysis.StandardType.GGQTwoBCDefs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.SpecificGroups.ZGroup

namespace CFSG.StandardType

public lemma ggQ2xE8_refl_apply {n : ℕ} (c : GGBCV n) (hc : c ⬝ᵥ c ≠ 0) (v : GGBCV n) :
    ggBCRefl c hc v = v + ((c ⬝ᵥ c) * (c ⬝ᵥ v)) • c := by
  have hcast : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
  have hcc : c ⬝ᵥ c * (c ⬝ᵥ c) = 1 := hcast _ hc
  have hinv : (c ⬝ᵥ c)⁻¹ = c ⬝ᵥ c := inv_eq_of_mul_eq_one_right hcc
  change Module.preReflection c ((2 / (c ⬝ᵥ c)) • ggBCDot c) v =
    v + ((c ⬝ᵥ c) * (c ⬝ᵥ v)) • c
  change v - (((2 / (c ⬝ᵥ c)) • ggBCDot c) v) • c =
    v + ((c ⬝ᵥ c) * (c ⬝ᵥ v)) • c
  rw [div_eq_mul_inv, hinv]
  rw [show (((2 * (c ⬝ᵥ c)) • ggBCDot c) v) = (2 * (c ⬝ᵥ c)) * (c ⬝ᵥ v) by
    rw [LinearMap.smul_apply, ggQ2x_ggBCDot_apply, smul_eq_mul]]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ggQ2x_coord (v i) (c i) (c ⬝ᵥ c) (c ⬝ᵥ v)

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_neg_one_smul_neg {n : ℕ} (x : GGBCV n) :
    (-1 : ZMod 3) • (-x) = x := by
  ext i
  rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  exact ggQ2x_neg_one_mul_neg (x i)

end CFSG.StandardType
