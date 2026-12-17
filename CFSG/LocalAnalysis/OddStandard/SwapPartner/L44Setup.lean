module

public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder

public section

namespace CFSG.OddStandard.AltStdSec.SwapPartner

open CFSG.LocalAnalysis.ComponentInitial LinearFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

variable {K : Type*} [Field K]

theorem center_projectiveSL_four (hK : Nat.card K = 4) (z : projectiveSL 4 K)
    (hz : ∀ x : projectiveSL 4 K, x * z = z * x) : z = 1 := by
  obtain ⟨g, rfl⟩ := proj_surjective (n := 4) (K := K) z
  have hg : g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) K) := by
    rw [Subgroup.mem_center_iff]
    intro h
    apply proj_four_injective hK
    rw [map_mul, map_mul]
    exact hz (proj 4 K h)
  have hg1 : g = 1 := by
    have hg' : g ∈ scalars 4 K := by
      rw [scalars_eq_center]
      exact hg
    simpa [SeitzReduction.LinearPilot.scalars_four_eq_bot_of_card_four hK] using hg'
  rw [hg1, map_one]

theorem exists_lift_of_orderOf_seven (hK : Nat.card K = 4) {y : projectiveSL 4 K}
    (hy : orderOf y = 7) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 4) K, proj 4 K g = y ∧
      (g : Matrix (Fin 4) (Fin 4) K) ^ 7 = 1 ∧ (g : Matrix (Fin 4) (Fin 4) K) ≠ 1 := by
  obtain ⟨g, rfl⟩ := proj_surjective (n := 4) (K := K) y
  have hg7 : g ^ 7 = 1 := by
    apply proj_four_injective hK
    rw [map_pow, map_one, ← hy]
    exact pow_orderOf_eq_one (proj 4 K g)
  refine ⟨g, rfl, ?_, ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_pow g 7, hg7, Matrix.SpecialLinearGroup.coe_one]
  · intro hmat
    have hg1 : g = 1 := by
      apply Subtype.ext
      rw [hmat, Matrix.SpecialLinearGroup.coe_one]
    have h1 : orderOf (proj 4 K g) = 1 := by rw [hg1, map_one, orderOf_one]
    omega

section Outer

variable {K : Type} [Field K]

end Outer

end CFSG.OddStandard.AltStdSec.SwapPartner
