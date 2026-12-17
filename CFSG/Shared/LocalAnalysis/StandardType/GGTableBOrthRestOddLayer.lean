module

public import CFSG.LocalAnalysis.StandardType.GGSixAutSteinbergTrialityModel
import CFSG.LocalAnalysis.StandardType.GGTableBOrthRestOddLayer

namespace CFSG.StandardType.OPlusEight
open CFSG.StandardType.Triality
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open scoped Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem center_om8_eq_bot : Subgroup.center (Om8 K) = ⊥ := by
  obtain ⟨hnd, -⟩ := regular_coordinateQuadPlus (K := K) (n := 4) (by norm_num)
  obtain ⟨-, hc, -⟩ := OrthRestOdd.orthDerived_facts (coordinateQuadPlus 4 K) hnd
    (by rw [Module.finrank_fin_fun]; norm_num)
  let φ : Om8 K ≃* CFSG.RankThree.Classical2.orthDerived (coordinateQuadPlus 4 K) :=
    CFSG.RankThree.PartOne.KCOrthComm.matrixDerivedEquiv (coordinateQuadPlus 4 K)
  rw [eq_bot_iff]
  intro z hz
  have hz' : φ z ∈ Subgroup.center
      (CFSG.RankThree.Classical2.orthDerived (coordinateQuadPlus 4 K)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨y, rfl⟩ := φ.surjective g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]
  rw [hc, Subgroup.mem_bot] at hz'
  exact (Subgroup.mem_bot).mpr (φ.injective (by rw [hz', map_one]))

end CFSG.StandardType.OPlusEight
