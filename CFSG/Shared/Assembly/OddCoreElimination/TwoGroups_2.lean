module

public import CFSG.Open.LocalVocabulary
import CFSG.Assembly.OddCoreElimination.Transfer
import CFSG.Assembly.OddCoreElimination.TwoGroups
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.NormalFourGeometry
import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.Assembly.Dichotomy
variable {G : Type*} [Group G] [Finite G]

public theorem pRank_centralizer_conj_le (g x : G) :
    pRank 2 (Subgroup.centralizer ({g⁻¹ * x * g} : Set G)) ≤
      pRank 2 (Subgroup.centralizer ({x} : Set G)) := by
  have h := tt_map_conj_centralizer_le g⁻¹ (g⁻¹ * x * g)
  have hx : (MulAut.conj g⁻¹⁻¹).toMonoidHom (g⁻¹ * x * g) = x := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hx] at h
  exact (CFSG.SectionRank.pRank_le_map one_lt_two _ (MulEquiv.injective _) _).trans
    (CFSG.SectionRank.pRank_mono one_lt_two h)

end CFSG.Assembly.Dichotomy
