module

public import CFSG.LieType.Universal.Spin.Action
public import CFSG.LieType.Universal.Spin.Forms
public import CFSG.RankThree.OrthogonalInvolutions.Dickson
import CFSG.ClassicalGroups.Orthogonal.RootGroupStabilizerFour
import CFSG.LocalAnalysis.StandardType.GGOppositeRadicalOmegaMinusModel

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.StandardType

public lemma bmsdm_minus_range_of_four (ρ f : ℕ) (hρ : 4 ≤ ρ) (β γ : GaloisField 2 f)
    (hirr : ∀ s : GaloisField 2 f, s ^ 2 + β * s + γ ≠ 0) :
    (Spin.spinAction (Spin.quadMinus ρ (GaloisField 2 f) β γ)).range =
      CFSG.RankThree.OrthogonalInvolutions.omegaGroup (Spin.quadMinus ρ (GaloisField 2 f) β γ)
        (Spin.nondegenerate_polarBilin_quadMinus_of_finite ρ (GaloisField 2 f) hirr) := by
  apply le_antisymm
  · rw [Spin.range_spinAction_quadMinus (K := GaloisField 2 f) hρ hirr]
    exact CFSG.ClassicalGroups.Orthogonal.elementaryGroup_le_omegaGroup
      (Q := Spin.quadMinus ρ (GaloisField 2 f) β γ)
      (Spin.nondegenerate_polarBilin_quadMinus_of_finite ρ (GaloisField 2 f) hirr)
  · intro g hg
    exact MonoidHom.mem_range.mpr
      (CFSG.StandardType.GGOppRadOmega.exists_spinAction_eq_of_mem_omegaGroup_minus
        (K := GaloisField 2 f) hirr hρ hg)

end CFSG.StandardType.ClassicalPosition
