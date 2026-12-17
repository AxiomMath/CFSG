module

public import CFSG.LieType.Universal.Spin.Action
public import CFSG.LieType.Universal.Spin.Forms
public import CFSG.RankThree.OrthogonalInvolutions.Dickson
import CFSG.ClassicalGroups.Orthogonal.RootGroupStabilizerFour
import CFSG.LocalAnalysis.StandardType.GGOppositeRadicalOmegaPlusModel

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.StandardType

public lemma bmsdm_plus_omegaGroup (f ρ : ℕ) (hρ : 3 ≤ ρ) :
    (Spin.spinAction (Spin.quadPlus ρ (GaloisField 2 f))).range =
      CFSG.RankThree.OrthogonalInvolutions.omegaGroup (Spin.quadPlus ρ (GaloisField 2 f))
        (Spin.nondegenerate_polarBilin_quadPlus ρ (GaloisField 2 f)) := by
  apply le_antisymm
  · rw [Spin.range_spinAction_quadPlus (K := GaloisField 2 f) hρ]
    exact CFSG.ClassicalGroups.Orthogonal.elementaryGroup_le_omegaGroup
      (Q := Spin.quadPlus ρ (GaloisField 2 f))
      (Spin.nondegenerate_polarBilin_quadPlus ρ (GaloisField 2 f))
  · intro g hg
    exact MonoidHom.mem_range.mpr
      (CFSG.StandardType.GGOppRadOmega.exists_spinAction_eq_of_mem_omegaGroup_plus
        (K := GaloisField 2 f) hρ hg)

end CFSG.StandardType.ClassicalPosition
