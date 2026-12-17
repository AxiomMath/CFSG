module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_10_12

public section

namespace CFSG.BenderSuzuki.Background

open CFSG.BenderSuzuki.External CFSG.BenderSuzuki.MatrixGroups
open scoped Matrix
open scoped commutatorElement

universe u

theorem hermitianUnipotent_commutator_fst
    {K : Type u} [Field K] {n : ℕ} (J : HermitianForm n K)
    (z w : hermitianUnipotentCoord J) : (⁅z, w⁆).1.1 = 0 := by
  rw [hermitianUnipotent_commutator]

end CFSG.BenderSuzuki.Background
