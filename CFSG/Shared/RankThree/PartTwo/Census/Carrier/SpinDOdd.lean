module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp
open CFSG.Open
open TauCeti
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.Adapters.RankTwoModelTransports
set_option linter.unusedSectionVars false

public theorem isChevSimple_statedProj_plus_gen {K : Type} [Field K] [Fintype K] (n : ℕ)
    (hn : 4 ≤ n) :
    IsChevSimple (ringChar K) (StatedProj (StatedOmega (StatedQuadPlus n K))) := by
  obtain ⟨f, hp, hcard⟩ := FiniteField.card K (ringChar K)
  let q : PrimePower := ⟨ringChar K, f, hp, f.pos⟩
  have hv : (LieTypeIndex.D n q).Valid := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff]
    exact ⟨hn, not_false⟩
  obtain ⟨φ⟩ := OmegaAux.C.nonempty_ringEquiv_fixedField (K := K) ⟨.D n q, hv⟩ (by
    simp [ValidLieTypeIndex.fieldOrder, q, hcard])
  exact Or.inl ⟨.lie ⟨.D n q, hv⟩, LieTypeIndex.characteristic_D n q,
    ⟨(statedProjCongr (glCongr φ) (CFSG.ClassicalInvolution.Upgrade.map_statedOmega φ
      (CFSG.ClassicalInvolution.Upgrade.statedQuadPlus_comp φ)) (glCongr_statedScalars φ)).trans
      (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid n q hv).symm⟩⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
