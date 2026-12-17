module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront09b
import CFSG.HardMathSupport.Cooperstein.Proving.PCoreSup
import CFSG.RankThree.GroupTheory.SteinbergBMCrossPrimeLocalCore

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_pCoreOf_I9 {H : Subgroup G} {h o : G} (hh : h ∈ H)
    (ho : o ∈ pCoreOf 2 (F09.I9 H)) : h * o * h⁻¹ ∈ pCoreOf 2 (F09.I9 H) := by
  have hHI : H ≤ normalizer (F09.I9 H : Set G) :=
    CFSG.RankThree.GroupTheory.SteinbergBM.le_normalizer_inSubgroup_pPrimeCore 3 H
  exact CFSG.HardMathSupport.Cooperstein.Proving.conj_mem_pCoreOf (hHI hh) ho

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
