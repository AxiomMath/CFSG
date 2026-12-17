module

public import CFSG.LocalAnalysis.StandardType.GGQTwoSUOrder
public import CFSG.RankThree.PartOne.KF.ClsSUUpper
public import CFSG.LocalAnalysis.SeitzReduction.UnitaryPilotBlocks
public import CFSG.ClassicalInvolution.Phan.Defs
public import CFSG.Open.StatedAPI
public import CFSG.Assembly.QuasithinDefs
public import CFSG.Quasithin.Background.Basic
public import CFSG.RankThree.GroupTheory.SteinbergBYSectionNineResidual
public import CFSG.RankThree.LocalRank.SelectorCases
public import CFSG.RankThree.PartOne.Assembly
public import CFSG.RankThree.PartOne.S10.ThetaContract
public import CFSG.RankThree.PartOne.S12.InputsBase
public import CFSG.RankThree.PartTwo.Census.Classical.EvenUnitary

public section

namespace CFSG.StandardType.QTwo

open CFSG.ClassicalInvolution.Phan CFSG.ClassicalInvolution.Balance.StrongBalance.Unitary
open CFSG.LocalAnalysis.ComponentInitial

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem qTwoS34_coordBlockSU_inf {N : ℕ} (A B : Finset (Fin N)) :
    coordBlockSU K 2 1 A ⊓ coordBlockSU K 2 1 B = coordBlockSU K 2 1 (A ∩ B) := by
  ext g
  simp only [Subgroup.mem_inf, mem_coordBlockSU_iff]
  constructor
  · rintro ⟨hA, hB⟩ i j hij
    rcases hij with hi | hj
    · by_cases hiA : i ∈ A
      · exact hB i j (Or.inl fun h => hi (Finset.mem_inter.mpr ⟨hiA, h⟩))
      · exact hA i j (Or.inl hiA)
    · by_cases hjA : j ∈ A
      · exact hB i j (Or.inr fun h => hj (Finset.mem_inter.mpr ⟨hjA, h⟩))
      · exact hA i j (Or.inr hjA)
  · intro h
    refine ⟨?_, ?_⟩ <;> intro i j hij
    · exact h i j (hij.elim (fun hi => Or.inl fun hmem => hi (Finset.mem_inter.mp hmem).1)
        (fun hj => Or.inr fun hmem => hj (Finset.mem_inter.mp hmem).1))
    · exact h i j (hij.elim (fun hi => Or.inl fun hmem => hi (Finset.mem_inter.mp hmem).2)
        (fun hj => Or.inr fun hmem => hj (Finset.mem_inter.mp hmem).2))

end CFSG.StandardType.QTwo

end
