module

public import Certificates.Certificate291130
public import CFSG.Monster.Existence.BabyOrder

public section

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary.BScal

open CFSG.Blueprint CFSG.RankThree.PartOne.KS.ScalFive

theorem bKernelTrivial
    (E : Type) [Group E] [Finite E] [Group.IsPerfect E] (π : E →* NativeSporadic.B)
    (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E) (hpg : IsPGroup 5 π.ker) :
    π.ker = ⊥ := by
  obtain ⟨q, z, s, t, h⟩ := Certificates.certificate291130
  exact h.kernelTrivial fiveSm_ne_one (by decide) (by decide) factorization_card_B_five.le π hπ hC
    hpg

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary.BScal
