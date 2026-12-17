module

import CFSG.RankThree.PartTwo.Sec6.Item612Basic
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore

public section

namespace CFSG.RankThree.PartTwo.Sec8

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo

namespace Hering88

theorem commutator_inf_le {G : Type} [Group G] (M K : Subgroup G) : ⁅M ⊓ K, K⁆ ≤ K := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  have hgK : g ∈ K := (Subgroup.mem_inf.mp hg).2
  simp only [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem hgK hh) (K.inv_mem hgK)) (K.inv_mem hh)

end Hering88

end CFSG.RankThree.PartTwo.Sec8
