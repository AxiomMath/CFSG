module

public import CFSG.LocalAnalysis.SectionRank.CentralLift

public section

namespace CFSG.SectionRank

theorem pRank_le_one_of_isCyclic {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    {S : Subgroup X} (hS : IsCyclic S) : CFSG.Open.pRank p S ≤ 1 := by
  refine pRank_le hp.one_lt fun E hES hE => ?_
  have : IsCyclic E :=
    isCyclic_of_injective (Subgroup.inclusion hES) (Subgroup.inclusion_injective hES)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
  rw [pow_one, ← hg]
  exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hE.2 g g.2)))

end CFSG.SectionRank
