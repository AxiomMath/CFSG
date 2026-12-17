module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Open.StatedDefs
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder

namespace CFSG.Quasithin.A318P
open CFSG.Open
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

public theorem outer_card_dvd_of_psl_two {S : Type} [Group S] {p f : ℕ}
    (hm : StatedClassicalModel S .PSL 2 p f) :
    Nat.card (Outer S) ∣ f * Nat.gcd 2 (p ^ f - 1) := by
  obtain ⟨⟨hp, -, -⟩, K, _, _, hK, ⟨e⟩⟩ := hm
  exact (CFSG.LocalAnalysis.ComponentInitial.linear_two_outer_order_divisor hp K hK).2 S
    ⟨e.trans (projectiveSpecialLinearGroupEquivStatedProj 2 K).symm⟩

end CFSG.Quasithin.A318P
