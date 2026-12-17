module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

public section

namespace CFSG.Monster.Schur.M24

open TauCeti

abbrev pres : GroupPresentation := SporadicName.M24.presentation

end CFSG.Monster.Schur.M24

end

namespace CFSG.LocalAnalysis.GLTheoremA.S265

public theorem two_pow_card {q : TauCeti.PrimePower} (hp : q.p = 2) :
    ∃ f, 1 ≤ f ∧ q.card = 2 ^ f :=
  ⟨q.exponent, q.exponent_pos, by rw [TauCeti.PrimePower.card_def, hp]⟩

end CFSG.LocalAnalysis.GLTheoremA.S265
