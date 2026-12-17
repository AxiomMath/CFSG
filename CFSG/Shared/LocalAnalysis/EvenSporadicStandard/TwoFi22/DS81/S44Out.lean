module

public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoFi22.DS81.S44Glue2
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoFi22.DS81.S44Out

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81.S44
open Subgroup
open MulAction
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem normClass_eq_image {E : Subgroup G} (x : ↥E) :
    normClass E (x : G) = Subtype.val '' orbit (XE E) x := by
  ext y
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨actN E ⟨n, hn⟩ x, ⟨⟨actN E ⟨n, hn⟩, ⟨⟨n, hn⟩, rfl⟩⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨m, ⟨n, rfl⟩⟩, rfl⟩, rfl⟩
    exact ⟨n, n.2, rfl⟩

end CFSG.EvenSporadicStandard.TwoFi22.DS81.S44
