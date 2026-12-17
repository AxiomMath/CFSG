module

public import CFSG.Quasithin.Background.A4Four
import CFSG.Quasithin.Background.B2FactorizationResidual
import CFSG.Quasithin.EmptyFaithful.S14117Star

namespace CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isPGroup_imageOTwoQuot {M X : Subgroup G} (hX : IsPGroup 2 X) :
    IsPGroup 2 ↥(imageOTwoQuot M X) := by
  intro u
  obtain ⟨x, hxM, hxX, hu⟩ := mem_imageOTwoQuot_iff.mp u.2
  obtain ⟨k, hk⟩ := hX ⟨x, hxX⟩
  refine ⟨k, Subtype.ext ?_⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h1 : (QuotientGroup.mk (⟨x, hxM⟩ : ↥M) : OTwoQuot M) ^ 2 ^ k = 1 := by
    rw [← QuotientGroup.mk_pow]
    have : (⟨x, hxM⟩ : ↥M) ^ 2 ^ k = 1 := Subtype.ext (by simpa using hk')
    rw [this, QuotientGroup.mk_one]
  show (u : OTwoQuot M) ^ 2 ^ k = 1
  rw [← hu]
  exact h1

end CFSG.Quasithin
