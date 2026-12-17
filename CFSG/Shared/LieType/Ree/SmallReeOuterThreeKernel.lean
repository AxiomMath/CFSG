module

public import CFSG.LieType.Ree.SmallReeOuterThreeKernel
public import CFSG.LocalAnalysis.ComponentClassification.LiteratureLocalSmallReeAutCore

namespace CFSG.OddStandard.GH71.S55
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Ree
open CFSG.Walter.Ree.Model
open CFSG.ComponentClassification.LiteratureLocal.SmallRee
variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1))

public theorem ree_fieldAut_uIn (σ : K ≃+* K) (t b c : K) :
    ReeTag.G2.reeGammaFieldAut K a σ (uIn hK t b c) = uIn hK (σ t) (σ b) (σ c) := by
  apply Subtype.ext
  rw [ReeTag.coe_reeGammaFieldAut, uIn_val, uIn_val]
  exact entrywise_smallReeCoord σ.toRingHom t b c

end CFSG.OddStandard.GH71.S55
