module

public import CFSG.Blueprint.ChevalleyRootGroups
public import CFSG.LieType.Simplicity.TitsBits
import CFSG.LieType.Chevalley.PinnedBridge

namespace CFSG.StandardType.TableBF4TwoInputs
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Simplicity.TitsBits
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharP K 2]

public theorem hasBits_pinnedX {β : Fin ReeTag.F4.tag.rank → ℤ} (hβ : IsRoot ReeTag.F4.tag β) {a : ℕ}
    (ha : a < ReeTag.F4.tag.rootCertificate.roots.length)
    (hroot : ReeTag.F4.tag.rootCertificate.root a = β) :
    HasBits K ⟨pinnedX ReeTag.F4.tag K β 1, pinnedX_mem_adjointGroup β 1⟩ (pack (eltBits a)) := by
  have h1 := hasBits_eltElement (K := K) ⟨β, hβ⟩
  rw [RootOps.rootPos_eq ha hroot] at h1
  have hs : ((rootOperatorFamily ReeTag.F4.tag).pinnedFamilySign β : K) * 1 = 1 := by
    rw [mul_one]
    rcases (rootOperatorFamily ReeTag.F4.tag).pinnedFamilySign_eq β with h | h <;> rw [h]
    · simp
    · simp [CharTwo.neg_eq]
  have h2 : (rootOperatorFamily ReeTag.F4.tag).eltElement ⟨β, hβ⟩ 1 =
      ⟨pinnedX ReeTag.F4.tag K β 1, pinnedX_mem_adjointGroup β 1⟩ := by
    apply Subtype.ext
    change (rootOperatorFamily ReeTag.F4.tag).eltUnit K ⟨β, hβ⟩ 1 = pinnedX ReeTag.F4.tag K β 1
    rw [(rootOperatorFamily ReeTag.F4.tag).pinnedX_eq_eltUnit K hβ, hs]
  rwa [h2] at h1

end CFSG.StandardType.TableBF4TwoInputs
