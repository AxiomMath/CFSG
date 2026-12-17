module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.LieType.BorelTits.Basic

namespace CFSG.CGT.PushingUpLit.A78Sp4
open CFSG.ABGLocalTools
variable {G : Type} [Group G]

public theorem pCoreOf_le_of_isSylowOf [Finite G] {R C : Subgroup G} (hR : IsSylowOf 2 R C) :
    CFSG.Open.pCoreOf 2 C ≤ R := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hQ⟩ := hR.exists_sylow_eq_subgroupOf
  have : (CFSG.Open.pCore 2 C).Normal := CFSG.LieType.BorelTits.pCore_normal 2
  have h1 : CFSG.Open.pCore 2 C ≤ (Q : Subgroup C) :=
    IsPGroup.le_sylow_of_normal (CFSG.LieType.BorelTits.pCore_isPGroup 2) Q
  have h2 := Subgroup.map_mono (f := C.subtype) h1
  rw [hQ, Subgroup.map_subgroupOf_eq_of_le hR.le] at h2
  exact h2

end CFSG.CGT.PushingUpLit.A78Sp4
