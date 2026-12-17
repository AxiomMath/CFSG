module

public import CFSG.Open.QuasithinDefs
import CFSG.Quasithin.Background.TwoReduced
import CFSG.Quasithin.EmptyFaithful.Setting

namespace CFSG.Quasithin.H13.A6
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

public theorem pCoreOf_le_of_sylow (hT : quasithinIsSylowTwo T) {H : Subgroup G} (hTH : T ≤ H) :
    pCoreOf 2 H ≤ T := by
  obtain ⟨P, hP⟩ := exists_sylow_of_quasithinIsSylowTwo hT
  have := pCoreOf_two_le_sylow H P (hP ▸ hTH)
  rwa [hP] at this

end CFSG.Quasithin.H13.A6

namespace CFSG.Quasithin.H13
open CFSG.Open
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pCoreOf_le_of_le_normalizer {T I : Subgroup G} (hT : quasithinIsSylowTwo T)
    (hTI : T ≤ Subgroup.normalizer (I : Set G)) : pCoreOf 2 I ≤ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS⟩ := CFSG.Quasithin.exists_sylow_of_quasithinIsSylowTwo hT
  have hTP : T ≤ Subgroup.normalizer (pCoreOf 2 I : Set G) :=
    hTI.trans (LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 I)
  have hsup : IsPGroup 2 ↥(T ⊔ pCoreOf 2 I) :=
    IsPGroup.to_sup_of_normal_right' (hS ▸ S.isPGroup) (LieType.BorelTits.pCoreOf_isPGroup 2 I)
      hTP
  have hmax : T ⊔ pCoreOf 2 I = T := by
    have := S.maximal_isPGroup.eq_of_ge hsup (by rw [hS]; exact le_sup_left)
    rwa [hS] at this
  rw [← hmax]
  exact le_sup_right

end CFSG.Quasithin.H13
