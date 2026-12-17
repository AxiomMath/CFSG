module

public import CFSG.Quasithin.EmptyFaithful.SBd7Ms

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits

namespace S15223

variable {G : Type} [Group G] [Finite G]

theorem pCoreOf_sup_le {K S I : Subgroup G} (hS : IsSylowTwoOf S I) (hKI : K ≤ I) :
    pCoreOf 2 (K ⊔ S) ≤ S :=
  F53Push.pCoreOf_le_of_sylow
    (ya7_isSylowTwoOf_restrict hS le_sup_right (sup_le hKI hS.1))

omit [Finite G] in
theorem le_normalizer_pCoreOf_sup {K S T H : Subgroup G} (hH : H = K ⊔ T)
    (hTK : T ≤ Subgroup.normalizer (K : Set G)) (hTS : T ≤ Subgroup.normalizer (S : Set G)) :
    H ≤ Subgroup.normalizer (pCoreOf 2 (K ⊔ S) : Set G) := by
  have hK : K ≤ Subgroup.normalizer ((K ⊔ S : Subgroup G) : Set G) :=
    le_sup_left.trans Subgroup.le_normalizer
  have hT : T ≤ Subgroup.normalizer ((K ⊔ S : Subgroup G) : Set G) :=
    fun t ht => Subgroup.inf_normalizer_le_normalizer_sup _ _ ⟨hTK ht, hTS ht⟩
  rw [hH]
  exact (sup_le hK hT).trans (normalizer_le_normalizer_pCoreOf 2 _)

end S15223

end CFSG.Quasithin
