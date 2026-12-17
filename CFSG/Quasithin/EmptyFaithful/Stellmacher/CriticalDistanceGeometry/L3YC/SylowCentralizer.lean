module

public import CFSG.Quasithin.EmptyFaithful.S153Plus
public import CFSG.Quasithin.EmptyFaithful.S153Baum
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique
open scoped Pointwise

namespace Stellmacher.CD.L3YC

variable {G : Type} [Group G] [Finite G]

theorem isSylowTwoOf_centralizer_singleton (h11 : StageLemma14111) {T Mc M V₁ V₂ : Subgroup G}
    {t : G} (h : Hyp153 G T Mc M) (D : Decomp153 T M V₁ V₂ t) {c : G} (hc : c ∈ V₁) (hc1 : c ≠ 1)
    (hcS : c ∈ Subgroup.centralizer ((Sgp153 T V₁ : Subgroup G) : Set G))
    (hcard : Nat.card ↥(V₁ ⊓ Subgroup.centralizer ((Sgp153 T V₁ : Subgroup G) : Set G)) = 2) :
    IsSylowTwoOf (Sgp153 T V₁) (Subgroup.centralizer ({c} : Set G)) := by
  have h3 := (h.lemma_15_3_6 h11 D).2.2.1
  have hK := ComponentClassification.GrSLit.HeSN.eq_zpowers_of_card_two hcard ⟨hc, hcS⟩ hc1
  rw [hK, centralizer_zpowers'] at h3
  exact h3

omit [Finite G] in
theorem isSylowTwoOf_centralizer_conj {S : Subgroup G} {c : G}
    (hS : IsSylowTwoOf S (Subgroup.centralizer ({c} : Set G))) {g : G}
    (hg : g ∈ Subgroup.normalizer (S : Set G)) :
    IsSylowTwoOf S (Subgroup.centralizer ({g * c * g⁻¹} : Set G)) := by
  have hSf := map_conj_eq_self hg
  have hHf := map_centralizer_singleton_conj c g
  refine ⟨?_, hS.2.1, ?_⟩
  · rw [← hHf, ← hSf]
    exact Subgroup.map_mono hS.1
  · have : S.relIndex (Subgroup.centralizer ({g * c * g⁻¹} : Set G)) =
        S.relIndex (Subgroup.centralizer ({c} : Set G)) := by
      calc S.relIndex (Subgroup.centralizer ({g * c * g⁻¹} : Set G))
          = (S.map (MulAut.conj g).toMonoidHom).relIndex
              ((Subgroup.centralizer ({c} : Set G)).map (MulAut.conj g).toMonoidHom) := by
            rw [hSf, hHf]
        _ = _ := Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective
    change ¬ 2 ∣ S.relIndex (Subgroup.centralizer ({g * c * g⁻¹} : Set G))
    rw [this]
    exact hS.2.2

end Stellmacher.CD.L3YC

end CFSG.Quasithin
