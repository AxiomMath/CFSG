module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Totient`

Lemmas about notions from `Mathlib.Data.Nat.Totient` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem relIndex_centralizer_normalizer_dvd_totient {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) [IsCyclic P] :
    (Subgroup.centralizer (P : Set G)).relIndex (Subgroup.normalizer (P : Set G)) ∣
      (Nat.card P).totient := by
  have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective
    P.normalizerMonoidHom)
  rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex,
    IsCyclic.card_mulAut] at key
  exact key

end CFSG
