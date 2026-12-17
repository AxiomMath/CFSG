module

public import CFSG.Quasithin.Background.B6Defs
import CFSG.Quasithin.Background.E1Invariance

namespace CFSG.Quasithin.Vol2.Ch11.SecB
variable {G : Type} [Group G] [Finite G]

public theorem twoPrimeResidual_le_of_forall {H V : Subgroup G}
    (hHN : H ≤ Subgroup.normalizer (V : Set G))
    (h : ∀ y ∈ H, (∃ k : ℕ, y ^ 2 ^ k = 1) → y ∈ Subgroup.centralizer (V : Set G)) :
    twoPrimeResidual H ≤ H ⊓ Subgroup.centralizer (V : Set G) := by
  obtain ⟨S, hS⟩ := E1.exists_isSylowIn_two H
  have hSC : S ≤ Subgroup.centralizer (V : Set G) := fun s hs => by
    obtain ⟨k, hk⟩ := hS.2.1 ⟨s, hs⟩
    exact h s (hS.1 hs) ⟨k, by simpa using congrArg Subtype.val hk⟩
  refine iInf₂_le (H ⊓ Subgroup.centralizer (V : Set G))
    ⟨inf_le_left, LocalAnalysis.SteinbergBV.ConstantRank.le_normalizer_inf Subgroup.le_normalizer
      (B6.le_normalizer_centralizer hHN), fun h2 => ?_⟩
  exact hS.2.2 (h2.trans (Subgroup.relIndex_dvd_of_le_left H (le_inf hS.1 hSC)))

end CFSG.Quasithin.Vol2.Ch11.SecB
