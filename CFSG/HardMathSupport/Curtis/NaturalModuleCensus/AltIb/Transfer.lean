module

public import CFSG.LocalAnalysis.AGLEmbedding.ToralCensusNodeGroup
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb

open CFSG.AGLEmbedding.ToralCensus

theorem eq_one_of_commute_of_perfect_of_not_sq_dvd {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : ¬ p ^ 2 ∣ Nat.card G) {V : Subgroup G} (hV : ⁅V, V⁆ = V)
    (hpV : p ∣ Nat.card V) {y : G} (hyp : y ^ p = 1) (hy : ∀ v ∈ V, v * y = y * v) :
    y = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : ∀ Q : Subgroup G, Q ≤ V → IsPGroup p Q → IsCyclic Q := fun Q _ hQ =>
    isCyclic_of_pGroup_of_not_sq_dvd hp hG hQ
  have hcycT : ∀ Q : Subgroup G, Q ≤ ⊤ → IsPGroup p Q → IsCyclic Q := fun Q _ hQ =>
    isCyclic_of_pGroup_of_not_sq_dvd hp hG hQ
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := V) p hpV
  have hr' : orderOf (r : G) = p := by rw [Subgroup.orderOf_coe]; exact hr
  have hyr : y ∈ Subgroup.zpowers (r : G) :=
    mem_zpowers_of_commute_of_pow hcycT trivial trivial (hy r r.2).symm hyp hr'
  have hyV : y ∈ V := (Subgroup.zpowers_le.2 r.2) hyr
  exact eq_one_of_commute_of_perfect_cyclic hp hV hcyc hyV (fun a ha => hy a ha) hyp

end CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb
