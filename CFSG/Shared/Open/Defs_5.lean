module

public import CFSG.Open.Defs
import CFSG.Mathlib.GroupTheory.Commutator.Basic

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem commutator_eq_of_isQuasisimple {X K : Subgroup Q} (hK : CFSG.Open.IsQuasisimple ↥K)
    (hXK : X ≤ Subgroup.normalizer (K : Set Q))
    (hnc : ¬ X ≤ Subgroup.centralizer (K : Set Q)) : ⁅X, K⁆ = K := by
  have hJK : ⁅X, K⁆ ≤ K := Subgroup.commutator_le.2 fun x hx k hk => by
    rw [commutatorElement_def]
    exact K.mul_mem ((Subgroup.mem_normalizer_iff.1 (hXK hx) k).1 hk) (K.inv_mem hk)
  have hn := normal_subgroupOf_commutator hXK
  rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hK (⁅X, K⁆.subgroupOf K) with hc | htop
  · exfalso
    apply hnc
    have hJcent : ⁅X, K⁆ ≤ Subgroup.centralizer (K : Set Q) := by
      intro j hj k hk
      have hjK : j ∈ K := hJK hj
      have := Subgroup.mem_center_iff.1
        (hc (show (⟨j, hjK⟩ : ↥K) ∈ ⁅X, K⁆.subgroupOf K from (Subgroup.mem_subgroupOf).2 hj))
        ⟨k, hk⟩
      exact congrArg Subtype.val this
    have h1 : ⁅⁅X, K⁆, K⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.2 hJcent
    have h2 : ⁅⁅K, X⁆, K⁆ = ⊥ := by rwa [Subgroup.commutator_comm K X]
    have h3 : ⁅⁅K, K⁆, X⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h2 h1
    have hperf : ⁅K, K⁆ = K := Subgroup.isPerfect_iff.1 ⟨hK.1⟩
    rw [hperf] at h3
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 (by rwa [Subgroup.commutator_comm])
  · exact le_antisymm hJK (by
      intro k hk
      have : (⟨k, hk⟩ : ↥K) ∈ ⁅X, K⁆.subgroupOf K := htop ▸ Subgroup.mem_top _
      exact (Subgroup.mem_subgroupOf).1 this)

end CFSG.LocalAnalysis.GLTheoremB
