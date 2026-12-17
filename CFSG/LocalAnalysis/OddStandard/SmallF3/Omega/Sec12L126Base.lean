module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Sylow
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3L310Conj

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec126_exists_conj_le [Finite G] {S H K : Subgroup G} (hS : IsSylow2Of S H)
    (hK : IsPGroup 2 K) (hKH : K ≤ H) : ∃ c ∈ H, ∀ k ∈ K, c * k * c⁻¹ ∈ S := by
  obtain ⟨Q, hQ, hKQ⟩ := sec68_exists_sylow_ge hK hKH
  obtain ⟨a, haH, ha⟩ := hS.exists_conj_mem hQ
  refine ⟨a⁻¹, inv_mem haH, fun k hk => ?_⟩
  simpa using (ha k).1 (hKQ hk)

end CFSG.OddStandard.SmallF3.Omega
