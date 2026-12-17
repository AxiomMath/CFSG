module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5S888PH1

public section

open Subgroup

namespace CFSG.OddStandard.SmallF3.Omega

variable {G : Type} [Group G] {z : G} {K : Fin 4 → Subgroup G}

theorem twoCoreIn_eq_inf [Finite G] (hq : Sec5B517Quad K z) (i : Fin 4) :
    twoCoreIn (K i) = Sec5B517Q8 hq ⊓ K i := by
  refine le_antisymm ?_ ?_
  · intro u hu
    have huK : u ∈ K i := twoCoreIn_le (K i) hu
    have huAll : u ∈ Sec5B517All K := s888b3a_mem_all_of_mem huK
    have hpow : ∃ m : ℕ, u ^ (2 ^ m) = 1 := by
      obtain ⟨m, hm⟩ := isPGroup_twoCoreIn (K i) ⟨u, hu⟩
      exact ⟨m, by
        simpa using congrArg (fun y : ↥(twoCoreIn (K i)) => (y : G)) hm⟩
    have huQ : u ∈ Sec5B517Q8 hq := by
      have h := (Sec5B517Quad.mem_core_iff hq).mpr ⟨huAll, hpow⟩
      rwa [hq.core_eq] at h
    exact (mem_inf_K_iff hq i).mpr ⟨huK, Sec5B517Q8.pow_four hq huQ⟩
  · intro u hu
    refine le_twoCoreIn_of_normal inf_le_right ?_ ?_ hu
    · intro x
      refine ⟨2, Subtype.ext ?_⟩
      have hx4 : (x : G) ^ 4 = 1 := ((mem_inf_K_iff hq i).mp x.2).2
      simpa using hx4
    · rw [Subgroup.normal_subgroupOf_iff inf_le_right]
      intro h k hh hk
      exact ⟨Sec5B517Q8.conj_mem hq (s888b3a_mem_all_of_mem hk) hh.1,
        (K i).mul_mem ((K i).mul_mem hk hh.2) ((K i).inv_mem hk)⟩

end CFSG.OddStandard.SmallF3.Omega
