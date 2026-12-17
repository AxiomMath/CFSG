module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.LyAssembly
public import CFSG.Adapters.ProjectiveSpecialLinear

public section

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.L128

open Subgroup CFSG CFSG.Blueprint

section LyJ

open Certificates.certificate3085 (lySeed)

theorem all_involutions_conj :
    ∀ u : CFSG.Sporadic.Ly.J lySeed, orderOf u = 2 → ∃ c : CFSG.Sporadic.Ly.J lySeed, u = c * ClassicalInvolution.LyProof.zJ * c⁻¹ := by
  obtain ⟨hSp, hidx⟩ := ClassicalInvolution.LyProof.S_sylow
  obtain ⟨-, hcover⟩ := ClassicalInvolution.LyProof.S_facts
  have key := ClassicalInvolution.cover_of_sylow (⊤ : Subgroup (CFSG.Sporadic.Ly.J lySeed))
    ClassicalInvolution.LyProof.SJ hSp hidx ClassicalInvolution.LyProof.zJ (fun s hs hord => by
    have hss : s * s = 1 := by
      have := pow_orderOf_eq_one s
      rwa [hord, pow_two] at this
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord
      exact absurd hord (by norm_num)
    obtain ⟨C, hC⟩ := hcover s hs hss hs1
    exact ⟨C, Subgroup.mem_top C, hC⟩)
  intro u hu
  obtain ⟨c, -, hc⟩ := key u (Subgroup.mem_top u) hu
  exact ⟨c, hc⟩

end LyJ

end CFSG.GH74.GLS.Stage2.Bender.Thm2.L128
