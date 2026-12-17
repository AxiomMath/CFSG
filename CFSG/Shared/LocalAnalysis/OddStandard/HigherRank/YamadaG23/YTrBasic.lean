module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Y54Defs
import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.YTrBasic

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem y54_mem_P' (s : Setting3 G L) {p : G} (hp : p ∈ f4P s) :
    p ∈ s.fr.F ∨ ∃ f ∈ s.fr.F, p = f * s.t := by
  have htt : s.t * s.t = 1 := by rw [← pow_two, ← s.t_order]; exact pow_orderOf_eq_one s.t
  rw [show f4P s = Subgroup.closure ((s.fr.F : Set G) ∪ (Subgroup.zpowers s.t : Set G)) from
    Subgroup.sup_eq_closure _ _] at hp
  refine Subgroup.closure_induction (p := fun p _ => p ∈ s.fr.F ∨ ∃ f ∈ s.fr.F, p = f * s.t)
    ?_ ?_ ?_ ?_ hp
  · intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rcases Int.emod_two_eq_zero_or_one n with h2 | h2
      · left
        have h2' : n % ((2 : ℕ) : ℤ) = 0 := h2
        rw [show s.t ^ n = 1 by rw [← zpow_mod_orderOf s.t n, s.t_order, h2']; simp]
        exact s.fr.F.one_mem
      · right
        have h2' : n % ((2 : ℕ) : ℤ) = 1 := h2
        exact ⟨1, s.fr.F.one_mem, by
          rw [show s.t ^ n = s.t by rw [← zpow_mod_orderOf s.t n, s.t_order, h2']; simp,
            one_mul]⟩
  · exact Or.inl s.fr.F.one_mem
  · intro x y _ _ hx hy
    rcases hx with hx | ⟨b, hb, rfl⟩
    · rcases hy with hy | ⟨c, hc, rfl⟩
      · exact Or.inl (s.fr.F.mul_mem hx hy)
      · exact Or.inr ⟨x * c, s.fr.F.mul_mem hx hc, by group⟩
    · rcases hy with hy | ⟨c, hc, rfl⟩
      · refine Or.inr ⟨b * y, s.fr.F.mul_mem hb hy, ?_⟩
        calc b * s.t * y = b * (s.t * y) := by group
          _ = b * (y * s.t) := by rw [← s3_comm_t_of_mem_L s (y54_F_le_L s hy)]
          _ = b * y * s.t := by group
      · refine Or.inl ?_
        rw [show b * s.t * (c * s.t) = b * c by
          calc b * s.t * (c * s.t) = b * (s.t * c) * s.t := by group
            _ = b * (c * s.t) * s.t := by rw [← s3_comm_t_of_mem_L s (y54_F_le_L s hc)]
            _ = b * c * (s.t * s.t) := by group
            _ = b * c := by rw [htt, mul_one]]
        exact s.fr.F.mul_mem hb hc
  · intro x _ hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact Or.inl (s.fr.F.inv_mem hx)
    · refine Or.inr ⟨b⁻¹, s.fr.F.inv_mem hb, ?_⟩
      have htb : s.t * b⁻¹ = b⁻¹ * s.t :=
        (s3_comm_t_of_mem_L s (y54_F_le_L s (s.fr.F.inv_mem hb))).symm
      calc (b * s.t)⁻¹ = s.t⁻¹ * b⁻¹ := mul_inv_rev b s.t
        _ = s.t * b⁻¹ := by rw [inv_eq_of_mul_eq_one_right htt]
        _ = b⁻¹ * s.t := htb

end CFSG.OddStandard.HigherRank.YamadaG23
