module

public import CFSG.Open.BenderStronglyEmbeddedMilestoneDefs
import CFSG.Mathlib.GroupTheory.Nilpotent

namespace CFSG.CGT.PushingUpLit.STT
open CFSG
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

public theorem isSolvable_centralizer_of_borel {q k : ℕ} (h : fusionBenderBorel G q k) {z : G}
    (hz : orderOf z = 2) : Group.IsSolvable ↥(Subgroup.centralizer ({z} : Set G)) := by
  have hzp : IsPGroup 2 (Subgroup.zpowers z) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hz, pow_one]
  obtain ⟨Q, hQ⟩ := IsPGroup.exists_le_sylow hzp
  have hzQ : z ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers z)
  obtain ⟨⟨-, -, hodd⟩, ⟨D, hDc, -, -, hsup⟩, -, -, -⟩ := h Q
  have hzM : z ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) := Subgroup.le_normalizer hzQ
  have hCM : Subgroup.centralizer ({z} : Set G) ≤
      Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
    intro g hg
    by_contra hgM
    have h1 := hodd g hgM
    have hg' : z * g = g * z := Subgroup.mem_centralizer_iff.mp hg z (Set.mem_singleton z)
    have hzi : z ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) ⊓
        (Subgroup.normalizer ((Q : Subgroup G) : Set G)).map (MulAut.conj g⁻¹).toMonoidHom := by
      refine ⟨hzM, z, hzM, ?_⟩
      change g⁻¹ * z * g⁻¹⁻¹ = z
      rw [inv_inv, mul_assoc, hg', ← mul_assoc, inv_mul_cancel, one_mul]
    have h2 := Subgroup.orderOf_dvd_natCard _ hzi
    rw [hz] at h2
    exact (Nat.not_even_iff_odd.mpr h1) (even_iff_two_dvd.mpr h2)
  have hsolv : Group.IsSolvable ↥(Subgroup.normalizer ((Q : Subgroup G) : Set G)) := by
    rw [← hsup]
    exact isSolvable_sup_of_cyclic Q.isPGroup hDc hsup
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hCM)

end CFSG.CGT.PushingUpLit.STT
