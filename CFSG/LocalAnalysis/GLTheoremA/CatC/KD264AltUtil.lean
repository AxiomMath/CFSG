module

public import CFSG.Open.LocalVocabulary

public section

open Subgroup

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Util

theorem isElemAbelian_range_of_hom {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsMulCommutative G) (hexp : ∀ g : G, g ^ p = 1) (φ : G →* H) :
    CFSG.Open.IsElemAbelian p φ.range := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, ?_⟩
  · obtain ⟨g, hg⟩ := x.2
    obtain ⟨h, hh⟩ := y.2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hg, ← hh, ← map_mul, ← map_mul, hG.is_comm.comm g h]
  · intro x hx
    obtain ⟨g, hg⟩ := hx
    rw [← hg, ← map_pow, hexp g, map_one]

theorem support_mul_subset' {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    (σ * τ).supportFinset ⊆ σ.supportFinset ∪ τ.supportFinset := by
  intro x hx
  rw [Equiv.Perm.mem_supportFinset_iff] at hx
  by_contra h
  simp only [Finset.mem_union, Equiv.Perm.mem_supportFinset_iff, not_or, not_not] at h
  apply hx
  simp [Equiv.Perm.mul_apply, h.1, h.2]

theorem maps_into_of_fix_outside {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (S : Finset α) (hσ : ∀ t, t ∉ S → σ t = t) {t : α} (_ht : t ∈ S) (hσt : σ t ≠ t) :
    σ t ∈ S := by
  by_contra h
  have h1 := hσ (σ t) h
  apply hσt
  exact σ.injective (by rw [h1])

end CFSG.LocalAnalysis.GLTheoremA.KD264Util
