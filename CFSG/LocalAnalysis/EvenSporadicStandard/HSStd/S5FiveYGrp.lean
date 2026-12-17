module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.S5FiveGood
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.GroupTheory.ABGLocalTools.Constraint

public section

namespace CFSG.EvenSporadicStandard.HSStd.FiveY

open Subgroup

section Commuting

variable {G : Type*} [Group G] {H K : Subgroup G}

theorem commute_subtype (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) (m : ↥H) (n : ↥K) :
    Commute (H.subtype m) (K.subtype n) :=
  hc m m.2 n n.2

theorem sup_eq_range_noncommCoprod (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) :
    H ⊔ K = (MonoidHom.noncommCoprod H.subtype K.subtype (commute_subtype hc)).range := by
  apply le_antisymm
  · refine sup_le (fun h hh => ⟨(⟨h, hh⟩, 1), ?_⟩) (fun k hk => ⟨(1, ⟨k, hk⟩), ?_⟩)
    · simp [MonoidHom.noncommCoprod_apply]
    · simp [MonoidHom.noncommCoprod_apply]
  · rintro _ ⟨⟨h, k⟩, rfl⟩
    rw [MonoidHom.noncommCoprod_apply]
    exact mul_mem (Subgroup.mem_sup_left h.2) (Subgroup.mem_sup_right k.2)

end Commuting

section Centralizers

variable {X : Type*} [Group X]

theorem card_inf_centralizer_conj (M : Subgroup X) {g : X} (hg : g ∈ M) (x : X) :
    Nat.card ↥(M ⊓ centralizer ({g * x * g⁻¹} : Set X)) =
      Nat.card ↥(M ⊓ centralizer ({x} : Set X)) := by
  refine Nat.card_congr
    { toFun := fun c => ⟨g⁻¹ * (c : X) * g, M.mul_mem (M.mul_mem (M.inv_mem hg) c.2.1) hg, ?_⟩
      invFun := fun c => ⟨g * (c : X) * g⁻¹, M.mul_mem (M.mul_mem hg c.2.1) (M.inv_mem hg), ?_⟩
      left_inv := fun c => ?_
      right_inv := fun c => ?_ }
  · exact mem_centralizer_singleton_iff.2
      ((conj_comm_iff g x c).1 (mem_centralizer_singleton_iff.1 c.2.2))
  · refine mem_centralizer_singleton_iff.2 ?_
    rw [commute_iff_eq, conj_comm_iff]
    have := mem_centralizer_singleton_iff.1 c.2.2
    simpa [mul_assoc] using this.eq
  · exact Subtype.ext (by simp [mul_assoc])
  · exact Subtype.ext (by simp [mul_assoc])

theorem map_conj_inf_centralizer (M : Subgroup X) {g : X} (hg : g ∈ M) (x : X) :
    (M ⊓ centralizer ({g * x * g⁻¹} : Set X)).map (MulAut.conj g⁻¹).toMonoidHom =
      M ⊓ centralizer ({x} : Set X) := by
  ext z
  simp only [mem_map, mem_inf, mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨c, ⟨hcM, hcC⟩, rfl⟩
    exact ⟨M.mul_mem (M.mul_mem (M.inv_mem hg) hcM) hg, (conj_comm_iff g x c).1 hcC⟩
  · rintro ⟨hzM, hzC⟩
    refine ⟨g * z * g⁻¹, ⟨M.mul_mem (M.mul_mem hg hzM) (M.inv_mem hg), ?_⟩, by group⟩
    rw [commute_iff_eq, conj_comm_iff]
    simpa [mul_assoc] using hzC.eq

end Centralizers

section Involutions

variable {G : Type*} [Group G]

end Involutions

section OddCore

variable {K : Type} [Group K] [Finite K]

theorem exists_conj_of_mk_conj {x x' : K} (hx : x * x = 1) (hx' : x' * x' = 1)
    (h : ∃ c : K ⧸ CFSG.oddCore K, c * QuotientGroup.mk x * c⁻¹ = QuotientGroup.mk x') :
    ∃ g : K, g * x * g⁻¹ = x' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective c
  set x'' := g₀ * x * g₀⁻¹ with hx''
  have hx''2 : x'' * x'' = 1 := by
    rw [hx'']
    calc g₀ * x * g₀⁻¹ * (g₀ * x * g₀⁻¹) = g₀ * (x * x) * g₀⁻¹ := by group
      _ = 1 := by rw [hx]; group
  have hmk : (QuotientGroup.mk x'' : K ⧸ CFSG.oddCore K) = QuotientGroup.mk x' := by
    rw [← hc, hx'']
    simp
  have hmem : x'⁻¹ * x'' ∈ CFSG.oddCore K := QuotientGroup.eq.1 hmk.symm
  have hodd : Odd (orderOf (x'⁻¹ * x'')) :=
    Odd.of_dvd_nat GH74.GLS.SP.Local.zstar_odd_card_oddCore (Subgroup.orderOf_dvd_natCard _ hmem)
  obtain ⟨d, hd⟩ := exists_conj_of_odd_order hx' hx''2 hodd
  refine ⟨d⁻¹ * g₀, ?_⟩
  calc d⁻¹ * g₀ * x * (d⁻¹ * g₀)⁻¹ = d⁻¹ * (g₀ * x * g₀⁻¹) * d := by group
    _ = d⁻¹ * x'' * d := by rw [hx'']
    _ = d⁻¹ * (d * x' * d⁻¹) * d := by rw [hd]
    _ = x' := by group

end OddCore

end CFSG.EvenSporadicStandard.HSStd.FiveY
