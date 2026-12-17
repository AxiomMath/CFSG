module

public import CFSG.LocalAnalysis.ComponentClassification.CatFC.CentA6Classify
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2

public section

namespace CFSG.ComponentClassification.CatFC

open Subgroup CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

section Inner

variable {X : Type} [Group X]

variable (hc : Subgroup.center X = ⊥)

include hc in
theorem psu_fixed_of_commute (α : MulAut X) (g : X)
    (h : MulAut.conj g * α = α * MulAut.conj g) : α g = g := by
  have h1 : ∀ y : X, g * y * g⁻¹ = α g * y * (α g)⁻¹ := by
    intro y
    have e := DFunLike.congr_fun h (α.symm y)
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply] at e
    exact e
  have h2 : (α g)⁻¹ * g ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro y
    have e := h1 y
    calc y * ((α g)⁻¹ * g) = (α g)⁻¹ * (α g * y * (α g)⁻¹) * g := by group
      _ = (α g)⁻¹ * (g * y * g⁻¹) * g := by rw [← e]
      _ = (α g)⁻¹ * g * y := by group
  rw [hc, Subgroup.mem_bot] at h2
  exact inv_mul_eq_one.mp h2

include hc in
theorem psu_card_fixed_eq_card_inf (σ : MulAut X) :
    Nat.card ↥(fixedSubgroup σ) = Nat.card ↥((MulAut.conj : X →* MulAut X).range ⊓
      Subgroup.centralizer ({σ} : Set (MulAut X))) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun g => ⟨MulAut.conj (g : X), ?_⟩) ⟨?_, ?_⟩
  · refine Subgroup.mem_inf.mpr ⟨⟨g, rfl⟩, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    ext x
    have hg : σ (g : X) = g := g.2
    simp [MulAut.conj_apply, MulAut.mul_apply, map_mul, hg]
  · intro g g' h
    apply Subtype.ext
    exact conj_inj_of_center_bot hc (congrArg Subtype.val h)
  · rintro ⟨a, ha⟩
    obtain ⟨⟨g, rfl⟩, hσ⟩ := Subgroup.mem_inf.mp ha
    have h' := Subgroup.mem_centralizer_singleton_iff.mp hσ
    exact ⟨⟨g, psu_fixed_of_commute hc σ g h'⟩, rfl⟩

end Inner

section Hyp

variable {S : Type} [Group S] [Finite S] {σ : MulAut S} {D : Subgroup ↥(fixedSubgroup σ)}

omit [Finite S] in
theorem A6Hyp.psu_pow_four (h : A6Hyp σ D) (x : ↥(fixedSubgroup σ)) (hx : x ∈ D)
    (h8 : x ^ 8 = 1) : x ^ 4 = 1 := by
  obtain ⟨-, ⟨eA⟩, -⟩ := h
  have h1 : eA ⟨x, hx⟩ ^ 8 = 1 := by rw [← map_pow]; simp [← Subtype.coe_inj, h8]
  have h2 := a6aut_pow_four _ h1
  have h3 : eA ((⟨x, hx⟩ : D) ^ 4) = eA 1 := by rw [map_pow, h2, map_one]
  have h4 := eA.injective h3
  exact congrArg Subtype.val h4

omit [Finite S] in
theorem A6Hyp.psu_not_comm (h : A6Hyp σ D) : ∃ a b : S, a * b ≠ b * a := by
  obtain ⟨-, ⟨eA⟩, -⟩ := h
  obtain ⟨a, b, hab⟩ := LocalAnalysis.GLTheoremB.Prop95Iv.alt_six_nonabelian
  refine ⟨(eA.symm a : ↥(fixedSubgroup σ)), (eA.symm b : ↥(fixedSubgroup σ)), fun hc => hab ?_⟩
  apply eA.symm.injective
  apply Subtype.ext
  apply Subtype.ext
  simpa using hc

end Hyp

end CFSG.ComponentClassification.CatFC
