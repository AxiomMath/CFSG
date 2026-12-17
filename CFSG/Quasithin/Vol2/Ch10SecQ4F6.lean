module

public import CFSG.Quasithin.Vol2.Ch10SecQ4F2
import CFSG.Mathlib.GroupTheory.GroupAction.Basic

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecG.C10E4

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

variable {V : Type} [CommGroup V]

theorem conj_transv_apply {a g : MulAut V} {v₁ : V}
    (hc : commV (Subgroup.zpowers a) = Subgroup.zpowers v₁) (hv₁ : v₁ ^ 2 = 1) (w : V) :
    (g⁻¹ * a * g) w = w ∨ (g⁻¹ * a * g) w = g⁻¹ v₁ * w := by
  rcases apply_eq_or_of_commV hc hv₁ (g w) with h | h
  · left
    simp only [MulAut.mul_apply, h, MulAut.inv_apply, MulEquiv.symm_apply_apply]
  · right
    simp only [MulAut.mul_apply, h, map_mul, MulAut.inv_apply, MulEquiv.symm_apply_apply]

theorem mem_commV_conj {a g : MulAut V} {v₁ : V}
    (hc : commV (Subgroup.zpowers a) = Subgroup.zpowers v₁) (hv₁ : v₁ ^ 2 = 1) (ha : a ≠ 1) :
    g⁻¹ v₁ ∈ commV (Subgroup.zpowers (g⁻¹ * a * g)) := by
  obtain ⟨w, hw⟩ : ∃ w, a w ≠ w := by
    by_contra hall
    push Not at hall
    exact ha (MulEquiv.ext hall)
  have h := (apply_eq_or_of_commV hc hv₁ w).resolve_left hw
  refine Subgroup.subset_closure ⟨g⁻¹ * a * g, Subgroup.mem_zpowers _, g⁻¹ w, ?_⟩
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply, h, map_mul,
    mul_inv_cancel_right]

variable {M : Type*} [Group M]

theorem mem_of_odd_of_mem_sup_zpowers [Finite M] {K : Subgroup M} {t : M} (ht : t ^ 2 = 1)
    (htK : t ∈ Subgroup.normalizer (K : Set M)) {z : M} (hz : z ∈ K ⊔ Subgroup.zpowers t)
    (hodd : Odd (orderOf z)) : z ∈ K := by
  obtain ⟨m, hm⟩ := hodd
  have h1 : z = (z ^ 2) ^ (m + 1) := by
    rw [← pow_mul, show 2 * (m + 1) = orderOf z + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  rw [h1]
  exact K.pow_mem (sq_mem_of_mem_sup_zpowers ht htK hz) _

end CFSG.Quasithin.Vol2.Ch10.SecG.C10E4
