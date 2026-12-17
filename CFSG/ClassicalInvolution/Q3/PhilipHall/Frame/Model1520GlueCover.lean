module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Thm1RTwinDefs
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame

theorem exists_equiv_of_covers {K X P : Type*} [Group K] [Group X] [Group P]
    (hK : Group.IsPerfect K) (ψ : K →* X) (hψ : Function.Surjective ψ)
    (hψker : ψ.ker ≤ Subgroup.center K) (π : K →* P) (hπ : Function.Surjective π)
    (hπker : π.ker = Subgroup.center K) :
    ∃ e : X ⧸ Subgroup.center X ≃* P, ∀ k, e (QuotientGroup.mk (ψ k)) = π k := by
  let q : K →* X ⧸ Subgroup.center X := (QuotientGroup.mk' (Subgroup.center X)).comp ψ
  have hq : Function.Surjective q := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, rfl⟩ := hψ x
    exact ⟨k, rfl⟩
  have hqker : q.ker = Subgroup.center K := by
    ext k
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro hk
      refine mem_center_of_commutators_central hK fun y => hψker ?_
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      have := Subgroup.mem_center_iff.mp hk (ψ y)
      calc ψ k * ψ y * (ψ k)⁻¹ * (ψ y)⁻¹ = (ψ y * ψ k) * (ψ k)⁻¹ * (ψ y)⁻¹ := by rw [this]
        _ = 1 := by group
    · intro hk
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨y, rfl⟩ := hψ x
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hk y]
  let e₁ : K ⧸ q.ker ≃* X ⧸ Subgroup.center X := QuotientGroup.quotientKerEquivOfSurjective q hq
  let e₂ : K ⧸ q.ker ≃* K ⧸ π.ker := QuotientGroup.quotientMulEquivOfEq (hqker.trans hπker.symm)
  let e₃ : K ⧸ π.ker ≃* P := QuotientGroup.quotientKerEquivOfSurjective π hπ
  refine ⟨e₁.symm.trans (e₂.trans e₃), fun k => ?_⟩
  have h1 : (QuotientGroup.mk (ψ k) : X ⧸ Subgroup.center X) = e₁ (QuotientGroup.mk k) := rfl
  rw [h1]
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
