module

public import CFSG.Quasithin.Background.A3Structure316

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique

namespace SBc5

section Generic

variable {X : Type} [Group X]

theorem oPrimeResidualOf_conj_mem (p : ℕ) {K : Subgroup X} {k : X} (hk : k ∈ K) {y : X}
    (hy : y ∈ oPrimeResidualOf p K) : k * y * k⁻¹ ∈ oPrimeResidualOf p K := by
  unfold oPrimeResidualOf at hy ⊢
  refine Subgroup.closure_induction (p := fun y _ => k * y * k⁻¹ ∈ Subgroup.closure
    {x : X | x ∈ K ∧ ∃ j : ℕ, orderOf x = p ^ j}) ?_ ?_ ?_ ?_ hy
  · rintro x ⟨hxK, j, hj⟩
    refine Subgroup.subset_closure ⟨K.mul_mem (K.mul_mem hk hxK) (K.inv_mem hk), j, ?_⟩
    have := orderOf_injective (MulAut.conj k).toMonoidHom (MulAut.conj k).injective x
    simpa [MulAut.conj_apply] using this.trans hj
  · simp
  · intro x y _ _ hx hy
    have : k * (x * y) * k⁻¹ = (k * x * k⁻¹) * (k * y * k⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem _ hx hy
  · intro x _ hx
    have : k * x⁻¹ * k⁻¹ = (k * x * k⁻¹)⁻¹ := by group
    rw [this]
    exact Subgroup.inv_mem _ hx

theorem mem_normalizer_subgroupOf_iff {P L : Subgroup X} (hPL : P ≤ L) {x : ↥L} :
    x ∈ Subgroup.normalizer ((P.subgroupOf L : Subgroup ↥L) : Set ↥L) ↔
      (x : X) ∈ Subgroup.normalizer (P : Set X) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    by_cases hy : y ∈ L
    · have := h ⟨y, hy⟩
      simpa [Subgroup.mem_subgroupOf] using this
    · constructor
      · intro hyP
        exact absurd (hPL hyP) hy
      · intro hxy
        exfalso
        apply hy
        have h1 : (x : X) * y * (x : X)⁻¹ ∈ L := hPL hxy
        have h2 : (x : X)⁻¹ * ((x : X) * y * (x : X)⁻¹) * (x : X) ∈ L :=
          L.mul_mem (L.mul_mem (L.inv_mem x.2) h1) x.2
        simpa [mul_assoc] using h2
  · intro h y
    simpa [Subgroup.mem_subgroupOf] using h (y : X)

end Generic

section Hom

variable {A B : Type} [Group A] [Group B]

end Hom

end SBc5

end CFSG.Quasithin
