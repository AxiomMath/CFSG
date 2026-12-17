module

public import CFSG.Sporadic.Co1.Module.OddGroup

public section

namespace CFSG.Sporadic.Co1.Module.Odd

open MulAction

section Conj

variable {G Ω : Type*} [Group G] [MulAction G Ω]

omit [MulAction G Ω] in
theorem comm_conj_iff (x c r : G) :
    c * r = r * c ↔ (x * c * x⁻¹) * (x * r * x⁻¹) = (x * r * x⁻¹) * (x * c * x⁻¹) := by
  constructor
  · intro h
    calc (x * c * x⁻¹) * (x * r * x⁻¹) = x * (c * r) * x⁻¹ := by group
      _ = x * (r * c) * x⁻¹ := by rw [h]
      _ = (x * r * x⁻¹) * (x * c * x⁻¹) := by group
  · intro h
    have h2 : x * (c * r) * x⁻¹ = x * (r * c) * x⁻¹ := by
      calc x * (c * r) * x⁻¹ = (x * c * x⁻¹) * (x * r * x⁻¹) := by group
        _ = (x * r * x⁻¹) * (x * c * x⁻¹) := h
        _ = x * (r * c) * x⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel h2)

omit [MulAction G Ω] in
theorem isConj_conj_iff (x r s : G) : IsConj (x * r * x⁻¹) (x * s * x⁻¹) ↔ IsConj r s := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨x⁻¹ * c * x, ?_⟩
    calc x⁻¹ * c * x * r * (x⁻¹ * c * x)⁻¹ = x⁻¹ * (c * (x * r * x⁻¹) * c⁻¹) * x := by group
      _ = x⁻¹ * (x * s * x⁻¹) * x := by rw [hc]
      _ = s := by group
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨x * c * x⁻¹, ?_⟩
    calc x * c * x⁻¹ * (x * r * x⁻¹) * (x * c * x⁻¹)⁻¹ = x * (c * r * c⁻¹) * x⁻¹ := by group
      _ = x * s * x⁻¹ := by rw [hc]

omit [MulAction G Ω] in
theorem conj_ne_iff (x r s : G) : x * s * x⁻¹ ≠ x * r * x⁻¹ ↔ s ≠ r := by
  constructor
  · intro h e
    exact h (by rw [e])
  · intro h e
    exact h (mul_left_cancel (mul_right_cancel e))

theorem mem_fix_conj_iff (x r : G) (ω : Ω) : (x * r * x⁻¹) • ω = ω ↔ r • x⁻¹ • ω = x⁻¹ • ω := by
  rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]

theorem smul_fix_conj_iff (x r : G) (v : Ω) : (x * r * x⁻¹) • x • v = x • v ↔ r • v = v := by
  rw [mem_fix_conj_iff, inv_smul_smul]

theorem smul_mem_orbit_iff' (x : G) (ω₀ v : Ω) : x • v ∈ orbit G ω₀ ↔ v ∈ orbit G ω₀ := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨x⁻¹ * h, ?_⟩
    show (x⁻¹ * h) • ω₀ = v
    rw [mul_smul]
    have : h • ω₀ = x • v := hh
    rw [this, inv_smul_smul]
  · rintro ⟨h, hh⟩
    refine ⟨x * h, ?_⟩
    show (x * h) • ω₀ = x • v
    rw [mul_smul]
    have : h • ω₀ = v := hh
    rw [this]

end Conj

end CFSG.Sporadic.Co1.Module.Odd
