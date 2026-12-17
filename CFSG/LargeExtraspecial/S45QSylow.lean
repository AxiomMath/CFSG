module

public import CFSG.LargeExtraspecial.S5Defs
import CFSG.Mathlib.GroupTheory.PGroup

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial.S45Q

open Subgroup

section PGroup

variable {G : Type*} [Group G]

end PGroup

section Sylow

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem nonabelianSylowTwo_of_mem [Finite (V ≃ₗ[ZMod 2] V)] {X : Subgroup (V ≃ₗ[ZMod 2] V)}
    {x y : V ≃ₗ[ZMod 2] V} (hxX : x ∈ X) (hyX : y ∈ X) (hx : x * x = 1) (hy : y * y = 1)
    {k : ℕ} (hxy : (x * y) ^ 2 ^ k = 1) (hne : x * y ≠ y * x) : S5.NonabelianSylowTwo X := by
  intro P hPX hP hidx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP' : IsPGroup 2 (P.subgroupOf X) := hP.of_equiv (subgroupOfEquivOfLe hPX).symm
  have hDX : closure {x, y} ≤ X := by
    rw [closure_le]
    intro w hw
    rcases hw with h | h
    · rw [h]
      exact hxX
    · have h' : w = y := h
      rw [h']
      exact hyX
  have hD : IsPGroup 2 ((closure {x, y}).subgroupOf X) :=
    (isPGroup_closure_pair_involutions hx hy hxy).of_equiv (subgroupOfEquivOfLe hDX).symm
  obtain ⟨T, hDT⟩ := hD.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X T (hP'.toSylow hidx)
  have key : ∀ w : X, (w : V ≃ₗ[ZMod 2] V) ∈ closure {x, y} →
      ((g * w * g⁻¹ : X) : V ≃ₗ[ZMod 2] V) ∈ P := by
    intro w hw
    have hwT : w ∈ T := hDT (mem_subgroupOf.mpr hw)
    have h1 : g * w * g⁻¹ ∈ ((g • T : Sylow 2 X) : Subgroup X) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul w (MulAut.conj g) (T : Subgroup X) hwT
    rw [hg] at h1
    exact mem_subgroupOf.mp h1
  have hxD : ((⟨x, hxX⟩ : X) : V ≃ₗ[ZMod 2] V) ∈ closure {x, y} :=
    subset_closure (Set.mem_insert x {y})
  have hyD : ((⟨y, hyX⟩ : X) : V ≃ₗ[ZMod 2] V) ∈ closure {x, y} :=
    subset_closure (Set.mem_insert_of_mem x rfl)
  refine ⟨_, key _ hxD, _, key _ hyD, fun h => hne ?_⟩
  have h2 : (g * ⟨x, hxX⟩ * g⁻¹) * (g * ⟨y, hyX⟩ * g⁻¹) =
      (g * ⟨y, hyX⟩ * g⁻¹) * (g * ⟨x, hxX⟩ * g⁻¹) := Subtype.ext (by
    simpa only [Subgroup.coe_mul] using h)
  have h3 : (⟨x, hxX⟩ : X) * ⟨y, hyX⟩ = ⟨y, hyX⟩ * ⟨x, hxX⟩ := by
    have e1 : (g * ⟨x, hxX⟩ * g⁻¹) * (g * ⟨y, hyX⟩ * g⁻¹) =
        g * ((⟨x, hxX⟩ : X) * ⟨y, hyX⟩) * g⁻¹ := by group
    have e2 : (g * ⟨y, hyX⟩ * g⁻¹) * (g * ⟨x, hxX⟩ * g⁻¹) =
        g * ((⟨y, hyX⟩ : X) * ⟨x, hxX⟩) * g⁻¹ := by group
    rw [e1, e2] at h2
    simpa using h2
  exact congrArg Subtype.val h3

end Sylow

section Index

end Index

end CFSG.LargeExtraspecial.S45Q
