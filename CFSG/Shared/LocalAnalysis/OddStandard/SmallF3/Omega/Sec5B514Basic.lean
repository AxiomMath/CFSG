module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Defs
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5B514Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {z : G} {r : G} {B : Subgroup G} {A : Subgroup G} {K₁ : Subgroup G} {K₂ : Subgroup G} {h : G}

public theorem sec5b513_deltaT (h37 : Asc82Lemma37)
    (c : Sec5HCtx G t L S z r B A K₁ K₂ h)
    {x : G} (hx : x ∈ CFSG.conjugate K₁ h ⊔ CFSG.conjugate K₂ h) :
    x⁻¹ * t * x ∈ DeltaT5 z (CFSG.conjugate K₁ h) (CFSG.conjugate K₂ h) := by
  have hxC : x ∈ centralizer ({z} : Set G) :=
    (sup_le c.K₃_le_centralizer c.K₄_le_centralizer) hx
  have ht : t ∈ CFSG.conjugate K₁ h ⊔ CFSG.conjugate K₂ h := c.t_mem_sup₃₄
  refine ⟨sec5b_K514_orderOf_conj c.t_mul_self c.t_ne_one, ?_, ?_⟩
  · intro hconj
    have hzx : z * x = x * z := Subgroup.mem_centralizer_iff.mp hxC z rfl
    have hxzx : x * z * x⁻¹ = z := by
      calc x * z * x⁻¹ = z * x * x⁻¹ := by rw [← hzx]
        _ = z := by rw [mul_assoc, mul_inv_cancel, mul_one]
    have htz : t = z := by
      calc t = x * (x⁻¹ * t * x) * x⁻¹ := by group
        _ = x * z * x⁻¹ := by rw [hconj]
        _ = z := hxzx
    exact c.t_ne_z h37 htz
  · exact mul_mem (mul_mem (inv_mem hx) ht) hx

end CFSG.OddStandard.SmallF3.Omega
