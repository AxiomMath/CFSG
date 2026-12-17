module

public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Order.CompletePartialOrder

namespace CFSG

public theorem normal_map_subtype_of_characteristic {M : Type*} [Group M] (R : Subgroup M) [R.Normal]
    (H : Subgroup R) [H.Characteristic] : (H.map R.subtype).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨r, hr, rfl⟩ g
  refine ⟨MulAut.conjNormal g r, ?_, ?_⟩
  · exact (Subgroup.characteristic_iff_le_comap.mp ‹H.Characteristic› (MulAut.conjNormal g)) hr
  · simp [MulAut.conjNormal_apply]

end CFSG

namespace CFSG.BenderSuzuki.External

/-- The kernel of conjugation on a normal subgroup is its ambient
centralizer. -/
public theorem conjNormal_ker_eq_centralizer
    {G : Type*} [Group G] {H : Subgroup G} [H.Normal] :
    (MulAut.conjNormal (H := H)).ker = Subgroup.centralizer (H : Set G) := by
  let phi : G →* MulAut H := MulAut.conjNormal (H := H)
  ext x
  rw [Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
  constructor
  · intro hx h hh
    have hx_apply : phi x ⟨h, hh⟩ = ⟨h, hh⟩ := by
      change (MulAut.conjNormal (H := H) x) ⟨h, hh⟩ = ⟨h, hh⟩
      rw [hx]
      rfl
    have hconj : x * h * x⁻¹ = h := by
      simpa [phi, MulAut.conjNormal_apply, MulAut.conj_apply] using
        congrArg Subtype.val hx_apply
    have heq := congrArg (fun y : G => y * x) hconj
    simpa [mul_assoc] using heq.symm
  · intro hx
    ext h
    have hcomm : (h : G) * x = x * h := hx h h.2
    have hconj : x * (h : G) * x⁻¹ = h := by
      calc
        x * (h : G) * x⁻¹ = ((h : G) * x) * x⁻¹ := by rw [hcomm]
        _ = h := by simp [mul_assoc]
    simpa [phi, MulAut.conjNormal_apply, MulAut.conj_apply] using hconj

end CFSG.BenderSuzuki.External

namespace CFSG

open Subgroup in
public theorem conjNormal_injective_of_centralizer {Y : Type*} [Group Y] (J : Subgroup Y) [J.Normal]
    (hC : centralizer (J : Set Y) = ⊥) :
    Function.Injective (MulAut.conjNormal (H := J) : Y →* MulAut J) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [MonoidHom.mem_ker] at hy
  have hmem : y ∈ centralizer (J : Set Y) := by
    rw [mem_centralizer_iff]
    intro j hj
    have h1 := congrArg (fun α : MulAut J => ((α ⟨j, hj⟩ : J) : Y)) hy
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  rw [hC] at hmem
  exact hmem

end CFSG
