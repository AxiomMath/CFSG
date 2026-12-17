module

public import CFSG.Quasithin.Background.Module
import CFSG.Mathlib.Algebra.Group.End

namespace CFSG.Quasithin.S146zU.UC1
variable {V : Type} [CommGroup V]

public theorem commV_map {L₁ L₂ : Subgroup (MulAut V)} {τ : MulAut V}
    (hτ : L₂ = L₁.map (MulAut.conj τ).toMonoidHom) :
    (commV L₁).map τ.toMonoidHom = commV L₂ := by
  subst hτ
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine (Subgroup.closure_le _).2 ?_
    rintro w ⟨a, ha, v, rfl⟩
    show τ (a v * v⁻¹) ∈ commV _
    have : τ (a v * v⁻¹) = ((MulAut.conj τ).toMonoidHom a) (τ v) * (τ v)⁻¹ := by
      rw [l3Pair_conj_apply, map_mul, map_inv]
      simp
    rw [this]
    exact Subgroup.subset_closure ⟨_, Subgroup.mem_map_of_mem _ ha, τ v, rfl⟩
  · refine (Subgroup.closure_le _).2 ?_
    rintro w ⟨x, hx, v, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hx
    refine ⟨a (τ⁻¹ v) * (τ⁻¹ v)⁻¹, Subgroup.subset_closure ⟨a, ha, τ⁻¹ v, rfl⟩, ?_⟩
    show τ (a (τ⁻¹ v) * (τ⁻¹ v)⁻¹) = _
    rw [l3Pair_conj_apply, map_mul, map_inv]
    simp

end CFSG.Quasithin.S146zU.UC1
