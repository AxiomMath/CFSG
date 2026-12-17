module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyGL3Irred
import CFSG.LieType.SteinbergBRAutGL32
import CFSG.Mathlib.Algebra.Group.End

namespace CFSG.Quasithin.H13.A5.L32
open CFSG.QuasithinUnique
open scoped IsMulCommutative
open CFSG.QuasithinUnique.Setup.Family

public theorem exists_conj_of_pow_three {X : Type*} [Group X] (E : X ≃* GL32) (α : MulAut X)
    (hα : α ^ 3 = 1) : ∃ c : X, α = MulAut.conj c := by
  set β := MulAut.congr E α with hβdef
  have hβ : β ^ 3 = 1 := by rw [hβdef, ← map_pow, hα, map_one]
  obtain ⟨g, hg⟩ :=
    Subgroup.sq_mem_of_index_two CFSG.LieType.SteinbergBR.AutGL32.index_inner β
  have hβ' : β = (β ^ 2)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    rw [pow_succ'] at hβ
    exact hβ
  refine ⟨E.symm g⁻¹, (MulAut.congr E).injective ?_⟩
  rw [congr_conj_eq, MulEquiv.apply_symm_apply, ← hβdef, hβ', ← hg, map_inv]

end CFSG.Quasithin.H13.A5.L32
