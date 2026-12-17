module

public import CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.Sec5.L514.Setup
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L69

variable {Γ : Type*} [Group Γ]

theorem mem_centralizer_map_conj {J : Subgroup Γ} {v c : Γ}
    (hv : v ∈ Subgroup.centralizer (J : Set Γ)) (hvc : v * c = c * v) :
    v ∈ Subgroup.centralizer ((J.map (MulAut.conj c).toMonoidHom : Subgroup Γ) : Set Γ) := by
  rw [Subgroup.mem_centralizer_iff] at hv ⊢
  rintro _ ⟨y, hy, rfl⟩
  have hc : Commute v c := hvc
  have hy' : Commute v y := (hv y hy).symm
  exact ((hc.mul_right hy').mul_right hc.inv_right).eq.symm

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L69
