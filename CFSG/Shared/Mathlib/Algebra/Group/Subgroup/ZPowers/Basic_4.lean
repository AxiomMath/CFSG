module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.LocalAnalysis.StandardType.GGFixSub

namespace CFSG.StandardType.SCFourCover
open CFSG
variable {C : Type} {R : Type} [Group C] [Group R] (ε : C ≃* R)

public theorem mem_zpowers_of_fix_map {A : Subgroup (MulAut R)} {J₁ : Subgroup R}
    {a₀ : MulAut R} (hcent : ∀ a ∈ A, (∀ m ∈ J₁, a m = m) → a ∈ Subgroup.zpowers a₀) :
    ∀ e ∈ A.map (MulAut.congr ε).symm.toMonoidHom,
      (∀ c ∈ J₁.map ε.symm.toMonoidHom, e c = c) →
        e ∈ Subgroup.zpowers ((MulAut.congr ε).symm a₀) := by
  rintro _ ⟨a, ha, rfl⟩ hfix
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hcent a ha fun m hm => ε.symm.injective (by
    rw [← congr_symm_apply_symm]
    exact hfix _ ⟨m, hm, rfl⟩))
  exact Subgroup.mem_zpowers_iff.2
    ⟨k, (map_zpow (MulAut.congr ε).symm a₀ k).symm.trans (congrArg _ hk)⟩

end CFSG.StandardType.SCFourCover
