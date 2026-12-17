module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
import CFSG.LocalAnalysis.StandardType.GGFixSub

namespace CFSG.StandardType.SCFourCover
open CFSG
variable {C : Type} {R : Type} [Group C] [Group R] (ε : C ≃* R)

public theorem map_map_symm_eq {A : Subgroup (MulAut R)} {J₁ : Subgroup R}
    (hnorm : ∀ a ∈ A, ∀ m ∈ J₁, a m ∈ J₁) :
    ∀ e ∈ A.map (MulAut.congr ε).symm.toMonoidHom,
      (J₁.map ε.symm.toMonoidHom).map e.toMonoidHom = J₁.map ε.symm.toMonoidHom := by
  rintro _ ⟨a, ha, rfl⟩
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨a m, hnorm a ha m hm, (congr_symm_apply_symm ε a m).symm⟩
  · obtain ⟨m, hm, rfl⟩ := hc
    refine ⟨ε.symm (a⁻¹ m), ⟨a⁻¹ m, hnorm _ (inv_mem ha) m hm, rfl⟩, ?_⟩
    change (MulAut.congr ε).symm a (ε.symm (a⁻¹ m)) = ε.symm m
    rw [congr_symm_apply_symm, MulAut.apply_inv_self]

end CFSG.StandardType.SCFourCover
