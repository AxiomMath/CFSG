module

public import CFSG.LocalAnalysis.StandardType.GGSignedCoordBlocks
import CFSG.LocalAnalysis.StandardType.GGTBRowSignedFrameAux

namespace CFSG.StandardType
open scoped commutatorElement
variable {p : ℕ} {n : ℕ}

public theorem permAut_mem_aPermutationFull (τ : Equiv.Perm (Fin n)) :
    SpCoord.permAut (p := p) τ ∈ aPermutationFull n p := by
  refine Equiv.Perm.swap_induction_on (motive := fun τ : Equiv.Perm (Fin n) =>
    SpCoord.permAut (p := p) τ ∈ aPermutationFull n p) τ ?_ ?_
  · change ggSpSigned_permAutHom p n 1 ∈ aPermutationFull n p
    rw [map_one]
    exact Subgroup.one_mem _
  · intro τ a b hab hτ
    change ggSpSigned_permAutHom p n (Equiv.swap a b * τ) ∈ aPermutationFull n p
    rw [map_mul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, b, hab, rfl⟩) hτ

end CFSG.StandardType
