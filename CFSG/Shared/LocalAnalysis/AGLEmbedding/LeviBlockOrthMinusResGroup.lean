module

public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelCoordinates
import CFSG.ClassicalGroups.Orthogonal.StatedOmegaElementary
import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockOrthMinusResGroup

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NatBorelIrr
open CFSG.AGLEmbedding.LeviBlock
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ClassicalGroups.Orthogonal
open CFSG.LieType.Universal.Spin
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] [CharP K 2] {b : K} {c : K}

public theorem commutator_orthogonalGroup_quadTail_two (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ⁅TauCeti.QuadraticMap.orthogonalGroup (quadTail 2 (minusTailForm K b c)),
      TauCeti.QuadraticMap.orthogonalGroup (quadTail 2 (minusTailForm K b c))⁆ =
        orthElementaryGroup (quadTail 2 (minusTailForm K b c)) := by
  let ψ : (quadTail 2 (minusTailForm K b c)).IsometryEquiv (quadMinus 3 K b c) :=
    minusTailIsometry 3 K b c
  apply Subgroup.map_injective (f := (LinearEquiv.autCongr ψ.toLinearEquiv).toMonoidHom)
    (LinearEquiv.autCongr ψ.toLinearEquiv).injective
  rw [orthMinus_map_autCongr_commutator ψ,
    commutator_orthogonalGroup_quadMinus_of_two_le (n := 3) (by norm_num) hirr]
  exact (CFSG.ComponentClassification.CatalogueBOrthogonalPointIsometry.elementaryGroup_map ψ).symm

end CFSG.LocalAnalysis.UniquenessCase.UC22.NatBorelIrr
