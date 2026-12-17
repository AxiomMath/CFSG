module

public import CFSG.ClassicalGroups.Orthogonal.Matrix
public import CFSG.LieType.Universal.Spin.Forms
import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.SmallCases

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Matrix
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open CFSG.LieType.Universal.Spin

public theorem eichler_mem_statedOmega {d : ℕ} (hd : 3 ≤ d) {K : Type} [Field K] (b c : K)
    (hK2 : Nat.card K = 2) (hpoly : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {g : (Fin (d - 1) ⊕ Fin (d - 1) ⊕ Fin 2 → K) ≃ₗ[K]
      (Fin (d - 1) ⊕ Fin (d - 1) ⊕ Fin 2 → K)}
    (hg : g ∈ elementaryGroup (quadMinus d K b c)) :
    (toLinEquiv (Fin (d - 1) ⊕ Fin (d - 1) ⊕ Fin 2) K).symm g ∈
      StatedOmega (StatedQuadMinus d K b c) := by
  have : CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.IsF2 K :=
    CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.IsF2.of_natCard_eq_two hK2
  have hQ : (polarBilin (quadMinus d K b c)).Nondegenerate :=
    nondegenerate_polarBilin_quadMinus_of_finite d K hpoly
  have hfr : 6 ≤ Module.finrank K (Fin (d - 1) ⊕ Fin (d - 1) ⊕ Fin 2 → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_sum]
    omega
  have hperf : Group.IsPerfect ↥(elementaryGroup (quadMinus d K b c)) :=
    Group.isPerfect_def.mpr
      (CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.commutator_elementaryGroup_eq_top_f2
        hQ hfr)
  have hle : elementaryGroup (quadMinus d K b c) ≤
      ⁅TauCeti.QuadraticMap.orthogonalGroup (quadMinus d K b c),
        TauCeti.QuadraticMap.orthogonalGroup (quadMinus d K b c)⁆ :=
    elementaryGroup_le_commutator_of_perfect hperf
  rw [CFSG.ClassicalGroups.Orthogonal.statedOmega_eq_comap
    (CFSG.LieType.Universal.Spin.coe_quadMinus d K b c), Subgroup.mem_comap]
  change (toLinEquiv (Fin (d - 1) ⊕ Fin (d - 1) ⊕ Fin 2) K)
    ((toLinEquiv (Fin (d - 1) ⊕ Fin (d - 1) ⊕ Fin 2) K).symm g) ∈
    ⁅TauCeti.QuadraticMap.orthogonalGroup (quadMinus d K b c),
      TauCeti.QuadraticMap.orthogonalGroup (quadMinus d K b c)⁆
  rw [MulEquiv.apply_symm_apply]
  exact hle hg

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
