module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3RowO4bAD
public import CFSG.Quasithin.Background.HStandard
import CFSG.LinearAlgebra.MatrixPlanes
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section18.EighteenTenCommutant

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open CFSG.Quasithin.H
open Subgroup
open scoped Matrix Pointwise

public theorem s16h_e3_centralizer_le_scalars {K : Type} [Field K] [Finite K] [CharP K 2]
    {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Subgroup.centralizer
        (natImage (StatedOmega (StatedQuadMinus 2 K b c)) :
          Set (MulAut (StdMod s16h_H5E3RkιA K))) ≤
      natImage (StatedScalars s16h_H5E3RkιA K) := by
  intro g hg
  have hΓ : HasScalarCommutant (StatedOmega (StatedQuadMinus 2 K b c)) :=
    S18.hasScalarCommutant_statedOmegaMinus2 hirr
  let f : (s16h_H5E3RkιA → K) →+ (s16h_H5E3RkιA → K) :=
    AddMonoidHom.mk' (toAddMap g) (fun v w => toAddMap_add g v w)
  have hcomm : ∀ γ ∈ StatedOmega (StatedQuadMinus 2 K b c), ∀ v : s16h_H5E3RkιA → K,
      f ((γ : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ v) =
        (γ : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ f v := by
    intro γ hγ v
    have hmem : natAut (StatedOmega (StatedQuadMinus 2 K b c)) ⟨γ, hγ⟩ ∈
        natImage (StatedOmega (StatedQuadMinus 2 K b c)) := ⟨_, rfl⟩
    have hc : natAut (StatedOmega (StatedQuadMinus 2 K b c)) ⟨γ, hγ⟩ * g =
        g * natAut (StatedOmega (StatedQuadMinus 2 K b c)) ⟨γ, hγ⟩ :=
      (Subgroup.mem_centralizer_iff.mp hg) _ hmem
    change toAddMap g ((γ : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ v) =
        (γ : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ toAddMap g v
    calc toAddMap g ((γ : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ v)
        = toAddMap (g * natAut (StatedOmega (StatedQuadMinus 2 K b c)) ⟨γ, hγ⟩) v := by
          rw [toAddMap_mul, toAddMap_natAut]
      _ = toAddMap (natAut (StatedOmega (StatedQuadMinus 2 K b c)) ⟨γ, hγ⟩ * g) v := by
          rw [← hc]
      _ = (γ : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ toAddMap g v := by
          rw [toAddMap_mul, toAddMap_natAut]
  obtain ⟨μ, hμ⟩ := hΓ f hcomm
  have hμ0 : μ ≠ 0 := by
    intro h0
    have hsingle : (Pi.single (Sum.inl (0 : Fin 1)) (1 : K) : s16h_H5E3RkιA → K) ≠ 0 := by
      intro h
      have := congrFun h (Sum.inl (0 : Fin 1))
      simp at this
    refine hsingle ((toAddMap_eq_zero_iff g).mp ?_)
    have h1 : f (Pi.single (Sum.inl (0 : Fin 1)) (1 : K)) = 0 := by
      rw [hμ, h0, zero_smul]
    change toAddMap g (Pi.single (Sum.inl (0 : Fin 1)) (1 : K)) = 0
    exact h1
  let u : Kˣ := Units.mk0 μ hμ0
  refine ⟨⟨Matrix.GeneralLinearGroup.scalar s16h_H5E3RkιA u, ⟨u, rfl⟩⟩, ?_⟩
  apply toAddMap_injective
  intro v
  rw [toAddMap_natAut]
  change ((Matrix.GeneralLinearGroup.scalar s16h_H5E3RkιA u :
      GL s16h_H5E3RkιA K) : Matrix s16h_H5E3RkιA s16h_H5E3RkιA K) *ᵥ v =
    toAddMap g v
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext x
  rw [Matrix.mulVec_diagonal]
  exact congrFun (hμ v).symm x

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open CFSG.Quasithin.H
open Subgroup
open scoped Matrix Pointwise

public theorem s16h_e3_card_statedScalars_natImage {K : Type} [Field K] [Finite K] :
    Nat.card (natImage (StatedScalars s16h_H5E3RkιA K)) = Nat.card K - 1 := by
  have hInj : Function.Injective (natAut (StatedScalars s16h_H5E3RkιA K)) :=
    matHom_injective.comp (Subgroup.subtype_injective (StatedScalars s16h_H5E3RkιA K))
  calc Nat.card (natImage (StatedScalars s16h_H5E3RkιA K))
      = Nat.card ↥(StatedScalars s16h_H5E3RkιA K) :=
        (Nat.card_congr (MonoidHom.ofInjective hInj).toEquiv).symm
    _ = Nat.card Kˣ :=
        (Nat.card_congr (MonoidHom.ofInjective
          (CFSG.LinearAlgebra.generalLinearGroup_scalar_injective
            (ι := s16h_H5E3RkιA) (R := K))).toEquiv).symm
    _ = Nat.card K - 1 := Nat.card_units K

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
