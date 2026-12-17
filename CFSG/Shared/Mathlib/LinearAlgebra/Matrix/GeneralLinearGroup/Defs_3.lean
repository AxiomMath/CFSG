module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Algebra.Module.Equiv.AutCongr

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16t3_resLevi_card {K : Type} [Field K] [Fintype K] (hK : Fintype.card K = 2) :
    Nat.card (((Fin 0 ⊕ Fin 0 → K) × (Fin 2 → K)) ≃ₗ[K]
      ((Fin 0 ⊕ Fin 0 → K) × (Fin 2 → K))) = 6 := by
  rw [show Nat.card (((Fin 0 ⊕ Fin 0 → K) × (Fin 2 → K)) ≃ₗ[K]
        ((Fin 0 ⊕ Fin 0 → K) × (Fin 2 → K))) =
      Nat.card ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) from
    Nat.card_congr (LinearEquiv.autCongr (LinearEquiv.uniqueProd (R := K)
      (M := Fin 2 → K) (M₂ := Fin 0 ⊕ Fin 0 → K))).toEquiv,
    show Nat.card ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) =
      Nat.card (LinearMap.GeneralLinearGroup K (Fin 2 → K)) from
    Nat.card_congr
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 2 → K)).symm.toEquiv,
    show Nat.card (LinearMap.GeneralLinearGroup K (Fin 2 → K)) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) from
    Nat.card_congr (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := K)).toEquiv.symm,
    s16t3_gl_card_two hK]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
