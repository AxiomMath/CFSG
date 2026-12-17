module

public import CFSG.LieType.Universal.SymplecticExtras.Matrices
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherAutomorphismData

namespace CFSG.SeitzReduction.F4Pilot
open Subgroup
open Matrix
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Symplectic
open CFSG.LieType.Universal.Symplectic.SpExtras
open TauCeti.GLSymplecticFin
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
variable {K : Type} [Field K] {n : ℕ}

public theorem fieldSp_elt (σ : K ≃+* K) (r : RootSubgroupIndex n) (c : K) :
    fieldSp n K σ (elt r c) = elt r (σ c) := by
  apply mat_injective
  rw [mat_elt]
  change (mat n K (elt r c)).map σ = _
  rw [mat_elt]
  ext a b
  cases r <;> simp [E, Matrix.single_apply, Matrix.one_apply, apply_ite σ]

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.StandardType
open CFSG.LieType.Universal.Symplectic
open CFSG.LieType.Universal.Symplectic.SpExtras
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open TauCeti.GLSymplecticFin
variable {n : ℕ} {F : Type} [Field F]

public theorem spFieldSp_elt (σ : F ≃+* F) (r : RootSubgroupIndex n) (c : F) :
    fieldSp n F σ (elt r c) = elt r (σ c) := by
  apply mat_injective
  have hE : (E F r).map σ = E F r := by
    cases r <;> simp [E, Matrix.map_sub, Matrix.map_add]
  have h : mat n F (fieldSp n F σ (elt r c)) = (mat n F (elt r c)).map σ := rfl
  rw [h, mat_elt, mat_elt]
  conv_rhs => rw [← hE]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.map_apply]
  · simp [Matrix.map_apply, Matrix.one_apply_ne hij]

end CFSG.StandardType
