module

public import CFSG.LocalAnalysis.ComponentInitial.LinearUnitaryField
public import CFSG.Open.StatedDefs
import CFSG.ClassicalGroups.UnitaryFlag.GroupData
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherScalarCommutantSpace

namespace CFSG.GH74.Generic.S1.Uni
open CFSG
open CFSG.GH74
open CFSG.GH74.L5U5
open CFSG.Assembly.LowTwoRank
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag
open scoped MatrixGroups
variable {p : ℕ} {f : ℕ} {F : Type} [Field F]

public theorem commutant_scalar (h : UnitaryFieldData p f F) (hp2 : p ≠ 2) {S : Matrix (Fin 4) (Fin 4) F}
    (hS : ∀ m : GL (Fin 4) F, m ∈ StatedSU 4 (p ^ f) F →
      S * (m : Matrix (Fin 4) (Fin 4) F) = (m : Matrix (Fin 4) (Fin 4) F) * S) :
    ∃ a : F, S = a • (1 : Matrix (Fin 4) (Fin 4) F) := by
  have h2 : (2 : F) ≠ 0 := BProg.B3.S45EvenN5D8.two_ne_zero_of_prime_ne_two h hp2
  obtain ⟨c, hcN, hck⟩ := exists_norm_one_not_fixed h hp2
  let X : (Fin 4 → F) →ₗ[h.fixedField] (Fin 4 → F) :=
    (Matrix.mulVecLin S).restrictScalars h.fixedField
  have hmem : ∀ M : GL (Fin 4) F, M ∈ gramSU h (1 : Matrix (Fin 4) (Fin 4) F) →
      ∀ u, X ((M : Matrix (Fin 4) (Fin 4) F) *ᵥ u) = (M : Matrix (Fin 4) (Fin 4) F) *ᵥ X u := by
    intro M hM u
    have hM' : M ∈ StatedSU 4 (p ^ f) F := by
      rw [show StatedSU 4 (p ^ f) F = unitarySU p f F 4 from rfl, unitarySU_eq_gramSU h]
      exact hM
    change S *ᵥ ((M : Matrix (Fin 4) (Fin 4) F) *ᵥ u) =
      (M : Matrix (Fin 4) (Fin 4) F) *ᵥ (S *ᵥ u)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS M hM']
  obtain ⟨a, ha⟩ := coordinate_commutant_scalar h h2 (by norm_num) hcN hck X
    (fun i l hil u => by
      obtain ⟨M, hM, hMmem⟩ := unitSignDiag_mem h hil
      have := hmem M hMmem u
      rwa [hM] at this)
    (fun i j hij u => by
      obtain ⟨M, hM, hMmem⟩ := unitLambdaDiag_mem h hcN hij
      have := hmem M hMmem u
      rwa [hM] at this)
    (fun i j hij u => by
      obtain ⟨M, hM, hMmem⟩ := unitSignedSwapMatrix_mem h hij
      have := hmem M hMmem u
      rwa [hM] at this)
  refine ⟨a, Matrix.ext_iff_mulVec.2 fun v => ?_⟩
  have h1 : S *ᵥ v = a • v := ha v
  rw [h1]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]

end CFSG.GH74.Generic.S1.Uni
