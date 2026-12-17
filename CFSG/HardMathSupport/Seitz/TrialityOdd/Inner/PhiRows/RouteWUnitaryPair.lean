module

public import CFSG.HardMathSupport.Seitz.TrialityOdd.Inner.PhiRows.RouteWSym2
public import CFSG.RankThree.Classical2.SLnRootPermutingFixedGroups
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs

set_option linter.unusedSectionVars false

public section

namespace CFSG.HardMathSupport.Seitz.TrialityOdd.Inner

open Matrix
open CFSG.RankThree.Classical2 (conjSLn coe_conjSLn fixSubgroup)
open scoped MatrixGroups

section Inj

variable {K : Type} [Field K] {n : ℕ}

end Inj

section Card

end Card

section Simple

theorem sym2Hom_ker_eq_center {F : Type} [Field F] (_h2 : (2 : F) ≠ 0) :
    (sym2Hom F).ker = Subgroup.center SL(2, F) := by
  ext g
  rw [MonoidHom.mem_ker, sym2Hom_eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · refine ⟨-1, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨r, hr, hg⟩
    have hr' : r ^ 2 = 1 := by simpa using hr
    have hrr : r * r = 1 := by rw [← sq]; exact hr'
    rcases mul_self_eq_one_iff.1 hrr with h | h
    · left
      refine Subtype.ext ?_
      rw [← hg, h]
      simp
    · right
      refine Subtype.ext ?_
      rw [← hg, h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp

theorem sym2_range_simple {F : Type} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (h4 : 4 ≤ Nat.card F) : IsSimpleGroup (sym2Hom F).range := by
  have e : (sym2Hom F).range ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
    (QuotientGroup.quotientKerEquivRange (sym2Hom F)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (sym2Hom_ker_eq_center h2))
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4
  exact e.isSimpleGroup_congr.mpr inferInstance

end Simple

section Main

variable {ℓ f : ℕ} [Fact ℓ.Prime] {L k : Type} [Field L] [Field k] [Algebra k L] [IsAlgClosure k L]

theorem mapSL_algebraMap_injective :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 3) (algebraMap k L)) := by
  intro A B h
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have := congrArg (fun X : SL(3, L) => (X : Matrix (Fin 3) (Fin 3) L) i j) h
  simpa using this

theorem conj_sym2_form (P : GL (Fin 3) k) (c : k) (Z : SL(2, k)) :
    ((conjSLn P (sym2Hom k Z) : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) *
        (c • ((P : Matrix (Fin 3) (Fin 3) k) * sym2Form k * (P : Matrix (Fin 3) (Fin 3) k)ᵀ)) *
      ((conjSLn P (sym2Hom k Z) : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ =
    c • ((P : Matrix (Fin 3) (Fin 3) k) * sym2Form k * (P : Matrix (Fin 3) (Fin 3) k)ᵀ) := by
  have hM := sym2Mat_form (F := k) (Z : Matrix (Fin 2) (Fin 2) k) Z.det_coe
  have h1 : (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k) * (P : Matrix (Fin 3) (Fin 3) k) = 1 := P.inv_mul
  have h1t : (P : Matrix (Fin 3) (Fin 3) k)ᵀ * (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [coe_conjSLn, coe_sym2Hom, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  calc (P : Matrix (Fin 3) (Fin 3) k) * sym2Mat (Z : Matrix (Fin 2) (Fin 2) k) *
          (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k) *
        ((P : Matrix (Fin 3) (Fin 3) k) * sym2Form k * (P : Matrix (Fin 3) (Fin 3) k)ᵀ) *
        ((↑P⁻¹ : Matrix (Fin 3) (Fin 3) k)ᵀ * ((sym2Mat (Z : Matrix (Fin 2) (Fin 2) k))ᵀ *
          (P : Matrix (Fin 3) (Fin 3) k)ᵀ))
      = (P : Matrix (Fin 3) (Fin 3) k) * sym2Mat (Z : Matrix (Fin 2) (Fin 2) k) *
          ((↑P⁻¹ : Matrix (Fin 3) (Fin 3) k) * (P : Matrix (Fin 3) (Fin 3) k)) * sym2Form k *
          ((P : Matrix (Fin 3) (Fin 3) k)ᵀ * (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k)ᵀ) *
          (sym2Mat (Z : Matrix (Fin 2) (Fin 2) k))ᵀ * (P : Matrix (Fin 3) (Fin 3) k)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (P : Matrix (Fin 3) (Fin 3) k) * (sym2Mat (Z : Matrix (Fin 2) (Fin 2) k) * sym2Form k *
          (sym2Mat (Z : Matrix (Fin 2) (Fin 2) k))ᵀ) * (P : Matrix (Fin 3) (Fin 3) k)ᵀ := by
        rw [h1, h1t, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hM]

end Main

end CFSG.HardMathSupport.Seitz.TrialityOdd.Inner
