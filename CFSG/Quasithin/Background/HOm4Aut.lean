module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields
public import CFSG.GroupTheory.ABGLocalTools.SL2FieldAutPGammaL

public section

namespace CFSG.Quasithin.H.Om4

open Matrix CFSG.GorensteinWalter CFSG.ComponentClassification.CatalogueSchreierLinearTwo
  CFSG.ABGLocalTools

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
theorem sl2_commutator_eq_top (h4 : 4 ≤ Nat.card K) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)), (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K))⁆ =
      (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)) := by
  have hs := sl2_isSimple h4
  rcases hs.eq_bot_or_eq_top_of_normal ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)),
      (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K))⁆ with h | h
  · exfalso
    set a : SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp⟩
    set b : SpecialLinearGroup (Fin 2) K := ⟨!![1, 0; 1, 1], by simp⟩
    have hab : a * b * a⁻¹ * b⁻¹ ∈ ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)),
        (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K))⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
        (Subgroup.mem_top (G := SpecialLinearGroup (Fin 2) K) b)
    rw [h, Subgroup.mem_bot] at hab
    have h1 : a * b = b * a := by
      calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
        _ = b * a := by rw [hab, one_mul]
    have h2 := congrArg (fun g : SpecialLinearGroup (Fin 2) K =>
      (g : Matrix (Fin 2) (Fin 2) K) 0 0) h1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h2
    simp [a, b, Matrix.mul_apply, Fin.sum_univ_two] at h2
  · exact h

end CFSG.Quasithin.H.Om4
