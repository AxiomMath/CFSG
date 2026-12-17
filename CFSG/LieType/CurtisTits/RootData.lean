module

public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Algebra.Module.LinearMap.End
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic

public section

namespace CFSG.LieType.CurtisTits

variable {I : Type*} {M : CoxeterMatrix I} {W : Type*} [Group W] (cs : CoxeterSystem M W)

structure IsCTRootSystem [DecidableEq I] (ρ : W →* Module.End ℤ (I → ℤ)) (Φ : Set (I → ℤ)) :
    Prop where
  single_mem : ∀ i, Pi.single i 1 ∈ Φ
  smul_mem : ∀ (w : W), ∀ γ ∈ Φ, ρ w γ ∈ Φ
  exists_eq : ∀ γ ∈ Φ, ∃ (w : W) (i : I) (c : ℤ), c ≠ 0 ∧ γ = c • ρ w (Pi.single i 1)
  simple_single : ∀ i, ρ (cs.simple i) (Pi.single i 1) = -Pi.single i 1
  simple_apply_of_ne : ∀ (i : I) (v : I → ℤ) (j : I), j ≠ i → ρ (cs.simple i) v j = v j
  not_isLeftDescent : ∀ (v : W) (k : I), 0 ≤ ρ v⁻¹ (Pi.single k 1) → ¬ cs.IsLeftDescent v k
  eq_single : ∀ (J : Set I) (u : W) (i : I), (∀ j ∈ J, ¬ cs.IsLeftDescent u j) →
    (∀ k ∉ J, ρ u (Pi.single i 1) k = 0) → ∃ m ∈ J, ρ u (Pi.single i 1) = Pi.single m 1
  exists_parabolic : ∀ (J : Set I) (w : W) (i : I), (∀ k ∉ J, ρ w (Pi.single i 1) k = 0) →
    ∃ z ∈ cs.parabolic J, ∃ m ∈ J, ρ z (ρ w (Pi.single i 1)) = Pi.single m 1

end CFSG.LieType.CurtisTits

end

namespace CFSG.ComponentClassification.RankTwoClassical
open scoped Matrix
variable {ι : Type} {K : Type} [Fintype ι] [DecidableEq ι] [Field K]

omit [Fintype ι] [DecidableEq ι] in
public theorem _root_.CFSG.matrix_add_self_wedge [CharP K 2] (X : Matrix ι ι K) : X + X = 0 := by
  rw [← two_smul K X, CharTwo.two_eq_zero, zero_smul]

end CFSG.ComponentClassification.RankTwoClassical

namespace CFSG.RankThree.PartTwo.KFacts
open Matrix
variable {K : Type} [Field K] [CharP K 2]

public theorem _root_.CFSG.ASVolI.burnsideF4f_add_self_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : A + A = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.ComponentClassification.OddSelector
open Matrix
variable {k : Type} [Field k] [Finite k]

omit [Finite k] in
public theorem _root_.CFSG.StandardType.lblk_scalar_eq_smul_one {n : ℕ} (c : k) :
    Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) k) := by
  rw [smul_one_eq_diagonal]
  rfl

end CFSG.ComponentClassification.OddSelector

namespace CFSG
open scoped Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem sInv_mul_sMat :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) F) * !![0, 1; -1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CFSG

namespace CFSG
open scoped Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem sMat_mul_sInv :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) F) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CFSG
