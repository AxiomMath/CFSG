module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

namespace CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof
open Matrix
variable {F : Type*} [Field F]

public theorem exists_entries (B : SpecialLinearGroup (Fin 2) F) :
    ∃ a b c d : F, (B : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] ∧ a * d - b * c = 1 := by
  refine ⟨(B : Matrix (Fin 2) (Fin 2) F) 0 0, (B : Matrix (Fin 2) (Fin 2) F) 0 1,
    (B : Matrix (Fin 2) (Fin 2) F) 1 0, (B : Matrix (Fin 2) (Fin 2) F) 1 1, eta_fin_two _, ?_⟩
  have h := B.2
  rwa [det_fin_two] at h

end CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof

namespace CFSG.Quasithin.FFC

public theorem card_sl2_two : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

end CFSG.Quasithin.FFC

namespace CFSG
open Matrix
universe v
variable {K : Type} [Field K]

public theorem X_mulVec {k : ℕ} {i j : Fin k} (hij : i ≠ j) (t : K) (v : Fin k → K) :
    ((SpecialLinearGroup.transvection hij t : SpecialLinearGroup (Fin k) K) :
      Matrix (Fin k) (Fin k) K) *ᵥ v = v + Pi.single i (t * v j) := by
  rw [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec_eq]
  congr 1
  ext l
  by_cases h : l = i
  · subst h
    simp
  · simp [h]

end CFSG

namespace CFSG.LocalAnalysis.ComponentInitial.FieldFourCover
open Matrix
variable {k : Type} [Field k]

public theorem trace_conj (g x : SpecialLinearGroup (Fin 3) k) :
    trace ((g⁻¹ * x * g : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
      trace (x : Matrix (Fin 3) (Fin 3) k) := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, one_mul]

end CFSG.LocalAnalysis.ComponentInitial.FieldFourCover

namespace CFSG.RankThree.PartTwo.Sec11.Item1118Res2Proof
open Matrix
variable {L : Type*} [Field L]

public theorem sl_ext {X Y : Matrix.SpecialLinearGroup (Fin 3) L}
    (h : (X : Matrix (Fin 3) (Fin 3) L) = Y) : X = Y :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j => by rw [h]

end CFSG.RankThree.PartTwo.Sec11.Item1118Res2Proof

namespace CFSG

open scoped MatrixGroups in
public theorem kl_noncomm_pair : ∃ i j : SL(2, ZMod 3), i ^ 4 = 1 ∧ j ^ 4 = 1 ∧ i * j ≠ j * i := by decide

end CFSG

namespace CFSG
open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K] {n : ℕ}

public theorem sl_coe_mul_inv (g : SpecialLinearGroup (Fin n) K) :
    (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

end CFSG

namespace CFSG.Quasithin.F112R.St84
open scoped commutatorElement
variable {G : Type*} [Group G]

public lemma commutatorElement_mul_left_of_commute {a b z : G} (hb : Commute z b) :
    ⁅a * z, b⁆ = ⁅a, b⁆ := by
  calc ⁅a * z, b⁆ = a * (z * b * z⁻¹) * a⁻¹ * b⁻¹ := by group
    _ = ⁅a, b⁆ := by rw [hb.mul_inv_cancel]; group

end CFSG.Quasithin.F112R.St84

namespace CFSG
open scoped IsMulCommutative Matrix
variable {n : ℕ} {R : Type*} [CommRing R]

public theorem transpose_transpose_sl (A : Matrix.SpecialLinearGroup (Fin n) R) :
    A.transpose.transpose = A :=
  Subtype.ext (Matrix.transpose_transpose _)

end CFSG

namespace CFSG.ClassicalInvolution.Q3.Q3T6
open Matrix
open scoped MatrixGroups

public theorem center_aux : ∀ g : SL(2, ZMod 3), (∀ h : SL(2, ZMod 3), g * h = h * g) →
    g = 1 ∨ g = -1 := by
  decide +kernel

end CFSG.ClassicalInvolution.Q3.Q3T6

namespace CFSG.ClassicalInvolution.Q3.Q3T6
open Matrix
open scoped MatrixGroups

public theorem q8_card_aux :
    (Finset.univ.filter fun x : SL(2, ZMod 3) => x ^ 4 = 1).card = 8 := by
  decide +kernel

end CFSG.ClassicalInvolution.Q3.Q3T6

namespace CFSG.ClassicalInvolution.Q3.Q3T6
open Matrix
open scoped MatrixGroups

public theorem exponent_aux : ∀ x : SL(2, ZMod 3), x ^ 8 = 1 → x ^ 4 = 1 := by
  decide +kernel

end CFSG.ClassicalInvolution.Q3.Q3T6

namespace CFSG
open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

public theorem transposeSL_one {d : ℕ} : (1 : SL(d, K)).transpose = 1 :=
  Subtype.ext Matrix.transpose_one

end CFSG

namespace CFSG
open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

public theorem transposeSL_transpose {d : ℕ} (A : SL(d, K)) : A.transpose.transpose = A :=
  Subtype.ext (Matrix.transpose_transpose _)

end CFSG

namespace CFSG
open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

public theorem transposeSL_mul {d : ℕ} (A B : SL(d, K)) :
    (A * B).transpose = B.transpose * A.transpose :=
  Subtype.ext (Matrix.transpose_mul _ _)

end CFSG

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS
open Matrix
variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
public theorem exists_mulVec_eq (v : Fin 2 → F) (hv : v ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin 2) F,
      (g : Matrix (Fin 2) (Fin 2) F).mulVec (Pi.single 0 1) = v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS
