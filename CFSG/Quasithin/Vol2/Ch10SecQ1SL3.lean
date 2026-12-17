module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L238BridgeAlt57ModelBasic
public import CFSG.Quasithin.Background.JonesParshallSL3

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecA

namespace C10P01

open Matrix CFSG.Quasithin.JonesParshall CFSG.QuasithinUnique.Bridge.Alt57Model
open scoped commutatorElement

variable {K : Type} [Field K]

@[expose] def jMat3 (K : Type) [Field K] : SL3 K :=
  ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], by simp [det_fin_three]⟩

@[expose] def pMat3 (K : Type) [Field K] : SL3 K :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [det_fin_three]⟩

theorem coe_jMat3_sq [CharP K 2] :
    ((jMat3 K ^ 2 : SL3 K) : Matrix (Fin 3) (Fin 3) K) = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [Matrix.SpecialLinearGroup.coe_pow, sq]
  change !![(1 : K), 1, 0; 0, 1, 1; 0, 0, 1] * !![(1 : K), 1, 0; 0, 1, 1; 0, 0, 1] = _
  rw [Matrix.mul_fin_three]
  simp [h2]

theorem jMat3_pow_four [CharP K 2] : jMat3 K ^ 4 = 1 := by
  have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  apply Subtype.ext
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Matrix.SpecialLinearGroup.coe_pow, coe_jMat3_sq, sq,
    Matrix.mul_fin_three, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_three]
  simp [h2]

theorem pMat3_pow_three : pMat3 K ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change !![(0 : K), 0, 1; 1, 0, 0; 0, 1, 0] ^ 3 = 1
  rw [pow_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.one_fin_three]
  simp

theorem jMat3_sq_not_mem_center [CharP K 2] : jMat3 K ^ 2 ∉ Subgroup.center (SL3 K) := by
  intro hmem
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hmem
  have h02 := congrFun (congrFun hr 0) 2
  rw [coe_jMat3_sq] at h02
  simp at h02

theorem pMat3_not_mem_center : pMat3 K ∉ Subgroup.center (SL3 K) := by
  intro hmem
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hmem
  have h02 := congrFun (congrFun hr 0) 2
  change Matrix.scalar (Fin 3) r 0 2 = !![(0 : K), 0, 1; 1, 0, 0; 0, 1, 0] 0 2 at h02
  simp at h02

end C10P01

end CFSG.Quasithin.Vol2.Ch10.SecA
