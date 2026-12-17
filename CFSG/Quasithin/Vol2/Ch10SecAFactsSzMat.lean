module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Blueprint.Catalog
public import CFSG.LieType.Ree.SmallReeFrattiniTorusNormalizer

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecA

open CFSG.Blueprint CFSG.LieType.Ree

variable {a : ℕ} {K : Type} [Field K]

theorem fixed_suzukiS {Y : Fin 4 → K} (h : ∀ u v : K, (suzukiS a u v).mulVec Y = Y) :
    Y 0 = 0 ∧ Y 1 = 0 ∧ Y 2 = 0 := by
  have h1 := congrFun (h 1 0) 1
  have h2 := congrFun (h 1 0) 2
  have h3 := congrFun (h 1 0) 3
  simp [suzukiS, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1 h2 h3
  have e0 : Y 0 = 0 := by linear_combination h1
  have e1 : Y 1 = 0 := by linear_combination h2
  refine ⟨e0, e1, ?_⟩
  rw [e0, e1] at h3
  linear_combination h3

theorem suzukiS_mulVec_e4 (u v z : K) :
    (suzukiS a u v).mulVec ![0, 0, 0, z] = ![0, 0, 0, z] := by
  ext i
  fin_cases i <;> simp [suzukiS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem suzukiD_mulVec_e4 (l : Kˣ) (z : K) :
    (suzukiD a l).mulVec ![0, 0, 0, z] =
      ![0, 0, 0, ((l ^ (-1 - (2 ^ a : ℤ)) : Kˣ) : K) * z] := by
  ext i
  fin_cases i <;> simp [suzukiD, Matrix.mulVec_diagonal]

theorem coprime_two_pow_add_one (a : ℕ) : Nat.Coprime (2 ^ a + 1) (2 ^ (2 * a + 1) - 1) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h : 2 ^ (2 * a + 1) - 1 = (2 * 2 ^ a - 2) * (2 ^ a + 1) + 1 := by
    have e : 2 ^ (2 * a + 1) = 2 * 2 ^ a * 2 ^ a := by ring
    rw [e]
    zify [Nat.one_le_two_pow, (by omega : 2 ≤ 2 * 2 ^ a),
      (by nlinarith : 1 ≤ 2 * 2 ^ a * 2 ^ a)]
    ring
  rw [h, Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

end CFSG.Quasithin.Vol2.Ch10.SecA
