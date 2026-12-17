module

public import CFSG.Quasithin.Vol2.Ch10SecQ4C1
import CFSG.Mathlib.Algebra.Field.MinimalAxioms

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecF.C10E4

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

theorem sl2_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (hx : x ^ 2 = 1) (hx1 : x ≠ 1) : x = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h'
    exact hp2 this
  have hdet := x.2
  have hm : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) * x = 1 := by
    have := congrArg (fun y : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
      (y : Matrix (Fin 2) (Fin 2) (ZMod p))) hx
    simpa [sq] using this
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10
  obtain ⟨hb, hc, hda, ha⟩ := entries_of_sq_eq_one h2 _ _ _ _ e00 e01 e10 hdet
  have hxm : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hda]
  rcases ha with h | h
  · exfalso
    apply hx1
    ext i j
    rw [hxm, h, one_smul]
    rfl
  · ext i j
    rw [hxm, h, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
    simp

end CFSG.Quasithin.Vol2.Ch10.SecF.C10E4
