module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Shared.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.Quasithin.JonesParshall.Curtis

open Matrix

abbrev BM : Type := Fin 5 → ℕ

@[expose] def toMat (A : BM) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j => if (A i).testBit j then 1 else 0

@[expose] def rowMul (a : ℕ) (B : BM) : ℕ :=
  (if a.testBit 0 then B 0 else 0) ^^^ (if a.testBit 1 then B 1 else 0) ^^^
    (if a.testBit 2 then B 2 else 0) ^^^ (if a.testBit 3 then B 3 else 0) ^^^
      (if a.testBit 4 then B 4 else 0)

@[expose] def bmul (A B : BM) : BM := fun i => rowMul (A i) B

@[expose] def bone : BM := ![1, 2, 4, 8, 16]

theorem toMat_bmul (A B : BM) : toMat (bmul A B) = toMat A * toMat B := by
  ext i j
  simp only [toMat, bmul, rowMul, of_apply, Matrix.mul_apply, Fin.sum_univ_five, Nat.testBit_xor,
    testBit_ite, D35Chk.ite_xor_zmod, D35Chk.ite_and_zmod]
  rfl

theorem toMat_bone : toMat bone = 1 := by decide

end CFSG.Quasithin.JonesParshall.Curtis
