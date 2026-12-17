module

public import Certificates.Data.SmithEModel
import Mathlib.Data.Bool.Basic

namespace CFSG.SmithL6.K
open CFSG.SmithE (tri applyCols)

public theorem applyCols_xorL (cols : Array Nat) (a b : Nat) :
    applyCols cols (a ^^^ b) = applyCols cols a ^^^ applyCols cols b := by
  unfold applyCols
  generalize List.range cols.size = L
  suffices h : ∀ x y, L.foldl (fun acc m => if (a ^^^ b).testBit m then acc ^^^ cols[m]! else acc)
      (x ^^^ y) = L.foldl (fun acc m => if a.testBit m then acc ^^^ cols[m]! else acc) x ^^^
        L.foldl (fun acc m => if b.testBit m then acc ^^^ cols[m]! else acc) y by
    simpa using h 0 0
  induction L with
  | nil => intro x y; rfl
  | cons m L ih =>
    intro x y
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    rw [Nat.testBit_xor]
    cases a.testBit m <;> cases b.testBit m <;>
      simp only [Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;>
      (apply Nat.eq_of_testBit_eq
       intro i
       simp only [Nat.testBit_xor]
       cases x.testBit i <;> cases y.testBit i <;> cases (cols[m]!).testBit i <;> rfl)

end CFSG.SmithL6.K
