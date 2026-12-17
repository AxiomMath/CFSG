module

public import CFSG.LocalAnalysis.ComponentInitial.LinearUnitaryField

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.LocalAnalysis.ComponentInitial

public theorem unitaryFieldData_of_card {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Nat.card K = (2 ^ n) ^ 2) : UnitaryFieldData 2 n K :=
  ⟨Nat.prime_two, hn, by rw [hcard, ← pow_mul, Nat.mul_comm]⟩

end CFSG.LocalAnalysis.GLTheoremA.Y10F
