module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafInputs
import CFSG.Mathlib.Algebra.Group.Nat.Even
import CFSG.Mathlib.Algebra.Ring.Parity

namespace CFSG.ComponentClassification.CatFC.L4Order
open CFSG.ComponentClassification.CatLeaf

public theorem lieOrderDivisor_psu_four {f : ℕ} (hf : 1 ≤ f) : lieOrderDivisor .PSU 4 (2 ^ f) = 1 := by
  show Nat.gcd 4 (2 ^ f + 1) = 1
  simpa using gcd_two_pow_eq_one (a := 2) (even_two_pow hf).add_one

end CFSG.ComponentClassification.CatFC.L4Order

namespace CFSG.ComponentClassification.CatFC.L4Order
open CFSG.ComponentClassification.CatLeaf

public theorem lieOrderDivisor_psl_four {g : ℕ} (hg : 1 ≤ g) : lieOrderDivisor .PSL 4 (2 ^ g) = 1 := by
  show Nat.gcd 4 (2 ^ g - 1) = 1
  have hodd : Odd (2 ^ g - 1) :=
    Nat.Even.sub_odd (Nat.one_le_pow _ _ (by norm_num)) (even_two_pow hg) odd_one
  simpa using gcd_two_pow_eq_one (a := 2) hodd

end CFSG.ComponentClassification.CatFC.L4Order
