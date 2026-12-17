module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.HardMathSupport.Meierfrankenfeld.LieOdd
open CFSG.LocalAnalysis.ComponentInitial

public theorem scalars_eq_bot_of_charP_three {K : Type} [Field K] [CharP K 3] :
    LinearFlag.scalars 3 K = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [eq_bot_iff]
  rintro A ⟨c, hc, hA⟩
  rw [Subgroup.mem_bot]
  have hc1 : (c : K) = 1 := by
    have h := congrArg (fun x : Kˣ => (x : K)) hc
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
    have hf := (frobenius_inj K 3)
    apply hf
    simp [frobenius_def, h]
  apply Subtype.ext
  rw [hA, hc1]
  simp

end CFSG.HardMathSupport.Meierfrankenfeld.LieOdd
