module

public import Mathlib.GroupTheory.Perm.Sign

namespace CFSG.Quasithin.ModC
open Equiv
open Equiv.Perm
variable {n : ℕ}

public theorem sign_conj (τ s : Perm (Fin n)) : sign (τ⁻¹ * s * τ) = sign s := by
  rw [map_mul, map_mul, map_inv]
  rw [mul_comm (sign τ)⁻¹ (sign s), mul_assoc, inv_mul_cancel, mul_one]

end CFSG.Quasithin.ModC

namespace CFSG.LocalAnalysis.GLTheoremA.CatB
open Equiv
open Equiv.Perm
set_option maxHeartbeats 400000

public theorem sign_swap_mul_swap {a b c d : Fin 8} (h1 : a ≠ b) (h2 : c ≠ d) :
    Equiv.Perm.sign (swap a b * swap c d) = 1 := by
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
  rfl

end CFSG.LocalAnalysis.GLTheoremA.CatB
