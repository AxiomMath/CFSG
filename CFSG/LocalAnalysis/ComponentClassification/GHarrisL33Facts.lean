module

public import Certificates.Certificate22603

public section

namespace CFSG.ComponentClassification.GHarris.SCert.SE

theorem mul_gen0_comm : ∀ s : SE, s * gen 0 = gen 0 * s := by decide +kernel

theorem x_comm_a : invRep 5 * invRep 7 = invRep 7 * invRep 5 := by decide

theorem a3a4_comm_a : invRep 3 * invRep 7 = invRep 7 * invRep 3 := by decide

theorem a3a4_comm_t : invRep 3 * invRep 1 = invRep 1 * invRep 3 := by decide

theorem comm_x_a3a4 : invRep 1 = (invRep 5)⁻¹ * (invRep 3)⁻¹ * invRep 5 * invRep 3 := by decide

theorem invRep_mul_self' : ∀ i : Fin 9, invRep i * invRep i = 1 := by decide

theorem a3a4_ne_gen0 : invRep 3 ≠ gen 0 := by decide

theorem a3a4_ne_t : invRep 3 ≠ invRep 1 := by decide

theorem a3a4_ne_tz : invRep 3 ≠ invRep 1 * gen 0 := by decide

theorem conj_x_xt : (invRep 3)⁻¹ * gen 6 * invRep 3 = gen 6 * invRep 1 := by decide

theorem conj_x_xtz : (gen 2 * invRep 3)⁻¹ * gen 6 * (gen 2 * invRep 3) =
    gen 6 * invRep 1 * gen 0 := by decide

end CFSG.ComponentClassification.GHarris.SCert.SE
