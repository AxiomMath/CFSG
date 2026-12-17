module

public import CFSG.Sporadic.J4.QTRankProof
import CFSG.Sporadic.J4
import CFSG.Sporadic.J4.QTOutChar

namespace CFSG.Quasithin.E2P.J4Two
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.QT

public theorem P0_le_centralizer :
    P0 ≤ Subgroup.centralizer ({eta uJ 11 1131} : Set J) := by
  have hZ := Zc_eq j4Facts.mat j4Facts 1 (by norm_num)
  have hmem : eta uJ 11 1131 ∈ Zc 1 := by
    rw [hZ]
    have hm : ucsMasks.getD 1 [] = [0, 1131] := rfl
    exact ⟨1131, by rw [hm]; simp, rfl⟩
  intro x hx
  rw [Subgroup.mem_centralizer_singleton_iff]
  have h := hmem.2 x hx
  have h1 : eta uJ 11 1131 * x * (eta uJ 11 1131)⁻¹ * x⁻¹ = 1 := h
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)).symm

end CFSG.Quasithin.E2P.J4Two
