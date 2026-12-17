module

public import CFSG.LocalAnalysis.WeakClosure81.FourFiveOrbit
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Open CFSG.Quasithin.A1b CFSG.Quasithin.E2.E22N Subgroup
open scoped Pointwise
open CFSG.Quasithin (IsSylowIn)

variable {Q : Type} [Group Q] [Finite Q]

theorem fourFive_orbit_centralizer_le {T N J X U C : Subgroup Q} (hT : IsSylowIn 2 T ⊤)
    (hN : FourFiveNMN N) (hJ : IsComponentOf J N) (hX : X = ⨆ t ∈ T, conjSub t J)
    (hU : U = X ⊔ T) (hC : C = U ⊓ Subgroup.centralizer (X : Set Q)) : C ≤ T := by
  have hTN : T ≤ Subgroup.normalizer (X : Set Q) := fourFive_le_normalizer_orbit hX
  have hTU : T ≤ U := by rw [hU]; exact le_sup_right
  have hUN : U ≤ Subgroup.normalizer (X : Set Q) := by
    rw [hU]
    exact sup_le Subgroup.le_normalizer hTN
  have hCU : C ≤ U := hC.le.trans inf_le_left
  have hCnormal : (C.subgroupOf U).Normal := by
    rw [hC]
    exact centralizer_inf_normal hUN
  have hCX : C ⊓ X = ⊥ := by
    rw [hC, inf_assoc, inf_comm (Subgroup.centralizer (X : Set Q)) X,
      fourFive_orbit_inf_centralizer hN hJ hX, inf_bot_eq]
  have hC2 : IsPGroup 2 C := by
    rw [isPGroup_iff_orderOf_dvd_pow]
    intro c
    obtain ⟨k, hk⟩ := exists_two_pow_mem_of_mem_sup hT.isPGroup hTN
      (show (c : Q) ∈ X ⊔ T from hU ▸ hCU c.2)
    have hcC : (c : Q) ^ 2 ^ k ∈ C := C.pow_mem c.2 (2 ^ k)
    have hbot : (c : Q) ^ 2 ^ k ∈ (⊥ : Subgroup Q) := by
      rw [← hCX]
      exact ⟨hcC, hk⟩
    have h1 : (c : Q) ^ 2 ^ k = 1 := Subgroup.mem_bot.mp hbot
    exact ⟨k, by rw [orderOf_dvd_iff_pow_eq_one]; exact Subtype.ext (by simpa using h1)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Quasithin.ASInputs.isSylowIn_of_le_top hT hTU).le_of_normal hCU hCnormal hC2

end CFSG.LocalAnalysis.WeakClosure81
