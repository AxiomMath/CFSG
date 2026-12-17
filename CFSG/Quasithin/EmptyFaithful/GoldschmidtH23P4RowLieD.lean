module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtH23P4RowLieA
public import CFSG.LocalAnalysis.ComponentInitial.SteinbergBXBinaryIndexThreeParabolics
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Defs_2

public section

namespace CFSG.Quasithin.H23P4

open Matrix CFSG.QuasithinUnique CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.LinearFlag
  CFSG.LocalAnalysis.ComponentInitial.LinearFlag.BinaryParabolic

theorem eq_zero_of_relIndex_unitriangular {n : ℕ}
    {Y : Subgroup (SpecialLinearGroup (Fin n) (ZMod 2))} (hUY : unitriangular n (ZMod 2) ≤ Y)
    {b : ℕ} (hb : (unitriangular n (ZMod 2)).relIndex Y = 5 ^ b) : b = 0 := by
  by_cases h : ∃ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n), reflection n (ZMod 2) j hj hjn ∈ Y
  · exfalso
    obtain ⟨j, hj, hjn, hr⟩ := h
    have hM : flagStabilizer n (ZMod 2) (Set.Icc 1 (n - 1) \ {j}) ≤ Y := by
      rw [parabolic_eq_closure hj hjn, Subgroup.closure_le]
      rintro g (hg | hg)
      · exact hUY hg
      · rw [Set.mem_singleton_iff] at hg
        rw [hg]
        exact hr
    have h3 : 3 ∣ (unitriangular n (ZMod 2)).relIndex Y := by
      have e := Subgroup.relIndex_mul_relIndex _ _ _ (H13.KG1297.unitriangular_le_flag _) hM
      rw [relIndex_parabolic hj hjn] at e
      exact Dvd.intro _ e
    rw [hb] at h3
    have h35 : 3 ∣ 5 := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  · have hY := (borel_overgroups Y (by rw [upperTriangular_eq_unitriangular]; exact hUY)).1
    have hcuts : Set.Icc 1 (n - 1) ⊆ borelOvergroupCuts Y := by
      intro i hi
      obtain ⟨hi1, hin⟩ := hi
      exact ⟨hi1, by omega, fun hr => h ⟨i, hi1, by omega, hr⟩⟩
    have hYU : Y ≤ unitriangular n (ZMod 2) :=
      calc Y = flagStabilizer n (ZMod 2) (borelOvergroupCuts Y) := hY
        _ ≤ flagStabilizer n (ZMod 2) (Set.Icc 1 (n - 1)) := flagStabilizer_anti hcuts
        _ = unitriangular n (ZMod 2) := flagStabilizer_Icc
    rw [le_antisymm hYU hUY, Subgroup.relIndex_self] at hb
    exact (Nat.pow_eq_one.mp hb.symm).resolve_left (by norm_num)

theorem noFiveIndex_specialLinear_two {n : ℕ} (hn : 1 ≤ n) :
    NoFiveIndex (SpecialLinearGroup (Fin n) (ZMod 2)) :=
  NoFiveIndex.of_sylow (E9P2.FinInst.isSylowTwoOf_unitriangular hn) fun _ hU _ hb =>
    eq_zero_of_relIndex_unitriangular hU hb

end CFSG.Quasithin.H23P4
