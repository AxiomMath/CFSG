module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.RingTheory.Polynomial.Dickson
import CFSG.Shared.Mathlib.Algebra.Field.ZMod_6

public section

namespace CFSG.Quasithin.H13.QRC

open Subgroup

section CyclicAction

variable {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]

theorem apply_eq_self_of_pow {y : U ≃ₗ[ZMod 2] U} {p m : ℕ} (hp : p.Prime) (hyp : y ^ p = 1)
    (hpm : ¬ p ∣ m) {w : U} (hw : (y ^ m) w = w) : y w = w := by
  have hcop : Nat.gcd m p = 1 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hbez := Nat.gcd_eq_gcd_ab m p
  rw [hcop] at hbez
  have h1 : y = (y ^ m) ^ (Nat.gcdA m p) * (y ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez]
    simp
  rw [hyp, one_zpow, mul_one] at h1
  rw [h1]
  exact zpow_apply_of_apply_eq hw _

theorem mem_range_sub_of_commute {y g : U ≃ₗ[ZMod 2] U} (hgy : g * y = y * g) {w : U}
    (hw : w ∈ LinearMap.range ((y : U →ₗ[ZMod 2] U) - LinearMap.id)) :
    g w ∈ LinearMap.range ((y : U →ₗ[ZMod 2] U) - LinearMap.id) := by
  obtain ⟨u, rfl⟩ := hw
  refine ⟨g u, ?_⟩
  have h := congrArg (fun f : U ≃ₗ[ZMod 2] U => f u) hgy
  simp only [mul_apply_eq_comp] at h
  simp [h]

theorem eq_zero_of_mem_range_sub_of_fixed {y : U ≃ₗ[ZMod 2] U} (hy : Odd (orderOf y)) {w : U}
    (hw : w ∈ LinearMap.range ((y : U →ₗ[ZMod 2] U) - LinearMap.id)) (hfix : y w = w) :
    w = 0 := by
  obtain ⟨u, rfl⟩ := hw
  simp only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, map_sub] at hfix ⊢
  have h2 : (y * y) u = u := by
    rw [mul_apply_eq_comp]
    have h3 : y (y u) = y u - u + y u := by
      have := congrArg (· + y u) hfix
      simpa using this
    rw [h3]
    calc y u - u + y u = (y u + y u) + -u := by abel
      _ = u := by rw [f2_add_self, zero_add, neg_eq_self']
  obtain ⟨n, hn⟩ := hy
  have hpow : (y * y) ^ (n + 1) = y := by
    rw [← sq, ← pow_mul, show 2 * (n + 1) = orderOf y + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have h6 := s12_mem_fixSpace_pow h2 (n + 1)
  rw [hpow] at h6
  rw [h6, sub_self]

variable [Finite U]

end CyclicAction

section TwoParts

end TwoParts

open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial.LinearFlag

end CFSG.Quasithin.H13.QRC
