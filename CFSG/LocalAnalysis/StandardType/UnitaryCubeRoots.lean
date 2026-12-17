module

public import CFSG.LieType.BorelTits.UnitaryForm
public import CFSG.LocalAnalysis.StandardType.UnitaryCenterOrders
public import Mathlib.GroupTheory.Perm.Cycle.Type
import CFSG.Mathlib.Algebra.Group.Nat.Even
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.StandardType

namespace UnitaryCubeRoots

open CFSG.LieType.BorelTits

variable {F : Type} [Field F] [Finite F] [CharP F 2] {f : ℕ}

omit [CharP F 2] in
theorem exists_cubeRoot (hF : Nat.card F = (2 ^ f) ^ 2) (_hf : 1 ≤ f) :
    ∃ ζ : F, ζ ≠ 1 ∧ ζ ^ 3 = 1 := by
  have hdvd : 3 ∣ Nat.card Fˣ := by
    rw [Nat.card_units, hF]
    exact three_dvd_sq_sub_one_of_mod_ne_zero (two_pow_mod_three_ne_zero f)
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) 3 hdvd
  refine ⟨(ω : F), ?_, ?_⟩
  · intro h
    have hu : ω = 1 := Units.ext h
    rw [hu, orderOf_one] at hω
    omega
  · have h1 : ω ^ 3 = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
    have h2 : ((ω : F)) ^ 3 = 1 := by
      have := congrArg (fun x : Fˣ => (x : F)) h1
      simpa using this
    exact h2

theorem exists_cubeRoot_inv_of_odd (hF : Nat.card F = (2 ^ f) ^ 2) (hf : 1 ≤ f) (hfo : Odd f) :
    ∃ ζ : F, ζ ≠ 1 ∧ ζ ^ 3 = 1 ∧ unitaryInvolution F 2 f ζ = ζ⁻¹ := by
  obtain ⟨ζ, hζ1, hζ3⟩ := exists_cubeRoot hF hf
  refine ⟨ζ, hζ1, hζ3, ?_⟩
  have hpow : ζ ^ (2 ^ f) = ζ ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ f = 3 * t + 2 := by
      refine ⟨2 ^ f / 3, ?_⟩
      have h := Nat.div_add_mod (2 ^ f) 3
      have hm := CFSG.two_pow_mod_three_odd hfo
      omega
    rw [ht, pow_add, pow_mul, hζ3, one_pow, one_mul]
  have hsq : ζ ^ 2 = ζ⁻¹ := by
    have h : ζ ^ 2 * ζ = 1 := by rw [← pow_succ]; exact hζ3
    exact eq_inv_of_mul_eq_one_left h
  rw [unitaryInvolution_apply, hpow, hsq]

theorem exists_cubeRoot_fixed_of_even (hF : Nat.card F = (2 ^ f) ^ 2) (hf : 1 ≤ f) (hfe : Even f) :
    ∃ ζ : F, ζ ≠ 1 ∧ ζ ^ 3 = 1 ∧ unitaryInvolution F 2 f ζ = ζ := by
  obtain ⟨ζ, hζ1, hζ3⟩ := exists_cubeRoot hF hf
  refine ⟨ζ, hζ1, hζ3, ?_⟩
  have hpow : ζ ^ (2 ^ f) = ζ := by
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ f = 3 * t + 1 := by
      refine ⟨2 ^ f / 3, ?_⟩
      have h := Nat.div_add_mod (2 ^ f) 3
      have hm := two_pow_mod_three_even hfe
      omega
    rw [ht, pow_add, pow_mul, hζ3, one_pow, one_mul, pow_one]
  rw [unitaryInvolution_apply, hpow]

end UnitaryCubeRoots

end CFSG.StandardType
