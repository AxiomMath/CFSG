module

public import Mathlib.Algebra.Field.ZMod

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharP.Basic`

Lemmas about notions from `Mathlib.Algebra.CharP.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_nsmul_eq_of_prime {q : ℕ} [NeZero q] (hq : q.Prime) {m : Fin q} (hm : m ≠ 0)
    (c : Fin q) : ∃ n : ℕ, n • m = c := by
  have : Fact q.Prime := ⟨hq⟩
  set e := ZMod.finEquiv q with he
  have hM : e m ≠ 0 := fun h => hm (by
    simpa using e.injective (show e m = e 0 by simpa using h))
  refine ⟨((e c) * (e m)⁻¹).val, e.injective ?_⟩
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id, inv_mul_cancel_right₀ hM]

theorem not_dvd_of_modEq_pow {p q M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (hq : q ≡ 1 [MOD p ^ M]) :
    ¬ p ∣ q := by
  intro h
  have h1 : q % p = 1 % p := Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) hq
  rw [Nat.mod_eq_zero_of_dvd h, Nat.mod_eq_of_lt hp.one_lt] at h1
  exact zero_ne_one h1

end CFSG
