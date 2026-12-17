module

public import Mathlib.Algebra.GCDMonoid.Multiset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.GCD.Prime

/-!
# Supplementary lemmas for `Mathlib.Dynamics.PeriodicPts.Lemmas`

Lemmas about notions from `Mathlib.Dynamics.PeriodicPts.Lemmas` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_mem_dvd_of_prime_dvd_lcm {s : Multiset ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ s.lcm) : ∃ n ∈ s, p ∣ n := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (by simpa using h) hp.not_dvd_one
  | cons a s ih =>
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, Nat.Prime.dvd_lcm hp] at h
    rcases h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨n, hn, hpn⟩ := ih hs
      exact ⟨n, Multiset.mem_cons_of_mem hn, hpn⟩

end CFSG
