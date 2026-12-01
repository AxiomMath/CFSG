module

public import Mathlib.NumberTheory.Multiplicity

public section

namespace CFSG.RankThree.PartTwo.Sec11

theorem three_dvd_sq_sub_one {q : ℕ} (h3 : ¬ 3 ∣ q) : 3 ∣ q ^ 2 - 1 := by
  have hq : q ^ 2 % 3 = 1 := by
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (fun h => h3 (h ▸ dvd_zero 3)))
  omega

theorem padicValNat_cube_sq_sub_one {q : ℕ} (hq : 2 ≤ q) (h3 : ¬ 3 ∣ q) :
    padicValNat 3 ((q ^ 3) ^ 2 - 1) = padicValNat 3 (q ^ 2 - 1) + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : 1 < q ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
  have hx : ¬ 3 ∣ q ^ 2 := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  have h := Nat.multiplicity_pow_sub_pow (p := 3) (by decide : Odd 3) (x := q ^ 2) (y := 1) h1
    (three_dvd_sq_sub_one h3) hx (n := 3) (by norm_num)
  rw [one_pow, Nat.Prime.multiplicity_self] at h
  rw [← pow_mul, mul_comm 3 2, pow_mul]
  exact h

theorem three_adic_L2 {q : ℕ} (hq : 2 ≤ q) (h3 : ¬ 3 ∣ q) {A B : ℕ}
    (hA : A * Nat.gcd 2 (q ^ 3 - 1) = q ^ 3 * ((q ^ 3) ^ 2 - 1))
    (hB : B * Nat.gcd 2 (q - 1) = q * (q ^ 2 - 1)) :
    9 ∣ A ∧ B.factorization 3 < A.factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq3 : ¬ 3 ∣ q ^ 3 := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  have hq0 : 0 < q := by omega
  have h1 : 1 < q ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
  have h1' : 1 < (q ^ 3) ^ 2 := Nat.one_lt_pow (by norm_num) (Nat.one_lt_pow (by norm_num) (by omega))
  have hg : ∀ n : ℕ, multiplicity 3 (Nat.gcd 2 n) = 0 := by
    intro n
    have hd : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
    have hle : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left _ (by norm_num)
    have hcases : Nat.gcd 2 n = 1 ∨ Nat.gcd 2 n = 2 := by omega
    rcases hcases with h | h
    · rw [h]; simp
    · rw [h]; exact multiplicity_eq_zero_of_not_dvd (by norm_num)
  have hA0 : A ≠ 0 := by
    rintro rfl
    have : 0 < q ^ 3 * ((q ^ 3) ^ 2 - 1) := Nat.mul_pos (by positivity) (by omega)
    omega
  have hB0 : B ≠ 0 := by
    rintro rfl
    have : 0 < q * (q ^ 2 - 1) := Nat.mul_pos hq0 (by omega)
    omega
  have hgA0 : Nat.gcd 2 (q ^ 3 - 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'
  have hgB0 : Nat.gcd 2 (q - 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'
  have hvA : multiplicity 3 A = multiplicity 3 (q ^ 2 - 1) + 1 := by
    have hc : multiplicity 3 ((q ^ 3) ^ 2 - 1) = multiplicity 3 (q ^ 2 - 1) + 1 := by
      simpa only [Nat.padicValNat_def] using padicValNat_cube_sq_sub_one hq h3
    have h := congrArg (multiplicity 3) hA
    rw [Nat.multiplicity_mul hA0 hgA0, hg, add_zero,
      Nat.multiplicity_mul (by positivity) (by omega), multiplicity_eq_zero_of_not_dvd hq3, zero_add,
      hc] at h
    exact h
  have hvB : multiplicity 3 B = multiplicity 3 (q ^ 2 - 1) := by
    have h := congrArg (multiplicity 3) hB
    rw [Nat.multiplicity_mul hB0 hgB0, hg, add_zero,
      Nat.multiplicity_mul (by omega) (by omega), multiplicity_eq_zero_of_not_dvd h3, zero_add] at h
    exact h
  have hge : 1 ≤ multiplicity 3 (q ^ 2 - 1) := by
    exact one_le_multiplicity_of_dvd (by omega) (three_dvd_sq_sub_one h3)
  refine ⟨?_, ?_⟩
  · have h2 : 2 ≤ multiplicity 3 A := by omega
    have := (multiplicity_dvd_iff_le (p := 3) (n := 2) hA0).2 h2
    simpa using this
  · rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three, hvA, hvB]
    omega

end CFSG.RankThree.PartTwo.Sec11
