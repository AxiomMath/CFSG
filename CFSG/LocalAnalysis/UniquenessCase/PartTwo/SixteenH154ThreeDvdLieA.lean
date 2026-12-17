module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs16a
public import CFSG.Open.StatedAPI
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

theorem s16h_three_dvd_prod_Icc {q n : ℕ} (hq : 3 ∣ q ^ 2 - 1) (hn : 2 ≤ n) :
    3 ∣ ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1) := by
  refine dvd_trans hq (Finset.dvd_prod_of_mem _ ?_)
  rw [Finset.mem_Icc]
  exact ⟨le_rfl, hn⟩

theorem s16h_three_dvd_div_of_mul_dvd {N g : ℕ} (hg0 : 0 < g) (hg : g ∣ N)
    (h : 3 * g ∣ N) : 3 ∣ N / g := by
  have hN : N = g * (N / g) := (Nat.mul_div_cancel' hg).symm
  have hmul : g * 3 ∣ g * (N / g) := by
    rw [hN] at h
    rwa [mul_comm 3 g] at h
  exact (Nat.mul_dvd_mul_iff_left hg0).mp hmul

theorem s16h_three_dvd_sq_add_self_add_one {q : ℕ} (hq : 1 ≤ q) (h : 3 ∣ q - 1) :
    3 ∣ q ^ 2 + q + 1 := by
  rw [← Int.natCast_dvd_natCast]
  have h3 : (3 : ℤ) ∣ (q : ℤ) - 1 := by
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ℤ), ?_⟩
    have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub hq, Nat.cast_one]
    rw [← hcast, hk]
    push_cast
    ring
  have hcast : ((q ^ 2 + q + 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by
    push_cast
    ring
  rw [hcast]
  have hEq : (q : ℤ) ^ 2 + (q : ℤ) + 1 = ((q : ℤ) - 1) * ((q : ℤ) + 2) + 3 := by ring
  rw [hEq]
  exact dvd_add (h3.mul_right _) (dvd_refl 3)

theorem s16h_three_dvd_sq_sub_self_add_one {q : ℕ} (hq : 1 ≤ q) (h : 3 ∣ q + 1) :
    3 ∣ q ^ 2 - q + 1 := by
  rw [← Int.natCast_dvd_natCast]
  have h3 : (3 : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast h
  have hcast : ((q ^ 2 - q + 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
    have h1 : q ≤ q ^ 2 := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub h1]
    push_cast
    ring
  rw [hcast]
  have hEq : (q : ℤ) ^ 2 - (q : ℤ) + 1 = ((q : ℤ) + 1) * ((q : ℤ) - 2) + 3 := by ring
  rw [hEq]
  exact dvd_add (h3.mul_right _) (dvd_refl 3)

theorem s16h_three_mul_dvd_pow_add_one {q g : ℕ} (hq : 1 ≤ q) (hg : g ∣ q + 1)
    (h3 : 3 ∣ q + 1) : 3 * g ∣ q ^ 3 + 1 := by
  have h3q : 3 ∣ q ^ 2 - q + 1 := s16h_three_dvd_sq_sub_self_add_one hq h3
  have h1 : (q + 1) * 3 ∣ q ^ 3 + 1 := by
    rw [cube_add_one_eq q]
    exact mul_dvd_mul_left (q + 1) h3q
  rw [mul_comm (q + 1) 3] at h1
  exact dvd_trans (mul_dvd_mul_left 3 hg) h1

theorem s16h_three_mul_dvd_pow_sub_one {q g : ℕ} (hq : 1 ≤ q) (hg : g ∣ q - 1)
    (h3 : 3 ∣ q - 1) : 3 * g ∣ q ^ 3 - 1 := by
  have h3q : 3 ∣ q ^ 2 + q + 1 := s16h_three_dvd_sq_add_self_add_one hq h3
  have h1 : (q - 1) * 3 ∣ q ^ 3 - 1 := by
    rw [cube_sub_one_eq hq]
    exact mul_dvd_mul_left (q - 1) h3q
  rw [mul_comm (q - 1) 3] at h1
  exact dvd_trans (mul_dvd_mul_left 3 hg) h1

theorem s16h_subsingleton_statedSU_of_le_one {K : Type} [Field K] {n q : ℕ} (hn : n ≤ 1) :
    Subsingleton ↥(StatedSU n q K) := by
  have : Subsingleton ↥(StatedSL n K) := s16h_subsingleton_statedSL_of_le_one hn
  refine Subsingleton.intro fun a b => ?_
  have ha : (a : GL (Fin n) K) ∈ StatedSL n K := CFSG.Open.StatedAPI.statedSU_le_statedSL n q K a.2
  have hb : (b : GL (Fin n) K) ∈ StatedSL n K := CFSG.Open.StatedAPI.statedSU_le_statedSL n q K b.2
  have h : (⟨(a : GL (Fin n) K), ha⟩ : ↥(StatedSL n K)) = ⟨(b : GL (Fin n) K), hb⟩ :=
    Subsingleton.elim _ _
  have hval : (a : GL (Fin n) K) = (b : GL (Fin n) K) :=
    congrArg (fun z : ↥(StatedSL n K) => (z : GL (Fin n) K)) h
  exact Subtype.ext hval

theorem s16h_card_statedSp_zero (K : Type) [Field K] :
    Nat.card ↥(StatedSp 0 K) = 1 := by
  have : Subsingleton (Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) K) := inferInstance
  have : Subsingleton (GL (Fin 0 ⊕ Fin 0) K) :=
    Subsingleton.units_of_isUnit fun a _ => Subsingleton.elim a 1
  have : Subsingleton ↥(StatedSp 0 K) := inferInstance
  exact Nat.card_of_subsingleton 1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

