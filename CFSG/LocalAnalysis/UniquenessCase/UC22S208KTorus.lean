module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S208KCommon
public import CFSG.Quasithin.Vol2.Ch11SecAKE13
import CFSG.LocalAnalysis.UniquenessCase.UC22S208KParab
import CFSG.RankThree.PartOne.S12K.Rigidity
import CFSG.Adapters.StatedClassicalSmallOrders
public import CFSG.LocalAnalysis.EvenSmallLie.CatalogOrdersLie
public import CFSG.Timmesfeld.Orders.Bang
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open Subgroup CFSG.Blueprint

theorem s208k_dvd_of_dvd_ordTrialityD4 {m r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ CFSG.Open.ordTrialityD4 (2 ^ m)) : r ∣ 2 ^ (m * 12) - 1 := by
  simp only [CFSG.Open.ordTrialityD4, ← pow_mul] at h
  have hd : ∀ k, k ∣ 12 → 2 ^ (m * k) - 1 ∣ 2 ^ (m * 12) - 1 := fun k hk =>
    Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left m hk)
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h)) hr2
      · refine h.trans ⟨2 ^ (m * 4) - 1, ?_⟩
        have e3 : 2 ^ (m * 12) = (2 ^ (m * 4)) ^ 3 := by rw [← pow_mul]; ring_nf
        have e2 : 2 ^ (m * 8) = (2 ^ (m * 4)) ^ 2 := by rw [← pow_mul]; ring_nf
        rw [e3, e2, cube_sub_one _ Nat.one_le_two_pow]
        exact mul_comm _ _
    · exact h.trans (hd 6 (by norm_num))
  · exact h.trans (hd 2 (by norm_num))

theorem s208k_dvd_factor_of_dvd_ordTwistedF4 {m r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ CFSG.Open.ordTwistedF4 (2 ^ m)) :
    r ∣ 2 ^ (m * 6) + 1 ∨ r ∣ 2 ^ (m * 4) - 1 ∨ r ∣ 2 ^ (m * 3) + 1 ∨ r ∣ 2 ^ m - 1 := by
  simp only [CFSG.Open.ordTwistedF4, ← pow_mul] at h
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · rcases hr.dvd_mul.mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h)) hr2
        · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem s208k_dvd_of_dvd_ordTwistedF4 {m r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ CFSG.Open.ordTwistedF4 (2 ^ m)) : r ∣ 2 ^ (m * 12) - 1 := by
  have hd : ∀ k, k ∣ 12 → 2 ^ (m * k) - 1 ∣ 2 ^ (m * 12) - 1 := fun k hk =>
    Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left m hk)
  have ha : ∀ k, 2 * k ∣ 12 → 2 ^ (m * k) + 1 ∣ 2 ^ (m * 12) - 1 := fun k hk =>
    (Dvd.intro_left _
      (two_pow_double_sub_one (m * k)).symm).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 (by
        rw [show 2 * (m * k) = m * (2 * k) by ring]
        exact Nat.mul_dvd_mul_left m hk))
  rcases s208k_dvd_factor_of_dvd_ordTwistedF4 hr hr2 h with h | h | h | h
  · exact h.trans (ha 6 (by norm_num))
  · exact h.trans (hd 4 (by norm_num))
  · exact h.trans (ha 3 (by norm_num))
  · exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right m 12))

theorem s208k_three_dvd_of_seven_dvd_ordTwistedF4 {m : ℕ}
    (h : 7 ∣ CFSG.Open.ordTwistedF4 (2 ^ m)) : 3 ∣ m := by
  have h7 : CFSG.Timmesfeld.IsPrimitivePrimeDivisor 7 3 :=
    ⟨by norm_num, by norm_num, fun j hj0 hj => by interval_cases j <;> norm_num⟩
  rcases s208k_dvd_factor_of_dvd_ordTwistedF4 (by norm_num) (by norm_num) h with h | h | h | h
  · exact absurd ((by norm_num : 3 ∣ 6).mul_left m) ((h7.dvd_add_one_iff (by norm_num) _).mp h).2
  · exact Nat.Coprime.dvd_of_dvd_mul_right (by norm_num)
      ((h7.dvd_sub_one_iff (by norm_num) _).mp h)
  · exact absurd (dvd_mul_left 3 m) ((h7.dvd_add_one_iff (by norm_num) _).mp h).2
  · exact (h7.dvd_sub_one_iff (by norm_num) _).mp h

theorem s208k_two_le_gcd {A : Type} [Group A] {m n : ℕ} (hn : 2 < n) (h3 : ¬ 3 ∣ n)
    (hA : IsL2 A n ∨ IsSz A n)
    (h12 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ Nat.card A → r ∣ 2 ^ (m * 12) - 1) :
    2 ≤ Nat.gcd n m := by
  have hc3 : Nat.Coprime n 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  have hsq : ∀ k : ℕ, (2 ^ k) ^ 2 = 2 ^ (2 * k) := fun k => by rw [← pow_mul, mul_comm]
  have hdvd : n ∣ m * 2 := by
    rcases hA with hA | hA
    · obtain ⟨r, hr⟩ := CFSG.Timmesfeld.exists_isPrimitivePrimeDivisor (k := 2 * n) (by omega)
        (by omega)
      have hrA : r ∣ Nat.card A := by
        rw [CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_two_two
          (LieModel.statedClassicalModel hA (by decide)), hsq]
        exact dvd_mul_of_dvd_right hr.dvd _
      have h := (hr.dvd_sub_one_iff (by omega) _).mp (h12 r hr.prime (hr.ne_two (by omega)) hrA)
      refine hc3.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) ?_)
      rw [show 2 * (m * 2 * 3) = m * 12 by ring]
      exact h
    · obtain ⟨a, -, rfl, hc⟩ := s208k_card_of_isSz hA
      obtain ⟨r, hr⟩ := CFSG.Timmesfeld.exists_isPrimitivePrimeDivisor (k := 4 * (2 * a + 1))
        (by omega) (by omega)
      have hr1 : r ∣ 2 ^ (2 * (2 * a + 1)) + 1 := (hr.dvd_add_one_iff (by omega) _).mpr
        ⟨⟨1, by ring⟩, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
      have hrA : r ∣ Nat.card A := by
        rw [hc, hsq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 _) _
      have h := (hr.dvd_sub_one_iff (by omega) _).mp (h12 r hr.prime (hr.ne_two (by omega)) hrA)
      refine (hc3.dvd_of_dvd_mul_right
        (Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) ?_)).mul_right 2
      rw [show 4 * (m * 3) = m * 12 by ring]
      exact h
  have hg : Nat.gcd n m ≠ 1 := fun hg => by
    have := Nat.le_of_dvd (by norm_num) (Nat.Coprime.dvd_of_dvd_mul_left hg hdvd)
    omega
  have hg0 : Nat.gcd n m ≠ 0 := fun h => by
    rw [Nat.gcd_eq_zero_iff] at h
    omega
  omega

theorem s208k_exists_odd_prime_dvd {d a b : ℕ} (hd : 2 ≤ d) (hda : d ∣ a) (hdb : d ∣ b) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a - 1 ∧ p ∣ 2 ^ b - 1 := by
  have h4 : 4 ≤ 2 ^ d :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show 2 ^ d - 1 ≠ 1 by omega)
  refine ⟨p, hp, ?_, hpd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hda),
    hpd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdb)⟩
  rintro rfl
  have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  omega

section Phi36

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.AlgebraicGroups
  CFSG.RankThree.Chevalley CFSG.RankThree.PartOne.KE CFSG.RankThree.PartOne.KGD
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.RankThree.Lattice
  CFSG.RankThree.PartOne.KLC
open scoped Matrix Polynomial


end Phi36

section Certified


variable {X : Type} [Group X] [Finite X]

theorem s208k_goal_of_is3D4 {m : ℕ} (hX : Is3D4 X m) {P : Subgroup X} {n : ℕ} (hn : 2 < n)
    (hQ : IsL2 (Bar2 (Hinf P)) n ∨ IsSz (Bar2 (Hinf P)) n) : S208kGoal P n := by
  have hC := LieModel.chevalleyExceptionalModel hX (by decide)
  have hcard : Nat.card X = CFSG.Open.ordTrialityD4 (2 ^ m) :=
    CFSG.EvenSmallLie.CatalogOrders.card_eq_lieOrd_of_exceptional hC
  have hQX : Nat.card (Bar2 (Hinf P)) ∣ Nat.card X :=
    (card_quotient_dvd_card (CFSG.pCore 2 ↥(Hinf P))).trans (card_subgroup_dvd_card (Hinf P))
  obtain ⟨d, hd, hdn, hdm⟩ : ∃ d, 2 ≤ d ∧ d ∣ n ∧ d ∣ m * 3 := by
    by_cases h3 : 3 ∣ n
    · exact ⟨3, by norm_num, h3, dvd_mul_left 3 m⟩
    · exact ⟨_, s208k_two_le_gcd hn h3 hQ fun r hr hr2 hrQ =>
        s208k_dvd_of_dvd_ordTrialityD4 hr hr2 (hcard ▸ hrQ.trans hQX),
        Nat.gcd_dvd_left _ _, (Nat.gcd_dvd_right _ _).trans (dvd_mul_right m 3)⟩
  obtain ⟨p, hp, hp2, hpn, hpm⟩ := s208k_exists_odd_prime_dvd hd hdn hdm
  rw [pow_mul, cube_sub_one _ Nat.one_le_two_pow] at hpm
  exact s208k_goal_of_two_le hQ hp hp2 hpn (Quasithin.Vol2.Ch11.SecA.C10KH.two_le_pRank_is3D4 hC hp (hp.dvd_mul.mp hpm))

theorem s208k_goal_of_isF4 {m : ℕ} (hX : LieModel X .twistedF4 0 2 m) {P : Subgroup X} {n : ℕ}
    (hn : 2 < n) (hQ : IsL2 (Bar2 (Hinf P)) n ∨ IsSz (Bar2 (Hinf P)) n) : S208kGoal P n := by
  have hR := (LieModel.reeTitsModel hX (by decide)).2
  have hcard := CFSG.RankThree.PartOne.S12K.card_of_reeTitsModel_twistedF4 hR
  have hQX : Nat.card (Bar2 (Hinf P)) ∣ Nat.card X :=
    (card_quotient_dvd_card (CFSG.pCore 2 ↥(Hinf P))).trans (card_subgroup_dvd_card (Hinf P))
  obtain ⟨d, hd, hdn, hdm⟩ : ∃ d, 2 ≤ d ∧ d ∣ n ∧ d ∣ m := by
    by_cases h3 : 3 ∣ n
    · have h7 : 7 ∣ Nat.card X := (Nat.pow_sub_one_dvd_pow_sub_one 2 h3 :
        2 ^ 3 - 1 ∣ 2 ^ n - 1).trans ((s208k_two_pow_sub_one_dvd_factor hQ).trans hQX)
      exact ⟨3, by norm_num, h3, s208k_three_dvd_of_seven_dvd_ordTwistedF4 (hcard ▸ h7)⟩
    · exact ⟨_, s208k_two_le_gcd hn h3 hQ fun r hr hr2 hrQ =>
        s208k_dvd_of_dvd_ordTwistedF4 hr hr2 (hcard ▸ hrQ.trans hQX), Nat.gcd_dvd_left _ _,
        Nat.gcd_dvd_right _ _⟩
  obtain ⟨p, hp, hp2, hpn, hpm⟩ := s208k_exists_odd_prime_dvd hd hdn hdm
  exact s208k_goal_of_two_le hQ hp hp2 hpn
    (CFSG.Quasithin.Vol2.Ch11.SecA.C10KH.two_le_pRank_is2F4 hR hp hp2 hpm)

end Certified

end CFSG.LocalAnalysis.UniquenessCase.UC22
