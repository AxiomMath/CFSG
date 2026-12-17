module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Quasithin.Background.A4Defs
public import CFSG.Quasithin.EmptyFaithful.S1422Basic

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

@[expose] def HeSubO2_kz : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], Nonempty (Q ≃* CFSG.Blueprint.NativeSporadic.Carrier .He) →
    ∀ U : Subgroup Q, Nat.card U = 2 ^ 10 * 3 ^ 2 →
      ∃ Y : Subgroup Q, Y ≤ U ∧ (Y.subgroupOf U).Normal ∧ Nat.card Y = 2 ^ 6 * 3 ∧
        Y ≤ oTwoUpper U

theorem card_dvd_two_pow_ten_of_isPGroup_kz {Q : Type} [Group Q] [Finite Q]
    (hQ : Nat.card Q = 4030387200) (R : Subgroup Q) (hR : IsPGroup 2 R) :
    Nat.card R ∣ 2 ^ 10 := by
  obtain ⟨k, hk⟩ := hR.exists_card_eq
  have hdvd : Nat.card R ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card R
  rw [hQ, hk] at hdvd
  have hodd : Nat.Coprime (2 ^ k) 3935925 := Nat.Coprime.pow_left k (by norm_num)
  have h2 : 2 ^ k ∣ 2 ^ 10 * 3935925 := by
    rw [show (4030387200 : ℕ) = 2 ^ 10 * 3935925 by norm_num] at hdvd
    exact hdvd
  rw [hk]
  exact hodd.dvd_of_dvd_mul_right h2

theorem card_le_of_two_pow_dvd_nine_mul_kz {b a : ℕ} (h : 2 ^ b ∣ 9 * 2 ^ a) : 2 ^ b ≤ 2 ^ a := by
  have hc : Nat.Coprime (2 ^ b) 9 := Nat.Coprime.pow_left b (by norm_num)
  exact Nat.le_of_dvd (by positivity) (hc.dvd_of_dvd_mul_left h)

end CFSG.Quasithin.H13
