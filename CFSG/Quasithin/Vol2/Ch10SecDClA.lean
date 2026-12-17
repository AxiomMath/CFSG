module

public import CFSG.Quasithin.Vol2.Ch10SecD33E
public import CFSG.Quasithin.Vol2.Ch10SecD33F
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.ThirdParty.QiuzhenCFSG.Glauberman.DicksonClassification
import CFSG.Shared.ThirdParty.QiuzhenCFSG.GorensteinWalter.LinearThreeEquiv

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecD

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13 CFSG.QuasithinUnique
open scoped MatrixGroups

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_quot_dvd_of_le {K H : Subgroup G} (hKH : K ≤ H) :
    Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) ∣ Nat.card H :=
  (Dvd.intro _ (Subgroup.card_eq_card_quotient_mul_card_subgroup (CFSG.pCore 2 ↥K)).symm).trans
    (Subgroup.card_dvd_of_le hKH)

theorem nonempty_alt5_of_type {K : Subgroup G} (hns : ¬ Group.IsSolvable ↥K) {a : ℕ}
    (hdvd : Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) ∣ 2 ^ a * 225)
    (htype : (∃ m : ℕ, 0 < m ∧ Even m ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F),
        Nat.card F = 2 ^ m ∧
        Nonempty (↥K ⧸ CFSG.pCore 2 ↥K ≃* Matrix.SpecialLinearGroup (Fin 2) F)) ∨
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nonempty (↥K ⧸ CFSG.pCore 2 ↥K ≃* PSL(2, ZMod p))) :
    Nonempty (↥K ⧸ CFSG.pCore 2 ↥K ≃* alternatingGroup (Fin 5)) := by
  rcases htype with ⟨m, hm0, hmev, F, _, _, hF, ⟨φ⟩⟩ | ⟨p, hp, hp2, ⟨φ⟩⟩
  · have hc : Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) = 2 ^ m * ((2 ^ m) ^ 2 - 1) := by
      rw [Nat.card_congr φ.toEquiv, CFSG.GorensteinWalter.sl2_card_formula, hF]
    have hm : m = 2 := by
      have h1 : (2 ^ m) ^ 2 - 1 ∣ 2 ^ a * 225 := by
        rw [hc] at hdvd
        exact (Dvd.intro_left _ rfl).trans hdvd
      have hodd : Odd ((2 ^ m) ^ 2 - 1) := by
        have he : Even ((2 ^ m) ^ 2) :=
          Nat.even_pow.mpr ⟨Nat.even_pow.mpr ⟨even_two, hm0.ne'⟩, two_ne_zero⟩
        have hpos : 0 < (2 ^ m) ^ 2 := by positivity
        obtain ⟨r, hr⟩ := he
        exact ⟨r - 1, by omega⟩
      have h2 : (2 ^ m) ^ 2 - 1 ∣ 225 :=
        (Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hodd)).dvd_of_dvd_mul_left h1
      have h3 : (2 ^ m) ^ 2 - 1 ≤ 225 := Nat.le_of_dvd (by norm_num) h2
      obtain ⟨k, rfl⟩ := hmev
      by_contra hne
      have hk : 4 ≤ k + k := by omega
      have h16 : 16 ≤ 2 ^ (k + k) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (k + k) := Nat.pow_le_pow_right (by norm_num) hk
      have : 256 ≤ (2 ^ (k + k)) ^ 2 := by
        calc 256 = 16 ^ 2 := by norm_num
          _ ≤ (2 ^ (k + k)) ^ 2 := Nat.pow_le_pow_left h16 2
      omega
    subst hm
    have := isSimpleGroup_of_sl2 φ le_rfl hF
    exact K1.Alt.nonempty_mulEquiv_alternatingGroup_five_of_card_sixty (by rw [hc]; norm_num)
  · have : Fact p.Prime := ⟨hp⟩
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hFc : Nat.card (ZMod p) = p ^ 1 := by rw [Nat.card_zmod, pow_one]
    have hcardL := CFSG.GorensteinWalter.psl2_card_formula (ZMod p)
      (CFSG.Walter.isOddPrimePower_of_card hFc hodd one_pos)
    rw [Nat.card_zmod] at hcardL
    have hc : Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) = p * (p ^ 2 - 1) / 2 := by
      rw [Nat.card_congr φ.toEquiv, hcardL]
    obtain ⟨k, hk⟩ := Nat.eight_dvd_sq_sub_one_of_odd hodd
    have hc' : Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) = p * (4 * k) := by
      rw [hc, hk, show p * (8 * k) = 2 * (p * (4 * k)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hp225 : p ∣ 225 := by
      have h1 : p ∣ 2 ^ a * 225 := (Dvd.intro _ hc'.symm).trans hdvd
      exact (Nat.Coprime.pow_right a
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).dvd_of_dvd_mul_left h1
    have hp35 : p = 3 ∨ p = 5 := by
      have h9 : p ∣ 3 ^ 2 * 5 ^ 2 := by simpa using hp225
      rcases (Nat.Prime.dvd_mul hp).mp h9 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))
    rcases hp35 with rfl | rfl
    ·
      exfalso
      have hsol : Group.IsSolvable ↥(barSub K K) := by
        have := isSolvable_psl2_three
        have : Group.IsSolvable (↥K ⧸ CFSG.pCore 2 ↥K) :=
          Group.isSolvable_of_surjective (f := φ.symm.toMonoidHom) φ.symm.surjective
        infer_instance
      exact hns (isSolvable_of_barSub le_rfl hsol)
    · have := isSimpleGroup_of_psl2 le_rfl φ
      exact K1.Alt.nonempty_mulEquiv_alternatingGroup_five_of_card_sixty (by rw [hc]; norm_num)

end CFSG.Quasithin.Vol2.Ch10.SecD
