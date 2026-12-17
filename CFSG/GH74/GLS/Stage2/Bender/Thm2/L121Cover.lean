module

public import CFSG.GH74.GLS.Stage2.Bender.Thm2.L121Alt
public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.GH74.GLS.Stage2.Bender.Thm1.Defs
public import CFSG.GH74.GLS.Stage2.Signalizer.Defs
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage12 CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Bg CFSG.GH74.GLS.Stage2.Signalizer
  CFSG.GH74.GLS.Stage2.Bender.Thm1 CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.L121

theorem card_eq_two_mul {K : Type} [Group K] {n : ℕ} (h : IsDoubleCoverOfAlt K n) :
    Nat.card K = 2 * Nat.card (alternatingGroup (Fin n)) := by
  obtain ⟨-, hc, ⟨e⟩⟩ := h
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center K)
  rw [Nat.card_congr e.toEquiv, hc] at h1
  omega

theorem factorization_two_pow_mul {m : ℕ} (hm : ¬ 2 ∣ m) (hm0 : m ≠ 0) :
    (2 ^ 8 * m).factorization 2 = 8 := by
  rw [Nat.factorization_mul (by positivity) hm0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  simp

variable {G : Type} [Group G] [Finite G]

theorem card_S_eq {z : G} {S : Subgroup G} (ctx : Stage2Ctx G z Kind.ly S) : Nat.card ↥S = 2 ^ 8 := by
  have hd := ctx.data
  cases hd with
  | ly hm =>
    obtain ⟨n, hn, hs⟩ := hm
    have hcov := hs.cover
    have h1 := ctx.sylow.card_eq
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (pPrimeCore 2 ↥(Cen z))
    have h3 : Nat.card (CentralizerBar z) = 2 * Nat.card (alternatingGroup (Fin n)) :=
      card_eq_two_mul hcov
    have hodd := OddStandard.ThmC.O2.A8.oc_odd_card ↥(Cen z)
    have hodd' : ¬ 2 ∣ Nat.card (pPrimeCore 2 ↥(Cen z)) := fun h =>
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    have hfac : (Nat.card ↥(Cen z)).factorization 2 = 8 := by
      rw [h2]
      change (Nat.card (CentralizerBar z) * Nat.card (pPrimeCore 2 ↥(Cen z))).factorization 2 = 8
      rw [Nat.factorization_mul (Nat.card_pos).ne' (Nat.card_pos).ne']
      rw [add_apply, Nat.factorization_eq_zero_of_not_dvd hodd', add_zero, h3]
      rcases hn with rfl | rfl
      · rw [card_alt_ten]
        have := factorization_two_pow_mul (m := 14175) (by norm_num) (by norm_num)
        simpa using this
      · rw [card_alternatingGroup_eleven]
        have := factorization_two_pow_mul (m := 155925) (by norm_num) (by norm_num)
        simpa using this
    rw [h1, hfac]

end CFSG.GH74.GLS.Stage2.Bender.Thm2.L121
