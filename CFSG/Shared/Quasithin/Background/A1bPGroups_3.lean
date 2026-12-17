module

public import CFSG.Quasithin.Background.A1bPGroups
public import CFSG.Quasithin.Background.D2Basic
import CFSG.HardMathSupport.Lang.Proving.FixedOrderCongruence
import CFSG.Mathlib.Data.Nat.ModEq

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_even_rk_fixV [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    (hcardW : Nat.card W = 2 ^ 6) {L : Subgroup (MulAut W)}
    (hL : IsElemAbelianOfRank 3 2 ↥L) {H : Subgroup (MulAut W)}
    (hHL : H ≤ L) (hHc : Nat.card H = 3) : Even (rk ↥(fixV H)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hHne : H ≠ ⊥ := by intro h; rw [h, Subgroup.card_bot] at hHc; norm_num at hHc
  obtain ⟨h, hhne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHne
  set hA : MulAut W := (h : MulAut W) with hhA
  have hhH : hA ∈ H := h.2
  have hhne' : hA ≠ 1 := fun h1 => hhne (Subtype.ext h1)
  have hh3 : hA ^ 3 = 1 := by
    have h' := s16e_e9_pow_three hL ⟨hA, hHL hhH⟩
    simpa using congrArg Subtype.val h'
  have hord : orderOf hA = 3 := by
    have hdvd : orderOf hA ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hh3
    have hle : orderOf hA ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have hne1 : orderOf hA ≠ 1 := fun h1 => hhne' (orderOf_eq_one_iff.mp h1)
    have hne2 : orderOf hA ≠ 2 := by intro h2; rw [h2] at hdvd; norm_num at hdvd
    have hpos : 1 ≤ orderOf hA := orderOf_pos hA
    omega
  have hzpH : Subgroup.zpowers hA = H := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hhH)
    rw [Nat.card_zpowers, hord, hHc]
  have hset : ∀ x : W, x ∈ fixV (Subgroup.zpowers hA) ↔ hA x = x := by
    intro x
    rw [mem_fixV]
    constructor
    · intro hx; exact hx hA (Subgroup.mem_zpowers hA)
    · intro hx y hy
      rw [Subgroup.mem_zpowers_iff] at hy
      obtain ⟨n, rfl⟩ := hy
      have ha_inv : hA⁻¹ x = x := by
        calc hA⁻¹ x = hA⁻¹ (hA x) := by rw [hx]
          _ = x := by simp
      exact zpow_induction_right (g := hA) (P := fun g => g x = x)
        (by rw [MulAut.one_apply])
        (fun g hg => by rw [MulAut.mul_apply, hx, hg])
        (fun g hg => by rw [MulAut.mul_apply, ha_inv, hg]) n
  have hcardfix : Nat.card (fixV H) = Nat.card {x : W // hA x = x} := by
    rw [← hzpH]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => hset x))
  have hmod := CFSG.HardMathSupport.Lang.Proving.card_modEq_card_fixedPoints_of_pow_prime
    (K := W) hA (p := 3) hh3
  rw [hcardW] at hmod
  have h64 : (64 : ℕ) ≡ 1 [MOD 3] := by decide
  have hfix1 : Nat.card {x : W // hA x = x} ≡ 1 [MOD 3] := hmod.symm.trans h64
  rw [← hcardfix, card_eq_two_pow hW (fixV H)] at hfix1
  exact even_of_two_pow_modEq_one hfix1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
