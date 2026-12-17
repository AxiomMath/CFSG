module

public import CFSG.GroupTheory.PCore.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Order.CompletePartialOrder

namespace CFSG.SeitzReduction.F4Pilot
open Subgroup
variable {H : Type*} [Group H] [Finite H]

public theorem oddCore_quotient_eq_bot : oddCore (H ⧸ oddCore H) = ⊥ := by
  set π := QuotientGroup.mk' (oddCore H) with hπ
  set N := (oddCore (H ⧸ oddCore H)).comap π with hN
  have hNn : N.Normal := (CFSG.oddCore_normal _).comap π
  have hidx : N.index = (oddCore (H ⧸ oddCore H)).index :=
    index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
  have h1 := N.card_mul_index
  have h2 := (oddCore (H ⧸ oddCore H)).card_mul_index
  have h3 := card_eq_card_quotient_mul_card_subgroup (oddCore H)
  have hcard : Nat.card N = Nat.card (oddCore (H ⧸ oddCore H)) * Nat.card (oddCore H) := by
    have hidx0 : N.index ≠ 0 := index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hidx0)
    rw [h1, h3, ← h2, hidx]
    ring
  have hNodd : Odd (Nat.card N) := by
    rw [hcard]
    exact (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore _).mul (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore H)
  have hNle : N ≤ oddCore H := le_sSup ⟨hNn, hNodd⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (oddCore H) x
  rw [mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hNle hx

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.QuasithinUnique

public theorem isPGroup_two_center_of_oddCore_eq_bot {Q : Type*} [Group Q] [Finite Q]
    (hcore : CFSG.oddCore Q = ⊥) : IsPGroup 2 (Subgroup.center Q) := by
  intro z
  obtain ⟨k, m, hm, hord⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos (z : Q)).ne'
  refine ⟨k, Subtype.ext ?_⟩
  have hy : orderOf ((z : Q) ^ 2 ^ k) = m := by
    rw [orderOf_pow_of_dvd (by positivity) (hord ▸ dvd_mul_right _ _), hord,
      Nat.mul_div_cancel_left _ (by positivity)]
  have hyc : (z : Q) ^ 2 ^ k ∈ Subgroup.center Q := Subgroup.pow_mem _ z.2 _
  have hzp : Subgroup.zpowers ((z : Q) ^ 2 ^ k) ≤ Subgroup.center Q :=
    (Subgroup.zpowers_le).mpr hyc
  have hnormal : (Subgroup.zpowers ((z : Q) ^ 2 ^ k)).Normal := Subgroup.normal_of_le_center hzp
  have hle : Subgroup.zpowers ((z : Q) ^ 2 ^ k) ≤ CFSG.oddCore Q :=
    le_sSup ⟨hnormal, by rwa [Nat.card_zpowers, hy]⟩
  rw [hcore, le_bot_iff, Subgroup.zpowers_eq_bot] at hle
  exact_mod_cast hle

end CFSG.QuasithinUnique
