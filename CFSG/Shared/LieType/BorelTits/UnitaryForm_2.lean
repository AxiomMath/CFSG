module

public import CFSG.LieType.BorelTits.UnitaryForm
import CFSG.LinearAlgebra.LinearGroups.QuadraticFrobenius

namespace CFSG.Timmesfeld.Transvection.ModelRank
open CFSG.LieType.BorelTits
variable {F : Type} [Field F]

public theorem natCard_add_unitaryInvolution_eq [Finite F] [CharP F 2] {f : ℕ}
    (hF : Nat.card F = (2 ^ f) ^ 2) {y : F} (hy : unitaryInvolution F 2 f y = y) :
    Nat.card {c : F // c + unitaryInvolution F 2 f c = y} = 2 ^ f := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨c₀, hc₀⟩ := exists_add_unitaryInvolution_eq hF hy
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  have hf : f ≠ 0 := by
    rintro rfl
    rw [hF] at h1
    norm_num at h1
  have hq : 2 ≤ 2 ^ f :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hf)
  have hK : Fintype.card F = (2 ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card, hF]
  have hcount := CFSG.LinearGroups.card_pow_eq_self_of_card_eq_sq hq hK
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have e : {c : F // c + unitaryInvolution F 2 f c = y} ≃ {c : F // c ^ 2 ^ f = c} := by
    refine Equiv.subtypeEquiv (Equiv.addRight c₀) fun c => ?_
    rw [Equiv.coe_addRight, ← unitaryInvolution_apply F 2 f, map_add]
    constructor
    · intro h
      linear_combination h + hc₀ + (y - c - c₀) * h2
    · intro h
      linear_combination h - hc₀ + (c + c₀ - y) * h2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  convert hcount

end CFSG.Timmesfeld.Transvection.ModelRank
