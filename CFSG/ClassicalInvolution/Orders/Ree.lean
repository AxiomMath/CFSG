module

public import CFSG.LieType.Ree.SmallReeModelSchreier

public section

namespace CFSG.ClassicalInvolution

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.Open
  CFSG.Assembly.LowTwoRank

theorem card_of_reeTitsModel_twistedG2 {G : Type} [Group G] {p f : ℕ}
    (h : ReeTitsModel G .twistedG2 p f) :
    p = 3 ∧ ∃ a : ℕ, 1 ≤ a ∧ f = 2 * a + 1 ∧ Nat.card G = ordRee (3 ^ f) := by
  obtain ⟨-, -, hp, -, hiso⟩ := small_Ree_model_Schreier G p f h
  refine ⟨hp, ?_⟩
  subst hp
  obtain ⟨hadm, a, hfa, hmodel⟩ := h
  have hf3 : 3 ≤ f := hadm.2.2.2.2.2
  have ha : 1 ≤ a := by omega
  refine ⟨a, ha, hfa, ?_⟩
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hmodel
  have : Fintype K := Fintype.ofFinite K
  have : CharP K ReeTag.G2.prime := charP_of_card_eq_prime_pow (f := f) (by
    rw [← Nat.card_eq_fintype_card, hK]
    rfl)
  obtain ⟨E⟩ := hiso a K hfa hK ⟨e⟩
  have hK' : Nat.card K = 3 ^ (2 * a + 1) := by rw [hK, hfa]
  obtain ⟨w₀, hw₀, -⟩ := weyl_longest_element ReeTag.G2.tag
  obtain ⟨-, -, -, -, -, -, -, -, -, hcard, -⟩ :=
    small_Ree_Borel_coset_Sylow_action a K hK' w₀ hw₀
  rw [Nat.card_congr E.toEquiv, hcard, ordRee, hfa]
  exact mul_right_comm _ _ _

end CFSG.ClassicalInvolution

end

namespace CFSG.ComponentClassification.GSThmB.P211X

public theorem not_sixteen_dvd_ordRee (k : ℕ) : ¬ 16 ∣ Open.ordRee (3 ^ (2 * k + 1)) := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h9 : (9 : ZMod 16) ^ k = 1 ∨ (9 : ZMod 16) ^ k = 9 := by
    induction k with
    | zero => exact Or.inl (pow_zero _)
    | succ k ih =>
      rcases ih with h | h
      · exact Or.inr (by rw [pow_succ, h, one_mul])
      · exact Or.inl (by rw [pow_succ, h]; decide)
  have hq1 : 1 ≤ 3 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hq : ((3 : ℕ) : ZMod 16) ^ (2 * k + 1) = 3 * 9 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [Open.ordRee, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_add, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_one, hq]
  rcases h9 with h | h <;> rw [h] <;> decide

end CFSG.ComponentClassification.GSThmB.P211X
