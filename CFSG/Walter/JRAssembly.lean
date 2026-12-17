module

public import CFSG.Walter.Assembly
public import CFSG.Walter.J1.Defs
public import CFSG.Walter.ReeOrder.JTMain
public import CFSG.LinearAlgebra.LinearGroups.SmallFieldModels
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import CFSG.Shared.FeitThompson.OddOrderTheorem_3

public section

namespace CFSG.Walter

open scoped MatrixGroups

@[expose] def Walter67Hyp : Prop := ∀ (G : Type) [Group G] [Finite G], IsTypeJR G →
  (∃ a b : G, a * b ≠ b * a) → ∀ t : G, orderOf t = 2 →
  ∃ (p f : ℕ) (_ : Fact p.Prime) (K : Subgroup G), Odd p ∧ 0 < f ∧ 5 ≤ p ^ f ∧
    K ≤ Subgroup.centralizer ({t} : Set G) ∧ t ∉ K ∧
    Subgroup.centralizer ({t} : Set G) = Subgroup.zpowers t ⊔ K ∧
    Nonempty (K ≃* PSL(2, GaloisField p f))

@[expose] def J1RecogHyp : Prop := ∀ (G : Type) [Group G] [Finite G], J1.JankoHyp G →
  Nonempty (G ≃* CFSG.Open.walterJ1)

@[expose] def JTThreeHyp : Prop := ∀ (G : Type) [Group G] [Finite G] (h : JT.JTHyp G),
  h.p ≠ 2 → h.p = 3

@[expose] def JRStrongHyp : Prop := ∀ (G : Type) [Group G] [Finite G], IsTypeJR G →
  (∃ a b : G, a * b ≠ b * a) → Nonempty (Ward.ReeTypeHyp G) ∨
    Nonempty (G ≃* CFSG.Open.walterJ1)

theorem jrStrongHyp_of
    (hW : Walter67Hyp) (hJ1 : J1RecogHyp) (hJT : JTThreeHyp) :
    JRStrongHyp := by
  intro G _ _ hJR hnonab
  have hS : IsSimpleGroup G := hJR.1
  obtain ⟨t, ht⟩ : ∃ t : G, orderOf t = 2 :=
    exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp (even_card_of_isSimpleGroup hnonab))
  obtain ⟨p, f, hp, K, hpodd, hf, h5, hKC, htK, hC, ⟨e⟩⟩ := hW G hJR hnonab t ht
  rcases (show 5 = p ^ f ∨ 5 < p ^ f by omega) with h5' | h5'
  ·
    have hp5 : p = 5 ∧ f = 1 := Nat.prime_five.pow_eq_iff.mp h5'.symm
    obtain ⟨rfl, rfl⟩ := hp5
    obtain ⟨eA⟩ := (CFSG.LinearGroups.five_field_linear_two_alternating_five_model
      (GaloisField 5 1) (by simpa using GaloisField.card 5 1 one_ne_zero)).1
    exact Or.inr (hJ1 G ⟨hS, hJR.2.1, t, ht, K, hKC, htK, hC, e.trans eA⟩)
  ·
    let h : JT.JTHyp G := ⟨p, f, h5', hJR.2.1, index_ne_two_of_simple hnonab, t, ht, K,
      hKC, htK, hC, e⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hpodd) even_two
    exact Or.inl (h.nonempty_reeTypeHyp_of_three (hJT G h hp2))

theorem exists_card_eq_ordRee
    {G : Type} [Group G] [Finite G] (h : Ward.ReeTypeHyp G) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.card G = CFSG.Open.ordRee (3 ^ (2 * m + 1)) := by
  obtain ⟨⟨k, hk, hq⟩, hcard⟩ := Ward.ward_order h
  exact ⟨k, hk, by rw [hcard, hq, CFSG.Open.ordRee]⟩

theorem jrHyp_of_jrStrongHyp
    (h : JRStrongHyp) : JRHyp := by
  intro G _ _ hJR hnonab
  rcases h G hJR hnonab with hR | hJ
  · obtain ⟨hR⟩ := hR
    exact Or.inl (exists_card_eq_ordRee hR)
  · exact Or.inr hJ

end CFSG.Walter
