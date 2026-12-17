module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Subgroup.Ker
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open Subgroup

private abbrev l28mInn (G : Type) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

private instance l28mInn_normal (G : Type) [Group G] : (l28mInn G).Normal :=
  ⟨by
    rintro _ ⟨g, rfl⟩ ψ
    refine ⟨ψ g, ?_⟩
    ext y
    simp [MulAut.conj_apply]⟩

private theorem l28m_card_quotient {G : Type} [Group G] [Finite G]
    (hZ : ∀ x : G, (∀ y : G, x * y = y * x) → x = 1) (hA : Nat.card (MulAut G) = 3 * Nat.card G) :
    Nat.card (MulAut G ⧸ l28mInn G) = 3 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hfin : Finite (MulAut G) := Nat.finite_of_card_ne_zero (by omega)
  have hinj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    refine Subgroup.mem_bot.mpr (hZ g fun y => ?_)
    have h := congrArg (fun α : MulAut G => α y) (MonoidHom.mem_ker.mp hg)
    simp only [MulAut.conj_apply, MulAut.one_apply] at h
    calc g * y = g * y * g⁻¹ * g := by group
      _ = y * g := by rw [h]
  have hInn : Nat.card (l28mInn G) = Nat.card G := by
    change Nat.card (MulAut.conj : G →* MulAut G).range = Nat.card G
    rw [MonoidHom.range_eq_map, Subgroup.card_map_of_injective hinj, Subgroup.card_top]
  have h := (l28mInn G).index_mul_card
  rw [hInn, hA] at h
  rw [← Subgroup.index_eq_card]
  have h3 : 3 * Nat.card G = (l28mInn G).index * Nat.card G := by rw [← h]
  exact (Nat.eq_of_mul_eq_mul_right hpos h3).symm

theorem l28m_exists_conj_of_pow_eq_one {G : Type} [Group G] [Finite G]
    (hZ : ∀ x : G, (∀ y : G, x * y = y * x) → x = 1) (hA : Nat.card (MulAut G) = 3 * Nat.card G)
    {ψ : MulAut G} {m : ℕ} (hψ : ψ ^ m = 1) (hm : Nat.Coprime m 3) :
    ∃ k : G, MulAut.conj k = ψ := by
  have hQ := l28m_card_quotient hZ hA
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hfin : Finite (MulAut G) := Nat.finite_of_card_ne_zero (by omega)
  let π : MulAut G →* MulAut G ⧸ l28mInn G := QuotientGroup.mk' _
  have h1 : π ψ ^ m = 1 := by rw [← map_pow, hψ, map_one]
  have h2 : π ψ ^ 3 = 1 := by
    have := pow_card_eq_one' (G := MulAut G ⧸ l28mInn G) (x := π ψ)
    rwa [hQ] at this
  have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rw [hm, pow_one] at h3
  have hmem : ψ ∈ l28mInn G := (QuotientGroup.eq_one_iff ψ).mp h3
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, hk⟩

theorem l28m_exists_conj_mul_of_outer {G : Type} [Group G] [Finite G]
    (hZ : ∀ x : G, (∀ y : G, x * y = y * x) → x = 1) (hA : Nat.card (MulAut G) = 3 * Nat.card G)
    {φ α : MulAut G} (hφ : ∀ g : G, MulAut.conj g ≠ φ) (hα : ∀ g : G, MulAut.conj g ≠ α) :
    (∃ g : G, α = MulAut.conj g * φ) ∨ (∃ g : G, α⁻¹ = MulAut.conj g * φ) := by
  have hQ := l28m_card_quotient hZ hA
  let π : MulAut G →* MulAut G ⧸ l28mInn G := QuotientGroup.mk' _
  have hnot : ∀ β : MulAut G, (∀ g : G, MulAut.conj g ≠ β) → π β ≠ 1 := by
    intro β hβ h
    obtain ⟨k, hk⟩ := (QuotientGroup.eq_one_iff β).mp h
    exact hβ k hk
  have hmk : ∀ β : MulAut G, π β = π φ → ∃ g : G, β = MulAut.conj g * φ := by
    intro β hβ
    have h1 : β⁻¹ * φ ∈ l28mInn G := QuotientGroup.eq.mp hβ
    have h2 : φ * β⁻¹ ∈ l28mInn G := (l28mInn_normal G).mem_comm h1
    obtain ⟨k, hk⟩ := h2
    refine ⟨k⁻¹, ?_⟩
    have : β⁻¹ = φ⁻¹ * MulAut.conj k := by rw [hk]; group
    calc β = (β⁻¹)⁻¹ := (inv_inv β).symm
      _ = (MulAut.conj k)⁻¹ * φ := by rw [this]; group
      _ = MulAut.conj k⁻¹ * φ := by rw [map_inv]
  rcases eq_or_inv_of_card_three hQ (hnot φ hφ) (hnot α hα) with h | h
  · exact Or.inl (hmk α h)
  · refine Or.inr (hmk α⁻¹ ?_)
    rw [map_inv, h, inv_inv]

end CFSG.LocalAnalysis.RankThreeTheoremC
