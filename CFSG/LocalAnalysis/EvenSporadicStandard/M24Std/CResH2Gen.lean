module

public import CFSG.Blueprint.MultiplierDefs
public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.CResEData
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public section

namespace CFSG.EvenSporadicStandard.M24Std

open Subgroup CFSG.Open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.Assembly.LowTwoRank CFSG.Blueprint.Multiplier

theorem range_elemAb_of_injective {A G : Type*} [CommGroup A] [Group G] (ψ : A →* G)
    (hψ : Function.Injective ψ) (h2 : ∀ a : A, a * a = 1) :
    (∀ a ∈ ψ.range, ∀ b ∈ ψ.range, a * b = b * a) ∧ (∀ a ∈ ψ.range, a * a = 1) ∧
      Nat.card ψ.range = Nat.card A := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨x, rfl⟩
    rw [← map_mul, h2, map_one]
  · exact (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv).symm

theorem center_eq_one_of_simple {E : Type} [Group E] [IsSimpleGroup E]
    (h : ∃ a b : E, a * b ≠ b * a) : ∀ e : E, (∀ x : E, x * e = e * x) → e = 1 := by
  intro e he
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center E) with hbot | htop
  · have : e ∈ center E := Subgroup.mem_center_iff.2 he
    rw [hbot] at this
    exact Subgroup.mem_bot.1 this
  · obtain ⟨a, b, hab⟩ := h
    have : a ∈ center E := htop ▸ Subgroup.mem_top a
    exact absurd (Subgroup.mem_center_iff.1 this b) (Ne.symm hab)

theorem eData_of_parts {E : Type} [Group E] [IsSimpleGroup E] {n : ℕ} (hn : Nat.card E = n)
    (hnp : ¬ n.Prime) (hbig : 256 < n) (h1080 : ¬ 1080 ∣ n)
    (hrank : ∃ m : ℕ, (∃ S₀ : Subgroup E, (∀ a ∈ S₀, ∀ b ∈ S₀, a * b = b * a) ∧
        (∀ a ∈ S₀, a * a = 1) ∧ Nat.card S₀ = 2 ^ m) ∧
      ((∀ p r : ℕ, p.Prime → p ≠ 2 → p ^ r * Nat.card E ∣ gl12 → r ≤ m) ∨
        ((∃ S₈ : Subgroup E, (∀ a ∈ S₈, ∀ b ∈ S₈, a * b = b * a) ∧ (∀ a ∈ S₈, a * a = 1) ∧
            Nat.card S₈ = 8 ∧
            ∀ s ∈ S₈, ∀ t ∈ S₈, s ≠ 1 → t ≠ 1 → ∃ g : E, g * s * g⁻¹ = t) ∧
          ∀ p r : ℕ, p.Prime → p ≠ 2 → p ^ r * Nat.card E ∣ gl12 → r ≤ 6)))
    (hopf : Nat.card (griessHopfMultiplier E) ∣ 2) (houter : Group.IsSolvable (Outer E)) :
    EData E := by
  have hnc : ∃ a b : E, a * b ≠ b * a := exists_noncomm_of_simple_not_prime (hn ▸ hnp)
  exact
    { chief := ⟨fun N _ => IsSimpleGroup.eq_bot_or_eq_top_of_normal N,
        center_eq_one_of_simple hnc, hrank⟩
      hopf := hopf
      outer := houter
      nonab := hnc
      big := hn ▸ hbig
      no3A6 := fun T _ hT _ _ _ _ =>
        h1080 (hn ▸ hT ▸ Subgroup.card_subgroup_dvd_card T) }

end CFSG.EvenSporadicStandard.M24Std
