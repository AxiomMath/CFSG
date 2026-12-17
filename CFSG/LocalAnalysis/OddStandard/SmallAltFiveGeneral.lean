module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
import CFSG.Mathlib.GroupTheory.SpecificGroups.KleinFour

public section

namespace CFSG.OddStandard

open Subgroup

variable {G : Type*} [Group G]

theorem card_eq_card_range_mul_card_ker {H : Type*} [Group H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

theorem card_eq_of_maximal [Finite G] {p : ℕ} [Fact p.Prime] {X Q : Subgroup G} (hQX : Q ≤ X)
    (hQ : IsPGroup p Q) (hmax : ∀ Q' : Subgroup G, Q' ≤ X → IsPGroup p Q' → Q ≤ Q' → Q' = Q) :
    Nat.card Q = p ^ (Nat.card X).factorization p := by
  have hQ' : IsPGroup p (Q.subgroupOf X) := hQ.of_equiv (subgroupOfEquivOfLe hQX).symm
  obtain ⟨V, hV⟩ := hQ'.exists_le_sylow
  have h1 : Q ≤ (V : Subgroup X).map X.subtype := fun x hx =>
    ⟨⟨x, hQX hx⟩, hV (mem_subgroupOf.mpr hx), rfl⟩
  have h2 : (V : Subgroup X).map X.subtype = Q :=
    hmax _ (map_subtype_le _) (V.isPGroup.map _) h1
  rw [← h2, Subgroup.card_map_of_injective X.subtype_injective, Sylow.card_eq_multiplicity]

theorem nonempty_mulEquiv_klein {P : Subgroup G} (h4 : Nat.card P = 4)
    (hsq : ∀ p ∈ P, p * p = 1) :
    Nonempty (P ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hKP : IsKleinFour P :=
    isKleinFour_of_card_four' h4 fun x => Subtype.ext (hsq x x.2)
  have hKV : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    isKleinFour_of_card_four' (by
      rw [Nat.card_prod, Nat.card_eq_fintype_card]; rfl) (by decide)
  exact IsKleinFour.nonempty_mulEquiv

theorem mem_sup_iff_of_commute {A B : Subgroup G} (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (x : G) : x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  have hAB : A ≤ normalizer (B : Set G) := fun a ha =>
    centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun b hb => (hc a ha b hb).symm)
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right A B hAB, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem exists_pow_orderOf_eq_two {g : G} {k : ℕ} (hg : orderOf g = 2 ^ k) (hg1 : g ≠ 1) :
    ∃ m : ℕ, orderOf (g ^ m) = 2 := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact hg1 (orderOf_eq_one_iff.mp (by simpa using hg))
  have h2 : 2 ∣ orderOf g := by
    rw [hg]
    exact dvd_pow_self 2 hk
  exact ⟨orderOf g / 2, orderOf_pow_orderOf_div (by rw [hg]; positivity) h2⟩

end CFSG.OddStandard
