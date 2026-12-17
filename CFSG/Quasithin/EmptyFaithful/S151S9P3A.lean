module

public import CFSG.LieType.BorelTits.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin

namespace HSRuLoc

namespace Excl

open CFSG.Open CFSG.LieType.BorelTits
open scoped commutatorElement

variable {G : Type} [Group G]

theorem exists_card_ker {L Q : Subgroup G} (hQL : Q ≤ L) {H : Type} [Group H] (π : ↥L →* H)
    (B : Subgroup H) (hB : ∀ y, y ∈ B ↔ ∃ q : G, ∃ hq : q ∈ Q, π ⟨q, hQL hq⟩ = y) :
    ∃ T : Subgroup G, T ≤ Q ∧ (∀ t ∈ T, ∃ l : ↥L, (l : G) = t ∧ π l = 1) ∧
      Nat.card ↥Q = Nat.card ↥B * Nat.card ↥T := by
  let φ : ↥Q →* H := π.comp (Subgroup.inclusion hQL)
  refine ⟨φ.ker.map Q.subtype, Subgroup.map_subtype_le _, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.mp ht
    exact ⟨Subgroup.inclusion hQL q, rfl, hq⟩
  · have hrange : φ.range = B := by
      ext y
      rw [hB y, MonoidHom.mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, q.2, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
    rw [Subgroup.card_map_of_injective Q.subtype_injective, ← Subgroup.card_ker_mul_card_range φ,
      hrange, mul_comm]

theorem commute_of_exists_ker {L : Subgroup G} {H : Type} [Group H] {π : ↥L →* H}
    (hz : π.ker ≤ Subgroup.center ↥L) {t : G} (ht : ∃ l : ↥L, (l : G) = t ∧ π l = 1) {y : G}
    (hy : y ∈ L) : y * t = t * y := by
  obtain ⟨l, rfl, hl⟩ := ht
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp (hz hl) ⟨y, hy⟩)

end Excl

end HSRuLoc

end CFSG.Quasithin
