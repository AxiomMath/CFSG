module

public import CFSG.Goldschmidt.Basic
import CFSG.Walter.Bender1970.S3.FStar

namespace CFSG.Goldschmidt.G53
open CFSG.Walter
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem oddFitting_eq_of_isPGroup {X : Subgroup G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hX : IsPGroup p X) : Goldschmidt.oddCoreOf (CFSG.fittingSubgroupOf X) = X := by
  have : Fact p.Prime := ⟨hp⟩
  have hF : CFSG.fittingSubgroupOf X = X := fittingSubgroupOf_eq_self_of_isNilpotent hX.isNilpotent
  have hodd : Odd (Nat.card X) := by
    obtain ⟨k, hk⟩ := hX.exists_card_eq
    rw [hk]
    exact (hp.odd_of_ne_two hp2).pow
  rw [hF]
  unfold Goldschmidt.oddCoreOf
  have htop : CFSG.Open.goldschmidtOddCore X = ⊤ :=
    eq_top_iff.mpr (le_sSup ⟨Subgroup.normal_top, by rw [Subgroup.card_top]; exact hodd⟩)
  rw [htop, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end CFSG.Goldschmidt.G53
