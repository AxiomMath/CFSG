module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.F7Geometry
public import CFSG.Quasithin.EmptyFaithful.S1422Basic
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.CosetGeom

theorem card_sylow_eq_pow {G : Type*} [Group G] [Finite G] {L S : Subgroup G} (hSL : S ≤ L)
    (hS : IsSylowTwoOf S L) {j m : ℕ} (hm : ¬ 2 ∣ m) (hL : Nat.card ↥L = 2 ^ j * m) :
    Nat.card ↥S = 2 ^ j := by
  obtain ⟨k, hk⟩ := hS.2.1.exists_card_eq
  have h1 := Subgroup.card_mul_index (S.subgroupOf L)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSL).toEquiv, hk, hL] at h1
  have hodd : ¬ 2 ∣ (S.subgroupOf L).index := hS.2.2
  rw [hk, pow_two_eq_of_odd hodd hm h1]

end CFSG.Quasithin
