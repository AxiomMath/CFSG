module

public import CFSG.GH74.Generic.QuaternionCentral
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.GH74.Generic

open Subgroup

variable {X : Type*} [Group X] [Finite X]

theorem outer_two_subgroup_not_centralizing (hX : Gen4 X) {j : ℕ} (hj : 1 ≤ j)
    {K : Subgroup X} (φ : Qgen j × Qgen j →* ↥K)
    (hφ : ∀ g, φ g = 1 → g = 1 ∨ g = (Qgen.z j, Qgen.z j)) (T : Subgroup X) (hT : IsPGroup 2 T)
    (hcomm : ∀ (a : Qgen j × Qgen j) (t : X), t ∈ T → (φ a : X) * t = t * (φ a : X)) : T ≤ K := by
  let Φ : Qgen j × Qgen j →* X := K.subtype.comp φ
  have hΦ : ∀ g, Φ g = 1 → g = 1 ∨ g = (Qgen.z j, Qgen.z j) := fun g hg =>
    hφ g (Subtype.ext hg)
  intro t ht
  obtain ⟨g, -, hg⟩ := qq_commuting_two_subgroup_le_range hX hj Φ hΦ T hT hcomm ht
  rw [← hg]
  exact (φ _).2

theorem outer_two_element_moves_qq (hX : Gen4 X) {j : ℕ} (hj : 1 ≤ j) {K : Subgroup X}
    (φ : Qgen j × Qgen j →* ↥K)
    (hφ : ∀ g, φ g = 1 → g = 1 ∨ g = (Qgen.z j, Qgen.z j)) {v : X} {n : ℕ}
    (hv : v ^ (2 ^ n) = 1) (hvK : v ∉ K) :
    ∃ a : Qgen j × Qgen j, v * (φ a : X) ≠ (φ a : X) * v := by
  by_contra hcon
  push Not at hcon
  have hT := GLS.Stage1.Thm3.Sec6.G2Syl.IASL2.isPGroup_zpowers_two hv
  have hle := outer_two_subgroup_not_centralizing hX hj φ hφ (Subgroup.zpowers v) hT
    (fun a t ht => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
      have h1 : Commute (φ a : X) v := (hcon a).symm
      exact (h1.zpow_right k).eq)
  exact hvK (hle (Subgroup.mem_zpowers v))

end CFSG.GH74.Generic
