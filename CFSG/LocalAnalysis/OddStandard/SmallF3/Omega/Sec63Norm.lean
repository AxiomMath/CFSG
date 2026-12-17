module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3L310Conj

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint
open scoped commutatorElement

variable {G : Type} [Group G]

theorem sec63_mem_normalizer_of_centralizes [Finite G] {y r : G} {V Y H : Subgroup G}
    (hY : IsComponentIn Y (centralizer ({y} : Set G))) (hr : r ∈ centralizer ({y} : Set G))
    (hV : IsComponentIn V H) (hVY : V ≤ Y) (hrV : ∀ a ∈ V, r * a = a * r) :
    r ∈ normalizer (Y : Set G) := by
  by_contra hn
  have hne : CFSG.conjugate Y r ≠ Y := fun h => hn (CGT.PushingUpLit.Glue.mem_normalizer_of_conjugate_eq' h)
  have hY' : IsComponentIn (CFSG.conjugate Y r) (centralizer ({y} : Set G)) := hY.conjugate hr
  have hcomm := hY.commute_of_ne hY' hne.symm
  apply hV.not_le_centralizer
  intro a ha
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  have hbY' : b ∈ CFSG.conjugate Y r := by
    rw [mem_conjugate_iff]
    have hrb : r * b * r⁻¹ = b := by
      rw [hrV b hb]
      group
    rw [hrb]
    exact hVY hb
  exact (hcomm a (hVY ha) b hbY').symm

end CFSG.OddStandard.SmallF3.Omega
