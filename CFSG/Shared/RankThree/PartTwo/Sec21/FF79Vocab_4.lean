module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem v_inf_cen_eq {M : Subgroup G} (hM : IsMulCommutative M) (c : G) :
    M ⊓ Cen c = M ⊓ CenS (M ⊔ Subgroup.zpowers c : Subgroup G) := by
  ext s
  constructor
  · rintro ⟨hs, hsc⟩
    refine ⟨hs, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
    have hle : M ⊔ Subgroup.zpowers c ≤ Cen s := by
      refine sup_le (fun m hm => ?_) ?_
      · exact Subgroup.mem_centralizer_iff.mpr fun h hh => by
          rw [Set.mem_singleton_iff] at hh; subst hh; exact v_comm hM hs hm
      · refine (Subgroup.zpowers_le).mpr ?_
        refine Subgroup.mem_centralizer_iff.mpr fun h hh => ?_
        rw [Set.mem_singleton_iff] at hh; subst hh
        exact ((Subgroup.mem_centralizer_iff.mp hsc) c rfl).symm
    exact ((Subgroup.mem_centralizer_iff.mp (hle hy)) s rfl).symm
  · rintro ⟨hs, hsc⟩
    refine ⟨hs, Subgroup.mem_centralizer_iff.mpr fun h hh => ?_⟩
    rw [Set.mem_singleton_iff] at hh; subst hh
    exact (Subgroup.mem_centralizer_iff.mp hsc) h
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers h))

end CFSG.RankThree.PartTwo.Sec21.FF79.H4
