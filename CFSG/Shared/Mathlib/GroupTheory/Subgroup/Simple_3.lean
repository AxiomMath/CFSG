module

public import CFSG.Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.PGroup

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148H
open CFSG
open scoped Pointwise
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem isPGroup_quotient_sup {Y P : Subgroup X} (hPY : P ≤ Subgroup.normalizer (Y : Set X))
    (hP : IsPGroup 3 P) :
    haveI := normal_subgroupOf_sup hPY
    IsPGroup 3 (↥(Y ⊔ P) ⧸ Y.subgroupOf (Y ⊔ P)) := by
  have := normal_subgroupOf_sup hPY
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, hy, p, hp, hyp⟩ := linodd_mem_sup_decomp hPY g.2
  obtain ⟨n, hn⟩ := hP ⟨p, hp⟩
  refine ⟨n, ?_⟩
  have hg : g = (⟨y, Subgroup.mem_sup_left hy⟩ : ↥(Y ⊔ P)) * ⟨p, Subgroup.mem_sup_right hp⟩ :=
    Subtype.ext hyp.symm
  have hy1 : (QuotientGroup.mk (⟨y, Subgroup.mem_sup_left hy⟩ : ↥(Y ⊔ P)) :
      ↥(Y ⊔ P) ⧸ Y.subgroupOf (Y ⊔ P)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hy
  have hp1 : (⟨p, Subgroup.mem_sup_right hp⟩ : ↥(Y ⊔ P)) ^ 3 ^ n = 1 := by
    apply Subtype.ext
    have := congrArg Subtype.val hn
    simpa using this
  rw [hg, QuotientGroup.mk_mul, hy1, one_mul, ← QuotientGroup.mk_pow, hp1, QuotientGroup.mk_one]

end CFSG.RankThree.PartTwo.Sec14.Ronan148H
