module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.KInputs812
public import CFSG.LocalAnalysis.AGLEmbedding.CaseTwoDefs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82

open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.PerfectAutomorphisms

private theorem mem_inner_of_centerQuotientHom_mem {X : Type*} [Group X] [Group.IsPerfect X]
    {a : MulAut X} (h : centerQuotientHom X a ∈ inner (X ⧸ Subgroup.center X)) :
    a ∈ inner X := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center X) s
  refine ⟨x, ?_⟩
  apply centerQuotientHom_injective X
  rw [ComponentClassification.PerfectAutomorphisms.centerQuotientHom_conj, hs]

theorem perfectAutInner_of_schreier (hSch : CFSG.AGLEmbedding.KFactCatalogSchreier) :
    PerfectAutInner := by
  intro X _ _ hXK hXq _ _ Y hY y hy
  have : Group.IsPerfect X := ⟨hXq.1⟩
  have hSsimple : IsSimpleGroup (X ⧸ Subgroup.center X) := hXq.2
  have hSnonab : ∃ a b : X ⧸ Subgroup.center X, a * b ≠ b * a :=
    RankThreeUC.S15.K7145Proof.quotient_center_nonabelian hXq
  have hScat : CFSG.Open.IsCatalogGroup (X ⧸ Subgroup.center X) :=
    GLTheoremA.I2611.isCatalogGroup_center_quotient' hXK hXq
  have : Group.IsSolvable (Outer (X ⧸ Subgroup.center X)) :=
    hSch (X ⧸ Subgroup.center X) hSsimple hSnonab hScat
  have : Group.IsPerfect ↥Y := Subgroup.isPerfect_iff.mpr hY
  obtain ⟨s, hs⟩ := perfect_action_inner ((centerQuotientHom X).comp Y.subtype) ⟨y, hy⟩
  have hs' : centerQuotientHom X y = MulAut.conj s := by simpa using hs
  exact mem_inner_of_centerQuotientHom_mem (a := y) ⟨s, hs'.symm⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82
