module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L63Facts
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Defs
import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L63Transport

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG
open CFSG.Open
open Subgroup

public theorem plane63_of_plane65 {A : Type} [Group A] [Finite A] {p : ℕ} {P : Sylow p A}
    {X : Subgroup A} {x z : A} (h : Plane65 p P X x z) (hx : x ∈ X) (hz : z ∈ X) :
    Plane63 p ↥X (P.subtype h.sylow_le) ⟨x, hx⟩ ⟨z, hz⟩ := by
  have hprime := h.prime
  have : Fact p.Prime := ⟨hprime⟩
  refine ⟨hprime, h.five_le, h.catalog, ?_, ?_, ?_, ?_, ?_, h.perfect⟩
  · exact smallRankPlane_subgroupOf h.sylow_le hx hz h.plane
  · rw [mem_centralizer_iff]
    intro g hg
    exact Subtype.ext (mem_centralizer_iff.mp h.z_central (g : A) hg)
  · have h4 := h.four_le
    change 4 ≤ Open.pRank p ((P : Subgroup A).subgroupOf X)
    rwa [pRank_subgroupOf hprime.one_lt h.sylow_le]
  · calc Open.pRank p (centralizer ({(⟨x, hx⟩ : X)} : Set X))
        = Open.pRank p ((centralizer ({(⟨x, hx⟩ : X)} : Set X)).map X.subtype) :=
          (pRank_map_subtype hprime.one_lt _).symm
      _ ≤ Open.pRank p (centralizer ({x} : Set A)) := by
          refine CFSG.SectionRank.pRank_mono hprime.one_lt ?_
          rintro _ ⟨y, hy, rfl⟩
          exact mem_centralizer_singleton_iff.mpr
            (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hy))
      _ ≤ 2 := h.rank_centralizer
  · set x' : X := ⟨x, hx⟩ with hx'
    have hPM := h.sylow_le
    have hB : (centralizer ({x'} : Set X)).map X.subtype = X ⊓ centralizer ({x} : Set A) := by
      ext y
      constructor
      · rintro ⟨y', hy', rfl⟩
        exact ⟨y'.2, mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hy'))⟩
      · rintro ⟨hyM, hyC⟩
        exact ⟨⟨y, hyM⟩, mem_centralizer_singleton_iff.mpr
          (Subtype.ext (mem_centralizer_singleton_iff.mp hyC)), rfl⟩
    have hA : ((P.subtype hPM : Subgroup X) ⊓ centralizer ({x'} : Set X)).map X.subtype =
        (P : Subgroup A) ⊓ centralizer ({x} : Set A) := by
      ext y
      constructor
      · rintro ⟨y', ⟨hy'P, hy'C⟩, rfl⟩
        exact ⟨hy'P, mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hy'C))⟩
      · rintro ⟨hyP, hyC⟩
        exact ⟨⟨y, hPM hyP⟩, ⟨hyP, mem_centralizer_singleton_iff.mpr
          (Subtype.ext (mem_centralizer_singleton_iff.mp hyC))⟩, rfl⟩
    rw [← CFSG.ABGLocalTools.isSylowOf_map_subtype_iff X, hA, hB]
    exact CFSG.ABGLocalTools.IsSylowOf.of_le h.sylow_centralizer (inf_le_inf_right _ hPM)
      inf_le_right

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
