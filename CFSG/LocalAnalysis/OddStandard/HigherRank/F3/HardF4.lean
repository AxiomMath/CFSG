module

public import CFSG.Milestones.ASVolI.I3
public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.GroupTheory.ConjugatePairSubnormality
public import CFSG.LocalAnalysis.OddStandard.HigherRank.F3.HardCentral

public section

namespace CFSG.OddStandard.HigherRank.F3

open Subgroup CFSG
open CFSG.ASVolI.ChIJK (IsComponentIn)

private theorem isSubnormal_subgroupOf_map_of_surjective {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (_hf : Function.Surjective f) {L C : Subgroup G} (hLC : L ≤ C)
    (h : (L.subgroupOf C).IsSubnormal) :
    ((L.map f).subgroupOf (C.map f)).IsSubnormal := by
  let φ : C →* C.map f :=
    { toFun := fun c => ⟨f (c : G), Subgroup.mem_map_of_mem f c.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc, hcf⟩ := Subgroup.mem_map.mp y.2
    exact ⟨⟨c, hc⟩, Subtype.ext hcf⟩
  have hmap := h.map hφ
  have heq : (L.subgroupOf C).map φ = (L.map f).subgroupOf (C.map f) := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact Subgroup.mem_map_of_mem f hc
    · intro hy
      obtain ⟨l, hl, hlf⟩ := Subgroup.mem_map.mp hy
      exact ⟨⟨l, hLC hl⟩, hl, Subtype.ext hlf⟩
  rw [heq] at hmap
  exact hmap

theorem isComponentIn_map_quotient_center {Y : Type} [Group Y] [Finite Y]
    (_hY : CFSG.IsQuasisimple Y) {v : Y} {L : Subgroup Y}
    (hL : IsComponentIn L (centralizer {v})) :
    IsComponentIn (L.map (QuotientGroup.mk' (center Y)))
        (centralizer {(QuotientGroup.mk v : Y ⧸ center Y)}) ∧
      Nonempty (↥L ⧸ center ↥L ≃* ↥(L.map (QuotientGroup.mk' (center Y))) ⧸
        center ↥(L.map (QuotientGroup.mk' (center Y)))) := by
  obtain ⟨hLC, hLq, hLsn⟩ := hL
  let π : Y →* Y ⧸ center Y := QuotientGroup.mk' (center Y)
  let C : Subgroup Y := centralizer {v}
  let D : Subgroup (Y ⧸ center Y) := centralizer {π v}
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective (center Y)
  have hLD : L.map π ≤ D := by
    rw [Subgroup.map_le_iff_le_comap]
    intro l hl
    change π l ∈ D
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp (hLC hl)).map π)
  let f : ↥L →* ↥(L.map π) :=
    { toFun := fun l => ⟨π (l : Y), Subgroup.mem_map_of_mem π l.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨l, hl, hlπ⟩ := Subgroup.mem_map.mp y.2
    exact ⟨⟨l, hl⟩, Subtype.ext hlπ⟩
  have hker : f.ker ≤ center ↥L := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hx1 : (QuotientGroup.mk (x : Y) : Y ⧸ center Y) = 1 := by
      have := congrArg Subtype.val hx
      simpa [f, π] using this
    have hxZ : (x : Y) ∈ center Y := (QuotientGroup.eq_one_iff (x : Y)).mp hx1
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    exact Subtype.ext ((Subgroup.mem_center_iff.mp hxZ) (g : Y))
  have hLq' : IsQuasisimple ↥(L.map π) := LocalCores.isQuasisimple_of_surjective hLq f hf hker
  have hcenter : Nonempty (↥L ⧸ center ↥L ≃* ↥(L.map π) ⧸ center ↥(L.map π)) :=
    LocalAnalysis.ComponentInitial.center_quotient_equiv_of_surjective hLq f hf hker
  have hAB : L.map π ≤ C.map π := Subgroup.map_mono hLC
  have hCD : C.map π ≤ D := by
    rw [Subgroup.map_le_iff_le_comap]
    intro c hc
    change π c ∈ D
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp hc).map π)
  have hLB : ((L.map π).subgroupOf (C.map π)).IsSubnormal :=
    isSubnormal_subgroupOf_map_of_surjective π hπsurj hLC hLsn
  have hBD : ((C.map π).subgroupOf D).IsSubnormal :=
    (normal_map_centralizer_subgroupOf_centralizer v).isSubnormal
  have hLDsn : ((L.map π).subgroupOf D).IsSubnormal :=
    fj_isSubnormal_subgroupOf_trans hAB hCD hLB hBD
  exact ⟨⟨hLD, hLq', hLDsn⟩, hcenter⟩

end CFSG.OddStandard.HigherRank.F3
