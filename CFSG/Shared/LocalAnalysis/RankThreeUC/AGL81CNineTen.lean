module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineTenDefs
import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineTen
import CFSG.Mathlib.GroupTheory.Sylow

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C
open CFSG.Open
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} {H : Subgroup G}

public theorem le_sup_of_starImg_isPGroup {H U S : Subgroup G} (hp : p.Prime) (hUH : U ≤ H)
    (hOU : relPPrimeCore p H ≤ U) (hUp : IsPGroup p ↥(starImg p H U))
    (hS' : CFSG.ABGLocalTools.IsSylowOf p (S ⊓ U) U) :
    U ≤ relPPrimeCore p H ⊔ (S ⊓ U) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let φ : ↥U →* StarGroup p H :=
    (QuotientGroup.mk' (primeComplementCore (G := ↥H) p)).comp (Subgroup.inclusion hUH)
  have hφker : φ.ker = (relPPrimeCore p H).subgroupOf U := by
    ext x
    constructor
    · intro hx
      have hx' : (QuotientGroup.mk' (primeComplementCore (G := ↥H) p))
          (Subgroup.inclusion hUH x) = 1 := MonoidHom.mem_ker.mp hx
      have hxO : (Subgroup.inclusion hUH x) ∈ primeComplementCore (G := ↥H) p :=
        (QuotientGroup.eq_one_iff _).mp hx'
      have hx'' : (x : G) ∈ (primeComplementCore (G := ↥H) p).map H.subtype :=
        ⟨Subgroup.inclusion hUH x, hxO, rfl⟩
      rw [← relPPrimeCore_eq_map_self hp H] at hx''
      exact hx''
    · intro hx
      rw [MonoidHom.mem_ker]
      have hx' : (x : G) ∈ relPPrimeCore p H := Subgroup.mem_subgroupOf.mp hx
      rw [relPPrimeCore_eq_map_self hp H] at hx'
      rcases hx' with ⟨z, hz, hzx⟩
      have hincl : Subgroup.inclusion hUH x = z := by
        apply Subtype.ext
        rw [Subgroup.coe_inclusion]
        exact hzx.symm
      show (QuotientGroup.mk' (primeComplementCore (G := ↥H) p))
        (Subgroup.inclusion hUH x) = 1
      rw [hincl]
      exact (QuotientGroup.eq_one_iff z).mpr hz
  have hφrange : φ.range = starImg p H U := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr x.2)
    · intro hy
      rcases Subgroup.mem_map.mp hy with ⟨z, hz, hzy⟩
      refine ⟨⟨z.1, hz⟩, ?_⟩
      change (QuotientGroup.mk' (primeComplementCore (G := ↥H) p))
        (Subgroup.inclusion hUH ⟨z.1, hz⟩) = y
      rw [show Subgroup.inclusion hUH ⟨z.1, hz⟩ = z from Subtype.ext rfl]
      exact hzy
  obtain ⟨S₀, hS₀⟩ := hS'.exists_sylow_eq_subgroupOf
  have hquot : IsPGroup p (↥U ⧸ φ.ker) := by
    refine hUp.of_equiv ?_
    exact ((QuotientGroup.quotientKerEquivRange φ).trans
      (MulEquiv.subgroupCongr hφrange)).symm
  have hsup : (S₀ : Subgroup ↥U) ⊔ φ.ker = ⊤ :=
    normal_subgroup_sup_sylow_eq_top_of_pGroup_quotient p hp φ.ker inferInstance hquot S₀
  have hmap := congrArg (Subgroup.map U.subtype) hsup
  rw [Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype] at hmap
  have hS₀map : ((S₀ : Subgroup ↥U).map U.subtype) = S ⊓ U := by
    rw [hS₀, Subgroup.map_subgroupOf_eq_of_le inf_le_right]
  have hkermap : φ.ker.map U.subtype = relPPrimeCore p H := by
    rw [hφker, Subgroup.map_subgroupOf_eq_of_le hOU]
  have hsum : (S ⊓ U) ⊔ relPPrimeCore p H = U := by
    rw [← hS₀map, ← hkermap, hmap]
  exact le_of_eq (hsum.symm.trans (sup_comm (S ⊓ U) (relPPrimeCore p H)))

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
