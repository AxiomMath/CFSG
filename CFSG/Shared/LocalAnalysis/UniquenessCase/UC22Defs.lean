module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.Adapters.GeneralizedFitting
import CFSG.LocalAnalysis.PreuniquenessRankFour.Helpers
import CFSG.Mathlib.Data.Nat.Prime.Defs

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem pCoreOf_ne_bot_of_fstar {H : Subgroup G} (hF : Fstar H = pCoreOf 2 H) (hH : H ≠ ⊥) :
    pCoreOf 2 H ≠ ⊥ := by
  intro h0
  rw [h0] at hF
  have h1 : CFSG.Open.genFittingFStar ↥H = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).1 hF
  have h2 := CFSG.Adapters.generalized_fitting_self_centralizing ↥H
  rw [h1] at h2
  apply hH
  rw [eq_bot_iff]
  intro x hx
  have hx' : (⟨x, hx⟩ : ↥H) ∈ Subgroup.centralizer ((⊥ : Subgroup ↥H) : Set ↥H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have : y = 1 := hy
    rw [this]; simp
  have := h2 hx'
  have h3 : (⟨x, hx⟩ : ↥H) = 1 := by simpa using this
  have h4 : x = 1 := congrArg Subtype.val h3
  simp [h4]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {Γ : Type} [Group Γ] [Finite Γ]

omit [Finite Γ] in
public theorem s15_Three_top_of_fstar {B : Subgroup Γ} (hF : Fstar B = B) :
    CFSG.fittingSubgroup ↥B ⊔ CFSG.layer ↥B = ⊤ := by
  have hmap : (genFittingFStar ↥B).map B.subtype = B := hF
  have htop : genFittingFStar ↥B = ⊤ := by
    apply Subgroup.map_injective (f := B.subtype) B.subtype_injective
    rw [hmap, Subgroup.map_top, Subgroup.range_subtype]
  rw [CFSG.Adapters.genFittingFStar_eq_foundations ↥B,
    CFSG.generalizedFitting.eq_sup] at htop
  exact htop

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s16h_pRank_le_one_of_isAlt_five {X : Type} [Group X] [Finite X]
    {H : Subgroup X} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h : IsAlt ↥H 5) :
    CFSG.Open.pRank q H ≤ 1 := by
  by_contra hlt
  have hr : 2 ≤ CFSG.Open.pRank q H := by omega
  exact not_sq_dvd_sixty hq hq2
    (s16h_card_alt_five h ▸ s16h_sq_dvd_card_of_two_le_pRank hq hr)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem uc22br4_M_ne_top (D : Data G) : D.M ≠ ⊤ := by
  have := D.standing.simple
  exact CFSG.PreuniquenessRankFour.Helpers.twoLocal_ne_top D.standing.nonab D.maxLocal.1

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F09
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem charTwo_of_fstar {H : Subgroup G} (hF : Fstar H = pCoreOf 2 H) :
    CFSG.QuasithinUnique.CharTwo H := by
  rintro y ⟨hyH, hyc⟩
  have hc : (⟨y, hyH⟩ : ↥H) ∈ centralizer (CFSG.Open.genFittingFStar ↥H : Set ↥H) := by
    rw [mem_centralizer_iff]
    intro w hw
    have hw' : (w : G) ∈ pCoreOf 2 H := by
      rw [← hF]
      exact mem_map_of_mem _ hw
    exact Subtype.ext ((mem_centralizer_iff.1 hyc) _ hw')
  rw [← hF]
  exact mem_map_of_mem H.subtype (CFSG.Adapters.generalized_fitting_self_centralizing ↥H hc)

end CFSG.LocalAnalysis.UniquenessCase.UC22.F09
