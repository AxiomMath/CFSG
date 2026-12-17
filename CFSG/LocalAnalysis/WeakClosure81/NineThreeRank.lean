module

public import CFSG.LocalAnalysis.WeakClosure81.NineThreeA

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.CGT.Timmesfeld75 Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [Finite G] {V T A K S X : Subgroup G} {p : ℕ} {g x : G}

namespace Nine3Choice

theorem conjSubgroup_nineZ_le (hc : Nine3Choice V T A K S X p g x) {r : G}
    (hr : r ∈ pCoreOf 2 K) : conjSubgroup (nineZ V K S) r ≤ nineZ V K S := by
  unfold nineZ
  rw [conjSubgroup_iSup]
  refine iSup_le fun B => ?_
  rw [conjSubgroup_iSup]
  refine iSup_le fun hB => ?_
  exact le_iSup₂_of_le (conjSubgroup B r) (hc.core.conjSubgroup_mem_nineOmegaIn hB hr) le_rfl

theorem nineD_le_normalizer_nineDp (hc : Nine3Choice V T A K S X p g x) :
    nineD K A x ≤ normalizer (nineDp K A x : Set G) := by
  have hmem : ∀ d ∈ nineD K A x, conjSubgroup (nineDp K A x) d ≤ nineDp K A x := by
    intro d hd
    have hdR : d ∈ pCoreOf 2 K := Nine3Core.nineD_le_pCoreOf hd
    have hdK : d ∈ K := CFSG.LieType.BorelTits.pCoreOf_le 2 K hdR
    rw [hc.core.nineDp_eq hc.x_mem, E3.conjSubgroup_inf, UniquenessCase.PartTwo.s16c1_conjSubgroup_pCoreOf_self K hdK]
    exact inf_le_inf_right _ (hc.conjSubgroup_nineZ_le hdR)
  exact fun d hd => nineThree_mem_normalizer_of_le (hmem d hd)
    (hmem d⁻¹ ((nineD K A x).inv_mem hd))

end Nine3Choice

end CFSG.LocalAnalysis.WeakClosure81
