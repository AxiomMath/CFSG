module

public import CFSG.LocalAnalysis.RankThreeTheoremC.RelPair2A7C_Defs
import CFSG.FeitThompson.OddOrderTheorem

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
open Equiv
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem a7s_isSolvable_K {D H V : Subgroup G} {ι : ↥H →* Perm (Fin 7)}
    (hF : A7Frame D H V ι) : Group.IsSolvable (a7K H) := by
  have hSK := hF.sylow.le
  have hKS : a7K H ≤ normalizer (pCoreOf 2 H : Set G) := (a7K_le H).trans hF.H_norm.ge
  have hidx : ¬ 2 ∣ (pCoreOf 2 H).relIndex (a7K H) :=
    (CFSG.ABGLocalTools.isSylowOf_iff.mp hF.sylow).2.2
  set N : Subgroup (a7K H) := (pCoreOf 2 H).subgroupOf (a7K H)
  have hNn : N.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hSK).mpr hKS
  have h1 : Group.IsSolvable N := by
    have : IsPGroup 2 N := hF.sylow.isPGroup.comap_subtype
    have := this.isNilpotent
    infer_instance
  have h2 : Group.IsSolvable (↥(a7K H) ⧸ N) := by
    apply CFSG.FeitThompson.isSolvable_of_odd_natCard _
    rw [← Subgroup.index_eq_card]
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hidx)
  exact Group.isSolvable_of_subgroup_quotient N

end CFSG.LocalAnalysis.RankThreeTheoremC
