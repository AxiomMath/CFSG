module

public import CFSG.Quasithin.EmptyFaithful.S146F3
public import CFSG.Quasithin.Vol2.Ch12Sec8OneL1
public import CFSG.Quasithin.EmptyFaithful.S14610Q0

public section

namespace CFSG.Quasithin.S152Y

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [Finite G]

section Basic

omit [Finite G] in
theorem wOf1469_le_omegaOneCenterOf (K : Subgroup G) :
    wOf1469 K ≤ omegaOneCenterOf (pCoreOf 2 K) :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp (SmithC27.le_normalizer_omegaOneCenterOf_pCoreOf K)

omit [Finite G] in
theorem wOf1469_sq {K : Subgroup G} {a : G} (ha : a ∈ wOf1469 K) : a * a = 1 := by
  have := A4.sq_eq_one_of_mem_omegaOneCenterOf (wOf1469_le_omegaOneCenterOf K ha)
  rwa [pow_two] at this

omit [Finite G] in
theorem le_normalizer_wOf1469 (K : Subgroup G) : K ≤ Subgroup.normalizer (wOf1469 K : Set G) :=
  Subgroup.normalizer_commutator_ge_right _ _

omit [Finite G] in
theorem wOf1469_comm_pCore {K : Subgroup G} {k x : G} (hk : k ∈ pCoreOf 2 K) (hx : x ∈ wOf1469 K) :
    k * x * k⁻¹ = x := by
  have h1 : x ∈ centerOf (pCoreOf 2 K) :=
    RankThree.PartTwo.Sec15.SimsBaumann.sbred_omegaOneCenterOf_le _ (wOf1469_le_omegaOneCenterOf K hx)
  have h2 : x ∈ Subgroup.centralizer (pCoreOf 2 K : Set G) := A4.centerOf_le_centralizer _ h1
  have h3 : k * x = x * k := Subgroup.mem_centralizer_iff.mp h2 k hk
  rw [h3]
  group

end Basic

section Quot

omit [Finite G] in
theorem exists_mulEquiv_of_isPSL {K : Subgroup G} (h : IsPSL 3 2 1 (OTwoQuot K)) :
    Nonempty (↥K ⧸ CFSG.pCore 2 ↥K ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) := by
  obtain ⟨e⟩ := isPSL_three_two_iff.mp h
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (CFSG.pCore_eq_open ↥K 2)).trans e⟩

theorem mem_cComp_of_eq_oTwoUpper {I K : Subgroup G} (hK : K = oTwoUpper I)
    (hq : CFSG.IsQuasisimple (↥K ⧸ CFSG.pCore 2 ↥K)) : K ∈ cComp I := by
  subst hK
  refine H13.mem_cComp_of_quasisimple_quotient (H13.oTwoUpper_eq_top_of_isPGroup I) hq
    (A3.subnormal_of_normal (oTwoUpper_le I) ?_)
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (oTwoUpper_le I)]
  exact le_normalizer_oTwoUpper I

end Quot

end CFSG.Quasithin.S152Y

