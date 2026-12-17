module

public import CFSG.HardMathSupport.Dickson.SuzukiReeB.Helpers
import CFSG.HardMathSupport.Curtis.Coordinator.SeitzCyc.ReeG2Outer
import CFSG.HardMathSupport.Lang.Coordinator.OuterFixedOrderSmallReeDescent
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerBridge
import CFSG.RankThree.Chevalley.SteinbergCFSmallReeComponentCores
import CFSG.Walter.ReeOrder.WardLocal.Main
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LieType.Ree.Duality
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Shared.Walter.Ree.Model.JTHyp

public section

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB

open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

section Dihedral


end Dihedral

section Ward


open CFSG.Walter.Ward CFSG.Walter.WardLocal CFSG.Walter.JT

end Ward

section Gamma

open CFSG.LieType.Ree CFSG.LieType.Chevalley CFSG.Blueprint CFSG.Blueprint.Chevalley
open CFSG.ComponentClassification CFSG.RankThree.PartOne.Sec66T


private theorem isSolvable_centralizer_reeGamma {a : ℕ} (ha : 1 ≤ a) (K : Type) [Field K]
    [Finite K] [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1)) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) {x : ReeTag.G2.reeGamma K a}
    (hx : orderOf x = p) :
    Group.IsSolvable (Subgroup.centralizer ({x} : Set (ReeTag.G2.reeGamma K a))) := by
  have : Finite (ModGL ReeTag.G2.tag K) := finite_modGL
  obtain ⟨hJT, hJ3, -⟩ := CFSG.Walter.Ree.Model.small_Ree_jtHyp a ha K hK
  obtain ⟨hW⟩ := CFSG.Walter.Ree.Model.small_Ree_reeTypeHyp a ha K hK
  refine isSolvable_of_three_not_dvd_of_sylow_two_small
    (not_three_dvd_card_centralizer hW hp hp2 hp3 hx) fun T => ?_
  exact sylow_two_centralizer_small hJT (by rw [hJ3]; decide) hp hp2 hx _
    (fun c hc => Subgroup.mem_centralizer_singleton_iff.mp hc) T

private theorem perfectInLayer_reeGamma {a : ℕ} (ha : 1 ≤ a) (K : Type) [Field K] [Finite K]
    [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1)) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) {β : MulAut (ReeTag.G2.reeGamma K a)} (hβ : β ^ p = 1)
    (hβ1 : β ≠ 1) : PerfectInLayer β := by
  have : Finite (ModGL ReeTag.G2.tag K) := finite_modGL
  have : Fact p.Prime := ⟨hp⟩
  by_cases hin : β ∈
      (MulAut.conj : ReeTag.G2.reeGamma K a →* MulAut (ReeTag.G2.reeGamma K a)).range
  · obtain ⟨-, hsimple, hnc⟩ := CatalogueBSmallRee.reeGamma_G2_simple ha K hK
    have := hsimple
    obtain ⟨x, rfl, hxp, hx1⟩ :=
      exists_eq_conj_of_mem_range (b3Lie_center_eq_bot hnc) hin hβ hβ1
    refine perfectInLayer_of_isSolvable _ ?_
    rw [Solomon.Coordinator.b3Lie_fixSubgroup_conj]
    exact isSolvable_centralizer_reeGamma ha K hK hp hp2 hp3 (orderOf_eq_prime hxp hx1)
  · obtain ⟨-, δ, σ, hσord, hδ, -⟩ :=
      CFSG.HardMathSupport.Lang.Coordinator.small_Ree_odd_prime_field_descent a ha K hK hp hp2 β
        hβ hin
    obtain ⟨b, -, hbcard, hchar, ⟨eC⟩⟩ :=
      CFSG.HardMathSupport.Curtis.Coordinator.SeitzCyc.reeG2_fixed_data hK hp hp2 hσord
    have := hchar
    obtain ⟨hs, hnc, -⟩ :=
      CatalogueBSmallRee.small_Ree_whole_group_p_components b (fixSubfield σ) hbcard
    have hfix : fixSubgroup (ReeTag.G2.reeGammaFieldAut K a σ) =
        fixSub (ReeTag.G2.reeGammaFieldAut K a σ) :=
      Subgroup.ext fun y => by rw [mem_fixSubgroup, mem_fixSub]
    have hσ : PerfectInLayer (ReeTag.G2.reeGammaFieldAut K a σ) :=
      DefCharOuter.perfectInLayer_of_commutator_simple _ ((MulEquiv.subgroupCongr hfix).trans eC) hs hnc
    have h2 := LieSemisimple.perfectInLayer_conj δ⁻¹ _ hσ
    rwa [← hδ, show δ⁻¹ * (δ * β * δ⁻¹) * δ⁻¹⁻¹ = β by group] at h2

end Gamma

theorem perfectInLayer_reeG2
    (m : ℕ) (hv : (TauCeti.LieTypeIndex.reeG2 m).Valid)
    {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (_hnc : ∃ a b : S, a * b ≠ b * a)
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie ⟨.reeG2 m, hv⟩).Group))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) {β : MulAut S} (hβ : β ^ p = 1) (hβ1 : β ≠ 1) :
    CFSG.HardMathSupport.Solomon.Coordinator.PerfectInLayer β := by
  obtain ⟨a, K, _, _, _, ha, hK, ⟨e⟩⟩ :=
    CFSG.RankThree.Chevalley.exists_mulEquiv_reeGamma_G2_of_reeTitsModel
      (CFSG.RankThree.PartOne.CTP.reeTitsModel_reeG2 m ⟨hv, he⟩)
  refine LieSemisimple.perfectInLayer_of_congr e β ?_
  refine perfectInLayer_reeGamma ha K hK hp hp2 hp3 ?_ ?_
  · rw [← map_pow, hβ, map_one]
  · intro h
    exact hβ1 ((MulAut.congr e).map_eq_one_iff.mp h)

end CFSG.HardMathSupport.Dickson.SuzukiReeB
