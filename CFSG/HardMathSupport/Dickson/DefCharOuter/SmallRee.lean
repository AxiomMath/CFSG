module

public import CFSG.Yardstones.Md42047359a2a.Definitions
import CFSG.HardMathSupport.Dickson.SuzukiReeB.Helpers
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerBridge
import CFSG.HardMathSupport.Lang.Coordinator.OuterFixedOrderSmallReeDescent
import CFSG.HardMathSupport.Curtis.Coordinator.SeitzCyc.ReeG2Outer
import CFSG.RankThree.Chevalley.SteinbergCFSmallReeComponentCores
public import CFSG.LieType.Ree.Duality
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.HardMathSupport.Dickson.DefCharOuter

open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

section Outer


open CFSG.LieType.Ree CFSG.LieType.Chevalley CFSG.Blueprint CFSG.Blueprint.Chevalley
open CFSG.ComponentClassification CFSG.RankThree.PartOne.Sec66T

private theorem perfectInLayer_reeGamma_outer {a : ℕ} (ha : 1 ≤ a) (K : Type) [Field K]
    [Finite K] [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1)) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {β : MulAut (ReeTag.G2.reeGamma K a)} (hβ : β ^ p = 1)
    (hin : β ∉ (MulAut.conj : ReeTag.G2.reeGamma K a →* MulAut (ReeTag.G2.reeGamma K a)).range) :
    PerfectInLayer β := by
  have : Finite (ModGL ReeTag.G2.tag K) := finite_modGL
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, δ, σ, hσord, hδ, -⟩ :=
    CFSG.HardMathSupport.Lang.Coordinator.small_Ree_odd_prime_field_descent a ha K hK hp hp2 β
      hβ hin
  obtain ⟨b, -, hbcard, hchar, ⟨eC⟩⟩ :=
    CFSG.HardMathSupport.Curtis.Coordinator.SeitzCyc.reeG2_fixed_data hK hp hp2 hσord
  have := hchar
  obtain ⟨hs, hnc, -⟩ :=
    CFSG.ComponentClassification.CatalogueBSmallRee.small_Ree_whole_group_p_components b
      (fixSubfield σ) hbcard
  have hfix : fixSubgroup (ReeTag.G2.reeGammaFieldAut K a σ) =
      fixSub (ReeTag.G2.reeGammaFieldAut K a σ) :=
    Subgroup.ext fun y => by rw [mem_fixSubgroup, mem_fixSub]
  have hσ : PerfectInLayer (ReeTag.G2.reeGammaFieldAut K a σ) :=
    perfectInLayer_of_commutator_simple _ ((MulEquiv.subgroupCongr hfix).trans eC) hs hnc
  have h2 := LieSemisimple.perfectInLayer_conj δ⁻¹ _ hσ
  rwa [← hδ, show δ⁻¹ * (δ * β * δ⁻¹) * δ⁻¹⁻¹ = β by group] at h2

private theorem perfectInLayer_reeG2_outer (m : ℕ) (hv : (TauCeti.LieTypeIndex.reeG2 m).Valid)
    {S : Type} [Group S]
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie ⟨.reeG2 m, hv⟩).Group))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {β : MulAut S} (hβ : β ^ p = 1)
    (hout : ∀ a : S, MulAut.conj a ≠ β) : PerfectInLayer β := by
  obtain ⟨a, K, _, _, _, ha, hK, ⟨e⟩⟩ :=
    CFSG.RankThree.Chevalley.exists_mulEquiv_reeGamma_G2_of_reeTitsModel
      (CFSG.RankThree.PartOne.CTP.reeTitsModel_reeG2 m ⟨hv, he⟩)
  refine LieSemisimple.perfectInLayer_of_congr e β ?_
  refine perfectInLayer_reeGamma_outer ha K hK hp hp2 ?_ ?_
  · rw [← map_pow, hβ, map_one]
  · rintro ⟨g, hg⟩
    apply hout (e.symm g)
    apply (MulAut.congr e).injective
    rw [congr_conj_eq, e.apply_symm_apply]
    exact hg

end Outer

theorem lieDefCharOuter_suzukiReeTits
    (idx : TauCeti.ValidLieTypeIndex)
    (hfam : CFSG.Yardstones.Md42047359a2a.lieFamily idx.1 =
        CFSG.Yardstones.Md42047359a2a.LieFamily.suzukiReeTits)
    {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (_hnc : ∃ a b : S, a * b ≠ b * a)
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie idx).Group))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpc : p = idx.1.characteristic)
    {β : MulAut S} (hβ : β ^ p = 1) (hout : ∀ a : S, MulAut.conj a ≠ β) :
    PerfectInLayer β ∨ CFSG.Open.GLAPPrimeCoreOf p (fixSubgroup β) = ⊥ := by
  left
  obtain ⟨d, hv⟩ := idx
  cases d with
  | suzuki m => exact absurd (hpc.trans (TauCeti.LieTypeIndex.characteristic_suzuki m)) hp2
  | reeG2 m =>
    have h3 : p = 3 := hpc.trans (TauCeti.LieTypeIndex.characteristic_reeG2 m)
    subst h3
    exact perfectInLayer_reeG2_outer m hv he hp hp2 hβ hout
  | reeF4 m => exact absurd (hpc.trans (TauCeti.LieTypeIndex.characteristic_reeF4 m)) hp2
  | tits => exact absurd (hpc.trans TauCeti.LieTypeIndex.characteristic_tits) hp2
  | _ => simp [CFSG.Yardstones.Md42047359a2a.lieFamily] at hfam

end CFSG.HardMathSupport.Dickson.DefCharOuter
