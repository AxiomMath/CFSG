module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestDefs
public import Certificates.Certificate9124
import CFSG.GroupTheory.Fitting.CharacteristicP
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core
import CFSG.GroupTheory.LocalCores.Components
import CFSG.LocalAnalysis.StandardType.GGSporKRestComp
import CFSG.Quasithin.Background.E1Solv
import CFSG.Sporadic.Presentation.McL
public import CFSG.Certificates.CentralizerPresented
import Certificates.Kernel.J4.Bridge

public section

namespace CFSG.StandardType.SporadicShape

open CFSG CFSG.Assembly

theorem ggSporKRest_coverOrUnmarked_of_fstar_isPGroup {K : Type} [Group K] [Finite K] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : ∀ (S : Sylow p K) (Y : Subgroup K), Y ≠ ⊤ →
      Subgroup.normalizer ((S : Subgroup K) : Set K) ≤ Y →
        IsPGroup p ↥(CFSG.generalizedFitting ↥Y)) :
    SporKRestCoverOrUnmarked p K := by
  intro E hE hcard
  refine Or.inr fun Y hY ⟨S, hSY⟩ hctl C hC _ => ?_
  have hEp : IsPGroup p E := fun x => ⟨1, by ext; simpa using hE.2 x x.2⟩
  have hE1 : E ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hcard
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
    omega
  obtain ⟨S₁, -, -, hN⟩ := ggSporKRestOverP_sylow_normalizer_le hEp hE1 S hSY hctl
  have hF := hA S₁ Y hY hN
  have hO2 : CFSG.pCore 2 ↥Y = ⊥ := by
    have hle : CFSG.pCore 2 ↥Y ≤ CFSG.generalizedFitting ↥Y := by
      rw [CFSG.generalizedFitting.eq_sup]
      exact (CFSG.pCore_le_fitting _ 2).trans le_sup_left
    exact disjoint_self.1 (IsPGroup.disjoint_of_ne 2 p (Ne.symm hp2) _ _
      (CFSG.pCore_isPGroup (p := 2)) (hF.to_le hle))
  let φ : (↥Y ⧸ CFSG.pCore 2 ↥Y) ≃* ↥Y :=
    (QuotientGroup.quotientMulEquivOfEq hO2).trans QuotientGroup.quotientBot
  have hC' := CFSG.LocalCores.isComponent_map_mulEquiv φ (ggSporKRestOverP_isComponent hC)
  have hle : C.map φ.toMonoidHom ≤ CFSG.generalizedFitting ↥Y := by
    rw [CFSG.generalizedFitting.eq_sup]
    exact (CFSG.LocalCores.component_le_layer hC').trans le_sup_right
  have : Group.IsNilpotent ↥(C.map φ.toMonoidHom) := (hF.to_le hle).isNilpotent
  exact Quasithin.E3.component_not_isSolvable hC' inferInstance

@[expose] def SporKRestAsch86J4Eleven : Prop :=
  ∀ (S : Sylow 11 (TauCeti.CFSGIndex.sporadic .J4).Group)
    (Y : Subgroup (TauCeti.CFSGIndex.sporadic .J4).Group), Y ≠ ⊤ →
    Subgroup.normalizer ((S : Subgroup (TauCeti.CFSGIndex.sporadic .J4).Group) :
      Set (TauCeti.CFSGIndex.sporadic .J4).Group) ≤ Y →
    IsPGroup 11 ↥(CFSG.generalizedFitting ↥Y)

@[expose] def SporKRestAsch86McLFive : Prop :=
  ∀ (S : Sylow 5 (TauCeti.CFSGIndex.sporadic .McL).Group)
    (Y : Subgroup (TauCeti.CFSGIndex.sporadic .McL).Group), Y ≠ ⊤ →
    Subgroup.normalizer ((S : Subgroup (TauCeti.CFSGIndex.sporadic .McL).Group) :
      Set (TauCeti.CFSGIndex.sporadic .McL).Group) ≤ Y →
    IsPGroup 5 ↥(CFSG.generalizedFitting ↥Y)

@[expose] def SporKRestAsch86J3Three : Prop :=
  ∀ (S : Sylow 3 (TauCeti.CFSGIndex.sporadic .J3).Group)
    (Y : Subgroup (TauCeti.CFSGIndex.sporadic .J3).Group), Y ≠ ⊤ →
    (S : Subgroup (TauCeti.CFSGIndex.sporadic .J3).Group) ≤ Y → Group.IsSolvable ↥Y

theorem ggSporKRest_coverOrUnmarked_J4_11_of_asch86
    (hA : SporKRestAsch86J4Eleven) :
    SporKRestCoverOrUnmarked 11 (TauCeti.CFSGIndex.sporadic .J4).Group :=
  haveI : Finite (TauCeti.CFSGIndex.sporadic .J4).Group :=
    CertificateChecks.KernelBounds.j4.1
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  ggSporKRest_coverOrUnmarked_of_fstar_isPGroup (by norm_num) hA

theorem ggSporKRest_coverOrUnmarked_McL_5_of_asch86
    (hA : SporKRestAsch86McLFive) :
    SporKRestCoverOrUnmarked 5 (TauCeti.CFSGIndex.sporadic .McL).Group :=
  haveI : Finite (TauCeti.CFSGIndex.sporadic .McL).Group := CFSG.Sporadic.Presentation.McL.finite
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  ggSporKRest_coverOrUnmarked_of_fstar_isPGroup (by norm_num) hA

theorem ggSporKRest_coverOrUnmarked_J3_3_of_asch86 (hA : SporKRestAsch86J3Three) :
    SporKRestCoverOrUnmarked 3 (TauCeti.CFSGIndex.sporadic .J3).Group :=
  fun _ _ _ => Or.inr fun Y hY ⟨S, hSY⟩ _ => ggSporKRest_unmarked_of_solvable (hA S Y hY hSY)

end CFSG.StandardType.SporadicShape
