module

public import CFSG.LocalAnalysis.StandardType.GGSporKM3Gmat
public import CFSG.Sporadic.Bridge.MonsterModels
public import CFSG.RankThree.PartOne.SPOR.OuterM
import CFSG.LocalAnalysis.StandardType.GGSporKBMBridgeZ
import CFSG.LocalAnalysis.StandardType.GGSporKBMTransportA

public section

namespace CFSG.StandardType.SporadicShape

open CFSG CFSG.StandardType CFSG.Assembly
open CFSG.Monster.Generated

/-- The presented carrier `TauCeti.CFSGIndex.sporadic .M` is the Monster, hence finite; recorded as
a global instance so that it need not be assumed locally. -/
instance GGSporKM3K_finiteSporadicM : Finite (TauCeti.CFSGIndex.sporadic .M).Group := by
  obtain ⟨e⟩ := CFSG.Blueprint.NativeSporadic.MonsterModel.iso_y443Derived_tauCeti
  have : Finite CFSG.Blueprint.NativeSporadic.MonsterModel.y443Derived.Carrier :=
    CFSG.Sporadic.finite_carrier_M_of_card CFSG.Milestones.fam_m_finiteness
  exact Finite.of_equiv _ e.toEquiv

theorem ggSporK_bmPCentralF1F4_M_three_of_simple
    (hS : IsSimpleGroup (TauCeti.CFSGIndex.sporadic .M).Group) :
    BMPCentralF1 3 (TauCeti.CFSGIndex.sporadic .M).Group ∧
      BMPCentralF4 3 (TauCeti.CFSGIndex.sporadic .M).Group := by
  obtain ⟨e⟩ := CFSG.Blueprint.NativeSporadic.MonsterModel.iso_y443Derived_tauCeti
  have := hS
  let e' : (TauCeti.CFSGIndex.sporadic .M).Group ≃* CFSG.Blueprint.NativeSporadic.Carrier .M :=
    e.symm.trans (MulEquiv.refl _)
  obtain ⟨f⟩ := CFSG.RankThree.PartOne.SPOR.mulEquiv_Gmat_of_simple
    (T := (TauCeti.CFSGIndex.sporadic .M).Group) e'
  have : Finite CFSG.Monster.Generated.Gmat :=
    CFSG.Monster.Generated.generated_rational_group_finite_simple.2.2
  exact ⟨bmPCentralF1_of_mulEquiv 3 f.symm ggSporK_bmPCentralF1F4_gmat_three.1,
    bmPCentralF4_of_mulEquiv 3 f.symm ggSporK_bmPCentralF1F4_gmat_three.2⟩

theorem ggSporK_bmCentreZ_M_three_of_simple
    (hS : IsSimpleGroup (TauCeti.CFSGIndex.sporadic .M).Group) :
    BMCentreZ 3 (TauCeti.CFSGIndex.sporadic .M).Group :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  bmCentreZ_of_F1_F4 3 _ (ggSporK_bmPCentralF1F4_M_three_of_simple hS).1
    (ggSporK_bmPCentralF1F4_M_three_of_simple hS).2

end CFSG.StandardType.SporadicShape
