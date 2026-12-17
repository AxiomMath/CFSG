module

public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
public import CFSG.Sporadic.Bridge.HSSurj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

public section

namespace CFSG.QuasithinUnique.SQTK

open TauCeti

/-- The group presented by the ATLAS presentation of `HS` is simple: it is isomorphic to the
native group `Blueprint.NativeSporadic.HS`, whose simplicity is
`CFSG.Sporadic.HS.isSimpleGroup_HS`. This is a global instance (rather than a local hypothesis of
`nonempty_mulEquiv_carrier_HS`) because the type has no free variables, and it is named explicitly
so that the name is unique to this file. -/
instance hsGroupIsSimple : IsSimpleGroup SporadicName.HS.Group :=
  @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.HS.isSimpleGroup_HS
    CFSG.Sporadic.Bridge.HS.nonempty_mulEquiv.some.symm

theorem nonempty_mulEquiv_carrier_HS :
    Nonempty (SporadicName.HS.Group ≃* Blueprint.NativeSporadic.Carrier .HS) := by
  have : Nontrivial CFSG.Sporadic.Bridge.HS.JD :=
    nontrivial_of_two_le_natCard (by norm_num) CFSG.Sporadic.Bridge.HS.le_card_J
  obtain ⟨e⟩ := nonempty_mulEquiv_of_relators_two SporadicName.HS.presentation
    (by rw [SporadicName.presentation_HS]; exact TauCeti.Sporadic.hsPresentation_generatorCount)
    (by rw [SporadicName.presentation_HS]; exact Certificates.certificate9209)
    (CFSG.Sporadic.SmallF2.closure_ab CFSG.Sporadic.HS.Native.hsData)
  exact ⟨e.trans CFSG.Sporadic.Bridge.HS.nativeEquiv.symm⟩

end CFSG.QuasithinUnique.SQTK
