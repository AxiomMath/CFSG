module

public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
public import CFSG.Sporadic.Bridge.Co2Surj
public import CFSG.Sporadic.Presentation.Co2Exact
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

public section

namespace CFSG.QuasithinUnique.SQTK

open TauCeti

/-- The group presented by the ATLAS presentation of `Co2` is simple: it is isomorphic to the
native group `Blueprint.NativeSporadic.Co2`, whose simplicity is
`CFSG.Sporadic.Co2.isSimpleGroup_Co2`. This is a global instance (rather than a local hypothesis
of `nonempty_mulEquiv_carrier_Co2`) because the type has no free variables, and it is named
explicitly so that the name is unique to this file. -/
instance co2GroupIsSimple : IsSimpleGroup SporadicName.Co2.Group :=
  @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.Co2.isSimpleGroup_Co2
    CFSG.Sporadic.Bridge.Co2.nonempty_mulEquiv.some.symm

theorem nonempty_mulEquiv_carrier_Co2 :
    Nonempty (SporadicName.Co2.Group ≃* Blueprint.NativeSporadic.Carrier .Co2) := by
  have : Nontrivial CFSG.Sporadic.Bridge.Co2.JD :=
    nontrivial_of_two_le_natCard (by norm_num) CFSG.Sporadic.Bridge.Co2.le_card_J
  obtain ⟨e⟩ := nonempty_mulEquiv_of_relators_two SporadicName.Co2.presentation
    (by rw [SporadicName.presentation_Co2]; exact TauCeti.Sporadic.co2Presentation_generatorCount)
    (by rw [SporadicName.presentation_Co2]; exact Certificates.certificate9203)
    (CFSG.Sporadic.SmallF2.closure_ab CFSG.Sporadic.Co2.Native.co2Data)
  exact ⟨e.trans CFSG.Sporadic.Bridge.Co2.nativeEquiv.symm⟩

end CFSG.QuasithinUnique.SQTK
