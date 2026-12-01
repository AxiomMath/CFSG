module

public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
public import CFSG.Sporadic.Bridge.M24Surj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

public section

namespace CFSG.QuasithinUnique.SQTK

open TauCeti

private theorem presentation_eq : SporadicName.M24.presentation = Sporadic.m24Presentation := rfl

/-- The group presented by the ATLAS presentation of `M24` is simple: it is isomorphic to the
native Mathieu group `Blueprint.NativeSporadic.M24`, whose simplicity is
`CFSG.Sporadic.Mathieu.fam_m24_simplicity`. This is a global instance (rather than a local
hypothesis of `nonempty_mulEquiv_carrier_M24`) because the type has no free variables, and
it is named explicitly so that the name is unique to this file. -/
instance m24GroupIsSimple : IsSimpleGroup SporadicName.M24.Group :=
  @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.Mathieu.fam_m24_simplicity.2.2
    CFSG.Sporadic.Bridge.M24.nonempty_mulEquiv.some.symm

theorem nonempty_mulEquiv_carrier_M24 :
    Nonempty (SporadicName.M24.Group ≃* Blueprint.NativeSporadic.Carrier .M24) := by
  have : Nontrivial (Blueprint.NativeSporadic.Carrier .M24) :=
    nontrivial_of_two_le_natCard (k := 244823040) (by norm_num)
      (le_of_eq CFSG.Sporadic.Mathieu.card_M24.symm)
  exact nonempty_mulEquiv_of_relators_two SporadicName.M24.presentation
    (by rw [presentation_eq]; exact CFSG.Sporadic.Bridge.M24.generatorCount_eq)
    (by rw [presentation_eq]; exact CFSG.Sporadic.Bridge.M24.relators_eval)
    CFSG.Sporadic.Bridge.M24.closure_gen

end CFSG.QuasithinUnique.SQTK
