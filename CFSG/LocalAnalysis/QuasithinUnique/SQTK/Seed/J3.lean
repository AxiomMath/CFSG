module

public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
public import CFSG.Sporadic.Bridge.J3Surj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import Certificates.Kernel.Sporadic.J3.Rels

public section

namespace CFSG.QuasithinUnique.SQTK

open TauCeti

theorem nonempty_mulEquiv_carrier_J3
    (h : IsSimpleGroup SporadicName.J3.Group) :
    Nonempty (SporadicName.J3.Group ≃* Blueprint.NativeSporadic.Carrier .J3) := by
  have : Nontrivial (CFSG.Sporadic.J3.J CFSG.Sporadic.J3.Native.j3Data) :=
    nontrivial_of_two_le_natCard (by norm_num) CFSG.Sporadic.Bridge.J3.le_card_J
  obtain ⟨e⟩ := nonempty_mulEquiv_of_relators_two SporadicName.J3.presentation
    (by rw [SporadicName.presentation_J3]; exact TauCeti.Sporadic.j3Presentation_generatorCount)
    (by rw [SporadicName.presentation_J3]; exact CertificateChecks.KernelSpor.J3Rels.relators)
    (CFSG.Sporadic.J3.closure_ab CFSG.Sporadic.J3.Native.j3Data)
  exact ⟨e.trans CFSG.Sporadic.Bridge.J3.nativeEquiv.symm⟩

end CFSG.QuasithinUnique.SQTK
