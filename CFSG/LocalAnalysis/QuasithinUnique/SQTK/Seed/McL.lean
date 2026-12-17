module

public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
public import CFSG.Sporadic.Bridge.McLSurj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import Certificates.Kernel.LocalQT.SR.McL
import Certificates.Kernel.Sporadic.McL.Rels
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import Certificates.Data.CFSGNative.SectionRank.McL
public meta import Certificates.Data.CFSGNative.SectionRank.McL

public section

namespace CFSG.QuasithinUnique.SQTK

open TauCeti

theorem nonempty_mulEquiv_carrier_McL
    (h : IsSimpleGroup SporadicName.McL.Group) :
    Nonempty (SporadicName.McL.Group ≃* Blueprint.NativeSporadic.Carrier .McL) := by
  have : Nontrivial CFSG.Sporadic.McL.J :=
    nontrivial_of_two_le_natCard (k := 898128000) (by norm_num)
      (le_of_eq CFSG.Sporadic.McL.card_J.symm)
  obtain ⟨e⟩ := nonempty_mulEquiv_of_relators_two SporadicName.McL.presentation
    (by rw [SporadicName.presentation_McL]; exact TauCeti.Sporadic.mclPresentation_generatorCount)
    (by rw [SporadicName.presentation_McL]; exact CertificateChecks.KernelSpor.McLRels.relators)
    CFSG.Sporadic.McL.closure_ab
  exact ⟨e.trans CFSG.Sporadic.McL.mclEquivJ.symm⟩

theorem tcExcludedSporadic_McL :
    TCExcludedSporadic .McL :=
  tcExcludedSporadic_of_equiv .McL (T := Blueprint.NativeSporadic.Carrier .McL)
    (fun h => nonempty_mulEquiv_carrier_McL h) (by
      obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.mcl_elem
      exact ⟨E, hE, 4, by norm_num, hc⟩)

end CFSG.QuasithinUnique.SQTK
