module

public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
public import CFSG.Sporadic.Bridge.Fi22Surj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import Certificates.Kernel.LocalQT.SR.Fi22
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import Certificates.Data.CFSGNative.SectionRank.Fi22
public meta import Certificates.Data.CFSGNative.SectionRank.Fi22

public section

namespace CFSG.QuasithinUnique.SQTK

open TauCeti

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem nonempty_mulEquiv_carrier_Fi22
    (h : IsSimpleGroup SporadicName.Fi22.Group) :
    Nonempty (SporadicName.Fi22.Group ≃* Blueprint.NativeSporadic.Carrier .Fi22) := by
  have : Nontrivial CFSG.Sporadic.Fi22.J :=
    nontrivial_of_two_le_natCard (k := 64561751654400) (by norm_num)
      (le_of_eq CFSG.Sporadic.Fi22.card_J.symm)
  obtain ⟨e⟩ := nonempty_mulEquiv_of_relators_two SporadicName.Fi22.presentation
    (by rw [SporadicName.presentation_Fi22]; exact TauCeti.Sporadic.fi22Presentation_generatorCount)
    (by rw [SporadicName.presentation_Fi22]; exact Certificates.certificate9205)
    CFSG.Sporadic.Fi22.closure_ab
  exact ⟨e.trans CFSG.Sporadic.Fi22.fi22EquivJ.symm⟩

theorem tcExcludedSporadic_Fi22 :
    TCExcludedSporadic .Fi22 :=
  tcExcludedSporadic_of_equiv .Fi22 (T := Blueprint.NativeSporadic.Carrier .Fi22)
    (fun h => nonempty_mulEquiv_carrier_Fi22 h) (by
      obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.fi22_elem
      exact ⟨E, hE, 4, by norm_num, hc⟩)

end CFSG.QuasithinUnique.SQTK
