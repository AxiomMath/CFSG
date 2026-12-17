module

public import CFSG.Sporadic.He
public import CFSG.Sporadic.Bridge.TwoGen
public import Certificates.Data.CFSGNative.Bridge.SurjA
public meta import Certificates.Data.CFSGNative.Bridge.SurjA
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public meta import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Certificates.CosetTableCompactPresented
public import CFSG.Sporadic.Presentation.Common
public import CFSG.Sporadic.Th.F2Spec
import Certificates.Kernel.He.Bridge
import Certificates.Kernel.Sporadic.He.Rels

public section

namespace CFSG.Sporadic.Bridge.He

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge.TwoGen CFSG.Sporadic.Bridge.TwoGen.Native TauCeti
open CFSG.Sporadic.He (a b J rep_alpha rep_beta a_inv actionFacts)

theorem rep_alpha_inv : Rep 8330 CFSG.Sporadic.He.orb.alpha a⁻¹ := by
  rw [a_inv]
  exact rep_alpha

theorem nonempty_mulEquiv_of_card_le
    (hfin : Finite SporadicName.He.Group)
    (hcard : Nat.card SporadicName.He.Group ≤ 4030387200) :
    Nonempty (Blueprint.NativeSporadic.He ≃* SporadicName.He.Group) := by
  revert hfin hcard
  show Finite SporadicName.He.presentation.Group →
    Nat.card SporadicName.He.presentation.Group ≤ 4030387200 →
    Nonempty (Blueprint.NativeSporadic.He ≃* SporadicName.He.presentation.Group)
  rw [SporadicName.presentation_He]
  intro hfin hcard
  obtain ⟨e⟩ := nonempty_mulEquiv_of_closure Sporadic.hePresentation TauCeti.Sporadic.hePresentation_generatorCount
    CFSG.Sporadic.He.closure_ab CertificateChecks.KernelSpor.HeRels.relators hcard (le_of_eq CFSG.Sporadic.He.card_J.symm)
  exact ⟨CFSG.Sporadic.He.heEquivJ.trans e⟩

theorem nonempty_mulEquiv :
    Nonempty (Blueprint.NativeSporadic.He ≃* SporadicName.He.Group) :=
  nonempty_mulEquiv_of_card_le CertificateChecks.KernelHe.he.1 CertificateChecks.KernelHe.he.2

end CFSG.Sporadic.Bridge.He
