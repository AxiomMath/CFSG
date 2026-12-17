module

public import CFSG.Sporadic.J3
public import CFSG.Sporadic.Bridge.TwoGen
public import Certificates.Data.CFSGNative.Bridge.SurjA
public meta import Certificates.Data.CFSGNative.Bridge.SurjA
public meta import Certificates.Data.CFSGNative.J3.Data
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public meta import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.J3.Bridge
import Certificates.Kernel.Sporadic.J3.Rels
public import CFSG.Sporadic.Presentation.Common

public section

namespace CFSG.Sporadic.Bridge.J3

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge.TwoGen CFSG.Sporadic.Bridge.TwoGen.Native TauCeti
open CFSG.Sporadic.J3 (a b J rep_a rep_b faithful j3Facts seedEquiv closure_ab)
open CFSG.Sporadic.J3.Native (j3Data)

private theorem seedA_eq : j3Data.seedA = Blueprint.NativeSporadic.J3Seed1 := rfl

private theorem seedB_eq : j3Data.seedB = Blueprint.NativeSporadic.J3Seed2 := rfl

noncomputable def nativeEquiv :
    Blueprint.NativeSporadic.J3 ≃* J j3Data := by
  have e := seedEquiv j3Facts.powA j3Facts.powB
  rw [seedA_eq, seedB_eq] at e
  exact e

theorem le_card_J : 50232960 ≤ Nat.card (J j3Data) := by
  rw [← Nat.card_congr nativeEquiv.toEquiv, CFSG.Sporadic.J3.card_J3]

theorem nonempty_mulEquiv_of_card_le
    (hfin : Finite SporadicName.J3.Group)
    (hcard : Nat.card SporadicName.J3.Group ≤ 50232960) :
    Nonempty (Blueprint.NativeSporadic.J3 ≃* SporadicName.J3.Group) := by
  revert hfin hcard
  show Finite SporadicName.J3.presentation.Group →
    Nat.card SporadicName.J3.presentation.Group ≤ 50232960 →
    Nonempty (Blueprint.NativeSporadic.J3 ≃* SporadicName.J3.presentation.Group)
  rw [SporadicName.presentation_J3]
  intro hfin hcard
  obtain ⟨e⟩ := nonempty_mulEquiv_of_closure Sporadic.j3Presentation TauCeti.Sporadic.j3Presentation_generatorCount
    (closure_ab j3Data) CertificateChecks.KernelSpor.J3Rels.relators hcard le_card_J
  exact ⟨nativeEquiv.trans e⟩

theorem nonempty_mulEquiv :
    Nonempty (Blueprint.NativeSporadic.J3 ≃* SporadicName.J3.Group) :=
  nonempty_mulEquiv_of_card_le CertificateChecks.KernelJ3.j3.1
    CertificateChecks.KernelJ3.j3.2

end CFSG.Sporadic.Bridge.J3

end

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.J3Cover
open CFSG.Sporadic.J3 (a b J closure_ab)
open CFSG.Sporadic.J3.Native (j3Data)

public theorem card_J : Nat.card (J j3Data) = 50232960 := by
  rw [← Nat.card_congr CFSG.Sporadic.Bridge.J3.nativeEquiv.toEquiv, CFSG.Sporadic.J3.card_J3]

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.J3Cover
