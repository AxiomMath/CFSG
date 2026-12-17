module

public import CFSG.Sporadic.Co3
public import CFSG.Sporadic.Bridge.VecSurj
public import Certificates.Data.CFSGNative.Bridge.SurjD
public meta import Certificates.Data.CFSGNative.Bridge.SurjD
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Sporadic.Bridge.HomSurj
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Presentation.Common
public import CFSG.Sporadic.Th.F2Spec
import Certificates.Kernel.Bounds.Co3Bridge
import Certificates.Kernel.Sporadic.Co3.Rels
public import CFSG.Sporadic.Presentation.Co3Inputs

public section

namespace CFSG.Sporadic.Bridge.Co3

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.Bridge.SurjD.Native TauCeti

theorem generatorCount_eq : Sporadic.co3Presentation.generatorCount = co3Spec.m := by
  simp [co3Spec]

theorem relatorLetters_eq : Sporadic.co3Presentation.relatorLetters = co3Spec.rels := by
  simp only [co3Spec, co3Rels, GroupPresentation.relatorLetters_def,
    GroupPresentation.relators_def, Sporadic.co3Presentation_transcribed, List.map_cons,
    List.map_nil, Relator.toWord_gen, Relator.toWord_mul, Relator.toWord_pow]
  rfl

noncomputable def nativeEquiv :
    Blueprint.NativeSporadic.Co3 ≃* J CFSG.Sporadic.Co3.Native.co3Data :=
  seedEquiv CFSG.Sporadic.Co3.co3Facts.toBaseFacts

theorem card_J :
    Nat.card (J CFSG.Sporadic.Co3.Native.co3Data) = 495766656000 := by
  rw [← Nat.card_congr nativeEquiv.toEquiv, CFSG.Sporadic.Co3.card_Co3]

theorem nonempty_mulEquiv_of_card_le
    (hfin : Finite SporadicName.Co3.Group)
    (hcard : Nat.card SporadicName.Co3.Group ≤ 495766656000) :
    Nonempty (Blueprint.NativeSporadic.Co3 ≃* SporadicName.Co3.Group) := by
  revert hfin hcard
  show Finite SporadicName.Co3.presentation.Group →
    Nat.card SporadicName.Co3.presentation.Group ≤ 495766656000 →
    Nonempty (Blueprint.NativeSporadic.Co3 ≃* SporadicName.Co3.presentation.Group)
  rw [SporadicName.presentation_Co3]
  intro hfin hcard
  obtain ⟨φ, hφ⟩ := CertificateChecks.KernelSpor.Co3Rels.le_range
  obtain ⟨e⟩ := nonempty_mulEquiv_of_le_range φ hφ hcard (le_of_eq card_J.symm)
  exact ⟨nativeEquiv.trans e⟩

theorem nonempty_mulEquiv :
    Nonempty (Blueprint.NativeSporadic.Co3 ≃* SporadicName.Co3.Group) :=
  nonempty_mulEquiv_of_card_le CertificateChecks.KernelBounds.co3.1
    CertificateChecks.KernelBounds.co3.2

end CFSG.Sporadic.Bridge.Co3
