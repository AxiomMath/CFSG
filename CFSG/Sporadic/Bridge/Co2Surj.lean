module

public import CFSG.Sporadic.Co2
public import CFSG.Sporadic.Bridge.TwoGen
public import Certificates.Data.CFSGNative.Bridge.SurjA
public meta import Certificates.Data.CFSGNative.Bridge.SurjA
public meta import Certificates.Data.CFSGNative.Co2.Data
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import Certificates.Certificate9203
public meta import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all CFSG.Blueprint.NativeSporadic

public section

namespace CFSG.Sporadic.Bridge.Co2

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.Th CFSG.Sporadic.Bridge.TwoGen
  CFSG.Sporadic.Bridge.TwoGen.Native TauCeti
open CFSG.Sporadic.Co2.Native (co2Data)

noncomputable abbrev JD : Subgroup (GL (Fin co2Data.d) (ZMod 2)) :=
  J co2Data

noncomputable def nativeEquiv : Blueprint.NativeSporadic.Co2 ≃* JD :=
  seedEquiv baseFacts

theorem le_card_J : 42305421312000 ≤ Nat.card JD := by
  rw [← Nat.card_congr nativeEquiv.toEquiv, CFSG.Sporadic.Co2.card_Co2]

theorem nonempty_mulEquiv_of_card_le
    (hfin : Finite SporadicName.Co2.Group)
    (hcard : Nat.card SporadicName.Co2.Group ≤ 42305421312000) :
    Nonempty (Blueprint.NativeSporadic.Co2 ≃* SporadicName.Co2.Group) := by
  revert hfin hcard
  show Finite SporadicName.Co2.presentation.Group →
    Nat.card SporadicName.Co2.presentation.Group ≤ 42305421312000 →
    Nonempty (Blueprint.NativeSporadic.Co2 ≃* SporadicName.Co2.presentation.Group)
  rw [SporadicName.presentation_Co2]
  intro hfin hcard
  obtain ⟨e⟩ := nonempty_mulEquiv_of_closure Sporadic.co2Presentation TauCeti.Sporadic.co2Presentation_generatorCount
    (closure_ab co2Data) Certificates.certificate9203 hcard le_card_J
  exact ⟨nativeEquiv.trans e⟩

end CFSG.Sporadic.Bridge.Co2

end

namespace CFSG.KD.SporCovF2.Co2Five
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Co2.Native (co2Data)

public theorem card_J : Nat.card (J co2Data) = 42305421312000 := by
  rw [← Nat.card_congr CFSG.Sporadic.Bridge.Co2.nativeEquiv.toEquiv, CFSG.Sporadic.Co2.card_Co2]

end CFSG.KD.SporCovF2.Co2Five
