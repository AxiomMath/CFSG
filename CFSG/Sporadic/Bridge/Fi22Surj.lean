module

public import CFSG.Sporadic.Fi22.Simple
public import CFSG.Sporadic.Bridge.TwoGen
public import Certificates.Data.CFSGNative.Bridge.SurjA
public meta import Certificates.Data.CFSGNative.Bridge.SurjA
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import Certificates.Certificate9205
public import Certificates.Certificate1005
public import Certificates.Certificate9107
public import Certificates.Certificate9108
public import Certificates.Certificate9109
public meta import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import CFSG.Certificates.CosetTableOrders
public import CFSG.Certificates.CosetTableShort
public import CFSG.Sporadic.Presentation.Common
public import CFSG.Sporadic.Presentation.Fi22ExactCover
public import CFSG.Sporadic.Th.F2Spec
import Certificates.Kernel.Fi22.Bridge
public import CFSG.Sporadic.Presentation.Fi22ExactChain

public section

namespace CFSG.Sporadic.Bridge.Fi22

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge.TwoGen CFSG.Sporadic.Bridge.TwoGen.Native TauCeti
open CFSG.Sporadic.Fi22 (a b J orb rep_alpha rep_beta a_inv actionChecks_parts)

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem nonempty_mulEquiv_of_card_le
    (hfin : Finite SporadicName.Fi22.Group)
    (hcard : Nat.card SporadicName.Fi22.Group ≤ 64561751654400) :
    Nonempty (Blueprint.NativeSporadic.Fi22 ≃* SporadicName.Fi22.Group) := by
  revert hfin hcard
  show Finite SporadicName.Fi22.presentation.Group →
    Nat.card SporadicName.Fi22.presentation.Group ≤ 64561751654400 →
    Nonempty (Blueprint.NativeSporadic.Fi22 ≃* SporadicName.Fi22.presentation.Group)
  rw [SporadicName.presentation_Fi22]
  intro hfin hcard
  obtain ⟨e⟩ := nonempty_mulEquiv_of_closure Sporadic.fi22Presentation TauCeti.Sporadic.fi22Presentation_generatorCount
    CFSG.Sporadic.Fi22.closure_ab Certificates.certificate9205 hcard
    (le_of_eq CFSG.Sporadic.Fi22.card_J.symm)
  exact ⟨CFSG.Sporadic.Fi22.fi22EquivJ.trans e⟩

theorem nonempty_mulEquiv :
    Nonempty (Blueprint.NativeSporadic.Fi22 ≃* SporadicName.Fi22.Group) :=
  nonempty_mulEquiv_of_card_le CertificateChecks.KernelFi22.fi22.1
    CertificateChecks.KernelFi22.fi22.2

end CFSG.Sporadic.Bridge.Fi22
