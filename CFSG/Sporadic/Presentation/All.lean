module

public import CFSG.Sporadic.Bridge.M11
public import CFSG.Sporadic.Bridge.M12
public import CFSG.Sporadic.Bridge.M22
public import CFSG.Sporadic.Bridge.J1
public import CFSG.Sporadic.Bridge.J2
public import CFSG.Sporadic.Presentation.M24
public import CFSG.Sporadic.Presentation.HS
public import CFSG.Sporadic.Presentation.McL
public import CFSG.Sporadic.Presentation.He
public import CFSG.Sporadic.Presentation.Ru
public import CFSG.Sporadic.Presentation.Co2
public import CFSG.Sporadic.Presentation.Fi22
public import CFSG.Sporadic.Presentation.Fi24Prime
public import CFSG.Sporadic.Presentation.B
public import CFSG.Sporadic.NativeFinite
import Certificates.Kernel.Bounds.Bridge
import Certificates.Kernel.Bounds.Co3Bridge
import Certificates.Kernel.Bounds.M23Bridge
import Certificates.Kernel.Bounds.ONBridge
import Certificates.Kernel.Co1.Bridge
import Certificates.Kernel.HN.Bridge
import Certificates.Kernel.J3.Bridge
import Certificates.Kernel.J4.Bridge
import Certificates.Kernel.Ly.Bridge
public import Certificates.Certificate9130
public import Certificates.Certificate9131
public import CFSG.Sporadic.Presentation.Co1Inputs
public import CFSG.Sporadic.Presentation.Co3Inputs
public import CFSG.Sporadic.Presentation.Fi23Inputs
public import CFSG.Sporadic.Presentation.HNInputs
public import CFSG.Sporadic.Presentation.LyInputs
public import Certificates.Certificate9111
public import Certificates.Certificate9127
public meta import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import CFSG.Shared.Blueprint.NativeSporadic_2
import CFSG.Shared.Certificates.Kernel.B433Alt.Bound

public section

namespace CFSG.Sporadic.Presentation

open TauCeti

theorem finite_of_bridge (s : SporadicName) (hs : s ≠ .M)
    (h : Nonempty (Blueprint.NativeSporadic.Carrier s ≃* s.Group)) : Finite s.Group := by
  obtain ⟨e⟩ := h
  have := Catalog.finite_carrier_of_ne_M s hs
  exact Finite.of_equiv _ e.toEquiv

theorem finite_group_of
    (hM : Finite SporadicName.M.Group) (s : SporadicName) :
    Finite s.Group := by
  cases s with
  | M11 => exact finite_of_bridge .M11 (by decide) Bridge.M11.nonempty_mulEquiv
  | M12 => exact finite_of_bridge .M12 (by decide) Bridge.M12.nonempty_mulEquiv
  | M22 => exact finite_of_bridge .M22 (by decide) Bridge.M22.nonempty_mulEquiv
  | M23 => exact CertificateChecks.KernelBounds.m23.1
  | M24 => exact M24.finite
  | J1 => exact finite_of_bridge .J1 (by decide) Bridge.J1.nonempty_mulEquiv
  | J2 => exact finite_of_bridge .J2 (by decide) Bridge.J2.nonempty_mulEquiv
  | J3 => exact CertificateChecks.KernelJ3.j3.1
  | J4 => exact CertificateChecks.KernelBounds.j4.1
  | HS => exact HS.finite
  | McL => exact McL.finite
  | He => exact He.finite
  | Ru => exact Ru.finite
  | Suz => exact CertificateChecks.KernelBounds.suz.1
  | ONan => exact CertificateChecks.KernelBounds.onan.1
  | Co1 => exact CertificateChecks.KernelCo1.co1.1
  | Co2 => exact Co2.finite
  | Co3 => exact CertificateChecks.KernelBounds.co3.1
  | Fi22 => exact Fi22.finite
  | Fi23 => exact Certificates.certificate9111.1
  | Fi24Prime => exact Fi24Prime.finite_card_le.1
  | HN => exact CertificateChecks.KernelBounds.hn.1
  | Ly => exact CertificateChecks.KernelBounds.ly.1
  | Th => exact Certificates.certificate9131.1
  | B => exact Bridge.B.finite_card_le.1
  | M => exact hM

end CFSG.Sporadic.Presentation
