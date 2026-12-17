module

public import CFSG.Sporadic.Bridge.M11
public import CFSG.Sporadic.Bridge.M12
public import CFSG.Sporadic.Bridge.J1
public import CFSG.Sporadic.Bridge.M22
public import CFSG.Sporadic.Bridge.J2
public import CFSG.Sporadic.Bridge.ONSurj
public import CFSG.Sporadic.Bridge.M23Surj
public import CFSG.Sporadic.Bridge.Fi23Surj
public import CFSG.Sporadic.Bridge.Y322Central
public import CFSG.Sporadic.Bridge.Co3Surj
public import CFSG.Sporadic.Bridge.HNSurj
public import CFSG.Sporadic.Bridge.J3Surj
public import CFSG.Sporadic.Bridge.SuzSurj
public import CFSG.Sporadic.Bridge.Co1Surj
public import CFSG.Sporadic.Bridge.HSSurj
public import CFSG.Sporadic.Bridge.M24Surj
public import CFSG.Sporadic.Bridge.Fi24Surj
public import CFSG.Sporadic.Bridge.LySurj
public import CFSG.Sporadic.Bridge.HeSurj
public import CFSG.Sporadic.Bridge.ThSurj
public import CFSG.Sporadic.Bridge.J4Surj
public import CFSG.Sporadic.Bridge.RuSurj
public import CFSG.Sporadic.Presentation.Co2Exact
public import CFSG.Sporadic.Bridge.Fi22Surj
public import CFSG.Sporadic.Bridge.BBound
public import CFSG.Sporadic.Presentation.McLExact
import CFSG.Shared.Sporadic.Bridge.BBound

public section

namespace CFSG.Sporadic.Bridge

theorem sporadicRep_iff_tauCeti (G : Type) [Group G] :
    Models.SporadicRep G ↔ ∃ s : TauCeti.SporadicName, Nonempty (G ≃* s.Group) := Iff.rfl

end CFSG.Sporadic.Bridge

end

namespace CFSG.HardMathSupport.Dickson.BMRows
open CFSG.Blueprint
open CFSG.Open
open scoped commutatorElement

public theorem isKGroup_carrier_of_mulEquiv {T : Type} [Group T] (hT : CFSG.Open.IsKGroup T)
    {s : TauCeti.SporadicName} (e : T ≃* (TauCeti.CFSGIndex.sporadic s).Group) :
    CFSG.Open.IsKGroup (NativeSporadic.Carrier s) := by
  obtain ⟨b⟩ := RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group s
  exact hT.of_surjective (e.trans b.symm).toMonoidHom (e.trans b.symm).surjective

end CFSG.HardMathSupport.Dickson.BMRows
