module

public import CFSG.Sporadic.Ly
public import CFSG.Sporadic.Bridge.LySurj
public import CFSG.Sporadic.Bridge.LyData
public meta import CFSG.Sporadic.Bridge.LyData
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public import Certificates.Certificate8160
public import Certificates.Certificate3085

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Sporadic.Ly CFSG.Sporadic.Bridge.SurjD.Native TauCeti

theorem ly_bridge :
    Nonempty (SporadicName.Ly.Group ≃* Blueprint.NativeSporadic.Ly) :=
  Certificates.certificate8160

theorem nonempty_mulEquiv_Ly_of_eq
    (P : GroupPresentation) (hP : P = Sporadic.Lyons.presentation)
    [IsSimpleGroup P.Group] : Nonempty (P.Group ≃* Blueprint.NativeSporadic.Ly) := by
  subst hP
  have e : SporadicName.Ly.presentation = Sporadic.Lyons.presentation := rfl
  have h := ly_bridge
  change Nonempty (SporadicName.Ly.presentation.Group ≃* Blueprint.NativeSporadic.Ly) at h
  rwa [e] at h

/-- The group presented by the ATLAS presentation of `Ly` is simple: it is isomorphic to the native
group `Blueprint.NativeSporadic.Ly`.  The simplicity hypothesis is an explicit argument with a
default so that callers may either pass their own proof or let it be filled in automatically. -/
theorem nonempty_mulEquiv_Ly
    (_h : IsSimpleGroup SporadicName.Ly.Group :=
      @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.Ly.isSimpleGroup_Ly
        CFSG.Sporadic.Bridge.Ly.nonempty_mulEquiv.some.symm) :
    Nonempty (SporadicName.Ly.Group ≃* Blueprint.NativeSporadic.Ly) :=
  nonempty_mulEquiv_Ly_of_eq SporadicName.Ly.presentation rfl

end CFSG.RankThree.PartTwo.Census
