module

public import CFSG.Sporadic.Bridge.J4Surj
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.SimpleTrick
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import CFSG.Shared.Certificates.Kernel.J4Hub.Card

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Blueprint TauCeti CFSG.QuasithinUnique.SQTK

/-- The group presented by the ATLAS presentation of `J₄` is simple: it is isomorphic to the
native group `CFSG.Sporadic.J4.J`, so the simplicity hypothesis is unconditional here.  It is kept
as an explicit argument with a default, because the linter `linter.concreteInstances` rejects an
instance-implicit hypothesis whose type has no free variables; an explicit argument with a default
is accepted, and every existing use site still reads exactly as before. -/
theorem nonempty_mulEquiv_carrier_J4
    (_h : IsSimpleGroup SporadicName.J4.Group :=
      @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.J4.isSimpleGroup_J4
        CFSG.Sporadic.Bridge.J4.nonempty_mulEquiv.some.symm) :
    Nonempty (SporadicName.J4.Group ≃* NativeSporadic.J4) := by
  have : IsSimpleGroup Sporadic.j4Presentation.Group := _h
  have : Nontrivial CFSG.Sporadic.J4.J :=
    nontrivial_of_two_le_natCard (k := 86775571046077562880) (by norm_num)
      CertificateChecks.KernelJ4Hub.card_J'.symm.le
  exact ⟨(mulEquivOfSurjective CFSG.Sporadic.Bridge.J4.φ
    CFSG.Sporadic.Bridge.J4.φ_surjective).trans
      (CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat).symm⟩

end CFSG.RankThree.PartTwo.Census
