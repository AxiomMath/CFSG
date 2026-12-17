module

public import CFSG.LocalAnalysis.GLTheoremA.S10.Defs
import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.S10
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem innDiagOn_mono {A A' L : Subgroup G} (hA : InnDiagOn p A L) (h : A' ≤ A) : InnDiagOn p A' L :=
  ⟨h.trans hA.1, CFSG.StandardType.Canonical.largeEvenMarking_mono
    (fun _ _ _ _ _ _ hP a ha => hP a (h ha)) hA.2⟩

end CFSG.LocalAnalysis.GLTheoremA.S10
