module

public import CFSG.RankThree.PartOne.N1322.MonoExtract
public import CFSG.RankThree.PartOne.N1322.CoreHyp
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.RankThree.PartOne.N1322

open Equiv CFSG.RankThree.SubgroupLists

@[expose] def PrimitiveResidual : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : CoreData (ZMod p)), CoreHyp d → IsTransitiveMonomial d.X

theorem core_main (hres : PrimitiveResidual) {p : ℕ} [Fact p.Prime] {d : CoreData (ZMod p)}
    (h : CoreHyp d) :
    d.n = 4 ∧ Nonempty (d.X ≃* Multiplicative (ZMod 2) × Perm (Fin 4)) :=
  core_of_monomial (two_ne_zero_of_five_le h.p5) h.toMonoHyp (hres p d h)

end CFSG.RankThree.PartOne.N1322
