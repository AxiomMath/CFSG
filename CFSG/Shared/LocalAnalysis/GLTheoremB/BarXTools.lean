module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Balance
import CFSG.LocalAnalysis.GLTheoremB.BarXTools

namespace CFSG.HardMathSupport.Timmesfeld.Coordinator
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.LocalBalance
variable {G : Type} [Group G] [Finite G]

public theorem isQuasisimple_barOf {p : ℕ} (hp : p.Prime) {X L : Subgroup G}
    (hL : GLAPComponent p X L) : CFSG.Open.IsQuasisimple (barOf p L) := by
  have e := quotEquivBarX hp hL.1 hL.2.1
  have hq : CFSG.Open.IsQuasisimple ↥(barX p X L) := hL.2.2.1.2.2
  obtain ⟨hcomm, hsimple⟩ := hq
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (Subgroup.map e.symm.toMonoidHom) hcomm
    rw [commutator, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.symm.surjective]
      at h1
    rw [commutator]
    exact h1
  · have := hsimple
    exact (QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq e.symm)).symm.isSimpleGroup

end CFSG.HardMathSupport.Timmesfeld.Coordinator

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

public theorem isQuasisimple_barOf {X L : Subgroup G} (hL : GLAPComponent 3 X L) :
    CFSG.Open.IsQuasisimple (barOf 3 L) := by
  have hcomp : IsComponentOf (barX 3 X L) ⊤ := hL.2.2.1
  exact Open.IsQuasisimple.of_mulEquiv
    (quotEquivBarX Nat.prime_three hL.1 hL.2.1) hcomp.2.2

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns
