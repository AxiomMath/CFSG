module

public import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Defs
import CFSG.LocalAnalysis.GLTheoremA.S4.StepTools

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims135
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremB.MovingAround
variable {G : Type} [Group G] [Finite G]

public theorem isSubnormal_Iof {p : ℕ} (hp : p.Prime) (M D : Subgroup G) :
    IsSubnormal (Iof p M D) M := by
  have e : Iof p M D = sSup {L | GLAPComponent p M L ∧ ¬ barX p M (gammaStar p D) ≤
      Subgroup.centralizer ((barX p M L : Subgroup (↥M ⧸ GLAPPrimeCore p ↥M)) :
        Set (↥M ⧸ GLAPPrimeCore p ↥M))} := by
    rw [sSup_eq_iSup]
    rfl
  rw [e]
  exact CFSG.LocalAnalysis.GLTheoremA.isSubnormal_sSup_glaPComponent hp _ fun _ h => h.1

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims135
