module

public import CFSG.Open.GLADefs
import CFSG.HardMathSupport.Solomon.LocalBalance.Components
import CFSG.LocalAnalysis.GLTheoremB.PCompBasics

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma33Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

public theorem glaPComponent_of_isSubnormal {p : ℕ} (hp : p.Prime) {H M K : Subgroup G}
    (hK : GLAPComponent p H K) (hHM : H ≤ M) (hsnM : IsSubnormal K M) :
    GLAPComponent p M K := by
  obtain ⟨hKH, hsnH, hcomp, hmin⟩ := hK
  have hKM : K ≤ M := hKH.trans hHM
  refine ⟨hKM, hsnM, ⟨le_top, ?_, ?_⟩, ?_⟩
  · have := isSubnormal_barX (C := M) p hsnM
    rwa [barX_self] at this
  · have e : ↥(barX p H K) ≃* ↥(barX p M K) :=
      (quotEquivBarX hp hKH hsnH).symm.trans (quotEquivBarX hp hKM hsnM)
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e hcomp.2.2
  · intro J hJ hJsn heq
    have hJL : J ≤ K := hJ.le
    have hcoreL : K ⊓ GLAPPrimeCoreOf p M ≤ GLAPPrimeCoreOf p H := by
      rw [glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hsnM]
      exact glaPPrimeCoreOf_le_of_isSubnormal p hsnH
    have hJsnH : IsSubnormal J H := Quasithin.A3.subnormal_of_le_of_le hJsn (hJL.trans hKH) hHM
    refine hmin J hJ hJsnH ?_
    show barX p H J = barX p H K
    refine le_antisymm (barX_mono p hJL) ?_
    refine barX_le_of_forall (hJL.trans hKH) (fun k hk => ?_)
    obtain ⟨j, hj, hjk⟩ := exists_of_barX_le (X := M) (le_of_eq heq.symm) hk (hKM hk)
    exact ⟨j, hj, hcoreL ⟨K.mul_mem (K.inv_mem (hJL hj)) hk, hjk⟩⟩

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma33Ns
