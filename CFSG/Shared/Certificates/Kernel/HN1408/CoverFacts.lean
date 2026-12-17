module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.Elems
import Certificates.Kernel.HN1408.CoverFacts

namespace CFSG.KD.HN1408.CzInv
open Subgroup
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.Sporadic.SmallOddCore
set_option maxRecDepth 400000

public theorem involution_cover_K (hP : Nat.card ↥P1408 = 177408000) :
    ∀ x : ↥P1408, orderOf x = 2 → ∃ i : Fin 5, IsConj (![pA, pZ, pA * pZ, pB, pZ₁] i) x := by
  intro x hx
  have hxv : orderOf (x : Equiv.Perm (Fin 1408)) = 2 := by rw [Subgroup.orderOf_coe]; exact hx
  have h2 : (x : Equiv.Perm (Fin 1408)) * x = 1 := by
    rw [← sq, ← hxv, pow_orderOf_eq_one]
  have h1 : (x : Equiv.Perm (Fin 1408)) ≠ 1 := fun e => by
    rw [e, orderOf_one] at hxv
    cases hxv
  obtain ⟨t, ht, c, hc, e⟩ := involution_cover hP x.2 h2 h1
  refine ⟨⟨t, ht⟩, (isConj_iff_mem_conjClass P1408 _ x).2 (mem_conjClass.2 ⟨c, hc, ?_⟩)⟩
  rw [e]
  congr 2
  interval_cases t <;> simp [namedA, namedE, pA, pZ, pB, pZ₁]

end CFSG.KD.HN1408.CzInv
