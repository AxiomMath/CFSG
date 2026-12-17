module

public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
import CFSG.HardMathSupport.Lang.Proving.FixedOrderCongruence

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie
open CFSG.HardMathSupport.Solomon.Coordinator

public theorem exists_orderOf_eq_prime_mem_fixSubgroup {S : Type*} [Group S] [Finite S] {p : ℕ}
    (hp : p.Prime) (x : MulAut S) (hx : x ^ p = 1) (hdvd : p ∣ Nat.card S) :
    ∃ y ∈ fixSubgroup x, orderOf y = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hmod := CFSG.HardMathSupport.Lang.Proving.card_modEq_card_fixedPoints_of_pow_prime x hx
  have hcard : Nat.card {y : S // x y = y} = Nat.card (fixSubgroup x) :=
    Nat.card_congr (Equiv.refl _)
  have hdvd' : p ∣ Nat.card (fixSubgroup x) := by
    rw [← hcard, Nat.dvd_iff_mod_eq_zero]
    rw [← hmod]
    exact Nat.dvd_iff_mod_eq_zero.1 hdvd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := fixSubgroup x) p hdvd'
  refine ⟨y.1, y.2, ?_⟩
  rwa [Subgroup.orderOf_coe]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie
