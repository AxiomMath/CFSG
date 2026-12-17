module

public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TwistedE6ThreeAux.Reduction
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.ExcInnerBase
public import CFSG.LieType.SeitzGeneration.ExcTorusCatTw
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.CrossLin
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2

open CFSG.Open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.Coordinator
  CFSG.HardMathSupport.Timmesfeld.CrossChar CFSG.HardMathSupport.Timmesfeld.LocalTwo
  CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.AlgebraicGroups
  CFSG.RankThree.PartOne.KE CFSG.RankThree.Lattice CFSG.LieType.SeitzGeneration
  CFSG.LieType.Steinberg.Adjoint CFSG.TauCetiBridge

set_option linter.unusedSectionVars false


theorem innerPlaneBalance_catTwistedE6_three {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (q : TauCeti.PrimePower) (hv : (excIndex .twistedE6 q).Valid)
    (hdvd : p ∣ q.card ^ 2 + q.card + 1) :
    InnerPlaneBalance p (CatT ⟨excIndex .twistedE6 q, hv⟩) := by
  obtain ⟨K, _, σ, hK, hσ, ⟨e⟩⟩ := exists_catEquiv_twistedE6 q hv
  rw [TauCeti.PrimePower.card_def] at hdvd
  exact InnerPlaneBalance.of_mulEquiv e (TwE6Three.innerPlaneBalance_twistedE6_three_R3 q.prime_p K
    q.exponent_pos hK σ hσ hp (by omega) hdvd)

theorem innerPlaneBalance_catTwistedE6_three_of_orderOf {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (q : TauCeti.PrimePower) (hv : (excIndex .twistedE6 q).Valid)
    (he : orderOf ((q.card : ℕ) : ZMod p) = 3) :
    InnerPlaneBalance p (CatT ⟨excIndex .twistedE6 q, hv⟩) :=
  innerPlaneBalance_catTwistedE6_three hp hp7 q hv (dvd_sq_add_add_one_of_orderOf hp he)

theorem innerPlaneBalanceAt_twistedE6_three : InnerPlaneBalanceAt .twistedE6 3 := by
  intro q hv p hp hp7 _ hpq he
  exact innerPlaneBalance_catTwistedE6_three_of_orderOf hp hp7 q hv he

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2
