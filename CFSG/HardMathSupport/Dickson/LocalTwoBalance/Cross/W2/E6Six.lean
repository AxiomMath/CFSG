module

public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.E6SixAux.Plane
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.ExcInnerBase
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


theorem e6Six_dvd_int {p q : ℕ} (h : p ∣ q ^ 2 - q + 1) :
    (p : ℤ) ∣ (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
  have h1 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have h2 : (((q ^ 2 - q + 1 : ℕ)) : ℤ) = (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
    push_cast [Nat.cast_sub h1]
    ring
  rw [← h2]
  exact_mod_cast h

theorem innerPlaneBalance_catE6_six {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (q : TauCeti.PrimePower) (hv : (excIndex .E6 q).Valid)
    (hdvd : p ∣ q.card ^ 2 - q.card + 1) :
    InnerPlaneBalance p (CatT ⟨excIndex .E6 q, hv⟩) := by
  obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.e6 q hv
  rw [← hK] at hdvd
  exact InnerPlaneBalance.of_mulEquiv e (innerPlaneBalance_adjointE6_six_R3 K hp (by omega)
    (e6Six_dvd_int hdvd))

theorem innerPlaneBalance_catE6_six_of_orderOf {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (q : TauCeti.PrimePower) (hv : (excIndex .E6 q).Valid)
    (he : orderOf ((q.card : ℕ) : ZMod p) = 6) :
    InnerPlaneBalance p (CatT ⟨excIndex .E6 q, hv⟩) :=
  innerPlaneBalance_catE6_six hp hp7 q hv (dvd_sq_sub_add_one_of_orderOf hp he)

theorem innerPlaneBalanceAt_E6_six : InnerPlaneBalanceAt .E6 6 := by
  intro q hv p hp hp7 _ hpq he
  exact innerPlaneBalance_catE6_six_of_orderOf hp hp7 q hv he

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2
