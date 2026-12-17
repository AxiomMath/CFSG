module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall
public import CFSG.Quasithin.Vol2.Ch10SecKIK4c
public import CFSG.Timmesfeld.Orders.ClassicalLinear
import CFSG.Mathlib.RingTheory.RootsOfUnity.Basic

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank

variable {Y X : Type} [Group Y] [Group X]

theorem nonempty_equiv_of_ker_eq_bot (π : Y →* X) (hπ : Function.Surjective π)
    (hk : π.ker = ⊥) : Nonempty (X ≃* Y) :=
  ⟨(MulEquiv.ofBijective π ⟨(MonoidHom.ker_eq_bot_iff π).1 hk, hπ⟩).symm⟩

theorem nonempty_equiv_quot_of_ker_eq (π : Y →* X) (hπ : Function.Surjective π) {N : Subgroup Y}
    [N.Normal] (hk : π.ker = N) : Nonempty (X ≃* Y ⧸ N) :=
  ⟨((QuotientGroup.quotientMulEquivOfEq hk).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)).symm⟩

theorem center_eq_bot_of_psl {n : ℕ} (hn : 0 < n) (h : IsPSL n 2 1 X) :
    Subgroup.center X = ⊥ := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  have hK2 : Nat.card K = 2 := by rw [hK, pow_one]
  let e' := e.trans (Setup.Family.statedProjSL_equiv_of_card_two n K hK2)
  have hZ := center_SL_eq_bot hn (K := ZMod 2) (Nat.card_zmod 2)
  apply Subgroup.card_eq_one.mp
  rw [Nat.card_congr (Subgroup.centerCongr e').toEquiv, hZ, Subgroup.card_bot]

theorem nonempty_equiv_sl_of_psl {n : ℕ} (h : IsPSL n 2 1 X) :
    Nonempty (X ≃* Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  exact ⟨e.trans (Setup.Family.statedProjSL_equiv_of_card_two n K (by rw [hK, pow_one]))⟩

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
