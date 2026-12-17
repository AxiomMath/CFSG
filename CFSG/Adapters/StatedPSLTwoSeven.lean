module

public import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms
import CFSG.Shared.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms

public section

namespace CFSG.Open.StatedAPI

open CFSG.Assembly.LowTwoRank

theorem statedClassicalModel_psl_three_two_of_psl_two_seven {X : Type} [Group X]
    (hX : StatedClassicalModel X .PSL 2 7 1) : StatedClassicalModel X .PSL 3 2 1 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_sl_three_two_of_psl_two_seven hX
  let e₂ : Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 2) ≃*
      Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq
      CFSG.LocalAnalysis.ComponentInitial.center_SL_three_zmod_two_eq_bot).trans
      QuotientGroup.quotientBot
  have hadm : StatedLieAdmissible .PSL 3 2 1 :=
    ⟨Nat.prime_two, le_rfl, by norm_num, by decide, by decide⟩
  exact ⟨hadm, ZMod 2, inferInstance, inferInstance, by rw [Nat.card_zmod, pow_one],
    ⟨(e.trans e₂.symm).trans (projectiveSpecialLinearGroupEquivStatedProj 3 (ZMod 2))⟩⟩

end CFSG.Open.StatedAPI
