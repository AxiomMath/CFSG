module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.LocalAnalysis.UniquenessCase.UC22P22d

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KOB
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.PartTwo (IsOmegaMinus)

public theorem isL2_of_isOmegaMinus_four {X : Type} [Group X] {k : ℕ} (hk : 1 ≤ k)
    (h : IsOmegaMinus X 4 k) : IsL2 X (2 * k) := by
  obtain ⟨-, K, hKf, hKfin, b, c, hcard, hbc, ⟨e⟩⟩ := h
  let := hKf
  let := hKfin
  have hchar : CharP K 2 := ASVolI.burnsideB49_charP_two hk hcard
  let Q : QuadraticForm K (Fin (4 / 2 - 1) ⊕ Fin (4 / 2 - 1) ⊕ Fin 2 → K) :=
    CFSG.LieType.Universal.Spin.quadMinus (4 / 2) K b c
  have hQ : ⇑Q = StatedQuadMinus (4 / 2) K b c :=
    CFSG.LieType.Universal.Spin.coe_quadMinus (n := 4 / 2) (K := K) b c
  have hv : ∃ v, Q v ≠ 0 := by
    refine ⟨Pi.single (Sum.inr (Sum.inr 0)) 1, ?_⟩
    rw [show Q = CFSG.LieType.Universal.Spin.quadMinus (4 / 2) K b c from rfl,
      CFSG.LieType.Universal.Spin.quadMinus_apply]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne]
  have hbot := CFSG.SectionRank.EvenCover.statedScalars_subgroupOf_statedOmega_eq_bot hQ hv
  let eΩ : StatedProj (StatedOmega (StatedQuadMinus (4 / 2) K b c)) ≃*
      ↥(StatedOmega (StatedQuadMinus (4 / 2) K b c)) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact uc22p22d_isL2_of_omegaMinus4 (k := k) hk hcard b c hbc (e.trans eΩ)

end CFSG.LocalAnalysis.UniquenessCase.UC22.KOB
