module

public import CFSG.LocalAnalysis.GLTheoremA.S10.CatDistinct
import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder
import CFSG.LocalAnalysis.StandardType.ChevTwoLieModel
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

namespace CFSG.LocalAnalysis.GLTheoremA.K148FTwoH
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.S10

public theorem k2h_card_l2n {S : Type} [Group S] [Finite S] {n : ℕ} (h : catalogIs S (isL2n n)) :
    (n = 2 ∧ Nat.card S = 60) ∨ (1 ≤ n ∧ Nat.card S = 2 ^ n * ((2 ^ n) ^ 2 - 1)) := by
  obtain ⟨i, hi, ⟨e⟩⟩ := h
  cases i with
  | cyclic _ _ => exact (show False from hi).elim
  | sporadic _ => exact (show False from hi).elim
  | alternating m hm =>
    obtain ⟨hn, rfl⟩ : n = 2 ∧ m = 5 := hi
    left
    refine ⟨hn, ?_⟩
    rw [card_alternating_of_iso hm e]
    decide
  | lie idx =>
    obtain ⟨d, hv⟩ := idx
    cases d with
    | A r q =>
      rcases r with _ | _ | r
      · exact (show False from hi).elim
      · obtain ⟨hp, hn⟩ : q.p = 2 ∧ q.exponent = n := hi
        right
        refine ⟨hn ▸ q.exponent_pos, ?_⟩
        rw [CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨.A 1 q, hv⟩ S ⟨e⟩]
        show CFSG.Open.orderA 1 q.card = _
        rw [TauCeti.PrimePower.card_def, hp, hn]
        exact CFSG.LocalAnalysis.GLTheoremA.CatDistinct.orderA_one_eq (hn ▸ q.exponent_pos)
      · exact (show False from hi).elim
    | _ => exact (show False from hi).elim

end CFSG.LocalAnalysis.GLTheoremA.K148FTwoH

namespace CFSG.LocalAnalysis.GLTheoremA.CatDistinct

public theorem ctx_holds
    :
    Ctx := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds
  · exact CFSG.ComponentClassification.CatLeafProof.lieOrderFormulasInput
  · intro S _ d hd e
    exact CFSG.StandardType.ChevTwo.exists_lieModel_two_of_valid d hd e
  · obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv
    exact (Nat.card_congr e.toEquiv).symm.trans (by
      simpa using CFSG.Sporadic.Mathieu.card_M22)

end CFSG.LocalAnalysis.GLTheoremA.CatDistinct
