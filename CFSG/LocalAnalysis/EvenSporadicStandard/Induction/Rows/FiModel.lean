module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.FiCoverLocal
import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Transport
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.EvenSporadicStandard.Induction

open Subgroup CFSG.EvenSporadicStandard.Solomon78

section StdBare

variable {A B : Type} [Group A] [Group B]

end StdBare

section Model

variable {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]

theorem CentralizerModel.of_mulEquiv (e : X ≃* Y) {tX : X} (h : CentralizerModel X tX) :
    CentralizerModel Y (e tX) := by
  have hc := centralizer_map e tX
  refine ⟨?_, ?_, ?_, ?_, ?_, OutTwo.of_mulEquiv e h.outTwo⟩
  · obtain ⟨S, d, hSq⟩ := h.squareFacts
    refine ⟨S.map e.toMonoidHom, e d, ?_⟩
    have := hSq.map e.toMonoidHom e.injective
    rw [← hc] at this
    exact this
  · rw [hc]
    exact (e.mapSubgroup.isCoatom_iff _).2 h.coatom
  · have h1 := h.twoAdic_lt
    rw [hc]
    unfold twoAdic at h1 ⊢
    rw [Subgroup.card_top] at h1
    rw [Subgroup.card_map_of_injective e.injective, Subgroup.card_top,
      ← Nat.card_congr e.toEquiv]
    exact h1
  · rw [hc]
    exact stdBare_map_mulEquiv e h.stdBare
  · have h1 := h.card_centralizer
    have h2 := fiCentralizer_map_mulEquiv e (centralizer ({tX} : Set X))
    rw [hc, h2, Subgroup.card_map_of_injective e.injective]
    exact h1

end Model

end CFSG.EvenSporadicStandard.Induction
