module

public import CFSG.Quasithin.H13.FiveMenu
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card_2

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint

@[expose] def FiveQuotientOddIndexSolvable : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], QT13Five Q → ∀ X : Subgroup Q, ¬ 2 ∣ X.index → X ≠ ⊤ →
    Group.IsSolvable X

@[expose] def L32NoIrrFour : Prop :=
  ∀ (V : Type) [CommGroup V] [Finite V], (∀ v : V, v ^ 2 = 1) → Nat.card V = 2 ^ 4 →
    ∀ H : Subgroup (MulAut V), Nonempty (↥H ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) →
      ∃ W : Subgroup V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ h ∈ H, ∀ w ∈ W, (h : MulAut V) w ∈ W

theorem card_of_qt13Five {Q : Type} [Group Q] [Finite Q] (h : QT13Five Q) :
    Nat.card Q = 60 ∨ Nat.card Q = 168 ∨ Nat.card Q = 360 ∨ Nat.card Q = 1080 ∨
      Nat.card Q = 6048 := by
  rcases h with ⟨⟨e⟩⟩ | h | ⟨⟨e⟩⟩ | ⟨-, hZ, ⟨e⟩⟩ | h
  · left
    rw [Nat.card_congr e.toEquiv, Vol2.Ch10.SecA.card_alt 5 (by norm_num)]
    decide
  · right; left
    obtain ⟨e⟩ := Vol2.Ch11.OE2.nonempty_sl_of_lieModel h
    rw [Nat.card_congr e.toEquiv, E9P2.FinL3.card_sl3]
  · right; right; left
    rw [Nat.card_congr e.toEquiv, Vol2.Ch10.SecA.card_alt 6 (by norm_num)]
    decide
  · right; right; right; left
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q),
      Nat.card_congr e.toEquiv, Vol2.Ch10.SecA.card_alt 6 (by norm_num), hZ]
    decide
  · right; right; right; right
    exact StatedAPI.card_of_statedClassicalModel_psu_three_three
      (ComponentClassification.HarrisLit.T1.F3FG.lieModel_classical (by decide) h)

theorem card_le_of_qt13Five {Q : Type} [Group Q] [Finite Q] (h : QT13Five Q) :
    Nat.card Q ≤ 6048 := by
  rcases card_of_qt13Five h with h | h | h | h | h <;> rw [h] <;> norm_num

theorem not_mulEquiv_sl_of_qt13Five {Q : Type} [Group Q] [Finite Q] (h : QT13Five Q) {n : ℕ}
    (hn : n = 4 ∨ n = 5) : ¬ Nonempty (Q ≃* Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) := by
  rintro ⟨e⟩
  have hc := card_le_of_qt13Five h
  rw [Nat.card_congr e.toEquiv] at hc
  rcases hn with rfl | rfl
  · rw [card_SL_four_two] at hc
    omega
  · rw [card_sl_five_zmod_two] at hc
    omega

theorem not_surjective_alternating_of_qt13Five {Q : Type} [Group Q] [Finite Q] (h : QT13Five Q)
    {n : ℕ} (hn : n = 7 ∨ n = 8) (ψ : Q →* alternatingGroup (Fin n)) :
    ¬ Function.Surjective ψ := by
  intro hψ
  have hdvd : Nat.card (alternatingGroup (Fin n)) ∣ Nat.card Q := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv]
    exact Subgroup.card_quotient_dvd_card _
  rw [Vol2.Ch10.SecA.card_alt n (by omega)] at hdvd
  rcases hn with rfl | rfl <;>
    rcases card_of_qt13Five h with h | h | h | h | h <;> rw [h] at hdvd <;> revert hdvd <;> decide

end CFSG.Quasithin.H13
