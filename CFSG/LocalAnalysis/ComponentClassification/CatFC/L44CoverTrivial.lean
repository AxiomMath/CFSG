module

public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4Mult

public section

namespace CFSG.ComponentClassification.CatFC

theorem center_eq_bot_of_quasisimple_psl44 {Y : Type} [Group Y] [Finite Y]
    (hY : CFSG.IsQuasisimple Y) (hL : CFSG.Blueprint.LieModel (Y ⧸ Subgroup.center Y) .PSL 4 2 2) :
    Subgroup.center Y = ⊥ := by
  have : Group.IsPerfect Y := hY.1
  have hM : CFSG.Models.LieModel (Y ⧸ Subgroup.center Y) .PSL 4 2 2 :=
    CFSG.ComponentClassification.CatFactsL4U4.Cover82.Mult.models_lieModel hL
  obtain ⟨-, ⟨e⟩⟩ :=
    CFSG.LieType.Steinberg.CentralExt.GriessClassical.griess_classical_of_large .PSL hM
      (Or.inl rfl)
  have hcard : Nat.card (CFSG.Open.griessHopfMultiplier (Y ⧸ Subgroup.center Y)) = 1 := by
    rw [Nat.card_congr e.toEquiv]
    exact LocalAnalysis.EvenBN.UnitaryFiveTwo.card_multiplier_psl_four_four
  have hdvd := Quasithin.H13.SLMult.card_center_dvd_multiplier
    (Q := Y) (S := Y ⧸ Subgroup.center Y) (MulEquiv.refl (Y ⧸ Subgroup.center Y))
  rw [hcard] at hdvd
  exact Subgroup.card_eq_one.1 (Nat.dvd_one.1 hdvd)

end CFSG.ComponentClassification.CatFC
