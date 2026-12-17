module

public import CFSG.Assembly.GL83LieDefs
import CFSG.Assembly.GL83StatedBridge
import CFSG.Quasithin.EmptyFaithful.S146zMListCl

namespace CFSG.StandardType.HdRo7C
open CFSG.Assembly

public theorem hdRo7CAJAux_three_dvd_quotient {X : Type} [Group X] [Finite X]
    (tag : LargeEvenLieTag) (r n : ℕ)
    (h : CFSG.Assembly.LargeEvenRawDatum ⟨tag, r, n⟩
      (fun R _ _ _ => Nonempty (X ≃* R)))
    (htag : tag = .B ∨ tag = .C) (_hn : n = 1) (hr : 1 ≤ r) :
    3 ∣ Nat.card X := by
  rcases htag with hB | hC
  · subst hB
    dsimp only [CFSG.Assembly.LargeEvenRawDatum, CFSG.Assembly.LargeEvenRecipeSymplectic] at h
    obtain ⟨K, hf, hfin, hK, ⟨e⟩⟩ := h
    have e' : X ≃* LargeEvenProj (LargeEvenSpGroup K r) := by simpa using e
    rw [Nat.card_congr e'.toEquiv]
    rw [largeEvenProj_eq_statedProj, largeEvenSpGroup_eq_statedSp]
    exact CFSG.Quasithin.three_dvd_card_psp hr
  · subst hC
    dsimp only [CFSG.Assembly.LargeEvenRawDatum, CFSG.Assembly.LargeEvenRecipeSymplectic] at h
    obtain ⟨K, hf, hfin, hK, ⟨e⟩⟩ := h
    have e' : X ≃* LargeEvenProj (LargeEvenSpGroup K r) := by simpa using e
    rw [Nat.card_congr e'.toEquiv]
    rw [largeEvenProj_eq_statedProj, largeEvenSpGroup_eq_statedSp]
    exact CFSG.Quasithin.three_dvd_card_psp hr

end CFSG.StandardType.HdRo7C
