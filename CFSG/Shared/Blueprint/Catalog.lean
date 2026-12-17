module

public import CFSG.Blueprint.Catalog
import CFSG.Assembly.GL83LieDefs

namespace CFSG.OddStandard.HigherRank.YamadaG23

public theorem l2_card_dvd_L34 {M : Type} [Group M] (hM : CFSG.Blueprint.LieModel M .PSL 3 2 2) :
    Nat.card M ∣ 60480 := by
  have h := CFSG.Blueprint.LieModel.statedClassicalModel_of_ne_zero
    (by norm_num : (3 : ℕ) ≠ 0) hM
  obtain ⟨-, K, hKf, hKfin, hcard, ⟨e⟩⟩ := h
  let := hKf
  let := hKfin
  have hcardM : Nat.card M = Nat.card (CFSG.Open.StatedProj (CFSG.Open.StatedSL 3 K)) :=
    Nat.card_congr e.toEquiv
  have hdvd : Nat.card (CFSG.Open.StatedProj (CFSG.Open.StatedSL 3 K)) ∣
      Nat.card (CFSG.Open.StatedSL 3 K) :=
    Subgroup.card_dvd_of_surjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have hSL : Nat.card (CFSG.Open.StatedSL 3 K) = 60480 := by
    rw [CFSG.Open.StatedAPI.card_statedSL_three K, hcard]
    norm_num
  rw [hcardM, ← hSL]
  exact hdvd

end CFSG.OddStandard.HigherRank.YamadaG23
