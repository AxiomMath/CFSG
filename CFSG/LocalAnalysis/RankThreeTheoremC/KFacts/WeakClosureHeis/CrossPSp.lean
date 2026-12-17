module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureHeis.LieDispatch
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureHeis.Transfer
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureHeis.SigmaDich
public import CFSG.GroupTheory.WeirSylow.Symplectic
import CFSG.Mathlib.NumberTheory.LucasPrimality

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

open CFSG.Assembly.LowTwoRank CFSG.Blueprint

private theorem sylowDichotomyAt_statedSp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (F : Type) [Field F]
    [Finite F] (hpF : ¬ p ∣ Nat.card F) (n : ℕ) : SylowDichotomyAt (StatedSp n F) p := by
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite F
  have hpF' : ¬ p ∣ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  exact SylowDichotomyAt.of_sylow_sigmaModel hp h5
    (qsPSp_one_le_padicValNat Fintype.one_lt_card hpF')
    (fun P => CFSG.GroupTheory.WeirSylow.sylow_Sp hodd F hpF' n P)

theorem sdLieCross_PSp : SDLieCrossAt .PSp := by
  intro K _ _ _ _ n ℓ f hadm hmodel p hp h5 hpℓ _
  obtain ⟨_, F, _, _, hF, ⟨e⟩⟩ := hmodel.statedClassicalModel (by simp [classicalTags])
  have hℓ : ℓ.Prime := hadm.1
  have hpF : ¬ p ∣ Nat.card F := by
    rw [hF]
    intro h
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 (hp.dvd_of_dvd_pow h))
  have hn : 1 ≤ n := by have := hadm.2.2.1; omega
  exact SylowDichotomyAt.of_mulEquiv hp e
    (SylowDichotomyAt.of_surjective_coprime_ker hp (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _) (not_dvd_card_ker_statedSp hp h5 hn)
      (sylowDichotomyAt_statedSp hp h5 F hpF n))

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
