module

public import CFSG.LocalAnalysis.WeakClosure81.W183TwoNoSectBase
import CFSG.LocalAnalysis.SeitzReduction.F4PilotLeviSp6
import CFSG.LocalAnalysis.WeakClosure81.W18ASNineT
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.RankThree.PartOne.KC.EvenSymplecticFourRootAxisModule

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor)
open CFSG.SeitzReduction.F4Pilot (one_le_of_natCard_eq_two_pow)
open Matrix (SpecialLinearGroup)
open scoped commutatorElement

public theorem w183b5_noPsp45Factor_sl2 (hO : LieOrderFormulasInput) {F : Type} [Field F]
    [Finite F] {n : ℕ} (hF : Nat.card F = 2 ^ n) :
    NoPsp45Factor (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have hn : 1 ≤ n := one_le_of_natCard_eq_two_pow hF
  have : CharP F 2 := charTwo_of_natCard_eq_two_pow hF
  have hcard : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      lieOrderNumerator .PSL 2 (2 ^ n) := by
    rw [CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq (by norm_num), hF]
    rfl
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · refine NoPsp45Factor.of_not_dvd fun T _ hT hd => ?_
    have h6 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = 6 := by
      rw [hcard]
      simp [lieOrderNumerator]
    rw [h6] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    have := (hT.card_facts hO).1
    omega
  · have h4 : 4 ≤ Nat.card F := by
      rw [hF]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    have : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) F) :=
      CFSG.RankThree.PartOne.KCRootAxis.sl2_isSimpleGroup h4
    refine NoPsp45Factor.of_isSimpleGroup fun T _ hT => ⟨fun e => ?_⟩
    have hadm : StatedLieAdmissible .PSL 2 2 n :=
      ⟨Nat.prime_two, hn, le_rfl, fun h => by simp at h; omega,
        fun h => by simp at h; omega⟩
    have hM : Nat.card T * lieOrderDivisor .PSL 2 (2 ^ n) = lieOrderNumerator .PSL 2 (2 ^ n) := by
      rw [lieOrderDivisor_psl_two_two_pow hn, mul_one, ← Nat.card_congr e.toEquiv, hcard]
    rcases hT.crossChar hO hadm hM with ⟨-, -, h2⟩ | ⟨-, h3, -⟩ | ⟨h1, -⟩
    · subst h2
      have : Nat.card T = 60 := by
        rw [← Nat.card_congr e.toEquiv, hcard]
        simp [lieOrderNumerator]
      have := (hT.card_facts hO).1
      omega
    · omega
    · exact absurd h1 (by decide)

end CFSG.LocalAnalysis.WeakClosure81
