module

public import CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput.PSLType

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanParabPrimeRankOne
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LieType.Universal.SpecialLinear
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanParabHub
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput

open Matrix CFSG.AGLEmbedding
open scoped commutatorElement

section Reindex

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {R : Type}
  [CommRing R]

@[expose] noncomputable def slReindexEquiv (e : m ≃ n) :
    SpecialLinearGroup m R ≃* SpecialLinearGroup n R where
  toFun A := ⟨reindex e e (A : Matrix m m R), by rw [det_reindex_self]; exact A.2⟩
  invFun A := ⟨reindex e.symm e.symm (A : Matrix n n R), by rw [det_reindex_self]; exact A.2⟩
  left_inv A := Subtype.ext (by simp)
  right_inv A := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by
    change reindex e e ((A : Matrix m m R) * (B : Matrix m m R)) =
      reindex e e (A : Matrix m m R) * reindex e e (B : Matrix m m R)
    rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv])

end Reindex

theorem isChevComponent_sl {k : ℕ} {F : Type} [Field F] [Finite F]
    [CharP F 2] (hk : 3 ≤ k ∨ (k = 2 ∧ 4 ≤ Nat.card F)) :
    CFSG.IsQuasisimple (SpecialLinearGroup (Fin k) F) ∧
      IsClassicalTwoOrG2 (SpecialLinearGroup (Fin k) F ⧸ Subgroup.center (SpecialLinearGroup (Fin k) F)) := by
  obtain ⟨f, hf1, hfcard⟩ := StandardType.RankOneXfer.ggCard_eq_two_pow F
  have hk2 : 2 ≤ k := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hquasi : CFSG.IsQuasisimple (SpecialLinearGroup (Fin (m + 1)) F) := by
    rcases hk with hk3 | ⟨hk2', hF4⟩
    · exact CFSG.LieType.Universal.SpecialLinear.isQuasisimple m F (by omega)
    · have hm : m = 1 := by omega
      subst hm
      refine OddStandard.SmallF3.Omega.ff_isQuasisimple_of_simple (Quasithin.H.Om4.sl2_isSimple (K := F) hF4) ?_
      exact ⟨_, _, CFSG.AGLEmbedding.ParabHub.sl2_upper_lower_not_commute (F := F)⟩
  refine ⟨hquasi, ?_⟩
  have hadm : CFSG.Assembly.LowTwoRank.StatedLieAdmissible .PSL (m + 1) 2 f := by
    refine ⟨Nat.prime_two, hf1, hk2, ?_, ?_⟩
    · intro h
      have h1 : m + 1 = 2 := (Prod.mk.inj h).1
      have h2 : 2 ^ f = 2 := (Prod.mk.inj h).2
      rcases hk with hk3 | ⟨-, hF4⟩
      · omega
      · rw [hfcard] at hF4; omega
    · intro h
      have h2 : 2 ^ f = 3 := (Prod.mk.inj h).2
      have : 2 ^ f % 2 = 0 := by
        rw [Nat.pow_mod]; simp [Nat.zero_pow (by omega : 0 < f)]
      omega
  exact isClassicalTwoOrG2_of_statedPSL
    (CFSG.LieType.Universal.SpecialLinear.statedClassicalModel_center_quotient m F hadm hfcard)

end CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput
