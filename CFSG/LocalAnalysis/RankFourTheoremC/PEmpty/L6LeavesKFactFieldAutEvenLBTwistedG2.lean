module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKFactFieldAutEvenDefs
public import CFSG.HardMathSupport.Lang.Coordinator.OuterFixedOrderSmallRee

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

namespace KFAE

open CFSG.Open (StatedLieTag StatedLieAdmissible)
open CFSG.Blueprint CFSG.LieType.Ree CFSG.LieType.Chevalley CFSG.LieType.AlgebraicGroups
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.CatLeaf (lieOrderNumerator lieOrderDivisor)
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.HardMathSupport.Lang.Coordinator (card_fixedSubgroup_congr
  small_Ree_odd_prime_field_descent)

theorem fixedLowerBoundAt_twistedG2 :
    FixedLowerBoundAt .twistedG2 := by
  intro K _ _ n ℓ f f₀ p hadm hmodel ht hp hp5 hpK hdiv hf α hαp hαin
  obtain ⟨-, -, -, hℓ, -, hf3⟩ := hadm
  subst hℓ
  have hp2 : p ≠ 2 := by omega
  have hR : ReeTitsModel K .twistedG2 3 f := by
    rcases hmodel with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩ | ⟨-, ht, -⟩
    · exact absurd ht (by decide)
    · exact absurd ht (by decide)
    · exact h
    · exact absurd ht (by decide)
  obtain ⟨-, a, hfa, hrel⟩ := hR
  obtain ⟨F, _, _, _, hF, ⟨e₁⟩⟩ := (reeTitsRelationModel_iff .G2 K f a).1 hrel
  have ha : 1 ≤ a := by omega
  have hF' : Nat.card F = 3 ^ (2 * a + 1) := hfa ▸ hF
  obtain ⟨e₂⟩ := AGLEmbedding.ReeModel.nonempty_derivedCentralQuotient_reeGamma (K := F) ha hF'
  set e := e₁.trans e₂ with he
  set β := MulAut.congr e α with hβdef
  have hβp : β ^ p = 1 := by rw [hβdef, ← map_pow, hαp, map_one]
  have hβout : β ∉ inner (ReeTag.G2.reeGamma F a) :=
    fun hin => hαin ((HardMathSupport.Dickson.Sec6.I923.congr_mem_inner_iff_of_equiv e α).mp hin)
  obtain ⟨b, hd, hcard⟩ := HardMathSupport.Lang.Coordinator.card_fixedSubgroup_outer_smallRee a ha F hF' hp hp2 β hβp hβout
  have hf₀ : f₀ = 2 * b + 1 := by
    have h1 : p * f₀ = p * (2 * b + 1) := by rw [← hf, hfa, hd]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  rw [← card_fixedSubgroup_congr e α, hcard, hf₀]
  simp only [lieOrderNumerator, lieOrderDivisor, one_mul]
  exact dvd_rfl

end KFAE

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
