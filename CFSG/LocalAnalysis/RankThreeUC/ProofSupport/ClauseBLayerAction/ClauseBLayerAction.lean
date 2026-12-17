module

public import CFSG.LocalAnalysis.RankThreeUC.ProofSupport.WeakClosedPrimeCentralized.WeakClosedPrimeCentralized
public import CFSG.LocalAnalysis.RankThreeUC.ProofSupport.LayerSylowAtLeastTwo.LayerSylowAtLeastTwo
public import CFSG.LocalAnalysis.RankThreeUC.ProofSupport.WitnessNormalizerContainment.WitnessNormalizerContainment
public import CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ModelledSylowNormalizerAction.ModelledSylowNormalizerAction

public section

namespace CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC

theorem layer_action {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {M : Subgroup G}
    (_hpA : p ∈ rankThreeSigmaA G) (P : Sylow p G) (hw : IsWitness p P M)
    {P₀ : Subgroup G} (hle : P₀ ≤ (P : Subgroup G)) (hcard : Nat.card P₀ = p)
    (hweak : CFSG.Quasithin.IsWeaklyClosedIn P₀ (P : Subgroup G))
    (hp5 : 5 ≤ p) {n : ℕ} (hn : 1 < n)
    (hmodel : Nonempty (↥(rankThreeLayer (Subgroup.centralizer (P₀ : Set G))) ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p n))) :
    (P : Subgroup G) ≤ Subgroup.centralizer (P₀ : Set G) ∧
    CFSG.ABGLocalTools.IsSylowOf p
      ((P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G)))
      (rankThreeLayer (Subgroup.centralizer (P₀ : Set G))) ∧
    (P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G)) ≠ ⊥ ∧
    1 < CFSG.Open.pRank p ((P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G))) ∧
    Subgroup.normalizer
      (((P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G)) : Subgroup G) :
        Set G) ≤ M ∧
    CFSG.LocalAnalysis.RankThreeUC.Section6.IsIrreducibleUnder
      (M ⊓ Subgroup.normalizer
        (((P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G)) : Subgroup G) :
          Set G))
      ((P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G))) := by
  have hprime : p.Prime := Fact.out
  have hTop := UniquenessCase.PartOne.Section8.k335exs_isSylowOf_top P
  have hPC := CFSG.LocalAnalysis.RankThreeUC.ProofSupport.WeakClosedPrimeCentralized.centralizes hprime
    P.isPGroup hle hcard hweak
  have hSyl := CFSG.LocalAnalysis.RankThreeUC.ProofSupport.LayerSylowAtLeastTwo.isSylow hprime hTop hPC
  have hrank := CFSG.LocalAnalysis.RankThreeUC.ProofSupport.LayerSylowAtLeastTwo.one_lt_rank (by omega) hTop hPC
    ⟨n, hn, hmodel⟩
  have hXP : (P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G)) ≤
      (P : Subgroup G) := inf_le_left
  have hne : (P : Subgroup G) ⊓ rankThreeLayer (Subgroup.centralizer (P₀ : Set G)) ≠ ⊥ := by
    intro h
    rw [h, pRank_bot_eq hprime] at hrank
    omega
  have hN := CFSG.LocalAnalysis.RankThreeUC.ProofSupport.WitnessNormalizerContainment.normalizer_le_of_isWitness
    hw hXP hrank
  refine ⟨hPC, hSyl, hne, hrank, hN, ?_⟩
  exact CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ModelledSylowNormalizerAction.isIrreducibleUnder_inf_normalizer_of_psl2_of_le
    hp5 hn hmodel inf_le_right hSyl
    (fun x hx => hN hx.2)

end CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction
