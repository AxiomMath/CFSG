module

public import CFSG.Open.LocalVocabulary
public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.RankThree.SubgroupLists.SL3Involutions

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG.Open (StatedClassicalModel StatedProj StatedSL StatedSU StatedScalars)

public theorem pRank_two_statedProj_le_two {K : Type} [Field K] [Finite K]
    (hK : Odd (Nat.card K)) {H : Subgroup (GL (Fin 3) K)}
    (hdet : ∀ g ∈ H, (g : Matrix (Fin 3) (Fin 3) K).det = 1) :
    CFSG.Open.pRank 2 (⊤ : Subgroup (StatedProj H)) ≤ 2 := by
  classical
  have h2 : (2 : K) ≠ 0 := CFSG.Wreathed.OddLinearThreeCentralizerCore.two_ne_zero K hK
  have hZ : ¬ 2 ∣ Nat.card ((StatedScalars (Fin 3) K).subgroupOf H) := by
    intro h2Z
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h2Z
    have hg3 : g ^ 3 = 1 := by
      obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf.1 g.2 : ((g : ↥H) : GL (Fin 3) K) ∈
        StatedScalars (Fin 3) K)
      have hdg := hdet (g : ↥H) (g : ↥H).2
      rw [← hc] at hdg
      have hc3 : c ^ 3 = 1 := by
        apply Units.ext
        have : (((Matrix.GeneralLinearGroup.scalar (Fin 3) c : GL (Fin 3) K) :
            Matrix (Fin 3) (Fin 3) K)).det = (c : K) ^ 3 := by
          simp
        rw [this] at hdg
        simpa using hdg
      apply Subtype.ext
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_pow]
      show (((g : ↥H) : GL (Fin 3) K)) ^ 3 = 1
      rw [← hc, ← map_pow, hc3, map_one]
    have := orderOf_dvd_of_pow_eq_one hg3
    rw [hg] at this
    omega
  rw [CFSG.SectionRank.pRank_quotient_eq _ hZ]
  refine CFSG.SectionRank.pRank_le (by norm_num) fun E _ hE => ?_
  have hle : Nat.card (E.map H.subtype) ≤ 4 := by
    apply CFSG.RankThree.SubgroupLists.card_le_four_of_sq_eq_one_sl3 h2
    · rintro _ ⟨x, hx, rfl⟩
      rw [← map_mul, ← sq, hE.2 x hx, map_one]
    · rintro _ ⟨x, -, rfl⟩
      exact hdet _ x.2
  have hc : Nat.card (E.map H.subtype) = Nat.card E :=
    Nat.card_congr (E.equivMapOfInjective _ H.subtype_injective).symm.toEquiv
  rw [hc] at hle
  simpa using hle

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1
