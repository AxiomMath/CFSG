module

public import CFSG.Sporadic.Schreier.LyDoubleCover
public import CFSG.Sporadic.Schreier.LySevenProof
public import CFSG.ClassicalInvolution.SmallCases.Sporadic.LyAbstract
public import CFSG.RankThree.PartOne.KS.LyFiveGeneric
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.Ly.Omega MulAction
open Certificates.certificate3085 (lySeed)

theorem full_involution_centralizer :
    lyC lySeed = Subgroup.centralizer ({lyz lySeed} : Set (J lySeed)) ∧
      Nat.card (Subgroup.centralizer ({lyz lySeed} : Set (J lySeed))) = 39916800 := by
  classical
  obtain ⟨-, hzv, hzc, -, -, -, -, hcard, -⟩ := centralizer_double_cover
  obtain ⟨-, -, -, -, ht, -, htcard⟩ := seven_space_centralizer_bound
  have hC : lyC lySeed ≤ Subgroup.centralizer ({lyz lySeed} : Set (J lySeed)) := by
    intro c hc
    rw [Subgroup.mem_centralizer_singleton_iff]
    have := congrArg Subtype.val (Subgroup.mem_center_iff.1 hzc ⟨c, hc⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hzv] at this
    exact this
  have hz : lyt lySeed • omegaE = omegaE := Subtype.ext ly_certificate.2.2.2.2.2.2.1
  let F : Finset (orbit (J lySeed) opE) :=
    (Set.toFinite {y : orbit (J lySeed) opE | lyt lySeed • y = y}).toFinset
  have hF : ∀ y : orbit (J lySeed) opE, lyt lySeed • y = y → y ∈ F := fun y hy => by
    rw [Set.Finite.mem_toFinset]
    exact hy
  have hFc : F.card ≤ 2772 := by
    have e := Set.ncard_eq_toFinset_card {y : orbit (J lySeed) opE | lyt lySeed • y = y}
      (Set.toFinite _)
    rw [← e, ← Nat.card_coe_set_eq]
    exact ly_certificate.2.2.2.2.2.2.2.1
  have h1 := CFSG.ClassicalInvolution.card_centralizer_le_of_fixed (lyt lySeed) omegaE hz F hF
  rw [stabilizer_omegaE, CFSG.RankThree.PartOne.card_centralizer_inf_eq (lyH lySeed)
    (lyt lySeed) ht] at h1
  have hzt : Nat.card (Subgroup.centralizer ({lyz lySeed} : Set (J lySeed))) =
      Nat.card (Subgroup.centralizer ({lyt lySeed} : Set (J lySeed))) := by
    have e : lyz lySeed = lyv lySeed * lyt lySeed * (lyv lySeed)⁻¹ := by
      change lyz lySeed =
        lyv lySeed * ((lyv lySeed)⁻¹ * lyz lySeed * lyv lySeed) * (lyv lySeed)⁻¹
      group
    rw [e]
    exact natCard_centralizer_conj (lyv lySeed) (lyt lySeed)
  have hle : Nat.card (Subgroup.centralizer ({lyz lySeed} : Set (J lySeed))) ≤
      Nat.card (lyC lySeed) := by
    rw [hcard, hzt]
    exact h1.trans ((Nat.mul_le_mul hFc htcard).trans (by norm_num))
  have heq := Subgroup.eq_of_le_of_card_ge hC hle
  exact ⟨heq, by rw [← heq, hcard]⟩

end CFSG.Sporadic.LySchreier
