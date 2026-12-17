module

public import CFSG.RankThree.PartTwo.Sec14.Notation
import CFSG.RankThree.PartTwo.Sec14.Item148Res5ProofComp
import CFSG.RankThree.PartTwo.Sec14.Ronan148NCentTools
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148A

open CFSG CFSG.GH74.GLS

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem eq_of_le_sup_centralizer_of_three {J X Y A : Subgroup Γ} {e : Γ}
    (hJX : J ≤ X) (hXY : X ≤ Y)
    (hXJC : X ≤ J ⊔ Subgroup.centralizer (J : Set Γ))
    (hZ : J ⊓ Subgroup.centralizer (J : Set Γ) = ⊥)
    (hYX : Y ≤ Subgroup.normalizer (X : Set Γ))
    (hY3 : ∀ P : Subgroup Γ, P ≤ Y → Y ≤ Subgroup.normalizer (P : Set Γ) →
      ¬ 3 ∣ Nat.card P → P = ⊥)
    (hA : IsPGroup 3 A) (hAX : A ≤ Subgroup.normalizer (X : Set Γ))
    (hAJ : A ≤ Subgroup.normalizer (J : Set Γ))
    (hF : ∀ w ∈ Y, w ∈ Subgroup.centralizer (A : Set Γ) → w ^ 3 = 1 →
      w ∈ Subgroup.zpowers e)
    (he : e ∈ J) : X = J := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set D : Subgroup Γ := X ⊓ Subgroup.centralizer (J : Set Γ)
  have hAD : A ≤ Subgroup.normalizer (D : Set Γ) := fun a ha =>
    mem_normalizer_inf_of_mem (hAX ha)
      (mem_normalizer_centralizer_of_mem (hAJ ha))
  have hD3 : ¬ 3 ∣ Nat.card D := by
    intro h3D
    have hmod := LocalAnalysis.UniquenessCase.PartTwo.Sixteen24.card_inf_centralizer_modEq hA hAD
    have h3C : 3 ∣ Nat.card (D ⊓ Subgroup.centralizer (A : Set Γ) : Subgroup Γ) :=
      Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr h3D))
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 3 h3C
    have hw' : orderOf (w : Γ) = 3 := by rw [Subgroup.orderOf_coe]; exact hw
    have hw3 : (w : Γ) ^ 3 = 1 := by rw [← hw']; exact pow_orderOf_eq_one _
    have hwX : (w : Γ) ∈ X := w.2.1.1
    have hwC : (w : Γ) ∈ Subgroup.centralizer (J : Set Γ) := w.2.1.2
    have hwe : (w : Γ) ∈ Subgroup.zpowers e := hF _ (hXY hwX) w.2.2 hw3
    have hweJ : (w : Γ) ∈ J := Subgroup.zpowers_le.mpr he hwe
    have hw1 : (w : Γ) = 1 := by
      have hmem : (w : Γ) ∈ J ⊓ Subgroup.centralizer (J : Set Γ) :=
        Subgroup.mem_inf.mpr ⟨hweJ, hwC⟩
      rw [hZ] at hmem
      exact Subgroup.mem_bot.mp hmem
    rw [hw1, orderOf_one] at hw'
    exact absurd hw' (by norm_num)
  have hDX : D ≤ pPrimeCoreOf 3 X := by
    refine CFSG.RankThree.PartTwo.Sec14.le_pPrimeCoreOf inf_le_left ?_
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hD3)
    intro x hx
    obtain ⟨j, hj, c, hc, rfl⟩ :=
      CFSG.RankThree.PartTwo.Sec14.Item148Res5.mem_sup_centralizer_iff.mp (hXJC hx)
    have hjN : j ∈ Subgroup.normalizer (Subgroup.centralizer (J : Set Γ) : Set Γ) :=
      mem_normalizer_centralizer_of_mem
        (Subgroup.le_normalizer hj)
    have hcN : c ∈ Subgroup.normalizer (Subgroup.centralizer (J : Set Γ) : Set Γ) :=
      Subgroup.le_normalizer hc
    exact mem_normalizer_inf_of_mem
      (Subgroup.le_normalizer hx) (mul_mem hjN hcN)
  have hPbot : pPrimeCoreOf 3 X = ⊥ := by
    refine hY3 (pPrimeCoreOf 3 X)
      ((CFSG.RankThree.PartTwo.Sec14.pPrimeCoreOf_le 3 X).trans hXY)
      (hYX.trans (CFSG.RankThree.PartTwo.Sec14.normalizer_le_normalizer_pPrimeCoreOf 3 X)) ?_
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
      (CFSG.RankThree.PartTwo.Sec14.coprime_card_pPrimeCoreOf 3 X)
  have hDbot : D ≤ ⊥ := hDX.trans hPbot.le
  refine le_antisymm ?_ hJX
  intro x hx
  obtain ⟨j, hj, c, hc, hjc⟩ :=
    CFSG.RankThree.PartTwo.Sec14.Item148Res5.mem_sup_centralizer_iff.mp (hXJC hx)
  have hc' : c = j⁻¹ * x := by rw [← hjc, inv_mul_cancel_left]
  have hcX : c ∈ X := by
    rw [hc']
    exact X.mul_mem (X.inv_mem (hJX hj)) hx
  have hcD : c ∈ D := Subgroup.mem_inf.mpr ⟨hcX, hc⟩
  have hc1 : c = 1 := Subgroup.mem_bot.mp (hDbot hcD)
  rw [← hjc, hc1, mul_one]
  exact hj

end CFSG.RankThree.PartTwo.Sec14.Ronan148A
