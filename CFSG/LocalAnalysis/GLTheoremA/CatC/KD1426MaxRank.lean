module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD1426E27
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD1426Common
public import CFSG.LocalAnalysis.GLTheoremA.S4S.Inputs
import CFSG.Shared.GroupTheory.ElemAbelianClosure
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

open CFSG.Open

namespace CFSG.LocalAnalysis.GLTheoremA.KD1426MaxRank

variable {Y : Type} [Group Y]

theorem max_rank_bound [Finite Y] {B : Subgroup Y} (hBel : IsElemAbelian 3 B)
    (hmax : IsMaxRankIn 3 B ⊤) {H B0 : Subgroup Y} (hH : IsElemAbelian 3 H) (hB0 : B0 ≤ B)
    (hc : ∀ h ∈ H, ∀ b ∈ B0, h * b = b * h) (hdisj : H ⊓ B0 = ⊥) :
    Nat.card H * Nat.card B0 ≤ Nat.card B := by
  have hB0el : IsElemAbelian 3 B0 := GLTheoremB.MovingAround.l119_isElemAbelian_of_le hB0 hBel
  have hnorm : B0 ≤ Subgroup.normalizer (H : Set Y) := by
    intro b hb
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have h1 : h * b = b * h := hc h hh b hb
      have e : b * h * b⁻¹ = h := by
        calc b * h * b⁻¹ = (b * h) * b⁻¹ := rfl
          _ = (h * b) * b⁻¹ := by rw [h1]
          _ = h := by group
      rw [e]
      exact hh
    · intro hg
      have hgb : (b * h * b⁻¹) * b = b * (b * h * b⁻¹) := hc _ hg b hb
      have hinv : b⁻¹ * (b * h * b⁻¹) * b = b * h * b⁻¹ := by
        calc b⁻¹ * (b * h * b⁻¹) * b = b⁻¹ * ((b * h * b⁻¹) * b) := by group
          _ = b⁻¹ * (b * (b * h * b⁻¹)) := by rw [hgb]
          _ = b * h * b⁻¹ := by group
      have e2 : h = b⁻¹ * (b * h * b⁻¹) * b := by group
      rw [e2, hinv]
      exact hg
  have hcard := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf hnorm
  rw [hdisj, Subgroup.card_bot, mul_one] at hcard
  have hle := hmax (H ⊔ B0) le_top (QuasithinUnique.DoubleA3.isElemAbelian_three_sup_of_commute hH hB0el hc)
  rw [hcard] at hle
  exact hle

end CFSG.LocalAnalysis.GLTheoremA.KD1426MaxRank

end
