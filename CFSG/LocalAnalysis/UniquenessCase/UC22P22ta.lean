module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S21d
public import CFSG.LocalAnalysis.UniquenessCase.UCFront12
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveShort
import CFSG.LocalAnalysis.UniquenessCase.UC22Main1
import CFSG.LocalAnalysis.UniquenessCase.UC22P22e
import CFSG.LocalAnalysis.UniquenessCase.UC22P22qv
import CFSG.Quasithin.Background.E3Gen
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open Subgroup CFSG.LocalAnalysis.RankThreeUC
open CFSG.Quasithin (IsSylowIn conjSubgroup conjSubgroup_one rk card_eq_two_pow_of_isPGroup)
open CFSG.LocalAnalysis.UniquenessCase.PartTwo (CompFactorAutInF W3Thm111 W3Lem45_2 twelve_twentyOne_two)
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

theorem uc22p22ta_card_le {M V : Subgroup G} {k : ℕ} (h : MBarGT M ⊥ V k) : 2 ^ (k + 1) ≤ Nat.card V := by
  classical
  by_cases hex : ∃ m ∈ M, ¬ CentralizesMod ⊥ V m ∧ CentralizesMod ⊥ V (m * m)
  · obtain ⟨m, hm, h1, h2⟩ := hex
    have h3 := h.1 m hm h1 h2
    have hpos : 0 < Nat.card (centMod ⊥ V m) := by
      have : Nonempty (centMod ⊥ V m) := ⟨⟨1, V.one_mem, by simp⟩⟩
      exact Nat.card_pos
    calc 2 ^ (k + 1) ≤ 2 ^ (k + 1) * Nat.card (centMod ⊥ V m) := Nat.le_mul_of_pos_right _ hpos
      _ ≤ Nat.card V := h3
  · push Not at hex
    have h3 := h.2 (fun m hm h2 => by_contra fun h1 => hex m hm h1 h2)
    rwa [Subgroup.card_bot, mul_one] at h3

end CFSG.LocalAnalysis.UniquenessCase.UC22
