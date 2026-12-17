module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4B.SbT17Cm
public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4B.SbT17Prod
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B

open Subgroup

variable {G : Type} [Group G] [Finite G]

theorem comm_zpowers_inv {A : Subgroup G} (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {g : G}
    (hg2 : g * g = 1) (hgA : ∀ a ∈ A, g * a * g⁻¹ ∈ A) :
    (∀ n : G, n ∈ ⁅A, zpowers g⁆ ↔ ∃ a ∈ A, n = a * g * a⁻¹ * g⁻¹) ∧
      Nat.card A = Nat.card ↥(⁅A, zpowers g⁆) * Nat.card ↥(A ⊓ centralizer ({g} : Set G)) := by
  obtain ⟨N, _hNA, hmemN, hsurjN, hcardN⟩ := exists_comm_image hA hgA
  have hEq : ⁅A, zpowers g⁆ = N := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a ha k hk
      rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self hg2 hk with rfl | rfl
      · rw [commutatorElement_def]; simp
      · rw [commutatorElement_def]; exact hmemN a ha
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := hsurjN n hn
      rw [← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_zpowers g)
  constructor
  · intro n
    rw [hEq]
    exact ⟨fun hn => hsurjN n hn, fun ⟨a, ha, h⟩ => h ▸ hmemN a ha⟩
  · rw [hEq]; exact hcardN

end CFSG.OddStandard.SmallF3.HarrisU33.S4B
