module

public import CFSG.Quasithin.Vol2.Ch11SecBHBGen
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecB

open CFSG.Open CFSG.QuasithinUnique
open scoped commutatorElement

variable {G : Type} [Group G]

theorem commutator_sSup_le {𝒜 : Set (Subgroup G)} {R : Subgroup G}
    (hR : sSup 𝒜 ≤ Subgroup.normalizer (R : Set G))
    (hgen : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ R) : ⁅sSup 𝒜, sSup 𝒜⁆ ≤ R := by
  set Y := sSup 𝒜 with hYdef
  have hconj : ∀ y ∈ Y, ∀ r ∈ R, y * r * y⁻¹ ∈ R := fun y hy r hr =>
    (Subgroup.mem_normalizer_iff.mp (hR hy) r).mp hr
  have hright : ∀ A ∈ 𝒜, ∀ a ∈ A, ∀ z ∈ Y, ⁅a, z⁆ ∈ R := by
    intro A hA a ha
    let W : Subgroup G :=
      { carrier := {z | z ∈ Y ∧ ⁅a, z⁆ ∈ R}
        one_mem' := ⟨Y.one_mem, by simp [commutatorElement_def]⟩
        mul_mem' := fun {x y} hx hy => ⟨Y.mul_mem hx.1 hy.1, by
          rw [cmE_mul_right]
          exact R.mul_mem hx.2 (hconj x hx.1 _ hy.2)⟩
        inv_mem' := fun {x} hx => ⟨Y.inv_mem hx.1, by
          rw [comm_inv_right_eq]
          have := hconj x⁻¹ (Y.inv_mem hx.1) _ (R.inv_mem hx.2)
          simpa using this⟩ }
    have hYW : Y ≤ W := sSup_le fun B hB b hb =>
      ⟨(le_sSup hB : B ≤ Y) hb, hgen A hA B hB a ha b hb⟩
    exact fun z hz => (hYW hz).2
  let Z : Subgroup G :=
    { carrier := {y | y ∈ Y ∧ ∀ z ∈ Y, ⁅y, z⁆ ∈ R}
      one_mem' := ⟨Y.one_mem, fun z _ => by simp [commutatorElement_def]⟩
      mul_mem' := fun {x y} hx hy => ⟨Y.mul_mem hx.1 hy.1, fun z hz => by
        rw [commutatorElement_mul_left']
        exact R.mul_mem (hconj x hx.1 _ (hy.2 z hz)) (hx.2 z hz)⟩
      inv_mem' := fun {x} hx => ⟨Y.inv_mem hx.1, fun z hz => by
        rw [comm_inv_left_eq]
        have := hconj x⁻¹ (Y.inv_mem hx.1) _ (R.inv_mem (hx.2 z hz))
        simpa using this⟩ }
  have hYZ : Y ≤ Z := sSup_le fun A hA a ha =>
    ⟨(le_sSup hA : A ≤ Y) ha, hright A hA a ha⟩
  exact Subgroup.commutator_le.mpr fun y hy z hz => (hYZ hy).2 z hz

theorem commutator_sSup_le_pCoreOf {𝒜 : Set (Subgroup G)}
    (hcomm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A = B ∨ ⁅A, B⁆ = ⊥)
    (h2 : ∀ A ∈ 𝒜, IsPGroup 2 ↥⁅A, A⁆) :
    ⁅sSup 𝒜, sSup 𝒜⁆ ≤ pCoreOf 2 (sSup 𝒜) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Y := sSup 𝒜 with hYdef
  have hnorm : ∀ A ∈ 𝒜, Y ≤ Subgroup.normalizer (A : Set G) := by
    intro A hA
    refine sSup_le fun B hB b hb => ?_
    rcases hcomm A hA B hB with rfl | h
    · exact Subgroup.le_normalizer hb
    · rw [Subgroup.mem_normalizer_iff]
      intro a
      have hab : ∀ a ∈ A, b * a * b⁻¹ = a := by
        intro a ha
        have h1 : ⁅a, b⁆ = 1 := by
          have := Subgroup.commutator_mem_commutator ha hb
          rwa [h, Subgroup.mem_bot] at this
        rw [commutatorElement_eq_one_iff_mul_comm] at h1
        rw [← h1]
        group
      constructor
      · intro ha
        rw [hab a ha]
        exact ha
      · intro ha
        have h1 := hab _ ha
        have h2 : a = b * a * b⁻¹ := by
          have := congrArg (fun z => b⁻¹ * z * b) h1
          simp only [mul_assoc, inv_mul_cancel_left] at this
          simpa [mul_assoc] using this.symm
        rw [h2]
        exact ha
  have hAO : ∀ A ∈ 𝒜, ⁅A, A⁆ ≤ pCoreOf 2 Y := fun A hA =>
    CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
      ((sd_commutator_self_le A).trans (le_sSup hA))
      ((hnorm A hA).trans (normalizer_le_normalizer_commutator A)) (h2 A hA)
  refine commutator_sSup_le (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 Y)
    fun A hA B hB a ha b hb => ?_
  rcases hcomm A hA B hB with rfl | h
  · exact hAO A hA (Subgroup.commutator_mem_commutator ha hb)
  · have := Subgroup.commutator_mem_commutator ha hb
    rw [h, Subgroup.mem_bot] at this
    rw [this]
    exact Subgroup.one_mem _

end CFSG.Quasithin.Vol2.Ch11.SecB
