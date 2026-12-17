module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Int.Defs

namespace CFSG.Quasithin.H.Pair
variable {V : Type*} [CommGroup V]

public theorem exists_decomp {V₁ V₂ : Subgroup V} (hsup : V₁ ⊔ V₂ = ⊤) (v : V) :
    ∃ a ∈ V₁, ∃ b ∈ V₂, a * b = v :=
  Subgroup.mem_sup.mp (hsup ▸ Subgroup.mem_top v)

end CFSG.Quasithin.H.Pair

namespace CFSG.OddStandard.Seitz77
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm {V R : Subgroup G} (hc : ∀ v ∈ V, ∀ r ∈ R, v * r = r * v) {x : G}
    (hx : x ∈ V ⊔ R) : ∃ v ∈ V, ∃ r ∈ R, x = v * r := by
  let S : Subgroup G :=
    { carrier := {x | ∃ v ∈ V, ∃ r ∈ R, x = v * r}
      mul_mem' := by
        rintro _ _ ⟨v, hv, r, hr, rfl⟩ ⟨w, hw, s, hs, rfl⟩
        exact ⟨v * w, mul_mem hv hw, r * s, mul_mem hr hs,
          Commute.mul_mul_mul_comm (hc w hw r hr).symm v s⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
      inv_mem' := by
        rintro _ ⟨v, hv, r, hr, rfl⟩
        exact ⟨v⁻¹, inv_mem hv, r⁻¹, inv_mem hr,
          (mul_inv_rev v r).trans (Commute.inv_inv (hc v hv r hr)).eq.symm⟩ }
  have hle : V ⊔ R ≤ S := sup_le (fun v hv => ⟨v, hv, 1, one_mem _, (mul_one v).symm⟩)
    (fun r hr => ⟨1, one_mem _, r, hr, (one_mul r).symm⟩)
  exact hle hx

end CFSG.OddStandard.Seitz77

namespace CFSG
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem mul_inter_of_le {A B K : Subgroup G} (hBK : B ≤ K) :
    ((A : Set G) * B) ∩ K = ((A ⊓ K : Subgroup G) : Set G) * B := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
    refine ⟨a, ⟨ha, ?_⟩, b, hb, rfl⟩
    have := K.mul_mem hx (K.inv_mem (hBK hb))
    simpa using this
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha.1, b, hb, rfl⟩, K.mul_mem ha.2 (hBK hb)⟩

end CFSG

namespace CFSG.ComponentClassification.CentralCover
open Subgroup
variable {E : Type*} [Group E]

public theorem exists_zpow_of_mem_closure_pair {R S x : E} (hS : S * S = 1) (hRS : S * R * S⁻¹ = R⁻¹)
    (hx : x ∈ closure {R, S}) : ∃ i : ℤ, x = R ^ i ∨ x = R ^ i * S := by
  have hSinv : S⁻¹ = S := inv_eq_of_mul_eq_one_left hS
  have hSR : ∀ j : ℤ, S * R ^ j = R ^ (-j) * S := by
    intro j
    have h := (conj_zpow (a := S) (b := R) (i := j)).symm
    rw [hRS, inv_zpow', zpow_neg, ← inv_zpow] at h
    rw [zpow_neg, ← inv_zpow, ← h, inv_mul_cancel_right]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨1, Or.inl (zpow_one y).symm⟩
    · exact ⟨0, Or.inr (by rw [zpow_zero, one_mul])⟩
  | one => exact ⟨0, Or.inl (zpow_zero R).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, rfl | rfl⟩ := hx <;> obtain ⟨j, rfl | rfl⟩ := hy
    · exact ⟨i + j, Or.inl (zpow_add R i j).symm⟩
    · exact ⟨i + j, Or.inr (by rw [← mul_assoc, ← zpow_add])⟩
    · exact ⟨i - j, Or.inr (by rw [mul_assoc, hSR, ← mul_assoc, ← zpow_add, sub_eq_add_neg])⟩
    · refine ⟨i - j, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc S, hSR, mul_assoc, hS, mul_one, ← zpow_add, sub_eq_add_neg]
  | inv x _ hx =>
    obtain ⟨i, rfl | rfl⟩ := hx
    · exact ⟨-i, Or.inl (zpow_neg R i).symm⟩
    · refine ⟨i, Or.inr ?_⟩
      rw [mul_inv_rev, hSinv, ← zpow_neg, hSR, neg_neg]

end CFSG.ComponentClassification.CentralCover

namespace CFSG
open Subgroup
variable {G : Type*} [Group G] {z : G} {g : G}

public theorem mem_closure_pair_left (z g : G) : z ∈ closure ({z, g} : Set G) :=
  subset_closure (Set.mem_insert z _)

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.Hering214
variable {H : Type*} [Group H]

public theorem klein_closure {a b : H} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) :
    ∀ w ∈ Subgroup.closure ({a, b} : Set H), w = 1 ∨ w = a ∨ w = b ∨ w = a * b := by
  have ha' : ∀ x : H, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x : H, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hba : b * a = a * b := hab.symm
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [ha]
    · simp
    · simp [ha']
    · simp
    · simp [hba]
    · simp [hb]
    · exact Or.inr (Or.inl (by rw [hab, hb']))
    · simp
    · simp [mul_assoc, hba, ha']
    · simp [mul_assoc, hb]
    · refine Or.inl ?_
      calc a * b * (a * b) = a * (b * a) * b := by simp [mul_assoc]
        _ = a * (a * b) * b := by rw [hba]
        _ = 1 := by simp [hb, ha']
  | inv x _ hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_left ha))
    · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_left hb)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      apply inv_eq_of_mul_eq_one_left
      calc a * b * (a * b) = a * (b * a) * b := by simp [mul_assoc]
        _ = a * (a * b) * b := by rw [hba]
        _ = 1 := by simp [hb, ha']

end CFSG.RankThree.PartTwo.Sec21.Hering214

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem le_normalizer_bot_subgroup (H : Subgroup G) :
    H ≤ normalizer ((⊥ : Subgroup G) : Set G) :=
  fun _ _ => mem_normalizer_iff.2 fun n => by simp

end CFSG
