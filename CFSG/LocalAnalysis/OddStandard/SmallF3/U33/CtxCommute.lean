module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Defs

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33

open Subgroup

variable {G : Type*} [Group G]

private lemma mul_mul_assoc_comm {b a' b' : G} (hb : b * a' = a' * b) :
    b * (a' * b') = a' * (b * b') := by
  rw [← mul_assoc, hb, mul_assoc]

theorem mem_sup_iff_of_commute {P Q : Subgroup G} (h : ∀ a ∈ P, ∀ b ∈ Q, a * b = b * a) {x : G} :
    x ∈ P ⊔ Q ↔ ∃ a ∈ P, ∃ b ∈ Q, x = a * b := by
  constructor
  · intro hx
    let R : Subgroup G :=
      { carrier := {x | ∃ a ∈ P, ∃ b ∈ Q, x = a * b}
        one_mem' := ⟨1, P.one_mem, 1, Q.one_mem, (one_mul 1).symm⟩
        mul_mem' := by
          rintro x y ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
          exact ⟨a * a', P.mul_mem ha ha', b * b', Q.mul_mem hb hb',
            mul_mul_comm_of_commute (x := a) (y := a') (z := b) (w := b')
              (h a' ha' b hb).symm⟩
        inv_mem' := by
          rintro x ⟨a, ha, b, hb, rfl⟩
          exact ⟨a⁻¹, P.inv_mem ha, b⁻¹, Q.inv_mem hb, by
            rw [mul_inv_rev, h a⁻¹ (P.inv_mem ha) b⁻¹ (Q.inv_mem hb)]⟩ }
    have hle : P ⊔ Q ≤ R :=
      sup_le (fun a ha => ⟨a, ha, 1, Q.one_mem, (mul_one a).symm⟩)
        (fun b hb => ⟨1, P.one_mem, b, hb, (one_mul b).symm⟩)
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

theorem isPGroup_sup_of_commute {p : ℕ} [Fact p.Prime] {P Q : Subgroup G}
    (h : ∀ a ∈ P, ∀ b ∈ Q, a * b = b * a) (hP : IsPGroup p P) (hQ : IsPGroup p Q) :
    IsPGroup p ↥(P ⊔ Q) := by
  rw [IsPGroup.iff_orderOf]
  intro x
  obtain ⟨a, ha, b, hb, hx⟩ := (mem_sup_iff_of_commute h).1 x.2
  obtain ⟨i, hi⟩ := (IsPGroup.iff_orderOf (p := p) (G := ↥P)).1 hP ⟨a, ha⟩
  obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf (p := p) (G := ↥Q)).1 hQ ⟨b, hb⟩
  have hi' : orderOf a = p ^ i := (Subgroup.orderOf_mk a ha).symm.trans hi
  have hj' : orderOf b = p ^ j := (Subgroup.orderOf_mk b hb).symm.trans hj
  have hcomm : Commute a b := h a ha b hb
  have hdiv : orderOf (a * b) ∣ p ^ max i j := by
    refine (hcomm.orderOf_mul_dvd_lcm).trans (Nat.lcm_dvd ?_ ?_)
    · rw [hi']; exact pow_dvd_pow p (le_max_left i j)
    · rw [hj']; exact pow_dvd_pow p (le_max_right i j)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdiv
  exact ⟨k, by rw [← Subgroup.orderOf_coe x, hx]; exact hk⟩

end CFSG.OddStandard.SmallF3.HarrisU33

end

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {lam : G}

omit [Finite G] in
public lemma p0_mem_normalizer_zpowers_of_inv {ρ lam : G} (hlam2 : lam ^ 2 = 1)
    (hlam : lam * ρ * lam⁻¹ = ρ⁻¹) :
    lam ∈ Subgroup.normalizer ((zpowers ρ : Subgroup G) : Set G) := by
  have hlinv : lam⁻¹ = lam := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hlam2)
  refine (Subgroup.mem_normalizer_iff).mpr fun h => ⟨fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
    refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
    rw [← hk, conj_zpow_of_inv hlam k]
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
    refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
    calc ρ ^ (-k) = lam * ρ ^ k * lam⁻¹ := (conj_zpow_of_inv hlam k).symm
      _ = lam⁻¹ * ρ ^ k * lam := by rw [hlinv]
      _ = h := by rw [hk]; group

end CFSG.OddStandard.SmallF3.HarrisU33.S4B
