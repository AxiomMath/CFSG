module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem w16g_card_sup_of_inf_eq_bot {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hnorm : K ≤ Subgroup.normalizer H) (h : H ⊓ K = ⊥) :
    Nat.card ↥(H ⊔ K) = Nat.card H * Nat.card K := by
  let f : H × K → ↥(H ⊔ K) := fun p =>
    ⟨(p.1 : G) * (p.2 : G), Subgroup.mul_mem_sup p.1.2 p.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ heq
      have hEq : p1 * p2 = q1 * q2 := Subtype.ext_iff.mp heq
      have h1 : q1⁻¹ * p1 = q2 * p2⁻¹ := by
        have h3 : q1⁻¹ * (p1 * p2) = q2 := by
          rw [hEq, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [← h3]
        symm
        rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      have hmemH : q1⁻¹ * p1 ∈ H := H.mul_mem (H.inv_mem hq1) hp1
      have hmemK : q2 * p2⁻¹ ∈ K := K.mul_mem hq2 (K.inv_mem hp2)
      have hmem : q1⁻¹ * p1 ∈ (⊥ : Subgroup G) := by
        rw [← h]
        exact ⟨hmemH, h1 ▸ hmemK⟩
      rw [Subgroup.mem_bot] at hmem
      have hp1' : p1 = q1 := by
        apply mul_left_cancel (a := q1⁻¹)
        rw [hmem, inv_mul_cancel]
      have hq2' : q2 = p2 := by
        have hz : q2 * p2⁻¹ = 1 := by rw [← h1]; exact hmem
        calc q2 = q2 * (p2⁻¹ * p2) := by rw [inv_mul_cancel, mul_one]
          _ = (q2 * p2⁻¹) * p2 := (mul_assoc q2 p2⁻¹ p2).symm
          _ = p2 := by rw [hz, one_mul]
      exact Prod.ext (Subtype.ext hp1') (Subtype.ext hq2').symm
    · intro x
      have hxsup : (x : G) ∈ H ⊔ K := x.2
      obtain ⟨h1, hh1, k1, hk1, hkx⟩ := linodd_mem_sup_decomp hnorm hxsup
      exact ⟨(⟨h1, hh1⟩, ⟨k1, hk1⟩), Subtype.ext hkx⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_prod] at hcard
  exact hcard.symm

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.GH74.GLS.IVK

public theorem isPGroup_sup_of_commute {G : Type*} [Group G] {p : ℕ} {H K : Subgroup G}
    (hH : IsPGroup p ↥H) (hK : IsPGroup p ↥K) (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) :
    IsPGroup p ↥(H ⊔ K) := by
  intro x
  obtain ⟨h, hh, k, hk, hx⟩ := (reduce_mem_sup_of_commute hc).mp x.2
  obtain ⟨i, hi⟩ := hH ⟨h, hh⟩
  obtain ⟨j, hj⟩ := hK ⟨k, hk⟩
  have hi' : h ^ (p ^ i) = 1 := congrArg Subtype.val hi
  have hj' : k ^ (p ^ j) = 1 := congrArg Subtype.val hj
  refine ⟨i + j, ?_⟩
  apply Subtype.ext
  have hxv : (x : G) = h * k := hx
  have hcomm : Commute h k := hc h hh k hk
  show (x : G) ^ (p ^ (i + j)) = 1
  rw [hxv, hcomm.mul_pow, pow_add, pow_mul, hi', one_pow, mul_comm (p ^ i), pow_mul, hj',
    one_pow, one_mul]

end CFSG.GH74.GLS.IVK

namespace CFSG.GH74.GLS.Stage2.Local.P27
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_sup_zpowers_invol {z u y : G} (hz : z * z = 1) (hu : u * u = 1) (hzu : z * u = u * z)
    (hy : y ∈ zpowers z ⊔ zpowers u) : y = 1 ∨ y = z ∨ y = u ∨ y = z * u := by
  have hone : ∀ {c : G}, c * c = 1 → ∀ a ∈ zpowers c, a = 1 ∨ a = c := by
    intro c hc a ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    have h2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hc
    rw [zpow_eq_zpow_emod k h2]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left; rw [h, zpow_zero]
    · right; rw [h, zpow_one]
  have hcomm : ∀ a ∈ zpowers z, ∀ b ∈ zpowers u, a * b = b * a := by
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩
    exact (Commute.zpow_zpow (hzu : Commute z u) i j).eq
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_of_comm hcomm).1 hy
  rcases hone hz a ha with rfl | rfl <;> rcases hone hu b hb with rfl | rfl <;> simp

end CFSG.GH74.GLS.Stage2.Local.P27
