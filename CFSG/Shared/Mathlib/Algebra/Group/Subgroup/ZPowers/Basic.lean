module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Int.Parity

namespace CFSG
open Subgroup
variable {M : Type*} [Group M]

public theorem mem_zpowers_involution {t x : M} (ht : t * t = 1) (hx : x ∈ zpowers t) :
    x = 1 ∨ x = t := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  have h2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ht
  obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' k
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]

end CFSG

namespace CFSG.Semidihedral.AllPrime

public theorem qdloc_sq_of_mem_zpowers {Y : Type*} [Group Y] {z v : Y} (hz : z * z = 1)
    (hv : v ∈ Subgroup.zpowers z) : v * v = 1 := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  rw [← zpow_add, ← two_mul, zpow_mul, zpow_two, hz, one_zpow]

end CFSG.Semidihedral.AllPrime

namespace CFSG

public theorem mem_normalizer_zpowers_of_conj {α : Type*} [Group α] {d a : α}
    (h1 : a * d * a⁻¹ ∈ Subgroup.zpowers d) (h2 : a⁻¹ * d * a ∈ Subgroup.zpowers d) :
    a ∈ Subgroup.normalizer (Subgroup.zpowers d : Set α) := by
  have key : ∀ b : α, b * d * b⁻¹ ∈ Subgroup.zpowers d →
      ∀ h ∈ Subgroup.zpowers d, b * h * b⁻¹ ∈ Subgroup.zpowers d := by
    intro b hb h hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    rw [← conj_zpow]
    exact Subgroup.zpow_mem _ hb k
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨key a h1 h, fun hh => ?_⟩
  have := key a⁻¹ (by simpa using h2) _ hh
  simpa [mul_assoc] using this

end CFSG

namespace CFSG

public theorem mem_zpowers_two {G : Type*} [Group G] {p : G} (hp : p * p = 1) (m : G) :
    m ∈ Subgroup.zpowers p ↔ m = 1 ∨ m = p := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : p ^ (2 : ℤ) = 1 := by rw [zpow_two, hp]
    change p ^ k = 1 ∨ p ^ k = p
    rw [← Int.emod_add_mul_ediv k 2, zpow_add, zpow_mul, h2, one_zpow, mul_one]
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h] <;> simp
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

end CFSG

namespace CFSG.RankThree.GF2n.Smith81.LinCount

public theorem mem_zpowers_cases {G : Type*} [Group G] {a : G} (ha : a * a = 1) {t : G}
    (ht : t ∈ Subgroup.zpowers a) : t = 1 ∨ t = a := by
  obtain ⟨n, rfl⟩ := ht
  show a ^ n = 1 ∨ a ^ n = a
  have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ha
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · left
    rw [hk, zpow_mul, h2, one_zpow]
  · right
    rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

end CFSG.RankThree.GF2n.Smith81.LinCount

namespace CFSG.RankThree.PartTwo.KFacts.KS14

public theorem commute_of_mem_zpowers {G : Type*} [Group G] {g x y : G} (hx : x ∈ Subgroup.zpowers g)
    (hy : y ∈ Subgroup.zpowers g) : Commute x y := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact Commute.zpow_zpow_self g m n

end CFSG.RankThree.PartTwo.KFacts.KS14

namespace CFSG

public theorem zpowers_normal_of_central {G : Type*} [Group G] {a : G} (ha : ∀ g, g * a = a * g) :
    (Subgroup.zpowers a).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  have hc : Commute g a := ha g
  rw [(hc.zpow_right k).eq, mul_inv_cancel_right]
  exact hn

end CFSG

namespace CFSG.ComponentClassification.Asc75T4
open Subgroup
variable {G : Type*} [Group G]

public theorem sq_eq_one_of_mem_zpowers {u : G} (hu : u ^ 2 = 1) {x : G} (hx : x ∈ zpowers u) :
    x ^ 2 = 1 := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  calc (u ^ i) ^ 2 = (u ^ 2) ^ i := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    _ = 1 := by rw [hu, one_zpow]

end CFSG.ComponentClassification.Asc75T4

namespace CFSG

public theorem zpowers_sq_one {G : Type*} [Group G] {x : G} (hx : x * x = 1) :
    ∀ y ∈ Subgroup.zpowers x, y * y = 1 := by
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two, hx]
  rw [← zpow_add, ← two_mul, zpow_mul, h2, one_zpow]

end CFSG

namespace CFSG
universe u
variable {G : Type*} [Group G]

public theorem mem_sup_zpowers_of_commute {u v : G} (h : u * v = v * u) {w : G}
    (hw : w ∈ Subgroup.zpowers u ⊔ Subgroup.zpowers v) : ∃ i j : ℤ, w = u ^ i * v ^ j := by
  have hc : Commute u v := h
  let Q : Subgroup G :=
    { carrier := {w | ∃ i j : ℤ, w = u ^ i * v ^ j}
      mul_mem' := by
        rintro _ _ ⟨i, j, rfl⟩ ⟨i', j', rfl⟩
        refine ⟨i + i', j + j', ?_⟩
        have e : v ^ j * u ^ i' = u ^ i' * v ^ j := (hc.symm.zpow_zpow j i').eq
        calc u ^ i * v ^ j * (u ^ i' * v ^ j') = u ^ i * (v ^ j * u ^ i') * v ^ j' := by
              simp only [mul_assoc]
          _ = u ^ i * (u ^ i' * v ^ j) * v ^ j' := by rw [e]
          _ = u ^ (i + i') * v ^ (j + j') := by rw [zpow_add, zpow_add]; simp only [mul_assoc]
      one_mem' := ⟨0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        refine ⟨-i, -j, ?_⟩
        have e : v ^ (-j) * u ^ (-i) = u ^ (-i) * v ^ (-j) := (hc.symm.zpow_zpow (-j) (-i)).eq
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, e] }
  have hle : Subgroup.zpowers u ⊔ Subgroup.zpowers v ≤ Q := by
    refine sup_le (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩)
      (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩)
  exact hle hw

end CFSG

namespace CFSG

public theorem mem_sup_zpowers_or {Y : Type*} [Group Y] {E : Subgroup Y} [E.Normal] {v : Y}
    (hv : v * v = 1) {g : Y} (hg : g ∈ E ⊔ Subgroup.zpowers v) :
    g ∈ E ∨ g * v ∈ E := by
  rw [Subgroup.mem_sup_of_normal_left] at hg
  obtain ⟨e, he, z, hz, rfl⟩ := hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hk : v ^ k = v ^ (k % 2) :=
    zpow_eq_zpow_emod' (x := v) k (n := 2) (by rw [pow_two]; exact hv)
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left
    rw [hk, h0, zpow_zero, mul_one]
    exact he
  · right
    rw [hk, h1, zpow_one, mul_assoc, hv, mul_one]
    exact he

end CFSG

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem closure_pair_eq (x y : G) : closure ({x, y} : Set G) = zpowers x ⊔ zpowers y := by
  rw [Set.insert_eq, Subgroup.closure_union, ← zpowers_eq_closure, ← zpowers_eq_closure]

end CFSG

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.I2
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_sup_zpowers_iff {H : Subgroup G} {t : G} (htt : t * t = 1)
    (hH : ∀ h ∈ H, h * t = t * h) {x : G} :
    x ∈ H ⊔ zpowers t ↔ ∃ h ∈ H, x = h ∨ x = h * t := by
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
  constructor
  · intro hx
    let S : Subgroup G :=
      { carrier := {x | ∃ h ∈ H, x = h ∨ x = h * t}
        one_mem' := ⟨1, H.one_mem, Or.inl rfl⟩
        mul_mem' := by
          rintro x y ⟨a, ha, h1 | h1⟩ ⟨b, hb, h2 | h2⟩ <;> subst x y
          · exact ⟨a * b, H.mul_mem ha hb, Or.inl rfl⟩
          · exact ⟨a * b, H.mul_mem ha hb, Or.inr (by rw [mul_assoc])⟩
          · refine ⟨a * b, H.mul_mem ha hb, Or.inr ?_⟩
            rw [mul_assoc, ← hH b hb, ← mul_assoc]
          · refine ⟨a * b, H.mul_mem ha hb, Or.inl ?_⟩
            calc a * t * (b * t) = a * (t * b) * t := by simp only [mul_assoc]
              _ = a * (b * t) * t := by rw [hH b hb]
              _ = a * b * (t * t) := by simp only [mul_assoc]
              _ = a * b := by rw [htt, mul_one]
        inv_mem' := by
          rintro x ⟨a, ha, h1 | h1⟩ <;> subst x
          · exact ⟨a⁻¹, H.inv_mem ha, Or.inl rfl⟩
          · refine ⟨a⁻¹, H.inv_mem ha, Or.inr ?_⟩
            rw [mul_inv_rev, htinv]
            exact (Commute.inv_left (show Commute a t from hH a ha)).eq.symm }
    have hle : H ⊔ zpowers t ≤ S := by
      refine sup_le (fun h hh => ⟨h, hh, Or.inl rfl⟩) ?_
      rw [zpowers_le]
      exact ⟨1, H.one_mem, Or.inr (one_mul t).symm⟩
    exact hle hx
  · rintro ⟨h, hh, rfl | rfl⟩
    · exact mem_sup_left hh
    · exact mul_mem (mem_sup_left hh) (mem_sup_right (mem_zpowers t))

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.I2

namespace CFSG
open Subgroup
variable {C' : Type} [Group C']

public theorem mem_zpowers_sq {z y : C'} (hz2 : z * z = 1) :
    y ∈ Subgroup.zpowers z ↔ y = 1 ∨ y = z := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : z ^ (2 : ℤ) = 1 := by rw [zpow_two, hz2]
    have hk : z ^ k = z ^ (k % 2) := zpow_eq_zpow_emod k h2
    show z ^ k = 1 ∨ z ^ k = z
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left; rw [hk, h]; simp
    · right; rw [hk, h]; simp
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

end CFSG
