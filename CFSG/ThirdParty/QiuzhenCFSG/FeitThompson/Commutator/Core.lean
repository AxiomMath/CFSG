module

public import Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

namespace CFSG
end CFSG
open CFSG

open scoped commutatorElement

universe u

/-- The commutator of `H` and `K` is a subgroup of `H ⊔ K`. -/
public lemma CFSG.commutator_le_sup {G : Type u} [Group G] (H K : Subgroup G) : ⁅H, K⁆ ≤ H ⊔ K := by
  refine (Subgroup.commutator_le).2 ?_
  intro h hh k hk
  -- Every commutator `⁅h, k⁆` lies in `H ⊔ K`, hence so does the subgroup they generate.
  have hh' : h ∈ H ⊔ K := Subgroup.mem_sup_left hh
  have hk' : k ∈ H ⊔ K := Subgroup.mem_sup_right hk
  simpa [commutatorElement_def, mul_assoc] using
    (H ⊔ K).mul_mem
      ((H ⊔ K).mul_mem ((H ⊔ K).mul_mem hh' hk') ((H ⊔ K).inv_mem hh'))
      ((H ⊔ K).inv_mem hk')

lemma CFSG.conj_commutator_left {G : Type u} [Group G] (x a b : G) :
    x * ⁅a, b⁆ * x⁻¹ = ⁅x * a, b⁆ * ⁅b, x⁆ := by
  simp [commutatorElement_def, mul_assoc]


-- A small helper: once we control conjugation on a generating set, we control it on the closure.

-- Conjugation by elements of the left subgroup preserves the commutator subgroup.
lemma CFSG.conj_mem_commutator_of_mem_left {G : Type u} [Group G] {H' K' : Subgroup G} {x y : G} (hx : x ∈ H')
    (hy : y ∈ ⁅H', K'⁆) : x * y * x⁻¹ ∈ ⁅H', K'⁆ := by
  let S : Set G := {g : G | ∃ a ∈ H', ∃ b ∈ K', ⁅a, b⁆ = g}
  have hy' : y ∈ Subgroup.closure S := by
    simpa [Subgroup.commutator_def, S] using hy
  have hS : ∀ z, z ∈ S → x * z * x⁻¹ ∈ Subgroup.closure S := by
    intro z hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    have h₁ : ⁅x * a, b⁆ ∈ Subgroup.closure S := by
      refine Subgroup.subset_closure ?_
      exact ⟨x * a, H'.mul_mem hx ha, b, hb, rfl⟩
    have hxb : ⁅x, b⁆ ∈ Subgroup.closure S := by
      refine Subgroup.subset_closure ?_
      exact ⟨x, hx, b, hb, rfl⟩
    have h₂ : ⁅b, x⁆ ∈ Subgroup.closure S := by
      have : (⁅x, b⁆)⁻¹ ∈ Subgroup.closure S := (Subgroup.closure S).inv_mem hxb
      simpa [commutatorElement_inv] using this
    have : ⁅x * a, b⁆ * ⁅b, x⁆ ∈ Subgroup.closure S := (Subgroup.closure S).mul_mem h₁ h₂
    rewrite [conj_commutator_left]
    exact this
  have : x * y * x⁻¹ ∈ Subgroup.closure S := CFSG.chapter2_claim15_conj_mem_closure (S := S) x y hy' hS
  simpa [Subgroup.commutator_def, S] using this

/-- The commutator `⁅H, K⁆` is normal in `H ⊔ K`. -/
public theorem CFSG.commutator_normal_in_sup {G : Type u} [Group G] (H K : Subgroup G) :
    ((⁅H, K⁆).subgroupOf (H ⊔ K)).Normal := by

  -- Conjugation by elements of `H` preserves `⁅H, K⁆`.
  have conj_mem_commutator_of_mem_H {x y : G} (hx : x ∈ H) (hy : y ∈ ⁅H, K⁆) :
      x * y * x⁻¹ ∈ ⁅H, K⁆ :=
    conj_mem_commutator_of_mem_left (H' := H) (K' := K) hx hy

  -- Conjugation by elements of `K` preserves `⁅H, K⁆` (reduce to the previous lemma by swapping).
  have conj_mem_commutator_of_mem_K {x y : G} (hx : x ∈ K) (hy : y ∈ ⁅H, K⁆) :
      x * y * x⁻¹ ∈ ⁅H, K⁆ := by
    have hy' : y ∈ ⁅K, H⁆ := by
      simpa [Subgroup.commutator_comm (H₁ := H) (H₂ := K)] using hy
    have h' : x * y * x⁻¹ ∈ ⁅K, H⁆ :=
      conj_mem_commutator_of_mem_left (H' := K) (K' := H) hx hy'
    simpa [Subgroup.commutator_comm (H₁ := K) (H₂ := H)] using h'

  -- First, `⁅H, K⁆ ≤ H ⊔ K`, so we can apply `normal_subgroupOf_iff_le_normalizer`.
  have hcomm_le : ⁅H, K⁆ ≤ H ⊔ K := commutator_le_sup H K

  -- Next, `H ⊔ K ≤ (⁅H, K⁆).normalizer`.
  have hH : H ≤ Subgroup.normalizer (⁅H, K⁆).carrier := by
    intro x hx
    -- Use the normalizer characterization `x ∈ N.normalizer ↔ ∀ n, n ∈ N ↔ x * n * x⁻¹ ∈ N`.
    refine (Subgroup.mem_normalizer_iff (H := ⁅H, K⁆) (g := x)).2 ?_
    intro y
    constructor
    · intro hy
      exact conj_mem_commutator_of_mem_H (x := x) hx hy
    · intro hy
      have hx' : x⁻¹ ∈ H := H.inv_mem hx
      have h : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ ∈ ⁅H, K⁆ :=
        conj_mem_commutator_of_mem_H (x := x⁻¹) hx' hy
      simpa [mul_assoc] using h

  have hK : K ≤ Subgroup.normalizer (⁅H, K⁆).carrier := by
    intro x hx
    refine (Subgroup.mem_normalizer_iff (H := ⁅H, K⁆) (g := x)).2 ?_
    intro y
    constructor
    · intro hy
      exact conj_mem_commutator_of_mem_K (x := x) hx hy
    · intro hy
      have hx' : x⁻¹ ∈ K := K.inv_mem hx
      have h : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ ∈ ⁅H, K⁆ :=
        conj_mem_commutator_of_mem_K (x := x⁻¹) hx' hy
      simpa [mul_assoc] using h

  have hsup : H ⊔ K ≤ Subgroup.normalizer (⁅H, K⁆).carrier := sup_le hH hK

  exact (Subgroup.normal_subgroupOf_iff_le_normalizer (H := ⁅H, K⁆) (K := H ⊔ K) hcomm_le).mpr hsup

namespace CFSG

public theorem y36_even_dvd_six {x : ℕ} (hx : x ∣ 6) (h2 : 2 ∣ x) :
    x = 2 ∨ x = 6 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := h2
  rw [hm] at hk
  have h3 : 2 * (m * k) = 2 * 3 := by
    calc 2 * (m * k) = (2 * m) * k := by ring
      _ = 6 := hk.symm
      _ = 2 * 3 := by norm_num
  have h2' : m * k = 3 := Nat.eq_of_mul_eq_mul_left (by norm_num) h3
  have hm3 : m ∣ 3 := ⟨k, h2'.symm⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hm3 with h1 | h4
  · left; rw [hm, h1]
  · right; rw [hm, h4]

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
variable {Y : Type*} [Group Y] (L : Subgroup Y) [L.Normal]

omit [L.Normal] in
public theorem _root_.CFSG.GH74.Uniqueness.inf_centralizer_eq_bot_of_center (hZ : center L = ⊥) : L ⊓ centralizer (L : Set Y) = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hgL, hgC⟩
  have : (⟨g, hgL⟩ : L) ∈ center L := by
    rw [mem_center_iff]
    intro l
    exact Subtype.ext (mem_centralizer_iff.mp hgC l l.2)
  rw [hZ, mem_bot] at this
  exact (mem_bot).mpr (congrArg Subtype.val this)

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.CGT.PushingUpLit.BHS6
open scoped commutatorElement
variable {Γ : Type} [Group Γ]

public theorem commutator_self_eq_bot {W : Subgroup Γ} (hW : ∀ x ∈ W, ∀ y ∈ W, x * y = y * x) :
    ⁅W, W⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro x hx y hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact hW x hx y hy

end CFSG.CGT.PushingUpLit.BHS6
