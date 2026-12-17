module

public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin.C134Res

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

@[expose] def elemCenter (Q : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ Q ∧ x ∈ centralizer (Q : Set G) ∧ x ^ 2 = 1}
  one_mem' := ⟨Q.one_mem, Subgroup.one_mem _, one_pow 2⟩
  mul_mem' := by
    rintro x y ⟨hxQ, hxc, hx2⟩ ⟨hyQ, hyc, hy2⟩
    refine ⟨Q.mul_mem hxQ hyQ, Subgroup.mul_mem _ hxc hyc, ?_⟩
    have hxy : Commute x y := (Subgroup.mem_centralizer_iff.1 hxc y hyQ).symm
    rw [hxy.mul_pow, hx2, hy2, one_mul]
  inv_mem' := by
    rintro x ⟨hxQ, hxc, hx2⟩
    exact ⟨Q.inv_mem hxQ, Subgroup.inv_mem _ hxc, by rw [inv_pow, hx2, inv_one]⟩

theorem elemCenter_le (Q : Subgroup G) : elemCenter Q ≤ Q := fun _ hx => hx.1

theorem elemCenter_comm {Q : Subgroup G} {x y : G} (hx : x ∈ elemCenter Q)
    (hy : y ∈ elemCenter Q) : x * y = y * x :=
  (Subgroup.mem_centralizer_iff.1 hx.2.1 y hy.1).symm

theorem conj_mem_elemCenter {Q : Subgroup G} {g : G} (hg : g ∈ normalizer (Q : Set G)) {x : G}
    (hx : x ∈ elemCenter Q) : g * x * g⁻¹ ∈ elemCenter Q := by
  refine ⟨(Subgroup.mem_normalizer_iff.1 hg x).1 hx.1,
    centralizer_normalized hg hx.2.1, ?_⟩
  have : g * x * g⁻¹ = (MulAut.conj g) x := rfl
  rw [this, ← map_pow, hx.2.2, map_one]

theorem le_normalizer_elemCenter {X Q : Subgroup G} (h : X ≤ normalizer (Q : Set G)) :
    X ≤ normalizer (elemCenter Q : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => conj_mem_elemCenter (h hg) hx, fun hx => ?_⟩
  have := conj_mem_elemCenter (h (X.inv_mem hg)) hx
  simpa [mul_assoc] using this

theorem exists_involution_central [Finite G] {T N : Subgroup G} (hT : IsPGroup 2 T) (hNT : N ≤ T)
    (hn : T ≤ normalizer (N : Set G)) (hN : N ≠ ⊥) :
    ∃ x ∈ N, x ≠ 1 ∧ x ^ 2 = 1 ∧ ∀ t ∈ T, t * x = x * t := by
  have hA := CFSG.inf_center_ne_bot hT hNT hn hN
  have hAp : IsPGroup 2 ↥(N ⊓ (T ⊓ centralizer (T : Set G))) :=
    hT.to_le (inf_le_right.trans inf_le_left)
  obtain ⟨x, hxA, hx2⟩ := ABGTheoremB.exists_orderOf_eq_two hAp hA
  refine ⟨x, hxA.1, ?_, ?_, fun t ht => Subgroup.mem_centralizer_iff.1 hxA.2.2 t ht⟩
  · intro h
    rw [h, orderOf_one] at hx2
    exact absurd hx2 (by norm_num)
  · rw [← hx2]
    exact pow_orderOf_eq_one x

theorem card_two_centralized {W X : Subgroup G} (hW : Nat.card W = 2)
    (hX : X ≤ normalizer (W : Set G)) {x : G} (hx : x ∈ X) {w : G} (hw : w ∈ W) :
    x * w = w * x := by
  by_cases hw1 : w = 1
  · rw [hw1]; simp
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 hW
  have hmem : ∀ v : W, v = a ∨ v = b := fun v => by
    have : v ∈ (Set.univ : Set W) := Set.mem_univ v
    rw [← hab] at this
    simpa using this
  have hc : x * w * x⁻¹ ∈ W := (Subgroup.mem_normalizer_iff.1 (hX hx) w).1 hw
  have hc1 : x * w * x⁻¹ ≠ 1 := fun h => hw1 (by simpa using h)
  have key : (⟨x * w * x⁻¹, hc⟩ : W) = ⟨w, hw⟩ := by
    have h1 : (1 : W) ≠ ⟨w, hw⟩ := fun h => hw1 (congrArg Subtype.val h).symm
    have h2 : (1 : W) ≠ ⟨x * w * x⁻¹, hc⟩ := fun h => hc1 (congrArg Subtype.val h).symm
    rcases hmem 1 with e1 | e1 <;> rcases hmem ⟨w, hw⟩ with e2 | e2 <;>
      rcases hmem ⟨x * w * x⁻¹, hc⟩ with e3 | e3 <;> simp_all
  have := congrArg Subtype.val key
  simp only at this
  calc x * w = (x * w * x⁻¹) * x := by group
    _ = w * x := by rw [this]

section Coprime

open scoped IsMulCommutative

end Coprime

end CFSG.Quasithin.C134Res
