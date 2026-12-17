module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`

Lemmas about notions from `Mathlib.LinearAlgebra.Dimension.StrongRankCondition` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {K : Type} [Field K]

lemma plh_planes_ne_facts {S T : Submodule K (Fin 4 → K)}
    (hS : finrank K S = 3) (hT : finrank K T = 3) (hne : S ≠ T) :
    S ⊔ T = ⊤ ∧ finrank K ↥(S ⊓ T) = 2 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hle_inf : finrank K ↥(S ⊓ T) ≤ 3 := by
    have h := Submodule.finrank_mono (inf_le_left : S ⊓ T ≤ S)
    rwa [hS] at h
  have htop : S ⊔ T = ⊤ := by
    by_contra h
    have hlt : finrank K ↥(S ⊔ T) < 4 := by
      have h := Submodule.finrank_lt (K := K) (V := Fin 4 → K) h
      rwa [Module.finrank_fin_fun] at h
    have hfin : finrank K ↥(S ⊓ T) = 3 := by omega
    have heq : S ⊓ T = S := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hfin, hS])
    have hle : S ≤ T := by rw [← heq]; exact inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hS, hT]))
  refine ⟨htop, ?_⟩
  rw [htop, finrank_top, Module.finrank_fin_fun, hS, hT] at hsum
  omega

end

section

open Module
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem plco_finrank_sup_one {p z : Submodule K (Fin 3 → K)}
    (hp : finrank K p = 1) (hz : finrank K z = 1) (hne : z ≠ p) :
    finrank K ↥(p ⊔ z) = 2 := by
  have hdisj : p ⊓ z = ⊥ := by
    by_contra h
    have h0 : finrank K ↥(p ⊓ z) ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.mp h0)
    have hle1 : finrank K ↥(p ⊓ z) ≤ 1 := by
      have := Submodule.finrank_mono (inf_le_left : p ⊓ z ≤ p)
      rwa [hp] at this
    have h1 : finrank K ↥(p ⊓ z) = 1 := by omega
    have e1 : p ⊓ z = p := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, hp])
    have e2 : p ⊓ z = z := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, hz])
    exact hne (e2.symm.trans e1)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p z
  rw [hdisj, finrank_bot, add_zero, hp, hz] at hsum
  exact hsum

end

section

variable {E : Type} {V : Type} [Field E] [AddCommGroup V] [Module E V] [Module.Finite E V]

theorem exists_ne_zero_apply_eq_zero (hW : 2 ≤ Module.finrank E V)
    (l : Module.Dual E V) : ∃ w : V, w ≠ 0 ∧ l w = 0 := by
  have hlt : Module.finrank E E < Module.finrank E V := by
    rw [CommSemiring.finrank_self E]
    omega
  have hker : LinearMap.ker l ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨w, hwmem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨w, hw0, hwmem⟩

end

end CFSG
