module

public import CFSG.RankThree.PartOne.S12.LinAlg
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.GroupTheory.Coset.Card

public section

namespace CFSG.RankThree.PartOne.N143

open scoped Pointwise

section Card

variable {A B : Type*} [Group A] [Group B]

end Card

theorem pow_apply_of_apply {G : Type*} [Group G] {A : Subgroup G} {z : MulAut A} {k : ℕ}
    (hz : ∀ a : A, z a = a ^ k) (n : ℕ) (a : A) : (z ^ n) a = a ^ (k ^ n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, hz, map_pow, ih, ← pow_mul, pow_succ]

section ElemNine

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {G : Type} [Group G] [Finite G]

theorem card_mulAut_dvd_forty_eight (E : Subgroup G) [CFSG.IsElementaryAbelian 3 E]
    (hcard : Nat.card E = 9) : Nat.card (MulAut E) ∣ 48 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨f⟩ := LinAlg.exists_coords (p := 3) E (n := 2) (by rw [hcard]; norm_num)
  have hinj := LinAlg.coordGL_injective f
  have h1 : Nat.card (MulAut E) ∣ Nat.card (GL (Fin 2) (ZMod 3)) :=
    Subgroup.card_dvd_of_injective _ hinj
  have h2 : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  rwa [h2] at h1

theorem three_subgroup_card_le (E : Subgroup G) [CFSG.IsElementaryAbelian 3 E]
    (hcard : Nat.card E = 9) (S : Subgroup (MulAut E)) (hS : IsPGroup 3 S) : Nat.card S ≤ 3 := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hS
  have hd : Nat.card S ∣ 48 :=
    (Subgroup.card_subgroup_dvd_card S).trans (card_mulAut_dvd_forty_eight E hcard)
  rw [hk] at hd ⊢
  by_contra hlt
  have : 2 ≤ k := by
    by_contra h2
    have : k ≤ 1 := by omega
    interval_cases k <;> simp_all
  have h9 : 9 ∣ 3 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le this
    exact ⟨3 ^ m, by ring⟩
  have := h9.trans hd
  omega

theorem card_le_three_mul_ker (E : Subgroup G) [CFSG.IsElementaryAbelian 3 E]
    (hcard : Nat.card E = 9) {P : Type*} [Group P] [Finite P] (hP : IsPGroup 3 P)
    (ρ : P →* MulAut E) : Nat.card P ≤ 3 * Nat.card ρ.ker := by
  have h := card_eq_range_mul_ker ρ
  have hr : IsPGroup 3 ρ.range := by
    have := hP.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
    exact this
  have h3 := three_subgroup_card_le E hcard ρ.range hr
  rw [h]
  exact Nat.mul_le_mul_right _ h3

end ElemNine


end CFSG.RankThree.PartOne.N143
