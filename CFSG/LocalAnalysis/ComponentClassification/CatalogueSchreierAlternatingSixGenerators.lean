module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.ComponentClassification.CatalogueSchreierAlternating.DegreeSix

open Equiv

@[expose] def xPermutation : Perm (Fin 6) := swap 0 1 * swap 1 2

@[expose] def yPermutation : Perm (Fin 6) :=
  swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5

theorem x_even : xPermutation.sign = 1 := by decide +kernel

theorem y_even : yPermutation.sign = 1 := by decide +kernel

@[expose] def x : alternatingGroup (Fin 6) :=
  ⟨xPermutation, Perm.mem_alternatingGroup.mpr x_even⟩

@[expose] def y : alternatingGroup (Fin 6) :=
  ⟨yPermutation, Perm.mem_alternatingGroup.mpr y_even⟩

private def letter (i : Fin 4) : alternatingGroup (Fin 6) := ![x, y, x⁻¹, y⁻¹] i

private def wordValue (word : List (Fin 4)) : alternatingGroup (Fin 6) :=
  (word.map letter).prod

private def threeCycleWords : List (List (Fin 4)) :=
  [ [1, 2, 3, 2, 1],
    [3, 0, 1, 0, 3],
    [2, 3, 2, 1, 1],
    [0, 3, 0, 1, 1, 0, 3],
    [3, 3, 0, 1, 0],
    [0, 1, 1, 2, 3, 0],
    [1, 1, 0, 1, 2, 1, 0],
    [1, 2, 3, 0, 3, 2],
    [0, 1, 0, 3],
    [0, 1, 1, 0, 3, 0, 3],
    [3, 0, 1, 0],
    [1, 2, 3, 2],
    [0, 3, 2, 1, 1, 0],
    [3, 0, 1, 1, 0, 3, 0],
    [1, 0, 1, 2, 1, 0, 1],
    [2, 3, 0, 3, 2, 1],
    [1, 1, 2, 3, 2],
    [2, 3, 2, 1],
    [0, 1, 2, 1, 0, 1, 1],
    [0, 1, 0, 3, 3],
    [0],
    [1, 0, 3, 0],
    [3, 3, 2, 1, 2, 1],
    [3, 2, 1],
    [2],
    [1, 0, 3],
    [1, 1, 0, 3, 0, 3],
    [3, 2, 1, 2],
    [2, 1, 2, 3],
    [1, 2, 3],
    [1, 1, 0, 3, 3],
    [2, 3, 3, 2, 3, 0, 3],
    [3, 0, 3, 0, 1, 1],
    [1, 2, 1, 2, 3, 3],
    [0, 3, 3, 0, 1],
    [2, 1, 1, 2, 3],
    [3, 0, 1],
    [0, 3, 0, 1],
    [0, 1, 1, 0, 1, 2, 1],
    [1, 0, 3, 3, 0] ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem threeCycleWords_cover :
    ∀ permutation : Perm (Fin 6), permutation.supportFinset.card = 3 →
      ∃ word ∈ threeCycleWords, (wordValue word : Perm (Fin 6)) = permutation := by
  decide +kernel

private theorem wordValue_mem_closure (word : List (Fin 4)) :
    wordValue word ∈ Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6))) := by
  let closure := Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6)))
  have hx : x ∈ closure := Subgroup.subset_closure (by simp)
  have hy : y ∈ closure := Subgroup.subset_closure (by simp)
  have hletter : ∀ i, letter i ∈ closure := by
    intro i
    fin_cases i
    · simpa [letter] using hx
    · simpa [letter] using hy
    · simpa [letter] using closure.inv_mem hx
    · simpa [letter] using closure.inv_mem hy
  induction word with
  | nil => exact closure.one_mem
  | cons i word inductionHypothesis =>
    exact closure.mul_mem (hletter i) inductionHypothesis

theorem generating_pair :
    Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6))) = ⊤ := by
  apply top_unique
  rw [← alternatingGroup.closure_isThreeCycles_eq_top (α := Fin 6)]
  apply (Subgroup.closure_le _).mpr
  intro permutation hpermutation
  obtain ⟨word, _, hword⟩ :=
    threeCycleWords_cover permutation (Perm.IsThreeCycle.card_supportFinset hpermutation)
  have heq : wordValue word = permutation := Subtype.ext hword
  rw [← heq]
  exact wordValue_mem_closure word

theorem x_order : orderOf x = 3 := by
  have hx : x ^ 3 = 1 ∧ x ≠ 1 := by decide +kernel
  exact orderOf_eq_prime hx.1 hx.2

theorem y_order : orderOf y = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hy : y ^ 5 = 1 ∧ y ≠ 1 := by decide +kernel
  exact orderOf_eq_prime hy.1 hy.2

theorem xy_order : orderOf (x * y) = 4 := by
  have hxy : (x * y) ^ 4 = 1 ∧ (x * y) ^ 2 ≠ 1 := by decide +kernel
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hxy.2 hxy.1

theorem commutator_order : orderOf (x * y * x⁻¹ * y⁻¹) = 2 := by
  have hcommutator : (x * y * x⁻¹ * y⁻¹) ^ 2 = 1 ∧ x * y * x⁻¹ * y⁻¹ ≠ 1 := by
    decide +kernel
  exact orderOf_eq_prime hcommutator.1 hcommutator.2

theorem generating_pair_word_orders :
    (orderOf x, orderOf y, orderOf (x * y), orderOf (x * y * x⁻¹ * y⁻¹)) = (3, 5, 4, 2) := by
  rw [x_order, y_order, xy_order, commutator_order]

end CFSG.ComponentClassification.CatalogueSchreierAlternating.DegreeSix

end

namespace CFSG.RankThree.PartTwo.KFacts.KF430ONProof

public theorem cube_aut_fixed {Γ : Type*} [Group Γ] {Z : Subgroup Γ} (hZ : Nat.card Z = 3)
    {σ : MulAut Γ} (hσ3 : σ ^ 3 = 1) (hσZ : ∀ z ∈ Z, σ z ∈ Z) {z : Γ} (hz : z ∈ Z) :
    σ z = z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite Z := Nat.finite_of_card_ne_zero (by rw [hZ]; norm_num)
  by_cases hz1 : z = 1
  · rw [hz1, map_one]
  have hzo : orderOf z = 3 := by
    have h := Subgroup.orderOf_dvd_natCard Z hz
    rw [hZ] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hz1
    · exact h
  have hZz : Z = Subgroup.zpowers z :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz)
      (by rw [hZ, Nat.card_zpowers, hzo])).symm
  have hσz : σ z ∈ Subgroup.zpowers z := hZz ▸ hσZ z hz
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hσz
  have hz3 : z ^ 3 = 1 := by rw [← hzo]; exact pow_orderOf_eq_one z
  have hkmod : z ^ k = z ^ (k % 3) := by
    rw [← zpow_mod_orderOf z k, hzo, Nat.cast_ofNat]
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hσ3z : σ (σ (σ z)) = z := by
    have h := congrArg (fun τ : MulAut Γ => τ z) hσ3
    simpa [pow_succ, MulAut.mul_apply] using h
  rcases hk3 with h | h | h
  · rw [hkmod, h, zpow_zero] at hk
    exact absurd ((map_eq_one_iff σ σ.injective).mp hk.symm) hz1
  · rw [hkmod, h, zpow_one] at hk
    exact hk.symm
  · rw [hkmod, h] at hk
    exfalso
    have h2 : σ z = z * z := by rw [← hk, zpow_two]
    have h4 : σ (σ z) = z := by
      rw [h2, map_mul, h2]
      calc z * z * (z * z) = z ^ 3 * z := by rw [pow_three]; simp only [mul_assoc]
        _ = z := by rw [hz3, one_mul]
    rw [h4, h2] at hσ3z
    apply hz1
    calc z = z * z * z⁻¹ := by group
      _ = z * z⁻¹ := by rw [hσ3z]
      _ = 1 := by group

end CFSG.RankThree.PartTwo.KFacts.KF430ONProof

namespace CFSG.OddStandard.Solomon75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.OddStandard.Solomon75

namespace CFSG
open scoped commutatorElement
open scoped Pointwise
variable {G : Type} [Group G]

public theorem n172_zpowers_eq_of_mem_zpowers {b d : G} (hd3 : orderOf d = 3)
    (hb : b ∈ Subgroup.zpowers d) (hb1 : b ≠ 1) : Subgroup.zpowers b = Subgroup.zpowers d := by
  have hdiv : orderOf b ∣ orderOf d := orderOf_dvd_of_mem_zpowers hb
  rw [hd3] at hdiv
  have hb3 : orderOf b = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hb1
    · exact h
  have hfin : Finite ↥(Subgroup.zpowers d) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hd3]; norm_num)
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hb)
  exact le_of_eq (by rw [Nat.card_zpowers, Nat.card_zpowers, hb3, hd3])

end CFSG

namespace CFSG

public theorem eq_of_pow_mul_eq {p a b A B : ℕ} (hp : p.Prime) (hA : ¬ p ∣ A) (hB : ¬ p ∣ B)
    (h : p ^ a * A = p ^ b * B) : a = b ∧ A = B := by
  have key : ∀ {a b A B : ℕ}, ¬ p ∣ A → p ^ a * A = p ^ b * B → ¬ a < b := by
    intro a b A B hA h hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show p ^ (a + c + 1) * B = p ^ a * (p * (p ^ c * B)) by ring] at h
    exact hA ⟨p ^ c * B, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h⟩
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hlt (key hA h)
    · exact heq
    · exact absurd hgt (key hB h.symm)
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h⟩

end CFSG

namespace CFSG.Quasithin.H13.L32A.C

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_card_mulAut_le_six {Y : Type} [Group Y] [Finite Y] (hY : Nat.card Y = 4) :
    Nat.card (MulAut Y) ≤ 6 := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  let φ : MulAut Y → Equiv.Perm {y : Y // y ≠ 1} := fun σ =>
    { toFun := fun y => ⟨σ y, fun h => y.2 (σ.injective (h.trans (map_one σ).symm))⟩
      invFun := fun y => ⟨σ.symm y, fun h => y.2 (σ.symm.injective (h.trans
        (map_one σ.symm).symm))⟩
      left_inv := fun y => Subtype.ext (σ.symm_apply_apply y)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply y) }
  have hφ : Function.Injective φ := by
    intro σ τ h
    refine MulEquiv.ext fun y => ?_
    by_cases hy : y = 1
    · rw [hy, map_one, map_one]
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨y, hy⟩)
  have h1 := Nat.card_le_card_of_injective φ hφ
  have h3 : Nat.card {y : Y // y ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hY]
  calc Nat.card (MulAut Y) ≤ Nat.card (Equiv.Perm {y : Y // y ≠ 1}) := h1
    _ = 6 := by
      rw [Nat.card_perm, h3]
      rfl

end CFSG.Quasithin.H13.L32A.C

namespace CFSG.EvenSporadicStandard.Co3Std.CentT

public theorem factorization_2903040_two : Nat.factorization 2903040 2 = 10 := by
  have h : (2903040 : ℕ) = 2 ^ 10 * 2835 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.factorization_pow_self (p := 2) (n := 10) Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 2835), add_zero]

end CFSG.EvenSporadicStandard.Co3Std.CentT

namespace CFSG.GroupTheory
variable {G : Type*} [Group G]

public theorem relIndex_sup_zpowers_le_two {A : Subgroup G} {s : G} (hs : s * s = 1)
    (hsA : ∀ p ∈ A, s * p * s⁻¹ ∈ A) : A.relIndex (A ⊔ Subgroup.zpowers s) ≤ 2 := by
  have hsN : s ∈ Subgroup.normalizer (A : Set G) := Subgroup.mem_normalizer_iff.mpr fun p =>
    ⟨hsA p, fun h => by
      have h1 := hsA _ h
      rwa [show s * (s * p * s⁻¹) * s⁻¹ = p by
        rw [inv_eq_of_mul_eq_one_right hs]
        calc s * (s * p * s) * s = (s * s) * p * (s * s) := by simp only [mul_assoc]
          _ = p := by rw [hs, one_mul, mul_one]] at h1⟩
  have hle : A ⊔ Subgroup.zpowers s ≤ Subgroup.normalizer (A : Set G) :=
    sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hsN)
  have := (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr hle
  set s' : ↥(A ⊔ Subgroup.zpowers s) := ⟨s, Subgroup.mem_sup_right (Subgroup.mem_zpowers s)⟩
  have hsup : A.subgroupOf (A ⊔ Subgroup.zpowers s) ⊔ Subgroup.zpowers s' = ⊤ := by
    apply Subgroup.map_injective (A ⊔ Subgroup.zpowers s).subtype_injective
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.subgroupOf_map_subtype,
      inf_of_le_left le_sup_left, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rfl
  rw [Subgroup.relIndex, ← Subgroup.relIndex_top_right, ← hsup, Subgroup.relIndex_sup_left,
    ← Subgroup.inf_relIndex_right]
  have h2 : orderOf s' ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
    rw [Subgroup.coe_pow, sq]
    exact hs))
  refine Nat.le_of_dvd two_pos ((Subgroup.relIndex_dvd_card _ _).trans ?_)
  rwa [Nat.card_zpowers]

end CFSG.GroupTheory
