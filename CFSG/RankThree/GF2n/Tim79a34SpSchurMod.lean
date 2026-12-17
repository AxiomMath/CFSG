module

public import CFSG.RankThree.GF2n.Tim79a34SpRad
import CFSG.Mathlib.Algebra.Module.Basic

public section

namespace CFSG.RankThree.GF2n.Tim79a

open scoped Matrix
open CFSG CFSG.Open CFSG.Timmesfeld.ARS CFSG.Timmesfeld.ARS.CaseM
  CFSG.Timmesfeld.Transvection CFSG.Timmesfeld.Transvection.ModelRank
  CFSG.LieType.Universal.Symplectic

section SchurLevi

variable {n : ℕ} {F : Type} [Field F]

private theorem schurm_map_smul_mod {a : Fin n ⊕ Fin n → F}
    {T : (Fin n ⊕ Fin n → F) → (Fin n ⊕ Fin n → F)}
    (hadd : ∀ x y, spForm a x = 0 → spForm a y = 0 →
      ∃ l : F, T (x + y) = T x + T y + l • a)
    (hcomm : ∀ (c y : Fin n ⊕ Fin n → F) (μ : F), spForm a c = 0 → (∀ l : F, c ≠ l • a) →
      spForm a y = 0 →
      ∃ l : F, T (y + (μ * spForm c y) • c) = T y + (μ * spForm c (T y)) • c + l • a)
    {c y : Fin n ⊕ Fin n → F} (hc : spForm a c = 0) (hca : ∀ l : F, c ≠ l • a)
    (hy : spForm a y = 0) (μ : F) :
    ∃ l : F, T ((μ * spForm c y) • c) = (μ * spForm c (T y)) • c + l • a := by
  obtain ⟨l, hl⟩ := hcomm c y μ hc hca hy
  have hz : spForm a ((μ * spForm c y) • c) = 0 := by
    rw [spForm_smul_right', hc, mul_zero]
  obtain ⟨l', hl'⟩ := hadd y _ hy hz
  have h := hl'.symm.trans hl
  exact ⟨l - l', by linear_combination (norm := module) h⟩

private theorem schurm_exists_scalar {a : Fin n ⊕ Fin n → F}
    {T : (Fin n ⊕ Fin n → F) → (Fin n ⊕ Fin n → F)} (ha : a ≠ 0)
    (hadd : ∀ x y, spForm a x = 0 → spForm a y = 0 →
      ∃ l : F, T (x + y) = T x + T y + l • a)
    (hcomm : ∀ (c y : Fin n ⊕ Fin n → F) (μ : F), spForm a c = 0 → (∀ l : F, c ≠ l • a) →
      spForm a y = 0 →
      ∃ l : F, T (y + (μ * spForm c y) • c) = T y + (μ * spForm c (T y)) • c + l • a)
    {c : Fin n ⊕ Fin n → F} (hc : spForm a c = 0) (hca : ∀ l : F, c ≠ l • a) :
    ∃ κ : F, (∃ l : F, T c = κ • c + l • a) ∧
      ∀ y, spForm a y = 0 → spForm c (T y) = κ * spForm c y := by
  obtain ⟨y₀, hy₀, hcy₀⟩ := exists_dual ha hc hca
  refine ⟨spForm c (T y₀), ?_, fun y hy => ?_⟩
  · obtain ⟨l, hl⟩ := schurm_map_smul_mod hadd hcomm hc hca hy₀ 1
    simp only [hcy₀, one_mul, one_smul] at hl
    exact ⟨l, hl⟩
  · obtain ⟨l₁, h₁⟩ := schurm_map_smul_mod hadd hcomm hc hca hy 1
    obtain ⟨l₂, h₂⟩ := schurm_map_smul_mod hadd hcomm hc hca hy₀ (spForm c y)
    simp only [hcy₀, mul_one, one_mul] at h₁ h₂
    exact (schur_eq_of_smul_add hca (h₁.symm.trans h₂)).trans (mul_comm _ _)

end SchurLevi

theorem sp_perp_schur_mod {n : ℕ} (hn : 2 ≤ n) {F : Type} [Field F] [CharP F 2]
    {a : Fin n ⊕ Fin n → F} (ha : a ≠ 0)
    (T : (Fin n ⊕ Fin n → F) → (Fin n ⊕ Fin n → F))
    (hadd : ∀ x y, spForm a x = 0 → spForm a y = 0 →
      ∃ l : F, T (x + y) = T x + T y + l • a)
    (hperp : ∀ x, spForm a x = 0 → spForm a (T x) = 0)
    (hcomm : ∀ (c y : Fin n ⊕ Fin n → F) (μ : F), spForm a c = 0 → (∀ l : F, c ≠ l • a) →
      spForm a y = 0 →
      ∃ l : F, T (y + (μ * spForm c y) • c) = T y + (μ * spForm c (T y)) • c + l • a) :
    ∃ κ : F, ∀ x, spForm a x = 0 → ∃ l : F, T x = κ • x + l • a := by
  have h1 : ∀ c : Fin n ⊕ Fin n → F, spForm a c = 0 → (∀ l : F, c ≠ l • a) →
      ∃ κ : F, (∃ l : F, T c = κ • c + l • a) ∧
        ∀ y, spForm a y = 0 → spForm c (T y) = κ * spForm c y :=
    fun c hc hca => schurm_exists_scalar ha hadd hcomm hc hca
  choose! κ hκ using h1
  obtain ⟨w, hw, hwa⟩ := schur_exists_outside hn ha
  have hconst : ∀ c : Fin n ⊕ Fin n → F, spForm a c = 0 → (∀ l : F, c ≠ l • a) →
      κ c = κ w := by
    intro c hc hca
    obtain ⟨d, hd, hcd, hwd⟩ := schur_exists_common ha hc hca hw hwa
    exact (schur_scalar_eq hκ hc hca hd hcd).trans (schur_scalar_eq hκ hw hwa hd hwd).symm
  refine ⟨κ w, fun x hx => ?_⟩
  have hau : spForm a (T x - κ w • x) = 0 := by
    rw [spForm_sub_right, spForm_smul_right', hx, hperp x hx, mul_zero, sub_zero]
  have hline : ∃ l : F, T x - κ w • x = l • a := by
    by_contra hne
    obtain ⟨y, hy, huy⟩ := exists_dual ha hau fun l hl => hne ⟨l, hl⟩
    by_cases hya : ∃ l : F, y = l • a
    · obtain ⟨l, rfl⟩ := hya
      rw [spForm_smul_right', spForm_eq_zero_comm hau, mul_zero] at huy
      exact zero_ne_one huy
    · have hya' : ∀ l : F, y ≠ l • a := fun l hl => hya ⟨l, hl⟩
      have h2 := (hκ y hy hya').2 x hx
      rw [hconst y hy hya'] at h2
      have h3 : spForm (T x) y = κ w * spForm x y := by
        rw [schur_spForm_symm (T x) y, h2, schur_spForm_symm y x]
      have h4 : spForm (T x - κ w • x) y = 0 := by
        rw [spForm_sub_left, spForm_smul_left', h3, sub_self]
      exact zero_ne_one (h4.symm.trans huy)
  obtain ⟨l, hl⟩ := hline
  exact ⟨l, by linear_combination (norm := module) hl⟩

end CFSG.RankThree.GF2n.Tim79a
