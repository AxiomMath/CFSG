module

public import CFSG.RankThree.PartOne.KC.CommonEigenbasis
public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Data.Finset.Card
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.KA7

open Matrix Finset

open scoped Classical

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]

@[expose] noncomputable def xL (x : Matrix.SpecialLinearGroup (Fin 7) K) : Matrix (Fin 7) (Fin 7) L :=
  (x : Matrix (Fin 7) (Fin 7) K).map (algebraMap K L)

theorem xL_mul (x y : Matrix.SpecialLinearGroup (Fin 7) K) :
    xL (L := L) (x * y) = xL (L := L) x * xL (L := L) y := by
  unfold xL
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]

theorem xL_one : xL (L := L) (1 : Matrix.SpecialLinearGroup (Fin 7) K) = 1 := by
  ext i j
  unfold xL
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem xL_injective {x : Matrix.SpecialLinearGroup (Fin 7) K} (h : xL (L := L) x = 1) :
    x = 1 := by
  apply Subtype.ext
  ext i j
  have hij := congrFun (congrFun h i) j
  unfold xL at hij
  rw [Matrix.map_apply] at hij
  simp only [Matrix.SpecialLinearGroup.coe_one]
  apply (algebraMap K L).injective
  rw [hij]
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

theorem xL_map_sigma (σ : L →ₐ[K] L) (x : Matrix.SpecialLinearGroup (Fin 7) K) :
    (xL (L := L) x).map σ = xL (L := L) x := by
  unfold xL
  rw [Matrix.map_map]
  ext i j
  simp [Matrix.map_apply, AlgHom.commutes]

theorem diag_mul_apply {M N : Matrix (Fin 7) (Fin 7) L}
    (hM : ∀ i j, i ≠ j → M i j = 0) (_hN : ∀ i j, i ≠ j → N i j = 0) (i : Fin 7) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rw [hM i k (Ne.symm hk), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem diag_mul_off {M N : Matrix (Fin 7) (Fin 7) L}
    (hM : ∀ i j, i ≠ j → M i j = 0) (hN : ∀ i j, i ≠ j → N i j = 0) :
    ∀ i j, i ≠ j → (M * N) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i = k
  · subst hik
    rw [hN i j hij, mul_zero]
  · rw [hM i k hik, zero_mul]

theorem diag_pow_apply {M : Matrix (Fin 7) (Fin 7) L}
    (hM : ∀ i j, i ≠ j → M i j = 0) (n : ℕ) :
    (∀ i j, i ≠ j → (M ^ n) i j = 0) ∧ (∀ i, (M ^ n) i i = M i i ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [pow_zero, Matrix.one_apply_ne hij]
    · rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [pow_succ]
      exact diag_mul_off ih1 hM i j hij
    · rw [pow_succ, diag_mul_apply ih1 hM, ih2, pow_succ]

@[expose] noncomputable def Dm (A : Matrix.GeneralLinearGroup (Fin 7) L) (x : Matrix.SpecialLinearGroup (Fin 7) K) :
    Matrix (Fin 7) (Fin 7) L :=
  (A : Matrix (Fin 7) (Fin 7) L) * xL (L := L) x * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) :
    Matrix (Fin 7) (Fin 7) L)

theorem Dm_mul (A : Matrix.GeneralLinearGroup (Fin 7) L) (x y : Matrix.SpecialLinearGroup (Fin 7) K) :
    Dm A (x * y) = Dm A x * Dm A y := by
  have hinv : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L) *
      (A : Matrix (Fin 7) (Fin 7) L) = 1 := Units.inv_mul A
  unfold Dm
  rw [xL_mul]
  rw [show (A : Matrix (Fin 7) (Fin 7) L) * xL (L := L) x *
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L) *
      ((A : Matrix (Fin 7) (Fin 7) L) * xL (L := L) y *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L)) =
      (A : Matrix (Fin 7) (Fin 7) L) * xL (L := L) x *
        (((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L) *
          (A : Matrix (Fin 7) (Fin 7) L)) * xL (L := L) y *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L) by
      simp only [Matrix.mul_assoc]]
  rw [hinv, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem Dm_one (A : Matrix.GeneralLinearGroup (Fin 7) L) :
    Dm A (1 : Matrix.SpecialLinearGroup (Fin 7) K) = 1 := by
  have hinv : (A : Matrix (Fin 7) (Fin 7) L) *
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L) = 1 :=
    Units.mul_inv A
  unfold Dm
  rw [xL_one, Matrix.mul_one, hinv]

theorem Dm_pow (A : Matrix.GeneralLinearGroup (Fin 7) L) (x : Matrix.SpecialLinearGroup (Fin 7) K)
    (n : ℕ) : Dm A (x ^ n) = Dm A x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Dm_one]
  | succ n ih => rw [pow_succ, pow_succ, Dm_mul, ih]

theorem diag_eigen [Finite L] {ζ : L} (hζ : IsPrimitiveRoot ζ 3) (σ : L →ₐ[K] L) (hσζ : σ ζ = ζ ^ 2)
    (hσσ : ∀ u, σ (σ u) = u) (P : Subgroup (Matrix.SpecialLinearGroup (Fin 7) K)) [Fintype P]
    (hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) (hpow : ∀ x ∈ P, x ^ 3 = 1) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 7) L,
      (∀ x : P, ∀ i j, i ≠ j → Dm A (x : Matrix.SpecialLinearGroup (Fin 7) K) i j = 0) ∧
      (∀ i (x y : P), Dm A ((x * y : P) : Matrix.SpecialLinearGroup (Fin 7) K) i i =
        Dm A (x : Matrix.SpecialLinearGroup (Fin 7) K) i i *
          Dm A (y : Matrix.SpecialLinearGroup (Fin 7) K) i i) ∧
      (∀ i (x : P), Dm A (x : Matrix.SpecialLinearGroup (Fin 7) K) i i ^ 3 = 1) ∧
      (∀ z : P, (univ.filter fun i => Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K) i i = ζ).card =
        (univ.filter fun i => Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K) i i = ζ ^ 2).card) ∧
      (∀ x : P, (∀ i, Dm A (x : Matrix.SpecialLinearGroup (Fin 7) K) i i = 1) → x = 1) := by
  let ι : Matrix.SpecialLinearGroup (Fin 7) K →* Matrix.SpecialLinearGroup (Fin 7) L :=
    Matrix.SpecialLinearGroup.map (algebraMap K L)
  have hι : ∀ x : Matrix.SpecialLinearGroup (Fin 7) K,
      (ι x : Matrix (Fin 7) (Fin 7) L) = xL (L := L) x := fun x => rfl
  let E₀ : Subgroup (Matrix.SpecialLinearGroup (Fin 7) L) := P.map ι
  have hcomm' : ∀ x ∈ E₀, ∀ y ∈ E₀, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hcomm x hx y hy]
  have hpow' : ∀ x ∈ E₀, x ^ 3 = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hpow x hx, map_one]
  obtain ⟨A, hA⟩ :=
    CFSG.RankThree.PartOne.exists_conj_diagonal_of_commuting_pow_eq_one hζ E₀ hcomm' hpow'
  have hoff : ∀ x ∈ P, ∀ i j, i ≠ j → Dm A x i j = 0 := by
    intro x hx i j hij
    exact hA (ι x) ⟨x, hx, rfl⟩ i j hij
  have hcoffx : ∀ x : P, ∀ i j, i ≠ j → Dm A (x : Matrix.SpecialLinearGroup (Fin 7) K) i j = 0 :=
    fun x i j hij => hoff x x.2 i j hij
  refine ⟨A, hcoffx, ?_, ?_, ?_, ?_⟩
  · intro i x y
    rw [Subgroup.coe_mul, Dm_mul]
    exact diag_mul_apply (hcoffx x) (hcoffx y) i
  · intro i x
    have h3 : (x : Matrix.SpecialLinearGroup (Fin 7) K) ^ 3 = 1 := hpow _ x.2
    have hdiag := (diag_pow_apply (hcoffx x) 3).2 i
    rw [← hdiag, ← Dm_pow, h3, Dm_one]
    simp
  · intro z
    have hchar : (xL (L := L) (z : Matrix.SpecialLinearGroup (Fin 7) K)).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C (Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K) i i)) := by
      have h1 : (Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K)).charpoly =
          (xL (L := L) (z : Matrix.SpecialLinearGroup (Fin 7) K)).charpoly := by
        unfold Dm
        rw [Matrix.coe_units_inv]
        exact Matrix.charpoly_units_conj A _
      rw [← h1]
      have hdg : Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K) =
          Matrix.diagonal (fun i => Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K) i i) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact hcoffx z i j hij
      rw [hdg, Matrix.charpoly_diagonal]
      simp only [Matrix.diagonal_apply_eq]
    exact KA6L.count_symm (D := fun i => Dm A (z : Matrix.SpecialLinearGroup (Fin 7) K) i i)
      (M := xL (L := L) (z : Matrix.SpecialLinearGroup (Fin 7) K))
      σ hσζ hσσ hζ.pow_eq_one hchar (xL_map_sigma σ _)
  · intro x hx
    apply Subtype.ext
    show (x : Matrix.SpecialLinearGroup (Fin 7) K) = 1
    apply xL_injective (L := L)
    have hDm : Dm A (x : Matrix.SpecialLinearGroup (Fin 7) K) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq]
        exact hx i
      · rw [Matrix.one_apply_ne hij]
        exact hcoffx x i j hij
    unfold Dm at hDm
    calc xL (L := L) (x : Matrix.SpecialLinearGroup (Fin 7) K)
        = ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L) *
            ((A : Matrix (Fin 7) (Fin 7) L) * xL (L := L) (x : Matrix.SpecialLinearGroup (Fin 7) K) *
              ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 7) L) : Matrix (Fin 7) (Fin 7) L)) *
            (A : Matrix (Fin 7) (Fin 7) L) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDm, Matrix.mul_one, Units.inv_mul]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.KA7

end
