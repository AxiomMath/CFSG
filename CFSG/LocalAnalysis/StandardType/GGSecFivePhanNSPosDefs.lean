module

import Lean
public import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSADefs

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.Blueprint CFSG.LieType.Universal CFSG.ClassicalInvolution.Phan
  CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits Matrix

open scoped MatrixGroups

section Vocab

variable {K : Type} [Field K] [Finite K] {G : Type} [Group G]

@[expose] def ggIsUnitaryMat {p f : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} (g : GL (Fin n) K) : Prop :=
  conjTr (unitaryInvolution K p f) (g : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1

@[expose] def ggIsDiagMat {n : ℕ} (g : GL (Fin n) K) : Prop :=
  ∃ d : Fin n → K, (g : Matrix (Fin n) (Fin n) K) = Matrix.diagonal d

@[expose] def GGInducesUnitary {p f : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} (ψ : Su K p f n →* G) (b : G)
    (g : GL (Fin n) K) : Prop :=
  ggIsUnitaryMat (p := p) (f := f) g ∧ ∀ x : Su K p f n, ∃ y : Su K p f n,
    ((y : GL (Fin n) K)) = g * (x : GL (Fin n) K) * g⁻¹ ∧ b * ψ x * b⁻¹ = ψ y

@[expose] def GGActsUnitarily {p f : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} (ψ : Su K p f n →* G) (Bs : Subgroup G) : Prop :=
  ∀ b ∈ Bs, ∃ g : GL (Fin n) K, GGInducesUnitary (p := p) (f := f) ψ b g

@[expose] def GGActsDiagonally {p f : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} (ψ : Su K p f n →* G) (Bs : Subgroup G) : Prop :=
  ∀ b ∈ Bs, ∃ g : GL (Fin n) K, ggIsDiagMat g ∧ GGInducesUnitary (p := p) (f := f) ψ b g

omit [Finite K] in
theorem ggNSPos_det_permMatrix [CharP K 2] {n : ℕ} (σ : Equiv.Perm (Fin n)) : (σ.permMatrix K).det = 1 := by
  rw [Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simp
  · simp [CharTwo.neg_eq]

theorem ggNSPos_conjTr_permMatrix_mul [CharP K 2] {f n : ℕ} (σ : Equiv.Perm (Fin n)) :
    conjTr (unitaryInvolution K 2 f) (σ.permMatrix K) * σ.permMatrix K = 1 := by
  have h : (σ.permMatrix K).map (unitaryInvolution K 2 f) = σ.permMatrix K := by
    ext i j
    rw [Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  rw [conjTr, h, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

@[expose] noncomputable def ggPermSU [CharP K 2] {f n : ℕ} (σ : Equiv.Perm (Fin n)) : Su K 2 f n :=
  ⟨Matrix.SpecialLinearGroup.toGL ⟨σ.permMatrix K, ggNSPos_det_permMatrix σ⟩,
    ⟨ggNSPos_det_permMatrix σ, ggNSPos_conjTr_permMatrix_mul σ⟩⟩

end Vocab

section LocalHyp

variable {G : Type} [Group G] [Finite G]

structure GGNSLocalHyp (p : ℕ) (B Bs : Subgroup G) (K : Type) [Field K] [Finite K] [CharP K 2] (f n : ℕ)
    (ψ : Su K 2 f n →* G) : Prop where
  prime : p.Prime
  odd : p ≠ 2
  card : Nat.card K = (2 ^ f) ^ 2
  dvd : p ∣ 2 ^ f + 1
  four_le : 4 ≤ n
  ker : ψ.ker ≤ Subgroup.center (Su K 2 f n)
  bstar : GGBstar p B Bs
  rank : p ^ 4 ≤ Nat.card B
  bmax : n ≤ 6 ∨ LargeEvenIsBmax p B
  cent : Nat.card ↥(B ⊓ Subgroup.centralizer (ψ.range : Set G)) = p
  noTr : GGNoTransvection p Bs
  acts : GGActsUnitarily (p := 2) (f := f) ψ Bs

end LocalHyp

end CFSG.StandardType

end

namespace CFSG.StandardType
open CFSG.LieType.BorelTits
open Matrix
open scoped MatrixGroups

public theorem ggNSPosPA_ggIsUnitaryMat_inv {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ}
    {A : GL (Fin n) K} (hA : ggIsUnitaryMat (p := 2) (f := f) A) :
    ggIsUnitaryMat (p := 2) (f := f) A⁻¹ :=
  InnerDiagSU.IsIdUnitary.inv (show InnerDiagSU.IsIdUnitary (unitaryInvolution K 2 f) A from hA)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open Matrix
open scoped MatrixGroups

public theorem ggNSPosPE_isUnitaryMat_mul {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ}
    {g₁ g₂ : GL (Fin n) K}
    (h₁ : ggIsUnitaryMat (p := 2) (f := f) g₁) (h₂ : ggIsUnitaryMat (p := 2) (f := f) g₂) :
    ggIsUnitaryMat (p := 2) (f := f) (g₁ * g₂) := by
  unfold ggIsUnitaryMat at h₁ h₂ ⊢
  rw [Units.val_mul, conjTr_mul]
  calc conjTr (unitaryInvolution K 2 f) (g₂ : Matrix (Fin n) (Fin n) K) *
        conjTr (unitaryInvolution K 2 f) (g₁ : Matrix (Fin n) (Fin n) K) *
        ((g₁ : Matrix (Fin n) (Fin n) K) * (g₂ : Matrix (Fin n) (Fin n) K))
      = conjTr (unitaryInvolution K 2 f) (g₂ : Matrix (Fin n) (Fin n) K) *
        (conjTr (unitaryInvolution K 2 f) (g₁ : Matrix (Fin n) (Fin n) K) *
          (g₁ : Matrix (Fin n) (Fin n) K)) * (g₂ : Matrix (Fin n) (Fin n) K) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₁, Matrix.mul_one, h₂]

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups

public theorem ggNSPosPE3_ufd {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G}
    {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ} {ψ : Su K 2 f n →* G}
    (h : GGNSLocalHyp p B Bs K f n ψ) : UnitaryFieldData 2 f K where
  prime := Nat.prime_two
  one_le := by
    by_contra hf
    have hf0 : f = 0 := by omega
    subst hf0
    have hdiv : p ∣ 2 := by simpa using h.dvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    have hge : 2 ≤ p := h.prime.two_le
    exact h.odd (by omega)
  card := by
    rw [h.card, ← pow_mul]
    congr 1
    ring

end CFSG.StandardType

namespace CFSG.StandardType.QTwo
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem p9uUCor_unitary_mul {n : ℕ} {A B : GL (Fin n) K}
    (hA : ggIsUnitaryMat (p := 2) (f := 1) A) (hB : ggIsUnitaryMat (p := 2) (f := 1) B) :
    ggIsUnitaryMat (p := 2) (f := 1) (A * B) := by
  unfold ggIsUnitaryMat at hA hB ⊢
  rw [Units.val_mul, conjTr_mul]
  calc conjTr (unitaryInvolution K 2 1) (B : Matrix (Fin n) (Fin n) K) *
        conjTr (unitaryInvolution K 2 1) (A : Matrix (Fin n) (Fin n) K) *
        ((A : Matrix (Fin n) (Fin n) K) * (B : Matrix (Fin n) (Fin n) K))
      = conjTr (unitaryInvolution K 2 1) (B : Matrix (Fin n) (Fin n) K) *
          (conjTr (unitaryInvolution K 2 1) (A : Matrix (Fin n) (Fin n) K) *
            (A : Matrix (Fin n) (Fin n) K)) *
          (B : Matrix (Fin n) (Fin n) K) := by noncomm_ring
    _ = 1 := by rw [hA, Matrix.mul_one, hB]

end CFSG.StandardType.QTwo

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open Matrix
open scoped MatrixGroups

public theorem ggNSPosPA_exists_zeta {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G}
    {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ} {ψ : Su K 2 f n →* G}
    (h : GGNSLocalHyp p B Bs K f n ψ) :
    ∃ ζ : Kˣ, orderOf ζ = p ∧ ζ ^ (2 ^ f + 1) = 1 := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hpK : p ∣ Nat.card Kˣ := by
    rw [Nat.card_units, h.card]
    have e : (2 ^ f) ^ 2 - 1 = (2 ^ f + 1) * (2 ^ f - 1) := by
      have := Nat.sq_sub_sq (2 ^ f) 1
      rwa [one_pow] at this
    rw [e]
    exact Dvd.dvd.mul_right h.dvd _
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' p hpK
  refine ⟨ζ, hζ, ?_⟩
  obtain ⟨k, hk⟩ := h.dvd
  rw [hk, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open Matrix
open scoped MatrixGroups

public theorem ggNSPosPE_induces_mul {G : Type} [Group G] {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ} {ψ : Su K 2 f n →* G} {b₁ b₂ : G} {g₁ g₂ : GL (Fin n) K}
    (h₁ : GGInducesUnitary (p := 2) (f := f) ψ b₁ g₁)
    (h₂ : GGInducesUnitary (p := 2) (f := f) ψ b₂ g₂) :
    GGInducesUnitary (p := 2) (f := f) ψ (b₁ * b₂) (g₁ * g₂) := by
  obtain ⟨hu₁, ha₁⟩ := h₁
  obtain ⟨hu₂, ha₂⟩ := h₂
  refine ⟨ggNSPosPE_isUnitaryMat_mul hu₁ hu₂, ?_⟩
  intro x
  obtain ⟨y₂, hy₂eq, hy₂act⟩ := ha₂ x
  obtain ⟨y₁, hy₁eq, hy₁act⟩ := ha₁ y₂
  refine ⟨y₁, ?_, ?_⟩
  · rw [hy₁eq, hy₂eq]
    group
  · calc b₁ * b₂ * ψ x * (b₁ * b₂)⁻¹
        = b₁ * (b₂ * ψ x * b₂⁻¹) * b₁⁻¹ := by group
      _ = b₁ * ψ y₂ * b₁⁻¹ := by rw [hy₂act]
      _ = ψ y₁ := hy₁act

end CFSG.StandardType

namespace CFSG.StandardType.QTwo
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem p9uUCor_unitary_pow {n : ℕ} {g : GL (Fin n) K}
    (hg : ggIsUnitaryMat (p := 2) (f := 1) g) (m : ℕ) :
    ggIsUnitaryMat (p := 2) (f := 1) (g ^ m) := by
  induction m with
  | zero => simp [ggIsUnitaryMat, conjTr_one]
  | succ m ih => rw [pow_succ]; exact p9uUCor_unitary_mul ih hg

end CFSG.StandardType.QTwo

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open Matrix
open scoped MatrixGroups

public theorem ggNSPosPF_ggIsUnitaryMat_pow {K : Type} [Field K] [Finite K] [CharP K 2]
    {f n : ℕ} {g : GL (Fin n) K} (hg : ggIsUnitaryMat (p := 2) (f := f) g) (k : ℕ) :
    ggIsUnitaryMat (p := 2) (f := f) (g ^ k) := by
  induction k with
  | zero =>
      unfold ggIsUnitaryMat
      rw [pow_zero, Units.val_one, conjTr_one, Matrix.one_mul]
  | succ k ih => rw [pow_succ]; exact ggNSPosPE_isUnitaryMat_mul ih hg

end CFSG.StandardType
