module

public import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294ODUnitaryTorus
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3

namespace CrossUni

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open CFSG.LocalAnalysis.RankFourTheoremC.TorusU

section Spectral

variable {K : Type} [Field K] {σ : K ≃+* K} {n p : ℕ}

@[expose] def spec (ζ : K) (S : (Fin n → K) →ₗ[K] (Fin n → K)) (p i : ℕ) (w : Fin n → K) :
    Fin n → K :=
  (p : K)⁻¹ • ∑ j ∈ Finset.range p, ζ⁻¹ ^ (i * j) • (S ^ j) w

variable {ζ : K} {S : (Fin n → K) →ₗ[K] (Fin n → K)}

theorem S_spec (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hSp : S ^ p = 1) (i : ℕ)
    (w : Fin n → K) : S (spec ζ S p i w) = ζ ^ i • spec ζ S p i w := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  set T : ℕ → Fin n → K := fun m => ζ⁻¹ ^ (i * m) • (S ^ m) w with hT
  have h1 : ∀ j, ζ⁻¹ ^ (i * j) • S ((S ^ j) w) = ζ ^ i • T (j + 1) := by
    intro j
    have e1 : S ((S ^ j) w) = (S ^ (j + 1)) w := by rw [pow_succ', mul_apply_eq_comp]
    have e2 : ζ ^ i * ζ⁻¹ ^ (i * (j + 1)) = ζ⁻¹ ^ (i * j) := by
      have h0 : ζ ^ i * ζ⁻¹ ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
      calc ζ ^ i * ζ⁻¹ ^ (i * (j + 1)) = (ζ ^ i * ζ⁻¹ ^ i) * ζ⁻¹ ^ (i * j) := by
            rw [mul_add, mul_one, pow_add]; ring
        _ = ζ⁻¹ ^ (i * j) := by rw [h0, one_mul]
    simp only [hT, e1, smul_smul, e2]
  have hTp : T p = T 0 := by
    have h2 : ζ⁻¹ ^ (i * p) = 1 := by
      rw [pow_mul', inv_pow, hζ.pow_eq_one, inv_one, one_pow]
    show ζ⁻¹ ^ (i * p) • (S ^ p) w = ζ⁻¹ ^ (i * 0) • (S ^ 0) w
    rw [h2, hSp]
    simp
  have hsum : ∑ j ∈ Finset.range p, T (j + 1) = ∑ j ∈ Finset.range p, T j := by
    have h2 := Finset.sum_range_succ' T p
    rw [Finset.sum_range_succ, hTp] at h2
    exact (add_right_cancel h2).symm
  have h3 : ∑ j ∈ Finset.range p, S (ζ⁻¹ ^ (i * j) • (S ^ j) w) =
      ζ ^ i • ∑ j ∈ Finset.range p, T j := by
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h1]
  unfold spec
  rw [map_smul, map_sum, h3, smul_comm]

theorem sum_spec (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hp0 : (p : K) ≠ 0)
    (w : Fin n → K) : ∑ i ∈ Finset.range p, spec ζ S p i w = w := by
  have hgeom : ∀ j ∈ Finset.range p,
      ∑ i ∈ Finset.range p, ζ⁻¹ ^ (i * j) = if j = 0 then (p : K) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp_rw [pow_mul']
    split_ifs with h0
    · subst h0
      simp
    · have hx : ζ⁻¹ ^ j ≠ 1 := by
        intro h1
        rw [inv_pow, inv_eq_one] at h1
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hζ.dvd_of_pow_eq_one j h1)
        omega
      have hxp : (ζ⁻¹ ^ j) ^ p = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
      have h2 := geom_sum_mul (ζ⁻¹ ^ j) p
      rw [hxp, sub_self] at h2
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hx)
  calc ∑ i ∈ Finset.range p, spec ζ S p i w
      = (p : K)⁻¹ • ∑ j ∈ Finset.range p, (∑ i ∈ Finset.range p, ζ⁻¹ ^ (i * j)) • (S ^ j) w := by
        unfold spec
        rw [← Finset.smul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_smul]
    _ = w := by
        rw [Finset.sum_congr rfl fun j hj => by rw [hgeom j hj], Finset.sum_eq_single 0]
        · simp [smul_smul, inv_mul_cancel₀ hp0]
        · intro j _ hj0
          simp [hj0]
        · intro h
          exact absurd (Finset.mem_range.mpr hp) h

theorem spec_mem {W : Submodule K (Fin n → K)} (hW : ∀ x ∈ W, S x ∈ W) {w : Fin n → K}
    (hw : w ∈ W) (i : ℕ) : spec ζ S p i w ∈ W := by
  have hpow : ∀ j, (S ^ j) w ∈ W := by
    intro j
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hW _ ih
  exact W.smul_mem _ (W.sum_mem fun j _ => W.smul_mem _ (hpow j))

theorem herm_eq_zero_of_eigen' (hS : ∀ x y, herm σ (S x) (S y) = herm σ x y)
    {x y : Fin n → K} {a b : K} (hx : S x = a • x) (hy : S y = b • y) (hab : σ a * b ≠ 1) :
    herm σ x y = 0 := by
  have h1 := hS x y
  rw [hx, hy, herm_smul_left, herm_smul_right, ← mul_assoc] at h1
  have h2 : (σ a * b - 1) * herm σ x y = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

end Spectral

section Field

theorem pow_prime_eq_one_zmod {p : ℕ} [NeZero p] (a : Multiplicative (ZMod p)) : a ^ p = 1 := by
  rw [← toAdd_eq_zero, toAdd_pow]
  simp

theorem exists_prime_pow_of_card_sq {K : Type} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) : ∃ r f : ℕ, r.Prime ∧ CharP K r ∧ q = r ^ f := by
  obtain ⟨r, m, hr, hchar, -, hKr⟩ := exists_charP_card K
  obtain ⟨f, -, hqf⟩ : ∃ f ≤ m, q = r ^ f := by
    refine (Nat.dvd_prime_pow hr).1 ?_
    rw [← hKr, hK]
    exact dvd_pow_self q two_ne_zero
  exact ⟨r, f, hr, hchar, hqf⟩

theorem exists_isPrimitiveRoot_three {K : Type} [Field K] [Finite K] (h : 3 ∣ Nat.card Kˣ) :
    ∃ ζ : K, IsPrimitiveRoot ζ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ζu, hζu⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 h
  exact ⟨(ζu : K), IsPrimitiveRoot.coe_units_iff.mpr (hζu ▸ IsPrimitiveRoot.orderOf ζu)⟩

end Field

end CrossUni

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3
