module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Mathlib.Algebra.Order.Ring.Star

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Isomorphisms`

Lemmas about notions from `Mathlib.LinearAlgebra.Isomorphisms` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_ringEquiv_pow_eq_one_of_frobenius {K : Type} [Field K] {q m : ℕ}
    (hK : Nat.card K = q ^ m) (hq : 0 < q) (σ : K →+* K) (hσ : ∀ c, σ c = c ^ q) :
    ∃ σ' : K ≃+* K, σ'.toRingHom = σ ∧ σ' ^ m = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hq m).ne')
  have : Fintype K := Fintype.ofFinite K
  set σ' : K ≃+* K :=
    RingEquiv.ofBijective σ ⟨σ.injective, Finite.surjective_of_injective σ.injective⟩
  have hσ' : ∀ c, σ' c = σ c := fun _ => rfl
  have hpow : ∀ n : ℕ, ∀ c, (σ' ^ n) c = c ^ (q ^ n) := by
    intro n
    induction n with
    | zero => intro c; rw [pow_zero, pow_zero, pow_one, RingAut.one_apply]
    | succ n ih =>
      intro c
      rw [pow_succ σ' n, RingAut.mul_apply, ih, hσ', hσ, ← pow_mul, ← pow_succ']
  refine ⟨σ', RingHom.ext hσ', RingEquiv.ext fun c => ?_⟩
  rw [hpow, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card, RingAut.one_apply]

theorem ringEquiv_eq_one_of_pow_three {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4)
    (φ : K ≃+* K) (h3 : φ ^ 3 = 1) : φ = 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK]
  have h3' : ∀ x, φ (φ (φ x)) = x := fun x => by
    have := congrArg (fun ψ : K ≃+* K => ψ x) h3
    simpa [pow_succ] using this
  ext x
  show φ x = x
  by_contra hx
  have h0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have h1 : x ≠ 1 := fun h => hx (by rw [h, map_one])
  have hy0 : φ x ≠ 0 := fun h => h0 (φ.injective (by rw [h, map_zero]))
  have hy1 : φ x ≠ 1 := fun h => h1 (φ.injective (by rw [h, map_one]))
  have hz0 : φ (φ x) ≠ 0 := fun h => hy0 (φ.injective (by rw [h, map_zero]))
  have hz1 : φ (φ x) ≠ 1 := fun h => hy1 (φ.injective (by rw [h, map_one]))
  have hcard : ({0, 1, x, φ x} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hx)]
    · simp [h1.symm, hy1.symm]
    · simp [zero_ne_one, h0.symm, hy0.symm]
  have huniv : ({0, 1, x, φ x} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (hcard.trans hc.symm)
  have hmem : φ (φ x) ∈ ({0, 1, x, φ x} : Finset K) := huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact hz0 h
  · exact hz1 h
  · apply hx
    have := h3' x
    rw [h] at this
    exact this
  · exact hx (φ.injective h)

theorem ringEquiv_sq_eq_one {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4)
    (φ : K ≃+* K) : φ ^ 2 = 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK]
  ext x
  show φ (φ x) = x
  by_cases hx : φ x = x
  · rw [hx, hx]
  have h0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have h1 : x ≠ 1 := fun h => hx (by rw [h, map_one])
  have hy0 : φ x ≠ 0 := fun h => h0 (φ.injective (by rw [h, map_zero]))
  have hy1 : φ x ≠ 1 := fun h => h1 (φ.injective (by rw [h, map_one]))
  have hz0 : φ (φ x) ≠ 0 := fun h => hy0 (φ.injective (by rw [h, map_zero]))
  have hz1 : φ (φ x) ≠ 1 := fun h => hy1 (φ.injective (by rw [h, map_one]))
  have hcard : ({0, 1, x, φ x} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hx)]
    · simp [h1.symm, hy1.symm]
    · simp [zero_ne_one, h0.symm, hy0.symm]
  have huniv : ({0, 1, x, φ x} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (hcard.trans hc.symm)
  have hmem : φ (φ x) ∈ ({0, 1, x, φ x} : Finset K) := huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact absurd h hz0
  · exact absurd h hz1
  · exact h
  · exact absurd (φ.injective h) hx

theorem triD4_sigma_cube {K : Type} [Field K] [Finite K] {Q : ℕ} (hK : Nat.card K = Q ^ 3)
    {σ : K ≃+* K} (hσ : ∀ c, σ c = c ^ Q) : σ ^ 3 = 1 := by
  have : Fintype K := Fintype.ofFinite K
  refine RingEquiv.ext fun c => ?_
  change σ (σ (σ c)) = c
  have h1 : Q * (Q * Q) = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, hK]
    ring
  rw [hσ, hσ, hσ, ← pow_mul, ← pow_mul, h1, FiniteField.pow_card]

section

open Matrix Subgroup
variable {K : Type} [Field K]

theorem ringEquiv_eq_one [Finite K] (h3 : Nat.card K = 3) (τ : K ≃+* K) :
    τ = 1 := by
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card (ZMod 3) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, h3]
  set e := FiniteField.ringEquivOfCardEq hc
  have h1 : τ.toRingHom.comp e.symm.toRingHom = e.symm.toRingHom := RingHom.ext_zmod _ _
  refine RingEquiv.ext fun x => ?_
  have := congrArg (fun φ : ZMod 3 →+* K => φ (e x)) h1
  simpa using this

end

section

theorem fieldAut_invol_eq_pow {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    (hσ2 : σ * σ = 1) (hσ1 : σ ≠ 1) :
    ∃ q : ℕ, q * q = Nat.card K ∧ ∀ x : K, σ x = x ^ q := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  have hpF : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp0⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : Fintype (ZMod p) := Fintype.ofFinite _
  have hcard : p ^ Module.finrank (ZMod p) K = Nat.card K :=
    FiniteField.pow_finrank_eq_natCard p K
  have hcomm : ∀ x : ZMod p, σ (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x := by
    intro x
    have h : σ.toRingHom.comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K :=
      RingHom.ext_zmod _ _
    exact DFunLike.congr_fun h x
  obtain ⟨τ, hτdef⟩ : ∃ τ : K ≃ₐ[ZMod p] K, ∀ x, τ x = σ x :=
    ⟨AlgEquiv.ofCommutes (e := σ) hcomm, fun x => rfl⟩
  have hτ2 : τ * τ = 1 := by
    ext x
    have h := congrArg (fun g : K ≃+* K => g x) hσ2
    rw [AlgEquiv.mul_apply, hτdef, hτdef]
    exact h
  have hτ1 : τ ≠ 1 := by
    intro h
    apply hσ1
    ext x
    have h' := congrArg (fun g : K ≃ₐ[ZMod p] K => g x) h
    rw [← hτdef]
    exact h'
  obtain ⟨φ, hφdef⟩ : ∃ φ : K ≃ₐ[ZMod p] K,
      φ = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K := ⟨_, rfl⟩
  have hord : orderOf φ = Module.finrank (ZMod p) K := by
    rw [hφdef]
    exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) K
  obtain ⟨a, ha⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).2 τ
  obtain ⟨j, hjτ⟩ : ∃ j : ℕ, φ ^ j = τ := ⟨a.1, by rw [hφdef]; exact ha⟩
  have h1 : φ ^ (j * 2) = 1 := by
    rw [pow_mul, hjτ, sq, hτ2]
  have h2 : ¬ orderOf φ ∣ j := by
    intro hd
    apply hτ1
    rw [← hjτ, orderOf_dvd_iff_pow_eq_one.mp hd]
  have h3 : orderOf φ ∣ j * 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
  rw [hord] at h2 h3
  obtain ⟨k, hk⟩ : 2 ∣ Module.finrank (ZMod p) K := by
    by_contra hodd
    have hc : Nat.Coprime (Module.finrank (ZMod p) K) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
    exact h2 (hc.dvd_of_dvd_mul_right h3)
  have h5 : k ∣ j := by
    have h3' : 2 * k ∣ 2 * j := by
      rw [← hk, mul_comm 2 j]
      exact h3
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3'
  obtain ⟨t, rfl⟩ := h5
  have ht : Odd t := by
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ht
    · exfalso
      apply h2
      refine ⟨s, ?_⟩
      rw [hk, hs]
      ring
    · exact ht
  obtain ⟨s, rfl⟩ := ht
  have hφf : φ ^ Module.finrank (ZMod p) K = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one φ
  have hτk : τ = φ ^ k := by
    rw [← hjτ]
    have hexp : k * (2 * s + 1) = k + Module.finrank (ZMod p) K * s := by
      rw [hk]
      ring
    rw [hexp, pow_add, pow_mul, hφf, one_pow, mul_one]
  have hiter : ∀ (n : ℕ) (x : K), (φ ^ n) x = x ^ (p ^ n) := by
    intro n x
    rw [hφdef, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  refine ⟨p ^ k, ?_, fun x => ?_⟩
  · rw [← hcard, hk, two_mul, pow_add]
  · have h : τ x = (φ ^ k) x := by rw [hτk]
    rw [← hτdef, h, hiter]

section

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

theorem natCard_map_equiv (e : M ≃ₗ[k] M) (S : Submodule k M) :
    Nat.card ↥(S.map (e : M →ₗ[k] M)) = Nat.card ↥S :=
  (Nat.card_congr (Submodule.equivMapOfInjective (e : M →ₗ[k] M) e.injective S).toEquiv).symm

end

end

end CFSG
