module

public import Mathlib.FieldTheory.Finite.GaloisField

public section

namespace CFSG.HardMathSupport.Lang.AnisoE6

theorem nonempty_ringHom_of_card_sq {ℓ f : ℕ} [Fact ℓ.Prime] {k K : Type} [Field k] [Field K]
    [Finite k] [Finite K] [CharP k ℓ] [CharP K ℓ] (hk : Nat.card k = ℓ ^ f)
    (hK : Nat.card K = (ℓ ^ f) ^ 2) : Nonempty (k →+* K) := by
  let : Algebra (ZMod ℓ) k := ZMod.algebra k ℓ
  let : Algebra (ZMod ℓ) K := ZMod.algebra K ℓ
  have h1 := FiniteField.pow_finrank_eq_natCard ℓ k
  have h2 := FiniteField.pow_finrank_eq_natCard ℓ K
  rw [hk] at h1
  rw [hK, ← pow_mul] at h2
  have e1 : Module.finrank (ZMod ℓ) k = f := Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le h1
  have e2 : Module.finrank (ZMod ℓ) K = f * 2 :=
    Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le h2
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod ℓ) (K := k) (L := K)
    (by rw [e1, e2]; exact dvd_mul_right _ _)
  exact ⟨φ.toRingHom⟩

end CFSG.HardMathSupport.Lang.AnisoE6

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeF4Close
open CFSG.HardMathSupport.Lang.AnisoE6
set_option linter.unusedSectionVars false

public theorem exists_fixed_subfield_of_sq (q : ℕ) (K : Type) [Field K] [Finite K]
    (σ : K ≃+* K) (hK : Nat.card K = q ^ 2) (hσ : ∀ c : K, σ c = c ^ q) (hq2 : 2 ≤ q) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra k K), Nat.card k = q ∧
      ringChar k = ringChar K ∧ ∀ c : k, σ (algebraMap k K c) = algebraMap k K c := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hpr, hKcard⟩ := FiniteField.card K (ringChar K)
  have hpr' : Fact (ringChar K).Prime := ⟨hpr⟩
  have hdvd : q ∣ ringChar K ^ (n : ℕ) := by
    rw [← hKcard, ← Nat.card_eq_fintype_card, hK]
    exact dvd_pow_self q two_ne_zero
  obtain ⟨i, -, hqi⟩ := (Nat.dvd_prime_pow hpr).1 hdvd
  have hi : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hqi
    omega
  have hkcard : Nat.card (GaloisField (ringChar K) i) = q := by
    rw [GaloisField.card (ringChar K) i hi, hqi]
  obtain ⟨ιk⟩ := nonempty_ringHom_of_card_sq (ℓ := ringChar K) (f := i) (hkcard.trans hqi)
    (by rw [hqi] at hK; exact hK)
  let : Algebra (GaloisField (ringChar K) i) K := ιk.toAlgebra
  refine ⟨GaloisField (ringChar K) i, inferInstance, inferInstance, inferInstance, hkcard, ?_, ?_⟩
  · exact ringChar.eq _ _
  · intro c
    rw [hσ]
    have hc : c ^ q = c := by
      rw [← hkcard]
      have : Fintype (GaloisField (ringChar K) i) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card c
    rw [← map_pow, hc]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeF4Close
