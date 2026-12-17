module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
public import Init.Core

/-!
# Supplementary lemmas for `TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius`

Lemmas about notions from `TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped MatrixGroups in
open TauCeti in
theorem card_fixedField_eq (d : ValidLieTypeIndex) [Fintype d.fixedField] :
    Fintype.card d.fixedField = d.fieldOrder := by
  rw [← Nat.card_eq_fintype_card, ValidLieTypeIndex.card_fixedField]

section

theorem exists_primePower_card_eq (F : Type) [Field F] [Finite F] :
    ∃ (q : TauCeti.PrimePower) (_ : Fact q.p.Prime), q.card = Nat.card F ∧
      Nonempty (F ≃+* GaloisField q.p q.exponent) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨m, hp, hm⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  refine ⟨⟨ringChar F, m, hp, m.pos⟩, ⟨hp⟩, ?_, ⟨?_⟩⟩
  · rw [TauCeti.PrimePower.card_def, Nat.card_eq_fintype_card, hm]
  · have : Fintype (GaloisField (ringChar F) m) := Fintype.ofFinite _
    refine FiniteField.ringEquivOfCardEq (K := F) (K' := GaloisField (ringChar F) m) ?_
    rw [hm, ← Nat.card_eq_fintype_card, GaloisField.card _ _ m.ne_zero]

end

end CFSG

end

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem exists_primePower_sq_card_eq (F : Type) [Field F] [Finite F] {q : ℕ}
    (hFq : Nat.card F = q ^ 2) (hq : 2 ≤ q) :
    ∃ (Q : TauCeti.PrimePower) (_ : Fact Q.p.Prime), Q.card = q ∧
      Nonempty (F ≃+* GaloisField Q.p (2 * Q.exponent)) := by
  obtain ⟨⟨p, e, hp, he⟩, hpf, hQ₀, ⟨φ⟩⟩ := exists_primePower_card_eq F
  rw [TauCeti.PrimePower.card_def, hFq] at hQ₀
  have hqd : q ∣ p ^ e := ⟨q, by rw [hQ₀, pow_two]⟩
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hqd
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hq
  have hek : e = 2 * k := by
    refine Nat.pow_right_injective hp.two_le ?_
    show p ^ e = p ^ (2 * k)
    rw [hQ₀, ← pow_mul, mul_comm]
  subst hek
  exact ⟨⟨p, k, hp, Nat.pos_of_ne_zero hk⟩, ⟨hp⟩, TauCeti.PrimePower.card_def _, ⟨φ⟩⟩

end CFSG.LocalAnalysis.GLTheoremA
