module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import CFSG.Mathlib.RingTheory.Ideal.Span

namespace CFSG.StandardType

public lemma pslB3bg2_quot_equiv {R F : Type*} [CommRing R] [Field F]
    (ε : R) (hε : IsIdempotentElem ε) (π : R →+* F) (hsurj : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ a * ε = 0) :
    ∃ q : R ⧸ Ideal.span ({1 - ε} : Set R) ≃+* F,
      ∀ a, q (Ideal.Quotient.mk _ a) = π a := by
  classical
  let I : Ideal R := Ideal.span ({1 - ε} : Set R)
  have hzero : ∀ a ∈ I, π a = 0 := by
    intro a ha
    rw [hker a]
    exact (pslB3bg2_mem_span_one_sub hε a).mpr ha
  let f : R ⧸ I →+* F := Ideal.Quotient.lift I π hzero
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at hxy
      rw [Ideal.Quotient.eq]
      have h1 : π (a - b) = 0 := by rw [map_sub, hxy, sub_self]
      rw [hker] at h1
      exact (pslB3bg2_mem_span_one_sub hε (a - b)).mp h1
    · intro y
      obtain ⟨a, ha⟩ := hsurj y
      exact ⟨Ideal.Quotient.mk I a, by rw [Ideal.Quotient.lift_mk, ha]⟩
  refine ⟨RingEquiv.ofBijective f hf, ?_⟩
  intro a
  show f (Ideal.Quotient.mk I a) = π a
  rw [Ideal.Quotient.lift_mk]

end CFSG.StandardType
