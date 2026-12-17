module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Algebra.NonUnitalSubalgebra`

Lemmas about notions from `Mathlib.Algebra.Algebra.NonUnitalSubalgebra` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem mem_of_mem_span_map {F E X : Type} [Field F] [Field E] [Algebra F E]
    (W : Submodule F (X → F)) {u : X → F}
    (h : (fun x => algebraMap F E (u x)) ∈
      Submodule.span E ((fun w : X → F => fun x => algebraMap F E (w x)) '' (W : Set (X → F)))) :
    u ∈ W := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.2 (algebraMap F E).injective)
  have hφ1 : ∀ k : F, φ (algebraMap F E k) = k := fun k => by
    simpa using LinearMap.congr_fun hφ k
  let S : Submodule E (X → E) :=
    { carrier := {c | ∀ ψ : E →ₗ[F] F, (fun x => ψ (c x)) ∈ W}
      zero_mem' := fun ψ => by
        have e : (fun x => ψ ((0 : X → E) x)) = 0 := by
          funext x; simp
        show (fun x => ψ ((0 : X → E) x)) ∈ W
        rw [e]
        exact W.zero_mem
      add_mem' := fun {c c'} hc hc' ψ => by
        have e : (fun x => ψ ((c + c') x)) = (fun x => ψ (c x)) + (fun x => ψ (c' x)) := by
          funext x; simp
        show (fun x => ψ ((c + c') x)) ∈ W
        rw [e]
        exact W.add_mem (hc ψ) (hc' ψ)
      smul_mem' := fun s c hc ψ => by
        have := hc (ψ ∘ₗ LinearMap.mulLeft F s)
        simpa using this }
  have hS : Submodule.span E
      ((fun w : X → F => fun x => algebraMap F E (w x)) '' (W : Set (X → F))) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ψ
    have e : (fun x => ψ (algebraMap F E (w x))) = (ψ 1) • w := by
      funext x
      simp [Algebra.algebraMap_eq_smul_one, mul_comm]
    show (fun x => ψ (algebraMap F E (w x))) ∈ W
    rw [e]
    exact W.smul_mem _ hw
  have := hS h φ
  simpa [hφ1] using this

end CFSG
