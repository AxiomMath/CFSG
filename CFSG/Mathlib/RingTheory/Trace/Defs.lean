module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Trace.Defs`

Lemmas about notions from `Mathlib.RingTheory.Trace.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma fepome_hermForm_trace {F E U : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    [AddCommGroup U] [Module F U] [Module E U] [IsScalarTower F E U]
    (β : U →ₗ[F] U →ₗ[F] F) (hβ : ∀ u w, β u w = β w u)
    (hnd : ∀ u, (∀ w, β u w = 0) → u = 0)
    (σ : E ≃ₐ[F] E) (hσσ : ∀ z, σ (σ z) = z)
    (hbal : ∀ (a : E) (u w : U), β (a • u) w = β u (σ a • w)) :
    ∃ H : U →ₛₗ[σ.toRingHom] U →ₗ[E] E, H.IsSymm ∧ H.SeparatingLeft ∧
      (∀ u w, Algebra.trace F E (H u w) = β u w) := by
  classical
  have hdual : ∀ f : E →ₗ[F] F, ∃ e : E, ∀ c, Algebra.trace F E (e * c) = f c := by
    intro f
    obtain ⟨e, he⟩ := ((Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)).surjective f
    refine ⟨e, fun c => ?_⟩
    have := LinearMap.congr_fun he c
    simpa [LinearMap.BilinForm.toDual_def] using this
  have heq : ∀ {e e' : E}, (∀ c, Algebra.trace F E (e * c) = Algebra.trace F E (e' * c)) → e = e' :=
      by
    intro e e' h
    refine sub_eq_zero.mp ((traceForm_nondegenerate F E).1 (e - e') fun c => ?_)
    rw [Algebra.traceForm_apply, sub_mul, map_sub, h, sub_self]
  let ffun (u w : U) : E →ₗ[F] F :=
    { toFun := fun c => β u (c • w)
      map_add' := fun c c' => by rw [add_smul, map_add]
      map_smul' := fun a c => by rw [smul_assoc, map_smul, RingHom.id_apply] }
  let H₀ : U → U → E := fun u w => Classical.choose (hdual (ffun u w))
  have hH₀ : ∀ u w c, Algebra.trace F E (H₀ u w * c) = β u (c • w) :=
    fun u w c => Classical.choose_spec (hdual (ffun u w)) c
  have htr : ∀ u w, Algebra.trace F E (H₀ u w) = β u w := by
    intro u w
    simpa using hH₀ u w 1
  have haddl : ∀ u u' w, H₀ (u + u') w = H₀ u w + H₀ u' w := by
    intro u u' w
    refine heq fun c => ?_
    rw [add_mul, map_add, hH₀ (u + u') w c, hH₀ u w c, hH₀ u' w c, map_add]
    rfl
  have haddr : ∀ u w w', H₀ u (w + w') = H₀ u w + H₀ u w' := by
    intro u w w'
    refine heq fun c => ?_
    rw [add_mul, map_add, hH₀ u (w + w') c, hH₀ u w c, hH₀ u w' c, smul_add, map_add]
  have hsmulr : ∀ (a : E) u w, H₀ u (a • w) = a * H₀ u w := by
    intro a u w
    refine heq fun c => ?_
    have e : a * H₀ u w * c = H₀ u w * (a * c) := by ring
    rw [e, hH₀ u (a • w) c, smul_smul, mul_comm, ← hH₀ u w (a * c)]
  have hsmull : ∀ (a : E) u w, H₀ (a • u) w = σ a * H₀ u w := by
    intro a u w
    refine heq fun c => ?_
    have e : σ a * H₀ u w * c = H₀ u w * (σ a * c) := by ring
    rw [e, hH₀ (a • u) w c, hbal a u (c • w), smul_smul, ← hH₀ u w (σ a * c)]
  have hsymm : ∀ u w, H₀ w u = σ (H₀ u w) := by
    intro u w
    refine heq fun c => ?_
    rw [hH₀ w u c]
    have h1 : β w (c • u) = Algebra.trace F E (H₀ u w * σ c) := by
      rw [← hβ (c • u) w, hbal c u w, ← hH₀ u w (σ c)]
    have h3 : Algebra.trace F E (H₀ u w * σ c) = Algebra.trace F E (σ (H₀ u w) * c) := by
      rw [← Algebra.trace_eq_of_algEquiv σ (H₀ u w * σ c), map_mul, hσσ]
    rw [h1, h3]
  have hsep : ∀ u, (∀ w, H₀ u w = 0) → u = 0 := by
    intro u hu
    apply hnd u
    intro w
    rw [← htr u w, hu w, map_zero]
  refine ⟨LinearMap.mk₂'ₛₗ σ.toRingHom (RingHom.id E) H₀ ?_ ?_ ?_ ?_, ⟨fun x y => (hsymm x y).symm⟩,
      ?_, htr⟩
  · exact haddl
  · intro l v w
    exact hsmull l v w
  · intro v w w'
    exact haddr v w w'
  · intro l v w
    exact hsmulr l v w
  · intro x hx
    exact hsep x fun w => by have h := hx w; change H₀ x w = 0 at h; exact h

end CFSG
