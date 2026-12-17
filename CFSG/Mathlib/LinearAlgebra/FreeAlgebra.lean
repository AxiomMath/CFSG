module

public import Init.Core
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.FreeAlgebra`

Lemmas about notions from `Mathlib.LinearAlgebra.FreeAlgebra` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial Module in
theorem natDegree_dvd_finrank_of_aeval_eq_zero {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {f : K[X]} (hf : Irreducible f) (T : Module.End K M) (hT : aeval T f = 0) :
    f.natDegree ∣ Module.finrank K M := by
  have := Fact.mk hf
  let φ : AdjoinRoot f →ₐ[K] Module.End K M := Ideal.Quotient.liftₐ (Ideal.span {f}) (aeval T)
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hT, mul_zero]
  let _ : Module (AdjoinRoot f) M := Module.compHom M φ.toRingHom
  have : IsScalarTower K (AdjoinRoot f) M := ⟨fun c a m => by
    change φ (c • a) m = c • φ a m
    rw [map_smul]
    rfl⟩
  have h1 : Module.finrank K (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  rw [← Module.finrank_mul_finrank K (AdjoinRoot f) M, h1]
  exact dvd_mul_right _ _

end CFSG
