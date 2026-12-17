module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Rat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Rat

/-!
# Supplementary lemmas for `Mathlib.Algebra.Order.Star.Basic`

Lemmas about notions from `Mathlib.Algebra.Order.Star.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_fix_sq_le {K : Type} [Field K] [Fintype K] [DecidableEq K] (σ : K ≃+* K)
    (hσ : σ ≠ 1) : (Finset.univ.filter (fun x => σ x = x)).card ^ 2 ≤ Fintype.card K := by
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  set E := Finset.univ.filter (fun x => σ x = x)
  rw [pow_two, ← Finset.card_product, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2 * y) (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, E, Finset.mem_filter,
    Finset.mem_univ, true_and] at hab hab'
  simp only at h
  by_cases hb : b = b'
  · subst hb
    simp only [Prod.mk.injEq, and_true]
    linear_combination h
  · exfalso
    have hb' : b - b' ≠ 0 := sub_ne_zero.mpr hb
    have hy' : y = (a' - a) / (b - b') := by
      field_simp
      linear_combination h
    apply hy
    rw [hy', map_div₀, map_sub, map_sub, hab.1, hab.2, hab'.1, hab'.2]

theorem ringAut_comm (K : Type) [Field K] [Finite K] (σ τ : K ≃+* K) :
    σ * τ = τ * σ := by
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let toAlg : (K ≃+* K) → (K ≃ₐ[ZMod (ringChar K)] K) := fun σ =>
    AlgEquiv.ofCommutes (e := σ) fun x => by
      have h := RingHom.congr_fun
        (RingHom.ext_zmod (σ.toRingHom.comp (algebraMap (ZMod (ringChar K)) K))
          (algebraMap (ZMod (ringChar K)) K)) x
      exact h
  have hmul : ∀ a b : K ≃+* K, toAlg (a * b) = toAlg a * toAlg b :=
    fun a b => AlgEquiv.ext fun x => rfl
  let : CommGroup (K ≃ₐ[ZMod (ringChar K)] K) := IsCyclic.commGroup
  have hc := mul_comm (toAlg σ) (toAlg τ)
  rw [← hmul σ τ, ← hmul τ σ] at hc
  exact RingEquiv.ext fun x => congrArg (fun f : K ≃ₐ[ZMod (ringChar K)] K => f x) hc

section

open Matrix
variable {K : Type} [Field K]

theorem isCyclic_ringAut [Finite K] : IsCyclic (K ≃+* K) := by
  let _ : Fintype K := Fintype.ofFinite K
  have := ringChar.charP K
  obtain ⟨n, hp, -⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let e : (K ≃+* K) ≃* (K ≃ₐ[ZMod (ringChar K)] K) :=
    { toFun := fun σ =>
        AlgEquiv.ofCommutes (e := σ) (by
          intro x
          have h : (σ.toRingHom.comp (algebraMap (ZMod (ringChar K)) K) :
              ZMod (ringChar K) →+* K) = algebraMap (ZMod (ringChar K)) K :=
            RingHom.ext_zmod _ _
          exact DFunLike.congr_fun h x)
      invFun := fun σ => σ.toRingEquiv
      left_inv := by intro σ; ext x; rfl
      right_inv := by intro σ; ext x; rfl
      map_mul' := by intro σ τ; ext x; rfl }
  exact e.isCyclic.mpr inferInstance

end

section

universe u

theorem exists_forall_ne_zero {V ι : Type*} [AddCommGroup V] [Module ℚ V] (P : V → Prop)
    (h0 : P 0) (hP : ∀ x y (c : ℚ), P x → P y → P (x + c • y)) (f : ι → V → ℚ)
    (hf : ∀ t x y (c : ℚ), f t (x + c • y) = f t x + c * f t y) (F : Finset ι)
    (hF : ∀ t ∈ F, ∃ y, P y ∧ f t y ≠ 0) : ∃ x, P x ∧ ∀ t ∈ F, f t x ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, h0, by simp⟩
  | insert t F ht ih =>
    obtain ⟨x, hx, hxF⟩ := ih fun s hs => hF s (Finset.mem_insert_of_mem hs)
    obtain ⟨y, hy, hty⟩ := hF t (Finset.mem_insert_self t F)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      (insert (-(f t x) / f t y) (F.image fun s => -(f s x) / f s y))
    refine ⟨x + c • y, hP x y c hx hy, fun s hs => ?_⟩
    rw [hf]
    have key : ∀ s, c ≠ -(f s x) / f s y → f s x ≠ 0 → f s x + c * f s y ≠ 0 := by
      intro s hcs hsx h
      by_cases hsy : f s y = 0
      · rw [hsy, mul_zero, add_zero] at h
        exact hsx h
      · exact hcs (by field_simp; linarith)
    rcases Finset.mem_insert.mp hs with rfl | hs
    · intro h
      apply hc
      refine Finset.mem_insert.mpr (Or.inl ?_)
      field_simp
      linarith
    · exact key s (fun h => hc (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, h.symm⟩)))
        (hxF s hs)

open scoped commutatorElement in
theorem fieldAut_isCyclic (K : Type u) [Field K] [Finite K] :
    IsCyclic (K ≃+* K) := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hpchar, n, hp, _hcard⟩ := FiniteField.card' K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := hpchar
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let e : (K ≃+* K) ≃* (K ≃ₐ[ZMod p] K) := {
    toFun := fun sigma =>
      AlgEquiv.ofCommutes (e := sigma) (by
        intro x
        have h :
            (sigma.toRingHom.comp (algebraMap (ZMod p) K) : ZMod p →+* K) =
              algebraMap (ZMod p) K := RingHom.ext_zmod _ _
        exact DFunLike.congr_fun h x)
    invFun := fun sigma => sigma.toRingEquiv
    left_inv := by intro sigma; ext x; rfl
    right_inv := by intro sigma; ext x; rfl
    map_mul' := by intro sigma tau; ext x; rfl }
  exact e.isCyclic.mpr inferInstance

end

end CFSG
