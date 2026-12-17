module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.BilinearMap
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Supplementary lemmas for `Mathlib.RingTheory.ZMod.LocalRing`

Lemmas about notions from `Mathlib.RingTheory.ZMod.LocalRing` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem field_trivial (φ : ZMod 2 ≃+* ZMod 2) : φ = 1 :=
  RingEquiv.toRingHom_injective (Subsingleton.elim _ _)

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem q_smul {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2}
    (hpol : ∀ v w, q (v + w) = q v + q w + B v w) (c : ZMod 2) (v : V) : q (c • v) = c * q v := by
  have h0 : q 0 = 0 := by
    have h := hpol 0 0
    simp only [add_zero, map_zero] at h
    revert h
    generalize q 0 = x
    decide +revert
  have hc : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · simp [h0]
  · simp

end

section

universe u

theorem burnsideJ7_decomp : ∀ y w : Fin 3 → ZMod 2, y 2 = 1 →
    ∃ a b c : Bool, w = (if a then ![1, 0, 0] else 0) + (if b then ![0, 1, 0] else 0) +
      (if c then y else 0) := by
  decide +kernel

theorem e02_four : (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) 4 = 0 := by
  decide +kernel

theorem eq_sum_basis (u : Fin 3 → ZMod 3) :
    u = (u 0).val • (![1, 0, 0] : Fin 3 → ZMod 3) + (u 1).val • (![0, 1, 0] : Fin 3 → ZMod 3) +
      (u 2).val • (![0, 0, 1] : Fin 3 → ZMod 3) := by
  revert u
  decide +kernel

theorem gg2ldml_zpow_mem_span {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {Bs : Subgroup G} {x : G} (hx : x ∈ Bs) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ι : Additive ↥Bs ≃+ V) {b : ↥Bs} (hb : b ∈ Subgroup.zpowers (⟨x, hx⟩ : ↥Bs)) :
    ι (Additive.ofMul b) ∈
      Submodule.span (ZMod p) ({ι (Additive.ofMul (⟨x, hx⟩ : ↥Bs))} : Set V) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb
  rw [← hk, ofMul_zpow, map_zsmul]
  exact Submodule.mem_span_singleton.mpr ⟨(k : ZMod p), Int.cast_smul_eq_zsmul (R := ZMod p) k _⟩

lemma ggQ2xBCt_span_sup_le_pair {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (a b : V) :
    Submodule.span (ZMod 3) ({a} : Set V) ⊔ Submodule.span (ZMod 3) ({b} : Set V) ≤
      Submodule.span (ZMod 3) ({a, b} : Set V) := by
  apply sup_le
  · rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact Submodule.subset_span (by simp)

theorem mem_span_pair_cases {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {u v w : V}
    (hw : w ∈ Submodule.span (ZMod 2) ({u, v} : Set V)) :
    w = 0 ∨ w = u ∨ w = v ∨ w = u + v := by
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hw
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl <;> simp

theorem mem_span_pair_zmod2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {p r q : W}
    (hq : q ∈ (ZMod 2) ∙ p ⊔ (ZMod 2) ∙ r) : q = 0 ∨ q = p ∨ q = r ∨ q = p + r := by
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy'
  have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl <;> simp

theorem mem_span_singleton_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {c x : V} : x ∈ ZMod 2 ∙ c ↔ x = 0 ∨ x = c := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases h2 a with rfl | rfl
    · left
      simp
    · right
      simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem signed_e2_ne_smul_e1 :
    ∀ t : ZMod 3, (![0, 1, 0] : Fin 3 → ZMod 3) ≠
      fun i => t * ![1, 0, 0] i := by
  decide

theorem signed_perm_e1_ne_e123 :
    ∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ZMod 3), (∀ i, ε i ≠ 0) →
      ∀ t : ZMod 3,
        (fun i => ε i * ![1, 0, 0] (σ i)) ≠
          fun i => t * ![1, 1, 1] i := by
  decide

theorem span_eq_top_of_closure {W : Type*} [CommGroup W] [Module (ZMod 2) (Additive W)]
    (T : Set W) (hT : Subgroup.closure T = ⊤) :
    Submodule.span (ZMod 2) (Additive.ofMul '' T) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have key : ∀ w : W, w ∈ Subgroup.closure T →
      Additive.ofMul w ∈ Submodule.span (ZMod 2) (Additive.ofMul '' T) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
    | one => exact Submodule.zero_mem _
    | mul a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | inv a _ ha => exact Submodule.neg_mem _ ha
  exact key (Additive.toMul x) (by rw [hT]; exact Subgroup.mem_top _)

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2)}

omit [Fintype ι] [DecidableEq ι] in
theorem b_symm (halt : ∀ x, b x x = 0) (x y : ι → ZMod 2) : b x y = b y x := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
  revert h
  generalize b x y = c
  generalize b y x = d
  revert c d
  decide

end

section

open Module
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
lemma act_eq_of_mem_span {γ δ p : V →ₗ[ZMod 2] V}
    (hcomm : Commute δ γ) (hp : Commute γ p) {u : V} (hpu : p u = δ u) :
    ∀ w ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 5 => (γ ^ (i : ℕ)) u),
      δ w = p w := by
  intro w hw
  have hgen : ∀ j : Fin 5, δ ((γ ^ (j : ℕ)) u) = p ((γ ^ (j : ℕ)) u) := by
    intro j
    calc δ ((γ ^ (j : ℕ)) u)
        = (δ * γ ^ (j : ℕ)) u := by rw [mul_apply_eq_comp]
      _ = (γ ^ (j : ℕ) * δ) u := by rw [(hcomm.pow_right (j : ℕ)).eq]
      _ = (γ ^ (j : ℕ)) (δ u) := by rw [mul_apply_eq_comp]
      _ = (γ ^ (j : ℕ)) (p u) := by rw [hpu]
      _ = (γ ^ (j : ℕ) * p) u := by rw [mul_apply_eq_comp]
      _ = (p * γ ^ (j : ℕ)) u := by rw [(hp.pow_left (j : ℕ)).eq]
      _ = p ((γ ^ (j : ℕ)) u) := by rw [mul_apply_eq_comp]
  have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin 5 => (γ ^ (i : ℕ)) u) ≤
      LinearMap.ker (δ - p) := by
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    change (δ - p) ((γ ^ (j : ℕ)) u) = 0
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact hgen j
  have hmem := hle hw
  change (δ - p) w = 0 at hmem
  rw [LinearMap.sub_apply, sub_eq_zero] at hmem
  exact hmem

end

section

open Module Submodule
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (B : LinearMap.BilinForm (ZMod 2) V)

theorem alt_symm (halt : ∀ v, B v v = 0) (x y : V) : B x y = B y x := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
  have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact (key _ _ h).symm

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U]

lemma finite_linearEquiv_zla : Finite (U ≃ₗ[ZMod p] U) := by
  have : Finite U := Module.finite_of_finite (ZMod p)
  exact Finite.of_injective (fun e : U ≃ₗ[ZMod p] U => (e : U → U)) DFunLike.coe_injective

end

end

end CFSG

end

namespace CFSG.Quasithin.FFC
open Module
open Submodule
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

end CFSG.Quasithin.FFC

namespace CFSG.StandardType

public lemma ggQ2xBCt_mem_span_pair {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (τ : V ≃ₗ[ZMod 3] W) (x y : V) (x' y' : W)
    (hx : Submodule.span (ZMod 3) {τ x} = Submodule.span (ZMod 3) {x'})
    (hy : Submodule.span (ZMod 3) {τ y} = Submodule.span (ZMod 3) {y'}) (u : V) :
    u ∈ Submodule.span (ZMod 3) ({x, y} : Set V) ↔
      τ u ∈ Submodule.span (ZMod 3) ({x', y'} : Set W) := by
  have hxmem : τ x ∈ Submodule.span (ZMod 3) ({x'} : Set W) := by
    rw [← hx]
    exact Submodule.subset_span (by simp)
  have hymem : τ y ∈ Submodule.span (ZMod 3) ({y'} : Set W) := by
    rw [← hy]
    exact Submodule.subset_span (by simp)
  have hx'mem : x' ∈ Submodule.span (ZMod 3) ({τ x} : Set W) := by
    rw [hx]
    exact Submodule.subset_span (by simp)
  have hy'mem : y' ∈ Submodule.span (ZMod 3) ({τ y} : Set W) := by
    rw [hy]
    exact Submodule.subset_span (by simp)
  constructor
  · intro hu
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, hab⟩ := hu
    have hmem : τ u ∈ Submodule.span (ZMod 3) ({x', y'} : Set W) := by
      rw [← hab, map_add, map_smul, map_smul]
      exact ggQ2xBCt_span_sup_le_pair x' y'
        (Submodule.add_mem_sup (Submodule.smul_mem _ a hxmem)
          (Submodule.smul_mem _ b hymem))
    exact hmem
  · intro hu
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, hab⟩ := hu
    have hmem : τ u ∈ Submodule.span (ZMod 3) ({τ x, τ y} : Set W) := by
      rw [← hab]
      exact ggQ2xBCt_span_sup_le_pair (τ x) (τ y)
        (Submodule.add_mem_sup (Submodule.smul_mem _ a hx'mem)
          (Submodule.smul_mem _ b hy'mem))
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨c, d, hcd⟩ := hmem
    rw [Submodule.mem_span_pair]
    refine ⟨c, d, ?_⟩
    have h2 := congrArg τ.symm hcd
    simp only [map_add, map_smul, LinearEquiv.symm_apply_apply] at h2
    exact h2

end CFSG.StandardType
