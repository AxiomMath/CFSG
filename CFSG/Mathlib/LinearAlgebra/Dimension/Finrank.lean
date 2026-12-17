module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Dimension.Finrank`

Lemmas about notions from `Mathlib.LinearAlgebra.Dimension.Finrank` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finrank_ker_eq {K : Type} [Field K] {f : (Fin 3 → K) →ₗ[K] K} (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker f) = 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fin_fun] at h1
  have h2 : Module.finrank K (LinearMap.range f) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_self] at this
  have h3 : Module.finrank K (LinearMap.range f) ≠ 0 := fun h0 =>
    hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  omega

section

open Matrix Subgroup
variable {K : Type} [Field K] [CharP K 2] {ε : ℕ}

omit [CharP K 2] in
theorem finrank_eq_of_card_eq [Finite K] {V V' : Submodule K (Fin ε → K)}
    (hc : Nat.card V = Nat.card V') : Module.finrank K V = Module.finrank K V' := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥V')] at hc
  exact Nat.pow_right_injective Finite.one_lt_card hc

end

section

open Module
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem finrank_V : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K

end

section

open scoped MatrixGroups
variable {F : Type} [Field F]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] {n : ℕ}

theorem finrank_ambient : Module.finrank K (Fin n ⊕ Fin n → K) = 2 * n := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  ring

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem card_submodule [Fintype F] (S : Submodule F (Fin 3 → F)) :
    Nat.card S = Fintype.card F ^ Module.finrank F S := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥S), Nat.card_eq_fintype_card]

end

section

open scoped commutatorElement Matrix
variable {F : Type} [Field F]

theorem exists_span_eq_of_finrank_eq_one {p : Submodule F (Fin 3 → F)}
    (hp : Module.finrank F p = 1) : ∃ u : Fin 3 → F, u ≠ 0 ∧ p = F ∙ u := by
  have hne : p ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hp
    exact zero_ne_one hp
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨u, hu0, eq_span_singleton_of_mem_of_finrank_eq_one hp hu hu0⟩

theorem finrank_inf_of_ne {P P' : Submodule F (Fin 3 → F)} (hP : Module.finrank F P = 2)
    (hP' : Module.finrank F P' = 2) (hne : P ≠ P') : Module.finrank F ↥(P ⊓ P') = 1 := by
  have hlt : P < P ⊔ P' := by
    refine lt_of_le_of_ne le_sup_left fun h => hne ?_
    have hle : P' ≤ P := h ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hP, hP'])).symm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (P ⊔ P')
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq P P'
  rw [Module.finrank_fin_fun] at h2
  omega

theorem le_of_finrank_eq_one {r H : Submodule F (Fin 3 → F)} (hr : Module.finrank F r = 1)
    {x : Fin 3 → F} (hx : x ∈ r) (hx0 : x ≠ 0) (hxH : x ∈ H) : r ≤ H := by
  have hspan : Submodule.span F {x} = r :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      (by rw [finrank_span_singleton hx0, hr])
  rw [← hspan]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hxH

end

section

theorem bmDPS_finrank_prod {m n : Type*} [Fintype m] [Fintype n]
    (F : Type) [Field F] (S : Submodule F (m → F)) (T : Submodule F (n → F)) :
    Module.finrank F (S.prod T) = Module.finrank F S + Module.finrank F T := by
  have iso : S.prod T ≃ₗ[F] (S × T) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := by intro x; ext <;> rfl
      right_inv := by intro y; ext <;> rfl
      map_add' := by intro x y; ext <;> rfl
      map_smul' := by intro c x; ext <;> rfl }
  rw [LinearEquiv.finrank_eq iso, Module.finrank_prod]

lemma fepome_blockField_card {F : Type} [Field F] (f d : ℕ) (hc : Nat.card F = 2 ^ f)
    {K : Type} [Field K] [Finite K] [Algebra F K]
    (h : Module.finrank F K = d) : Nat.card K = 2 ^ (f * d) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := K), h, hc, pow_mul]

theorem finrank_span_pair {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {e₁ e₂ : W} (hli : LinearIndependent K ![e₁, e₂]) :
    Module.finrank K (Submodule.span K ({e₁, e₂} : Set W)) = 2 := by
  have hspan : Submodule.span K ({e₁, e₂} : Set W) =
      Submodule.span K (Set.range ![e₁, e₂]) := by
    rw [Matrix.range_cons_cons_empty]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

open scoped Matrix in
open Module in
theorem finrank_span_singleton_le_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (v : V) :
    finrank K (Submodule.span K ({v} : Set V)) ≤ 1 := by
  refine finrank_le_one ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ ?_
  rintro ⟨w, hw⟩
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, hc⟩ := hw
  exact ⟨c, Subtype.ext hc⟩

theorem mul_comm_of_finrank_one {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    (hW : Module.finrank K W = 1) (f g : W ≃ₗ[K] W) : f * g = g * f := by
  obtain ⟨w, hw0, hspan⟩ := finrank_eq_one_iff'.1 hW
  have hs : ∀ h : W ≃ₗ[K] W, ∃ c : K, h w = c • w := fun h => by
    obtain ⟨c, hc⟩ := hspan (h w)
    exact ⟨c, hc.symm⟩
  obtain ⟨cf, hf⟩ := hs f
  obtain ⟨cg, hg⟩ := hs g
  ext v
  obtain ⟨c, rfl⟩ := hspan v
  show f (g (c • w)) = g (f (c • w))
  simp only [map_smul, hf, hg, smul_smul]
  congr 1
  ring

theorem natCard_submod_field {K : Type} [Field K] [Fintype K] {V : Type} [AddCommGroup V]
    {inst : Module K V} [Finite V] (W : Submodule K V) :
    Nat.card W = Fintype.card K ^ Module.finrank K W := by
  have : Module.Finite K V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W), Nat.card_eq_fintype_card]

theorem qext_data {K : Type} [Field K] [Finite K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Finite K₂) (_ : Algebra K K₂) (σ : K₂ ≃+* K₂),
      Module.finrank K K₂ = 2 ∧ ∀ c, σ c = c ^ Nat.card K := by
  have : CharP K (ringChar K) := ringChar.charP K
  have : Fact (ringChar K).Prime :=
    ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right
      (CharP.ringChar_ne_zero_of_finite K)⟩
  exact ⟨FiniteField.Extension K (ringChar K) 2, inferInstance, inferInstance, inferInstance,
    (FiniteField.Extension.frob K (ringChar K) 2).toRingEquiv,
    FiniteField.finrank_extension K (ringChar K) 2, fun c => by simp⟩

section

open Module
variable {K : Type} [Field K] {n : ℕ}

lemma q2cFG_finrank_span_image (b : Fin n → (Fin n → K))
    (hb : LinearIndependent K b) (S : Finset (Fin n)) :
    finrank K (Submodule.span K (b '' (S : Set (Fin n)))) = S.card := by
  have hrange : Set.range (fun x : S => b x.1) = b '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hrange, finrank_span_eq_card]
  · exact Fintype.card_coe S
  · exact hb.comp _ Subtype.val_injective

end

section

open scoped Classical
open Module
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
lemma plh_inf_eq_bot_iff {a Y : Submodule K (Fin 4 → K)}
    (ha : finrank K a = 1) : a ⊓ Y = ⊥ ↔ ¬ a ≤ Y := by
  constructor
  · intro h hle
    have hbot : a = ⊥ := by rw [← inf_eq_left.mpr hle]; exact h
    have h0 : finrank K a = 0 := by rw [hbot, finrank_bot]
    omega
  · intro h
    by_contra hne
    have h0 : finrank K ↥(a ⊓ Y) ≠ 0 := fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
    have hle1 : finrank K ↥(a ⊓ Y) ≤ 1 := ha ▸ Submodule.finrank_mono inf_le_left
    have h1 : finrank K ↥(a ⊓ Y) = 1 := by omega
    have heq : a ⊓ Y = a :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, ha])
    exact h (heq ▸ inf_le_right)

end

section

open scoped Pointwise LinearAlgebra.Projectivization
open Module
variable {K : Type*} [Field K] {n : ℕ}

theorem exists_eq_span_of_finrank_eq_one {L : Submodule K (Fin n → K)} (hL : finrank K L = 1) :
    ∃ v : Fin n → K, v ≠ 0 ∧ L = K ∙ v :=
  ⟨(Projectivization.mk'' L hL).rep, Projectivization.rep_ne_zero _, by
    rw [← Projectivization.submodule_eq, Projectivization.submodule_mk'']⟩

end

section

open scoped commutatorElement
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N]

omit [Finite K'] [FiniteDimensional K' N] [CharP K' 2] in
theorem finrank_span_triple {a d u : N} (h : LinearIndependent K' ![a, d, u]) :
    finrank K' (Submodule.span K' ({a, d, u} : Set N)) = 3 := by
  have h3 := finrank_span_eq_card h
  rw [show Set.range ![a, d, u] = ({a, d, u} : Set N) by
    ext x; simp [eq_comm]; tauto] at h3
  simpa using h3

end

section

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrank_span_pair_le (a b : V) : Module.finrank K (Submodule.span K {a, b}) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := K) ({a, b} : Finset V)
  have h2 : (({a, b} : Finset V) : Set V) = {a, b} := by simp
  rw [Set.finrank, h2] at h
  exact h.trans Finset.card_le_two

end

end

end CFSG
