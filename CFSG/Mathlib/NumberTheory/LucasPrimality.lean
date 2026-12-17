module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.LucasPrimality`

Lemmas about notions from `Mathlib.NumberTheory.LucasPrimality` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem irreducible_quad :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
      compute_degree!
    rw [this]
    decide
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hx
    revert x
    decide

theorem linearIndependent_pair_zmod_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {u v : M}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) : LinearIndependent (ZMod 2) ![u, v] := by
  rw [LinearIndependent.pair_iff]
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  intro s t hst
  rcases hz s with rfl | rfl <;> rcases hz t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at hst; exact absurd hst hv
  · simp at hst; exact absurd hst hu
  · simp only [one_smul] at hst
    exact absurd (eq_neg_of_add_eq_zero_left hst |>.trans (ZModModule.neg_eq_self v)) huv

theorem qsPSp_one_le_padicValNat {p q : ℕ} [hp : Fact p.Prime] (hq : 1 < q) (hpq : ¬ p ∣ q) :
    1 ≤ padicValNat p (q ^ orderOf (q : ZMod p) - 1) := by
  have hq0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).1 h)
  have hepos : 0 < orderOf (q : ZMod p) := by
    rw [orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
    exact ⟨p - 1, Nat.sub_pos_of_lt hp.out.one_lt, ZMod.pow_card_sub_one_eq_one hq0⟩
  have h1 : 1 < q ^ orderOf (q : ZMod p) := Nat.one_lt_pow hepos.ne' hq
  rw [Nat.padicValNat_def]
  refine one_le_multiplicity_of_dvd (by omega) ?_
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1.le, Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one,
    sub_self]

open Polynomial in
lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h2 : (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := (map_ofNat C 2).symm
  have h0 : (2 : ZMod 2) = 0 := rfl
  rw [h2, h0, C_0]

section

theorem commute_aeval_poly {S : Type*} [Semiring S] [Algebra (ZMod 2) S] {x y : S}
    (h : Commute x y) (p : Polynomial (ZMod 2)) : Commute x (Polynomial.aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact Commute.mul_right (Algebra.commutes a x).symm (h.pow_right n)

lemma ggQ2s08am_coord_of_ne {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {N : ℕ}
    (b : Module.Basis (Fin N) (ZMod 3) V) {i j : Fin N} (h : i ≠ j) : b.coord i (b j) = 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self]
  exact Finsupp.single_eq_of_ne h

lemma ggQ2s08am_coord_self {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {N : ℕ}
    (b : Module.Basis (Fin N) (ZMod 3) V) (i : Fin N) : b.coord i (b i) = 1 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

lemma hdRo7CNormAux_coord_smul_basis {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) (ZMod 3) V) (k i : Fin (n + 1)) (c : ZMod 3) : b.coord k (c • b i) = c * (if i = k then 1 else 0) := by
  rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  exact congrArg (c * ·) (if_congr eq_comm rfl rfl)

lemma l05nK42b_basis_ne_zero
    {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) V) (i : Fin n) : b i ≠ 0 := by
  intro h
  have h1 : b.equivFun (b i) = b.equivFun 0 := congrArg b.equivFun h
  rw [map_zero] at h1
  have h2 := congrFun h1 i
  rw [Module.Basis.equivFun_self, Pi.zero_apply, ite_eq_left rfl] at h2
  exact one_ne_zero h2

lemma sec9e_injective
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type} [Group E]
    (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hρ : Function.Injective ρ)
    {n : ℕ} {b : Module.Basis (Fin n) (ZMod 3) V} {f : E →* Module.End (ZMod 3) V}
    (hf : ∀ g, f g = ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V))
    {μ : E → Fin n → ZMod 3} (hb : ∀ g j, f g (b j) = μ g j • b j)
    (hμ : ∀ g j, μ g j = 1 ∨ μ g j = -1) :
    Function.Injective (fun g : E => Finset.univ.filter (fun j : Fin n => μ g j = -1)) := by
  intro g h hgh
  have hmem : ∀ (x : E) (j : Fin n),
      j ∈ Finset.univ.filter (fun j : Fin n => μ x j = -1) ↔ μ x j = -1 := by
    intro x j
    simp
  have hgh' : Finset.univ.filter (fun j : Fin n => μ g j = -1) =
      Finset.univ.filter (fun j : Fin n => μ h j = -1) := hgh
  have hiff : ∀ j, μ g j = -1 ↔ μ h j = -1 := by
    intro j
    have h1 : j ∈ Finset.univ.filter (fun j : Fin n => μ g j = -1) ↔
        j ∈ Finset.univ.filter (fun j : Fin n => μ h j = -1) := by rw [hgh']
    rwa [hmem g j, hmem h j] at h1
  have hμeq : ∀ j, μ g j = μ h j := by
    intro j
    rcases hμ g j with hg | hg <;> rcases hμ h j with hh | hh
    · rw [hg, hh]
    · exact absurd ((hiff j).mpr hh) (by rw [hg]; decide)
    · exact absurd ((hiff j).mp hg) (by rw [hh]; decide)
    · rw [hg, hh]
  have hfh : f g = f h := b.ext fun j => by rw [hb, hb, hμeq j]
  have hfh' : ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) =
      ((ρ h : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) := by
    rw [← hf g, ← hf h]
    exact hfh
  exact hρ (LinearEquiv.toLinearMap_injective hfh')

lemma sec9e_mu_eq_one_or_neg_one
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type} [Group E]
    {f : E →* Module.End (ZMod 3) V} {n : ℕ} {b : Module.Basis (Fin n) (ZMod 3) V}
    {μ : E → Fin n → ZMod 3} (hb : ∀ g j, f g (b j) = μ g j • b j)
    (hsq : ∀ g, f g ^ 2 = 1) : ∀ g j, μ g j = 1 ∨ μ g j = -1 := by
  intro g j
  have h1 : (f g ^ 2) (b j) = b j := by rw [hsq g, one_apply_eq_self]
  rw [sq, mul_apply_eq_comp, hb, map_smul, hb, smul_smul] at h1
  have h3 : (μ g j * μ g j - 1) • b j = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  have h4 : μ g j * μ g j = 1 :=
    sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (b.ne_zero j))
  exact mul_self_eq_one_iff.1 h4

lemma zsnc_smul_index_eq {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) V)
    {c d : ZMod p} (hc : c ≠ 0) {i j : Fin n} (h : c • b i = d • b j) : i = j :=
  b.linearIndependent.eq_of_smul_apply_eq_smul_apply c d i j hc h

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

theorem coord_basis_self (b : Module.Basis (Fin n) (ZMod p) U) (i : Fin n) :
    b.coord i (b i) = 1 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self]
  exact Finsupp.single_eq_same

end

end

end CFSG
