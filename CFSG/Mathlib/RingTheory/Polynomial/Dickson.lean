module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Polynomial.Dickson`

Lemmas about notions from `Mathlib.RingTheory.Polynomial.Dickson` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_dual {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card (Module.Dual (ZMod 2) V) = Nat.card V := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have : Finite (Module.Dual (ZMod 2) V) := Module.finite_of_finite (ZMod 2)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V),
    Subspace.dual_finrank_eq]
  exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)).symm

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem gl_apply_inv_apply (g : LinearMap.GeneralLinearGroup (ZMod 2) V) (x : V) :
    (g : V →ₗ[ZMod 2] V) (((g⁻¹ : LinearMap.GeneralLinearGroup (ZMod 2) V) : V →ₗ[ZMod 2] V) x) = x := by
  have := congrArg (fun u : V →ₗ[ZMod 2] V => u x) (Units.mul_inv g)
  exact this

theorem gl_apply_ne_zero (g : LinearMap.GeneralLinearGroup (ZMod 2) V) {v : V} (hv : v ≠ 0) :
    (g : V →ₗ[ZMod 2] V) v ≠ 0 := by
  have h := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V g).map_ne_zero_iff.mpr hv
  rwa [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv] at h

theorem gl_inv_apply (m : LinearMap.GeneralLinearGroup (ZMod 2) V) (x : V) :
    ((m⁻¹ : LinearMap.GeneralLinearGroup (ZMod 2) V) : Module.End (ZMod 2) V)
      ((m : Module.End (ZMod 2) V) x) = x := by
  rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_apply_eq_self]

theorem i285_ext {x y : LinearMap.GeneralLinearGroup (ZMod 2) V}
    (h : ∀ v, (x : V →ₗ[ZMod 2] V) v = (y : V →ₗ[ZMod 2] V) v) : x = y :=
  Units.ext (LinearMap.ext h)

theorem sub_one_apply (α : V ≃ₗ[ZMod 2] V) (v : V) :
    ((α : V →ₗ[ZMod 2] V) - 1) v = α v - v :=
  rfl

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {x : V ≃ₗ[ZMod 2] V}

omit [FiniteDimensional (ZMod 2) V] in
theorem s12_mem_fixSpace_pow {v : V} (hx1 : x v = v) (k : ℕ) : (x ^ k) v = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, hx1, ih]

end

section

open Module Subgroup
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem eq_one_of_forall_apply_eq {g : V ≃ₗ[ZMod 2] V} (hg : ∀ v : V, g v = v) : g = 1 :=
  LinearEquiv.ext hg

end

section

open Module Subgroup
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {b : V ≃ₗ[ZMod 2] V}

theorem pow_three_apply (hb3 : b ^ 3 = 1) (v : V) : b (b (b v)) = v := by
  have h := congrArg (fun e : V ≃ₗ[ZMod 2] V => e v) hb3
  simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp] at h
  exact h

end

section

open Module Submodule
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
theorem mul_self_apply {τ : V ≃ₗ[ZMod 2] V} (hττ : τ * τ = 1) (v : V) :
    τ (τ v) = v := by
  rw [← mul_apply_eq_comp, hττ]
  rfl

end

section

open Subgroup
variable {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]

theorem one_apply_two (v : U) : (1 : U ≃ₗ[ZMod 2] U) v = v := rfl

end

section

open scoped commutatorElement
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem inv_mul_apply (g : V ≃ₗ[ZMod 2] V) (v : V) : g⁻¹ (g v) = v :=
  g.symm_apply_apply v

theorem mul_inv_apply (g : V ≃ₗ[ZMod 2] V) (v : V) : g (g⁻¹ v) = v :=
  g.apply_symm_apply v

end

section

open scoped Classical in
lemma g71_simple_card {p : ℕ} (hp : p.Prime) {M G : Type} [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] [Nontrivial M] [Group G] [Finite G]
    (ψ : G →* (M ≃ₗ[ZMod 2] M))
    (hcomm : ∀ g h : G, ψ g * ψ h = ψ h * ψ g) (hexp : ∀ g : G, g ^ p = 1)
    (hsimple : ∀ N : Submodule (ZMod 2) M, (∀ g : G, ∀ x ∈ N, ψ g x ∈ N) → N = ⊥ ∨ N = ⊤) :
    Nat.card ψ.range ≤ p := by
  let E : (M ≃ₗ[ZMod 2] M) → Module.End (ZMod 2) M := fun e => (e : M →ₗ[ZMod 2] M)
  have hEmul : ∀ e f : M ≃ₗ[ZMod 2] M, E (e * f) = E e * E f := fun e f => by
    apply LinearMap.ext
    intro x
    rfl
  have hE1 : E 1 = 1 := by
    apply LinearMap.ext
    intro x
    rfl
  let S : Set (Module.End (ZMod 2) M) := {r | ∃ g : G, r = E (ψ g)}
  have hScomm : S.Pairwise Commute := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ _
    show E (ψ g) * E (ψ h) = E (ψ h) * E (ψ g)
    rw [← hEmul, ← hEmul, hcomm g h]
  let : CommRing (Subring.closure S) :=
    haveI : IsMulCommutative (Subring.closure S) := Subring.isMulCommutative_closure hScomm
    IsMulCommutative.instCommRing
  have hRS : ∀ r ∈ S, ∀ a : Subring.closure S,
      (a : Module.End (ZMod 2) M) * r = r * (a : Module.End (ZMod 2) M) := by
    intro r hr a
    have hc := mul_comm a (⟨r, Subring.subset_closure hr⟩ : Subring.closure S)
    have := congrArg Subtype.val hc
    simpa using this
  have hnzd : NoZeroDivisors (Subring.closure S) := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hab' : (a : Module.End (ZMod 2) M) * (b : Module.End (ZMod 2) M) = 0 := by
      have := congrArg Subtype.val hab
      simpa using this
    have hker : ∀ g : G, ∀ x ∈ LinearMap.ker (a : Module.End (ZMod 2) M),
        ψ g x ∈ LinearMap.ker (a : Module.End (ZMod 2) M) := by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hc := hRS (E (ψ g)) ⟨g, rfl⟩ a
      have := congrArg (fun r : Module.End (ZMod 2) M => r x) hc
      simp only [mul_apply_eq_comp] at this
      rw [hx, map_zero] at this
      exact this
    rcases hsimple _ hker with hbot | htop
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      have hbx : (b : Module.End (ZMod 2) M) x ∈ LinearMap.ker (a : Module.End (ZMod 2) M) := by
        rw [LinearMap.mem_ker]
        have := congrArg (fun r : Module.End (ZMod 2) M => r x) hab'
        simpa [mul_apply_eq_comp] using this
      rw [hbot, Submodule.mem_bot] at hbx
      simpa using hbx
    · exfalso
      apply ha
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      have hx : x ∈ LinearMap.ker (a : Module.End (ZMod 2) M) := by
        rw [htop]
        exact Submodule.mem_top
      rw [LinearMap.mem_ker] at hx
      simpa using hx
  have : NoZeroDivisors (Subring.closure S) := hnzd
  have : IsDomain (Subring.closure S) := NoZeroDivisors.to_isDomain _
  let f : Polynomial (Subring.closure S) := Polynomial.X ^ p - Polynomial.C 1
  have hf0 : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hp.pos 1
  have hfdeg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C 1
  let rts : Finset (Subring.closure S) := f.roots.toFinset
  have hrts : ∀ r : Subring.closure S, r ^ p = 1 → r ∈ rts := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp [f, hr]
  have hcardrts : rts.card ≤ p := by
    calc rts.card ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = p := hfdeg
  have hmemS : ∀ x ∈ ψ.range, E (x : M ≃ₗ[ZMod 2] M) ∈ Subring.closure S := by
    intro x hx
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hx
    exact Subring.subset_closure ⟨g, rfl⟩
  have hEpow : ∀ g : G, ∀ n : ℕ, E (ψ g) ^ n = E (ψ g ^ n) := by
    intro g n
    induction n with
    | zero => rw [pow_zero, pow_zero, hE1]
    | succ n ih => rw [pow_succ, pow_succ, ih, hEmul]
  have hpowE : ∀ x ∈ ψ.range, E (x : M ≃ₗ[ZMod 2] M) ^ p = 1 := by
    intro x hx
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hx
    have hgp : ψ g ^ p = 1 := by rw [← map_pow, hexp g, map_one]
    rw [hEpow, hgp, hE1]
  let F : ψ.range → rts := fun x =>
    ⟨⟨E (x.1 : M ≃ₗ[ZMod 2] M), hmemS x.1 x.2⟩, hrts _ (Subtype.ext (by
      simpa using hpowE x.1 x.2))⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    have h1 : E (x.1 : M ≃ₗ[ZMod 2] M) = E (y.1 : M ≃ₗ[ZMod 2] M) := by
      have := congrArg (fun r : rts => (r.1 : Module.End (ZMod 2) M)) hxy
      exact this
    apply Subtype.ext
    apply LinearEquiv.ext
    intro m
    exact congrArg (fun f : Module.End (ZMod 2) M => f m) h1
  have hle : Nat.card ψ.range ≤ Nat.card rts := Nat.card_le_card_of_injective F hFinj
  have hrtsc : Nat.card rts = rts.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

lemma ggQ2s08ar_inv_le_line_absurd {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (R : Subgroup (V ≃ₗ[ZMod 3] V)) (xv : V)
    (hxmove : ¬ ∀ a ∈ R, ∀ u ∈ Submodule.span (ZMod 3) {xv},
      a u ∈ Submodule.span (ZMod 3) {xv})
    (S : Submodule (ZMod 3) V) (hS0 : S ≠ ⊥)
    (hSR : ∀ a ∈ R, ∀ u ∈ S, a u ∈ S)
    (hSle : S ≤ Submodule.span (ZMod 3) {xv}) : False := by
  obtain ⟨u, huS, hu0⟩ := (Submodule.ne_bot_iff S).mp hS0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSle huS)
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hu0
    rw [← hc, hc0, zero_smul]
  have hxvS : xv ∈ S := by
    have hmem := S.smul_mem c⁻¹ huS
    rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hmem
    exact hmem
  have hspanle : Submodule.span (ZMod 3) {xv} ≤ S :=
    (Submodule.span_singleton_le_iff_mem xv S).mpr hxvS
  have hSeq : S = Submodule.span (ZMod 3) {xv} := le_antisymm hSle hspanle
  apply hxmove
  intro a ha u hu
  rw [← hSeq]
  exact hSR a ha u (by rw [hSeq]; exact hu)

lemma ggQ2s08at_mem_span_map {V V' : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup V'] [Module (ZMod 3) V'] (κ : V ≃ₗ[ZMod 3] V') (y : V) (v : V') :
    v ∈ Submodule.span (ZMod 3) {κ y} ↔ κ.symm v ∈ Submodule.span (ZMod 3) {y} := by
  have hmap : (Submodule.span (ZMod 3) {y}).map κ.toLinearMap =
      Submodule.span (ZMod 3) {κ y} := by
    rw [Submodule.map_span]
    simp
  rw [← hmap, Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, hzv⟩
    have hzv' : κ.symm v = z := by
      rw [← hzv]
      exact LinearEquiv.symm_apply_apply κ z
    simpa [hzv'] using hz
  · intro hv
    exact ⟨κ.symm v, hv, by simp⟩

theorem ggQ2s08k4_mono_data_eq
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {N : ℕ}
    (f : Module.Basis (Fin N) (ZMod 3) V)
    {g : V ≃ₗ[ZMod 3] V} {σ τ : Equiv.Perm (Fin N)} {ε δ : Fin N → ZMod 3}
    (hε : ∀ i, ε i ≠ 0) (_hδ : ∀ i, δ i ≠ 0)
    (hg : ∀ i, g (f i) = ε i • f (σ i)) (hh : ∀ i, g (f i) = δ i • f (τ i)) :
    σ = τ ∧ ε = δ := by
  have hrepr : ∀ (a b : Fin N) (c : ZMod 3),
      f.repr (c • f a) b = c * (if a = b then 1 else 0) := by
    intro a b c
    simp [map_smul, smul_eq_mul, Finsupp.single_apply, eq_comm]
  have hστ : ∀ i, σ i = τ i := by
    intro i
    by_contra h
    have h1 : f.repr (g (f i)) (σ i) = ε i := by
      rw [hg i, hrepr, ite_eq_left rfl, mul_one]
    have h2 : f.repr (g (f i)) (σ i) = 0 := by
      rw [hh i, hrepr, ite_eq_right (Ne.symm h), mul_zero]
    rw [h1] at h2
    exact hε i h2
  have hεδ : ε = δ := by
    funext i
    have h1 : f.repr (g (f i)) (σ i) = ε i := by
      rw [hg i, hrepr, ite_eq_left rfl, mul_one]
    have h2 : f.repr (g (f i)) (σ i) = δ i := by
      rw [hh i, hrepr, ← hστ i, ite_eq_left rfl, mul_one]
    rw [h1] at h2
    exact h2
  exact ⟨Equiv.ext hστ, hεδ⟩

lemma ggQ2xBCt_map_span_singleton {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (τ : V ≃ₗ[ZMod 3] W) (a : V) :
    Submodule.map τ.toLinearMap (Submodule.span (ZMod 3) {a}) =
      Submodule.span (ZMod 3) {τ a} := by
  rw [Submodule.map_span]
  simp

lemma ggTrE_range_reflection {U : Type} [AddCommGroup U] [Module (ZMod 3) U] {ι : Type}
    (h : ι → U) (α : ι → Module.Dual (ZMod 3) U) (s : ι → U ≃ₗ[ZMod 3] U)
    (hs : ∀ i v, s i v = v - α i v • h i) :
    Set.range s = {t : U ≃ₗ[ZMod 3] U | ∃ j, ∀ v, t v = v - α j v • h j} := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, hs i⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, LinearEquiv.ext fun v => by rw [hj v, hs j v]⟩

lemma ggWAutN_equivFun_basis {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    {m : ℕ} (b : Module.Basis (Fin m) (ZMod 3) V) (i : Fin m) :
    b.equivFun (b i) = (Pi.single i (1 : ZMod 3) : Fin m → ZMod 3) := by
  ext j
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun hj => h hj.symm)]

theorem hdRo7CLinAux_coord_apply {p : ℕ} [Fact p.Prime] {n : ℕ}
    (a : (Fin (n + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (n + 1) → ZMod p))
    (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ZMod p)
    (ha : ∀ i, a (Pi.basisFun (ZMod p) (Fin (n + 1)) i) =
      c i • Pi.basisFun (ZMod p) (Fin (n + 1)) (σ i))
    (g : Fin (n + 1) → ZMod p) (i : Fin (n + 1)) :
    (a g) (σ i) = c i * g i := by
  have hg : g = ∑ j, g j • Pi.basisFun (ZMod p) (Fin (n + 1)) j := by
    conv_lhs => rw [← Module.Basis.sum_repr (Pi.basisFun (ZMod p) (Fin (n + 1))) g]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.basisFun_repr]
  have h1 : a g = ∑ j, g j • (c j • Pi.basisFun (ZMod p) (Fin (n + 1)) (σ j)) := by
    conv_lhs => rw [hg]
    simp only [map_sum, map_smul, ha]
  rw [h1, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same]
    ring
  · intro j _ hj
    rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply,
      Pi.single_eq_of_ne (by exact fun h => hj (σ.injective h).symm)]
    simp
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem instFiniteDualZModOfNatNat_cFSG {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Finite (Module.Dual (ZMod 2) M) :=
  Finite.of_injective (fun f : Module.Dual (ZMod 2) M => (f : M → ZMod 2)) DFunLike.coe_injective

lemma l05nK42b_equivFun_b
    {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) V) (k : Fin n) :
    b.equivFun (b k) = Pi.single k 1 := by
  funext j
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  by_cases h : k = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm)]

lemma l05nOB_refl_invol {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (r : V ≃ₗ[ZMod p] V) {h : V} {α : Module.Dual (ZMod p) V}
    (hr : ∀ v, r v = v - α v • h) (hα : α h = 2) : r * r = 1 := by
  ext v
  rw [mul_apply_eq_comp, hr (r v), hr v]
  have hαv : α (v - α v • h) = -α v := by
    rw [map_sub, map_smul, hα, smul_eq_mul]
    ring
  rw [hαv, neg_smul]
  abel

lemma l6km_ext_basis {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) M) {e₁ e₂ : M ≃ₗ[ZMod p] M}
    (h : ∀ k, e₁ (b k) = e₂ (b k)) : e₁ = e₂ := by
  apply LinearEquiv.ext
  intro v
  have h' : (e₁ : M →ₗ[ZMod p] M) = (e₂ : M →ₗ[ZMod p] M) := by
    apply Module.Basis.ext
    exact h
  exact congrArg (fun f : M →ₗ[ZMod p] M => f v) h'

theorem lna_sq {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {Λ : Type} (s : Λ → V ≃ₗ[ZMod p] V) (h : Λ → V) (α : Λ → Module.Dual (ZMod p) V)
    (hs : ∀ i v, s i v = v - α i v • h i) (hα : ∀ i, α i (h i) = 2) (i : Λ) :
    s i * s i = 1 := by
  refine LinearEquiv.ext fun v => ?_
  rw [mul_apply_eq_comp, hs i (s i v), hs i v, map_sub, map_smul, hα]
  change _ = v
  simp only [smul_eq_mul]
  module

lemma s16t_l4f_basisFun_linearCombination {m : ℕ} (w : Fin m → ZMod 2) :
    Fintype.linearCombination (ZMod 2) (Pi.basisFun (ZMod 2) (Fin m)) w = w := by
  rw [Fintype.linearCombination_apply]
  conv_rhs => rw [← Module.Basis.sum_repr (Pi.basisFun (ZMod 2) (Fin m)) w]
  simp

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem gl_one_apply (v : V) :
    ((1 : LinearMap.GeneralLinearGroup (ZMod 2) V) : V →ₗ[ZMod 2] V) v = v :=
  rfl

theorem i285_mul_apply (x y : LinearMap.GeneralLinearGroup (ZMod 2) V) (v : V) :
    ((x * y : LinearMap.GeneralLinearGroup (ZMod 2) V) : V →ₗ[ZMod 2] V) v =
      (x : V →ₗ[ZMod 2] V) ((y : V →ₗ[ZMod 2] V) v) :=
  rfl

end

section

open Module
variable {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] [Module.Finite (ZMod 2) Y]

omit [Module.Finite (ZMod 2) Y] in
theorem exists_linearEquiv_apply_eq {y₀ y : Y} (hy₀ : y₀ ≠ 0) (hy : y ≠ 0) :
    ∃ τ : Y ≃ₗ[ZMod 2] Y, τ y₀ = y := by
  let f := (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) Y y₀ hy₀).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) Y y hy)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨y₀, Submodule.mem_span_singleton_self y₀⟩
  have h2 : f ⟨y₀, Submodule.mem_span_singleton_self y₀⟩ =
      ⟨y, Submodule.mem_span_singleton_self y⟩ := by
    simp only [f, LinearEquiv.trans_apply]
    rw [← LinearEquiv.toSpanNonzeroSingleton_one (ZMod 2) Y y₀ hy₀, LinearEquiv.symm_apply_apply,
      LinearEquiv.toSpanNonzeroSingleton_one]
  rw [← h1, h2]

end

section

open Module Subgroup
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {b : V ≃ₗ[ZMod 2] V}

theorem zpow_apply_of_apply_eq {v : V} (hv : b v = v) (k : ℤ) : (b ^ k) v = v := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [add_comm, zpow_one_add, mul_apply_eq_comp, ih, hv]
  | pred i ih =>
    have hv' : b⁻¹ v = v := by
      calc b⁻¹ v = b⁻¹ (b v) := by rw [hv]
        _ = v := b.symm_apply_apply v
    rw [zpow_sub_one, mul_apply_eq_comp, hv', ih]

end

section

open scoped commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem cube_apply' {e : V ≃ₗ[ZMod 2] V} (h3 : e ^ 3 = 1) (v : V) : e (e (e v)) = v := by
  have : (e ^ 3) v = v := by rw [h3]; rfl
  simpa [pow_succ, mul_apply_eq_comp] using this

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

theorem ne_zero_of_pairing (hp : p ≠ 2) {a : U} {φ : Module.Dual (ZMod p) U}
    (hφ : φ a = 2) : a ≠ 0 := by
  intro h
  have h2 : (2 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 2 hp
  rw [h, map_zero] at hφ
  exact h2 hφ.symm

lemma sum_smul_coord_apply {m : ℕ} (f : Module.Basis (Fin m) (ZMod p) U)
    (κ : Fin m → ZMod p) (i : Fin m) : (∑ j, κ j • f.coord j) (f i) = κ i := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    rw [ite_eq_right hij, mul_zero]
  · intro hi; simp at hi

end

section

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem exists_dual_one_of_notMem {W : Submodule (ZMod p) V} {x : V} (hx : x ∉ W) :
    ∃ f : Module.Dual (ZMod p) V, f x = 1 ∧ ∀ y ∈ W, f y = 0 := by
  obtain ⟨ψ, hψx, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(ψ x)⁻¹ • ψ, ?_, fun y hy => ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψx]
  · have h : ψ y ∈ W.map ψ := Submodule.mem_map_of_mem hy
    rw [hψ, Submodule.mem_bot] at h
    rw [LinearMap.smul_apply, h, smul_zero]

end

section

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Module.Finite (ZMod p) W]

omit [Module.Finite (ZMod p) W] in
theorem repr_sum_smul {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) W)
    (ρ : Fin n → ZMod p) (i : Fin n) : f.repr (∑ j, ρ j • f j) i = ρ i := by
  have h1 : f.repr (∑ j, ρ j • f j) = ∑ j, Finsupp.single j (ρ j) := by
    simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single]
  rw [h1, sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij; rw [ite_eq_right hij.symm]
  · intro hi; simp at hi

end

end

end CFSG

end

namespace CFSG.StandardType

public lemma ggQ2xBCt_span_eq_map_iff {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (τ : V ≃ₗ[ZMod 3] W) (a b : V) :
    (Submodule.span (ZMod 3) {a} = Submodule.span (ZMod 3) {b}) ↔
      (Submodule.span (ZMod 3) {τ a} = Submodule.span (ZMod 3) {τ b}) := by
  constructor
  · intro h
    rw [← ggQ2xBCt_map_span_singleton τ a, ← ggQ2xBCt_map_span_singleton τ b, h]
  · intro h
    have h' := congrArg (Submodule.map (τ.symm : W ≃ₗ[ZMod 3] V).toLinearMap) h
    simpa [Submodule.map_span] using h'

end CFSG.StandardType

namespace CFSG.StandardType

public lemma l05nOB_closure_preserves {p N : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {h : Fin (N - 1) → V} {α : Fin (N - 1) → Module.Dual (ZMod p) V}
    (r : Fin (N - 1) → (V ≃ₗ[ZMod p] V)) (hr : ∀ i v, r i v = v - α i v • h i)
    (hii : ∀ i, α i (h i) = 2) :
    ∀ g ∈ Subgroup.closure (Set.range r),
      (∀ v ∈ Submodule.span (ZMod p) (Set.range h), g v ∈ Submodule.span (ZMod p) (Set.range h)) ∧
      (∀ v ∈ Submodule.span (ZMod p) (Set.range h),
        g⁻¹ v ∈ Submodule.span (ZMod p) (Set.range h)) := by
  intro g hg
  refine Subgroup.closure_induction (p := fun x _ =>
    (∀ v ∈ Submodule.span (ZMod p) (Set.range h), x v ∈ Submodule.span (ZMod p) (Set.range h)) ∧
    (∀ v ∈ Submodule.span (ZMod p) (Set.range h),
      x⁻¹ v ∈ Submodule.span (ZMod p) (Set.range h))) ?_ ?_ ?_ ?_ hg
  · intro x hx
    obtain ⟨i, rfl⟩ := hx
    have hinv : (r i)⁻¹ = r i := by
      rw [inv_eq_iff_mul_eq_one]
      exact l05nOB_refl_invol (r i) (hr i) (hii i)
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [hr i v]
      exact Submodule.sub_mem _ hv (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · intro v hv
      rw [hinv, hr i v]
      exact Submodule.sub_mem _ hv (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · refine ⟨?_, ?_⟩
    · intro v hv; simpa using hv
    · intro v hv; simpa using hv
  · intro x y hx hy ihx ihy
    refine ⟨?_, ?_⟩
    · intro v hv
      exact ihx.1 (y v) (ihy.1 v hv)
    · intro v hv
      rw [mul_inv_rev]
      exact ihy.2 (x⁻¹ v) (ihx.2 v hv)
  · intro x hx ih
    refine ⟨?_, ?_⟩
    · exact ih.2
    · intro v hv
      rw [inv_inv]
      exact ih.1 v hv

end CFSG.StandardType
