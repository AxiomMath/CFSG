module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Subtype.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.PrimeField`

Lemmas about notions from `Mathlib.FieldTheory.PrimeField` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finite_gl {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Finite (V ≃ₗ[ZMod 2] V) :=
  Finite.of_injective (fun γ : V ≃ₗ[ZMod 2] V => (γ : V → V))
    (fun _ _ hab => LinearEquiv.ext (congrFun hab))

theorem ringChar_subfield_ne_two {K : Type} [Field K] (hK : ringChar K ≠ 2) (S : Subfield K) :
    ringChar S ≠ 2 := by
  intro h
  have h0 : ((2 : ℕ) : S) = 0 := by
    rw [← h]
    exact ringChar.Nat.cast_ringChar
  apply Ring.two_ne_zero hK
  have := congrArg S.subtype h0
  rw [map_natCast, map_zero] at this
  exact_mod_cast this

theorem zero_or_one_of_mem_card_two {F : Type} [Field F] {k : Subfield F} (hk : Nat.card k = 2) {c : F}
    (hc : c ∈ k) : c = 0 ∨ c = 1 := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (0 : k)).1 hk
  by_cases h0 : (⟨c, hc⟩ : k) = 0
  · exact Or.inl (congrArg Subtype.val h0)
  · exact Or.inr (congrArg Subtype.val ((hy _ h0).trans (hy 1 one_ne_zero).symm))

section

open Module
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

theorem char_two : (2 : Module.End (ZMod 2) E) = 0 := by
  have h : (2 : Module.End (ZMod 2) E) = algebraMap (ZMod 2) (Module.End (ZMod 2) E) 2 :=
    (map_ofNat (algebraMap (ZMod 2) (Module.End (ZMod 2) E)) 2).symm
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h, h2, map_zero]

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
theorem nu_coe_pow (x : V ≃ₗ[ZMod 2] V) (k : ℕ) :
    ((x ^ k : V ≃ₗ[ZMod 2] V) : Module.End (ZMod 2) V) = (x : Module.End (ZMod 2) V) ^ k :=
  map_pow LinearEquiv.automorphismGroup.toLinearMapMonoidHom x k

end

section

theorem addMonoidHom_smul {p n : ℕ} [Fact p.Prime]
    (M : (Fin n → ZMod p) →+ (Fin n → ZMod p)) (c : ZMod p) (x : Fin n → ZMod p) :
    M (c • x) = c • M x := by
  have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
  calc M (c • x) = M ((c.val : ZMod p) • x) := by rw [hc]
    _ = M ((c.val : ℕ) • x) := by rw [Nat.cast_smul_eq_nsmul (ZMod p) c.val x]
    _ = (c.val : ℕ) • M x := map_nsmul M c.val x
    _ = (c.val : ZMod p) • M x := by rw [Nat.cast_smul_eq_nsmul (ZMod p) c.val (M x)]
    _ = c • M x := by rw [hc]

theorem caseI_pair0_apply_cube {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (z : Module.End (ZMod 2) V) (hz3 : z ^ 3 = 1) (v : V) : z (z (z v)) = v := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_two, ← pow_succ, hz3,
    one_apply_eq_self]

theorem charP_two_of_subfield_card_two {K : Type} [Field K] {k : Subfield K}
    (hk : Nat.card k = 2) : CharP K 2 := by
  have hfin : Finite k := Nat.finite_of_card_ne_zero (by rw [hk]; norm_num)
  have := Fintype.ofFinite k
  have hq : Fintype.card k = 2 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have hc : CharP k (ringChar k) := ringChar.charP k
  obtain ⟨m, hpr, hm⟩ := FiniteField.card k (ringChar k)
  have hdvd : ringChar k ∣ 2 := by
    rw [hq] at hm
    rw [hm]
    exact dvd_pow_self _ m.ne_zero
  have h2 : ringChar k = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hdvd
  have : CharP k 2 := h2 ▸ hc
  exact charP_of_injective_ringHom (f := k.subtype) Subtype.val_injective 2

theorem exists_char_dvd_card (K : Type) [Field K] [Finite K] (L : Type) [Field L] [Algebra K L] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ CharP L ℓ ∧ ℓ ∣ Nat.card K := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨f, hℓ, hf⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hℓ⟩
  have hq : Nat.card K = ringChar K ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hf
  have : CharP K (ringChar K) := ringChar.charP K
  refine ⟨ringChar K, hℓ, charP_of_injective_algebraMap (algebraMap K L).injective _, ?_⟩
  rw [hq]
  exact dvd_pow_self _ f.ne_zero

theorem finite_linEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W] :
    Finite (W ≃ₗ[ZMod 2] W) :=
  Finite.of_injective (fun e : W ≃ₗ[ZMod 2] W => (e : W → W)) fun _ _ h =>
    LinearEquiv.ext (congrFun h)

lemma ggNineDepRowSymSuccAux_commute_coe {p n : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W]
    [Module (ZMod p) W] {Q : Subgroup (W ≃ₗ[ZMod p] W)}
    {e : Q ≃* Equiv.Perm (Fin n)} {x y : Q} (h : Commute (e x) (e y)) :
    Commute ((x : Q) : W ≃ₗ[ZMod p] W) ((y : Q) : W ≃ₗ[ZMod p] W) := by
  have h1 : x * y = y * x := e.injective (by
    rw [map_mul, map_mul]
    exact h)
  show (x : W ≃ₗ[ZMod p] W) * (y : W ≃ₗ[ZMod p] W) =
    (y : W ≃ₗ[ZMod p] W) * (x : W ≃ₗ[ZMod p] W)
  rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, h1]

lemma ggNineDepRowSymSuccAux_orderOf_e_coe {p n : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W]
    [Module (ZMod p) W] {Q : Subgroup (W ≃ₗ[ZMod p] W)}
    (e : Q ≃* Equiv.Perm (Fin n)) (x : Q) :
    orderOf (e x) = orderOf ((x : Q) : W ≃ₗ[ZMod p] W) := by
  rw [MulEquiv.orderOf_eq, Subgroup.orderOf_coe]

lemma ggQ2hD_eq_sum_single (x : Fin 6 → ZMod 3) :
    x = ∑ k, x k • Pi.single k 1 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma ggQ2nP2_finite_le {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Finite V] :
    Finite (V ≃ₗ[ZMod 3] V) :=
  Finite.of_injective (fun e : V ≃ₗ[ZMod 3] V => (e : V → V))
    (fun _e₁ _e₂ h => LinearEquiv.ext (fun x => congrFun h x))

theorem lr7sv_coe_pow {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (e : V ≃ₗ[ZMod 3] V) (n : ℕ) :
    ((e ^ n : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) = (e : V →ₗ[ZMod 3] V) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, LinearEquiv.coe_toLinearMap_one, Module.End.one_eq_id]
  | succ n ih => rw [pow_succ, pow_succ, LinearEquiv.coe_toLinearMap_mul, ih]

theorem lr7sv_linearEquiv_ext {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    {e f : V ≃ₗ[ZMod 3] V}
    (h : (e : V →ₗ[ZMod 3] V) = (f : V →ₗ[ZMod 3] V)) : e = f := by
  apply LinearEquiv.coe_injective
  funext v
  exact congrArg (fun m : V →ₗ[ZMod 3] V => m v) h

theorem pge_conj_sub_id {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (e : V ≃ₗ[ZMod p] W) (g : V ≃ₗ[ZMod p] V) :
    ((e.symm.trans (g.trans e) : W ≃ₗ[ZMod p] W) : W →ₗ[ZMod p] W) - LinearMap.id =
      e.toLinearMap.comp (((g : V →ₗ[ZMod p] V) - LinearMap.id).comp e.symm.toLinearMap) := by
  ext w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, map_sub,
    LinearEquiv.apply_symm_apply]

lemma pk4_pi_single_expand (y : Fin 9 → ZMod 3) :
    y = ∑ j : Fin 9, y j • (Pi.single j 1 : Fin 9 → ZMod 3) := by
  ext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp only [Pi.single_apply]
    rw [ite_eq_right (Ne.symm hj), mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem sevenLin_two_eq_zero {V : Type} [AddCommGroup V] [Module (ZMod 2) V] :
    (2 : Module.End (ZMod 2) V) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc (2 : Module.End (ZMod 2) V)
      = algebraMap (ZMod 2) (Module.End (ZMod 2) V) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [h, map_zero]

theorem zmod_smul_eq_nsmul (c : ZMod 3) (v : Fin 3 → ZMod 3) :
    c • v = c.val • v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]

section

open Module
variable {Q : Type} [AddCommGroup Q] [Module (ZMod 2) Q]

theorem end_add_self (x : Module.End (ZMod 2) Q) : x + x = 0 := by
  have : (2 : ZMod 2) = 0 := rfl
  rw [← two_smul (ZMod 2) x, this, zero_smul]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] [CharP K 2] {k : Type} [Field k] [Algebra K k] [CharP k 2]

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem dvd_of_forall_pow_eq {n : ℕ} (hK : Nat.card K = 2 ^ n) {b b' : ℕ} (hb : b ≤ b')
    (h : ∀ z : Kˣ, (algebraMap K k (z : K)) ^ b = (algebraMap K k (z : K)) ^ b') :
    (2 ^ n - 1) ∣ b' - b := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf γ = 2 ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_units, hK]
  have hinj : Function.Injective (Units.map (algebraMap K k).toMonoidHom) :=
    Units.map_injective (algebraMap K k).injective
  have hmod : orderOf (Units.map (algebraMap K k).toMonoidHom γ) = 2 ^ n - 1 :=
    (orderOf_injective _ hinj γ).trans hord
  have h2 : (Units.map (algebraMap K k).toMonoidHom γ) ^ b =
      (Units.map (algebraMap K k).toMonoidHom γ) ^ b' := by
    refine Units.ext ?_
    simpa using h γ
  rw [pow_eq_pow_iff_modEq, hmod] at h2
  exact (Nat.modEq_iff_dvd' hb).1 h2

end

section

open scoped commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {U : Submodule (ZMod 2) V} {Uc : Submodule (ZMod 2) V} (hc : IsCompl U Uc)

theorem exists_decomp_glue (hc : IsCompl U Uc) (x : V) : ∃ (u : U) (u' : Uc), x = (u : V) + (u' : V) := by
  have hx : x ∈ U ⊔ Uc := by rw [hc.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
  exact ⟨⟨y, hy⟩, ⟨z, hz⟩, hyz.symm⟩

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem i28_14_identB_finite_submodule [Finite V] : Finite (Submodule (ZMod 2) V) :=
  Finite.of_injective (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective

end

section

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

theorem natCard_lt_of_ne_top {U : Submodule (ZMod 2) W} (hU : U ≠ ⊤) :
    Nat.card U < Nat.card W := by
  have h : (↑U : Set W) ⊂ Set.univ := by
    rw [Set.ssubset_iff_subset_ne]
    exact ⟨Set.subset_univ _, by simpa using hU⟩
  simpa using Set.Finite.card_lt_card (Set.toFinite (Set.univ : Set W)) h

end

section

variable {k : Type} [Field k] [CharP k 2]

theorem mem_of_sq_mem_subfield [Finite k] (F : Subfield k) {x : k} (hx : x ^ 2 ∈ F) : x ∈ F := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hinj : Function.Injective (fun y : F => y ^ 2) := by
    intro a b hab
    have hab' : (a : k) ^ 2 = (b : k) ^ 2 := by simpa using congrArg Subtype.val hab
    apply Subtype.ext
    have h0 : ((a : k) - b) ^ 2 = 0 := by
      linear_combination hab' + ((b : k) ^ 2 - a * b) * h2
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj ⟨x ^ 2, hx⟩
  have hy' : (y : k) ^ 2 = x ^ 2 := by simpa using congrArg Subtype.val hy
  have h0 : ((y : k) - x) ^ 2 = 0 := by
    linear_combination hy' + (x ^ 2 - y * x) * h2
  rw [← sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)]
  exact y.2

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

theorem ker_conj_sub_one (g t : U ≃ₗ[ZMod p] U) :
    LinearMap.ker (((g * t * g⁻¹ : U ≃ₗ[ZMod p] U) : U →ₗ[ZMod p] U) - 1) =
      (LinearMap.ker ((t : U →ₗ[ZMod p] U) - 1)).map (g : U →ₗ[ZMod p] U) := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
    refine Submodule.mem_map.mpr ⟨g⁻¹ x, ?_, by simp⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have h := congrArg (fun y => g⁻¹ y) hx
    simpa [mul_apply_eq_comp] using h
  · rintro ⟨y, hy, hxy⟩
    have hy0 : ((t : U →ₗ[ZMod p] U) - 1) y = 0 := hy
    have hyt : t y = y := by
      simpa [LinearMap.sub_apply] using sub_eq_zero.mp hy0
    rw [← hxy, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    simp [hyt]

theorem le_of_eq_closure_insert {F H : Subgroup (U ≃ₗ[ZMod p] U)}
    {a : U ≃ₗ[ZMod p] U} (hF : F = Subgroup.closure (insert a (H : Set (U ≃ₗ[ZMod p] U)))) :
    H ≤ F := by
  rw [hF]
  exact fun h hh => Subgroup.subset_closure (Set.mem_insert_of_mem a hh)

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U]

omit [Module.Finite (ZMod p) U] in
lemma tfmd_orderOf_conj (k x : U ≃ₗ[ZMod p] U) : orderOf (k * x * k⁻¹) = orderOf x :=
  (SemiconjBy.orderOf_eq k (show k * x = k * x * k⁻¹ * k by group)).symm

omit [Module.Finite (ZMod p) U] in
lemma zs4h_comm_of_orderOf_two {x y : U ≃ₗ[ZMod p] U} (hx : x * x = 1) (hy : y * y = 1)
    (h : orderOf (x * y) = 2) : x * y = y * x := by
  have h1 : (x * y) * (x * y) = 1 := by
    have := pow_orderOf_eq_one (x * y)
    rwa [h, sq] at this
  have e1 : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right h1
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy] at e1
  exact e1.symm

omit [Module.Finite (ZMod p) U] in
lemma zs4n_orderOf_mul_comm (x y : U ≃ₗ[ZMod p] U) : orderOf (x * y) = orderOf (y * x) :=
  SemiconjBy.orderOf_eq y (show y * (x * y) = y * x * y by group)

end

end

end CFSG
