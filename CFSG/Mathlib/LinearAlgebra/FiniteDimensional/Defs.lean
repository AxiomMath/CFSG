module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Init.SizeOf
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.FiniteDimensional.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finrank_biSup_eq_sum {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type*} [DecidableEq ι] {W : ι → Submodule K V}
    (hW : iSupIndep W) (s : Finset ι) :
    Module.finrank K (⨆ i ∈ s, W i : Submodule K V) = ∑ i ∈ s, Module.finrank K (W i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hi]
    have hdisj : Disjoint (W i) (⨆ j ∈ s, W j) := by
      have := hW.disjoint_biSup (y := (s : Set ι)) (by simpa using hi)
      simpa using this
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (W i) (⨆ j ∈ s, W j)
    rw [hdisj.eq_bot, finrank_bot, add_zero, ih] at h3
    exact h3

theorem pow_finrank_eq_zero_of_isNilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : Module.End K V} (hf : IsNilpotent f) :
    f ^ Module.finrank K V = 0 := by
  have : Module.Free K V := Module.Free.of_divisionRing K V
  have hchar : LinearMap.charpoly f = Polynomial.X ^ Module.finrank K V :=
    (LinearMap.isNilpotent_iff_charpoly f).mp hf
  have h := LinearMap.aeval_self_charpoly f
  rw [hchar, map_pow, Polynomial.aeval_X] at h
  exact h

section

open Module
variable {F : Type*} {V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem eq_span_of_finrank_eq_one [FiniteDimensional F V] {E : Submodule F V}
    (hE : finrank F E = 1) {e : V} (he : e ∈ E) (he0 : e ≠ 0) : E = F ∙ e := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem e E).2 he) ?_
  rw [finrank_span_singleton he0, hE]

end

section

open Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_inf_ker_ge (U : Submodule K V) (φ : V →ₗ[K] K) :
    finrank K U ≤ finrank K ↥(U ⊓ LinearMap.ker φ) + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker φ)
  have hle := Submodule.finrank_le (U ⊔ LinearMap.ker φ)
  have hk := LinearMap.finrank_range_add_finrank_ker φ
  have hr := Submodule.finrank_le (LinearMap.range φ)
  rw [Module.finrank_self] at hr
  omega

theorem finrank_sup_eq_two_of_ne {Q Q' : Submodule K V} (hQ : finrank K Q = 1)
    (hQ' : finrank K Q' = 1) (hne : Q ≠ Q') : finrank K ↥(Q ⊔ Q') = 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq Q Q'
  have hle : finrank K ↥(Q ⊓ Q') ≤ 1 := hQ ▸ Submodule.finrank_mono inf_le_left
  have hne' : finrank K ↥(Q ⊓ Q') ≠ 1 := by
    intro h1
    have h₁ : Q ⊓ Q' = Q := Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hQ.symm)
    have h₂ : Q ⊓ Q' = Q' := Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hQ'.symm)
    exact hne (h₁.symm.trans h₂)
  omega

theorem finrank_sup_span_of_not_mem {U : Submodule K V} {v : V} (hv : v ∉ U) :
    finrank K ↥(U ⊔ K ∙ v) = finrank K U + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
  have hinf : U ⊓ K ∙ v = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨hwU, hwv⟩ := Submodule.mem_inf.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwv
    by_cases hc : c = 0
    · rw [hc, zero_smul]; exact Submodule.zero_mem _
    · exact absurd (by simpa [hc] using U.smul_mem c⁻¹ hwU) hv
  rw [hinf, finrank_bot, finrank_span_singleton hv0] at h
  omega

end

section

open Module
variable {K : Type} [Field K] [Finite K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Finite K] [CharP K 2] in
theorem finrank_le_finrank_inf_ker_add_one (W : Submodule K V) (φ : V →ₗ[K] K) :
    finrank K W ≤ finrank K ↥(W ⊓ LinearMap.ker φ) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker φ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : finrank K (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at this
  have h4 := Submodule.finrank_le (W ⊔ LinearMap.ker φ)
  omega

end

section

open Module in
theorem card_linearEquiv_of_card_two {F M : Type*} [Field F] [Finite F] [AddCommGroup M]
    [Module F M] [FiniteDimensional F M] (hF : Nat.card F = 2) :
    Nat.card (M ≃ₗ[F] M) = ∏ i : Fin (finrank F M), (2 ^ finrank F M - 2 ^ (i : ℕ)) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let b : Module.Basis (Fin (finrank F M)) F M := Module.finBasisOfFinrankEq F M rfl
  let e : GL (Fin (finrank F M)) F ≃* (M ≃ₗ[F] M) :=
    (Matrix.GeneralLinearGroup.toLin' b).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F M)
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ← Nat.card_eq_fintype_card, hF]

lemma commute_of_finrank_le_one {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (hW : Module.finrank E W ≤ 1)
    (u u' : LinearMap.GeneralLinearGroup E W) : Commute u u' := by
  rcases Nat.lt_or_ge (Module.finrank E W) 1 with h0 | h1
  · have : Subsingleton W := (Module.finrank_zero_iff (R := E)).mp (by omega)
    exact Units.ext (LinearMap.ext fun w => Subsingleton.elim _ _)
  · have hfr : Module.finrank E W = 1 := by omega
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hfr
    obtain ⟨a, ha⟩ := hv ((u : Module.End E W) v)
    obtain ⟨b, hb⟩ := hv ((u' : Module.End E W) v)
    have hu : ∀ t : E, (u : Module.End E W) (t • v) = (t * a) • v := fun t => by
      rw [map_smul, ← ha, smul_smul]
    have hu' : ∀ t : E, (u' : Module.End E W) (t • v) = (t * b) • v := fun t => by
      rw [map_smul, ← hb, smul_smul]
    refine Units.ext (LinearMap.ext fun w => ?_)
    obtain ⟨c, rfl⟩ := hv w
    change (u : Module.End E W) ((u' : Module.End E W) (c • v)) =
      (u' : Module.End E W) ((u : Module.End E W) (c • v))
    rw [hu', hu, hu, hu']
    congr 1
    ring

theorem exists_linearEquiv_apply_eq_of_ne {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : W ≃ₗ[F] W, g x = y := by
  let f : (F ∙ x) ≃ₗ[F] (F ∙ y) :=
    (LinearEquiv.toSpanNonzeroSingleton F W x hx).symm ≪≫ₗ
      (LinearEquiv.toSpanNonzeroSingleton F W y hy)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  rw [← h1]
  have h2 : (LinearEquiv.toSpanNonzeroSingleton F W x hx).symm
      ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    simp
  simp [f, h2]

lemma fepome_selfDual_blockBasis (K : Type) [Field K] (W : Type) [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (m' : ℕ) (Φ : W ≃ₗ[K] (Fin m' → K)) :
    ∃ bW : Module.Basis (Fin m') K W, ∀ i : Fin m', bW i = Φ.symm (Pi.single i 1) := by
  refine ⟨(Pi.basisFun K (Fin m')).map Φ.symm, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Pi.basisFun_apply]

lemma fepome_selfDual_blockBasis_linearCombination (K : Type) [Field K] (W : Type)
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (m' : ℕ) (Φ : W ≃ₗ[K] (Fin m' → K))
    (bW : Module.Basis (Fin m') K W) (hbW : ∀ i : Fin m', bW i = Φ.symm (Pi.single i 1)) :
    ∀ v : Fin m' → K, Φ (Fintype.linearCombination K (⇑bW) v) = v := by
  intro v
  rw [Fintype.linearCombination_apply]
  simp only [map_sum, map_smul]
  have hbWi : ∀ i, Φ (bW i) = Pi.single i 1 := by
    intro i
    rw [hbW i]
    exact Φ.apply_symm_apply _
  simp only [hbWi]
  funext j
  simp [Pi.single_apply, Finset.sum_apply]

lemma finrank_sup_of_disjoint {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {W1 W2 : Submodule K V}
    (h : Disjoint W1 W2) :
    Module.finrank K ↥(W1 ⊔ W2) = Module.finrank K ↥W1 + Module.finrank K ↥W2 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W1 W2
  have h2 : W1 ⊓ W2 = ⊥ := le_bot_iff.mp h.le_bot
  rw [h2, finrank_bot] at h1
  omega

theorem ggJSf2a_finrank_biSup_eq_sum {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] [DecidableEq ι] {S : ι → Submodule K M}
    (hS : iSupIndep S) (s : Finset ι) :
    Module.finrank K (⨆ i ∈ s, S i : Submodule K M) = ∑ i ∈ s, Module.finrank K (S i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdis : Disjoint (S a) (⨆ i ∈ s, S i) := hS.disjoint_biSup (by simpa using ha)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
    rw [hdis.eq_bot, finrank_bot, add_zero] at h
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    exact h

lemma ggJSt1_finrank_range_add {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (p q : Module.End k V) (hp : p * p = p) (hq : q * q = q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    Module.finrank k (LinearMap.range (p + q)) =
      Module.finrank k (LinearMap.range p) + Module.finrank k (LinearMap.range q) := by
  have hrange : LinearMap.range (p + q) = LinearMap.range p ⊔ LinearMap.range q := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      rw [LinearMap.add_apply]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (show p w ∈ LinearMap.range p from ⟨w, rfl⟩))
        (Submodule.mem_sup_right (show q w ∈ LinearMap.range q from ⟨w, rfl⟩))
    · apply sup_le
      · rintro v ⟨w, rfl⟩
        refine ⟨p w, ?_⟩
        rw [LinearMap.add_apply, ← mul_apply_eq_comp q p w, hqp, LinearMap.zero_apply,
          add_zero, ← mul_apply_eq_comp p p w, hp]
      · rintro v ⟨w, rfl⟩
        refine ⟨q w, ?_⟩
        rw [LinearMap.add_apply, ← mul_apply_eq_comp p q w, hpq, LinearMap.zero_apply,
          zero_add, ← mul_apply_eq_comp q q w, hq]
  have hbot : LinearMap.range p ⊓ LinearMap.range q = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨x, hx⟩ := hv.1
    obtain ⟨y, hy⟩ := hv.2
    have h1 : q (p x) = p x := by
      have hpx : p x = q y := by rw [hx, ← hy]
      rw [hpx, ← mul_apply_eq_comp, hq]
    have h2 : q (p x) = 0 := by
      rw [← mul_apply_eq_comp, hqp, LinearMap.zero_apply]
    rw [← hx, ← h1, h2]
  rw [hrange]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range p) (LinearMap.range q)
  rw [hbot, finrank_bot, add_zero] at h
  exact h

theorem gl65_exists_smul_of_finrank_le_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : Module.finrank K V ≤ 1) (f : V →ₗ[K] V) :
    ∃ r : K, f = r • (1 : V →ₗ[K] V) := by
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (fun v hv => ?_)
  have h := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h
  omega

open Polynomial Module in
theorem om9_exists_eigen {K : Type} [Field K] [Finite K] {V : Type} [AddCommGroup V] [Module
    K V] [FiniteDimensional K V] (hK : Nat.card K = 8) {g : V ≃ₗ[K] V} (hg : g ^ 7 = 1)
    {Y : Submodule K V} (hY : Y ≠ ⊥) (hYg : ∀ y ∈ Y, g y ∈ Y) :
    ∃ y ∈ Y, y ≠ 0 ∧ ∃ c : K, g y = c • y := by
  classical
  set f : Module.End K Y := g.toLinearMap.restrict hYg with hf
  have hpow : ∀ n : ℕ, ∀ y : Y, ((f ^ n) y : V) = (g ^ n) y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      rfl
  have hf8 : aeval f (X ^ 8 - X : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X]
    refine LinearMap.ext fun y => Subtype.ext ?_
    rw [LinearMap.sub_apply, Submodule.coe_sub, hpow 8, LinearMap.zero_apply,
      Submodule.coe_zero, pow_succ, hg, one_mul]
    exact sub_self _
  have hspl : (X ^ 8 - X : K[X]).Splits := by
    have := Polynomial.splits_X_pow_nat_card_sub_X (K := K)
    rwa [hK] at this
  have hne : (X ^ 8 - X : K[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.natDegree) h
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow] at this
    simp at this
  have hdvd : minpoly K f ∣ X ^ 8 - X := minpoly.dvd K f hf8
  have hms : (minpoly K f).Splits := hspl.of_dvd hne hdvd
  have : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hY
  have hdeg : (minpoly K f).degree ≠ 0 := by
    have := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) f)
    intro h
    rw [Polynomial.natDegree_eq_of_degree_eq_some h] at this
    exact lt_irrefl 0 this
  obtain ⟨c, hc⟩ := hms.exists_eval_eq_zero hdeg
  have hev : f.HasEigenvalue c := Module.End.hasEigenvalue_of_isRoot hc
  obtain ⟨y, hy⟩ := hev.exists_hasEigenvector
  refine ⟨y, y.2, fun h0 => hy.2 (Subtype.ext h0), c, ?_⟩
  have := congrArg Subtype.val hy.apply_eq_smul
  simpa [hf] using this

theorem sq_eq_zero_of_isNilpotent {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 2) {N : Module.End F V}
    (hN : IsNilpotent N) : N ^ 2 = 0 := by
  have h := (LinearMap.isNilpotent_iff_charpoly N).1 hN
  rw [hV] at h
  have h2 := LinearMap.aeval_self_charpoly N
  rw [h] at h2
  simpa using h2

open Module in
theorem sz5e1_ksu_three_fix {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (h2 : (2 : F) ≠ 0) (a b : V →ₗ[F] V) (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b = b * a) :
    finrank F V ≤ finrank F (LinearMap.ker (a - 1)) + finrank F (LinearMap.ker (b - 1)) +
      finrank F (LinearMap.ker (a * b - 1)) := by
  have hax : ∀ v, a (a v) = v := fun v => by
    simpa using congrArg (fun f : V →ₗ[F] V => f v) ha
  have hbx : ∀ v, b (b v) = v := fun v => by
    simpa using congrArg (fun f : V →ₗ[F] V => f v) hb
  have habx : ∀ v, a (b v) = b (a v) := fun v => by
    simpa using congrArg (fun f : V →ₗ[F] V => f v) hab
  have hc : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have hcov : (⊤ : Submodule F V) ≤
      LinearMap.ker (a - 1) ⊔ LinearMap.ker (b - 1) ⊔ LinearMap.ker (a * b - 1) := by
    intro w _
    set c : F := (2 : F)⁻¹ with hcdef
    set u : V := c • (w - a w) with hu
    have hau : a u = -u := by
      rw [hu, map_smul, map_sub, hax, ← smul_neg]
      congr 1
      abel
    have hbu : a (b u) = -b u := by
      rw [habx, hau, map_neg]
    have h1 : c • (w + a w) ∈ LinearMap.ker (a - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_smul, map_add, hax]
      simp [add_comm]
    have h2' : c • (u + b u) ∈ LinearMap.ker (b - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_smul, map_add, hbx]
      simp [add_comm]
    have h3 : c • (u - b u) ∈ LinearMap.ker (a * b - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, mul_apply_eq_comp, map_smul, map_sub, hbx,
        map_smul, map_sub, hau, hbu, one_apply_eq_self]
      simp only [smul_sub, smul_neg]
      abel
    have e1 : c • (u + b u) + c • (u - b u) = u := by
      rw [← smul_add]
      have : u + b u + (u - b u) = (2 : F) • u := by rw [two_smul]; abel
      rw [this, smul_smul, hc, one_smul]
    have e2 : c • (w + a w) + u = w := by
      rw [hu, ← smul_add]
      have : w + a w + (w - a w) = (2 : F) • w := by rw [two_smul]; abel
      rw [this, smul_smul, hc, one_smul]
    have hsum : w = (c • (w + a w) + c • (u + b u)) + c • (u - b u) := by
      rw [add_assoc, e1, e2]
    rw [hsum]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup h1 h2') h3
  calc finrank F V = finrank F (⊤ : Submodule F V) := (finrank_top F V).symm
    _ ≤ finrank F (LinearMap.ker (a - 1) ⊔ LinearMap.ker (b - 1) ⊔
          LinearMap.ker (a * b - 1) : Submodule F V) := Submodule.finrank_mono hcov
    _ ≤ finrank F (LinearMap.ker (a - 1) ⊔ LinearMap.ker (b - 1) : Submodule F V) +
          finrank F (LinearMap.ker (a * b - 1)) := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ (finrank F (LinearMap.ker (a - 1)) + finrank F (LinearMap.ker (b - 1))) +
          finrank F (LinearMap.ker (a * b - 1)) := by
        gcongr
        exact Submodule.finrank_add_le_finrank_add_finrank _ _

section

open Matrix
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

set_option linter.unusedSectionVars false in
theorem map_eq_of_forall (e : V ≃ₗ[K] V) (W : Submodule K V) (h : ∀ w ∈ W, e w ∈ W) :
    W.map (e : V →ₗ[K] V) = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun w hw => h w hw)
    (LinearEquiv.finrank_map_eq e W)

end

section

open Module
variable {K : Type*} [Field K] [CharP K 2] [Finite K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [CharP K 2] [Finite K] in
theorem finrank_inf_eq_one_of_ne {A A' : Submodule K V} (h2 : finrank K A = 2)
    (h2' : finrank K A' = 2) (hne : A ≠ A') (hbot : A ⊓ A' ≠ ⊥) : finrank K ↥(A ⊓ A') = 1 := by
  have hpos : 1 ≤ finrank K ↥(A ⊓ A') := Submodule.one_le_finrank_iff.mpr hbot
  have hle : finrank K ↥(A ⊓ A') ≤ 2 := h2 ▸ Submodule.finrank_mono inf_le_left
  by_contra h1
  have h22 : finrank K ↥(A ⊓ A') = 2 := by omega
  apply hne
  have e1 : A ⊓ A' = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h22, h2])
  have e2 : A ⊓ A' = A' := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h22, h2'])
  exact e1.symm.trans e2

end

section

open Module
variable {k : Type*} [Field k] {S : Type*} [AddCommGroup S] [Module k S] [Finite k] [FiniteDimensional k S]

end

section

open scoped commutatorElement
open Module
variable {K : Type} [Field K] [Finite K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finite_linearEquiv_self : Finite (V ≃ₗ[K] V) :=
  have : Finite V := Module.finite_of_finite K
  Finite.of_injective (fun e : V ≃ₗ[K] V => (e : V → V)) fun _ _ h => LinearEquiv.ext (congrFun h)

end

end

end CFSG

end

namespace CFSG.StandardType.ClassicalPosition

public lemma fepome_selfDual_coord_expansion (K : Type) [Field K] (W : Type) [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (m' : ℕ) (Φ : W ≃ₗ[K] (Fin m' → K)) (x : W) :
    Fintype.linearCombination K
      (fun i => (((Pi.basisFun K (Fin m')).map Φ.symm) i : W)) (Φ x) = x := by
  have hbW : ∀ i : Fin m', ((Pi.basisFun K (Fin m')).map Φ.symm) i = Φ.symm (Pi.single i 1) := by
    intro i
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact Φ.injective (fepome_selfDual_blockBasis_linearCombination K W m' Φ
    ((Pi.basisFun K (Fin m')).map Φ.symm) hbW (Φ x))

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalBlocks

public lemma ggOmW2_finrank_range_add_matrix {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {e e' : Matrix ι ι K} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (horth : e * e' = 0) (horth' : e' * e = 0) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (e + e'))) =
      Module.finrank K (LinearMap.range (Matrix.toLin' e)) +
        Module.finrank K (LinearMap.range (Matrix.toLin' e')) := by
  have hp : Matrix.toLin' e * Matrix.toLin' e = Matrix.toLin' e := by
    rw [Module.End.mul_eq_comp, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, he.eq]
  have hq : Matrix.toLin' e' * Matrix.toLin' e' = Matrix.toLin' e' := by
    rw [Module.End.mul_eq_comp, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, he'.eq]
  have hpq : Matrix.toLin' e * Matrix.toLin' e' = 0 := by
    rw [Module.End.mul_eq_comp, Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
      horth]
    exact map_zero Matrix.toLin'
  have hqp : Matrix.toLin' e' * Matrix.toLin' e = 0 := by
    rw [Module.End.mul_eq_comp, Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
      horth']
    exact map_zero Matrix.toLin'
  have hsum : Matrix.toLin' (e + e') = Matrix.toLin' e + Matrix.toLin' e' := map_add _ _ _
  rw [hsum]
  exact ggJSt1_finrank_range_add _ _ hp hq hpq hqp

end CFSG.StandardType.ClassicalBlocks

namespace CFSG.StandardType.ClassicalPosition

public lemma fepome_sesq_expansion {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {τ : K →+* K} (H : W →ₛₗ[τ] W →ₗ[K] K)
    (m : ℕ) (Φ : W ≃ₗ[K] (Fin m → K)) (x y : W) :
    H x y = ∑ c, ∑ d, τ ((Φ x) c) * H (Φ.symm (Pi.single c 1)) (Φ.symm (Pi.single d 1)) * (Φ y) d :=
        by
  let b : Fin m → W := fun i => ((Pi.basisFun K (Fin m)).map Φ.symm) i
  have hb : ∀ i, b i = Φ.symm (Pi.single i 1) := by
    intro i
    change ((Pi.basisFun K (Fin m)).map Φ.symm) i = Φ.symm (Pi.single i 1)
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
  have hx : x = ∑ c, (Φ x) c • b c := by
    conv_lhs => rw [← fepome_selfDual_coord_expansion K W m Φ x]
    rw [Fintype.linearCombination_apply]
  have hy : y = ∑ d, (Φ y) d • b d := by
    conv_lhs => rw [← fepome_selfDual_coord_expansion K W m Φ y]
    rw [Fintype.linearCombination_apply]
  conv_lhs => rw [hx, hy]
  have hH : H (∑ c, (Φ x) c • b c) = ∑ c, H ((Φ x) c • b c) := by rw [map_sum]
  rw [hH, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  have hHc : H (b c) (∑ d, (Φ y) d • b d) = ∑ d, H (b c) ((Φ y) d • b d) := by rw [map_sum]
  rw [hHc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [LinearMap.map_smul, smul_eq_mul]
  rw [hb c, hb d]
  ring

end CFSG.StandardType.ClassicalPosition
