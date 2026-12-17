module

public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.IsAlgClosed.Basic`

Lemmas about notions from `Mathlib.FieldTheory.IsAlgClosed.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial in
open Module in
open Matrix in
theorem burnside_exists_common_eigenbasis_pow_three {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (h3 : (3 : K) ≠ 0) (E : Subgroup (GL ι K))
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hexp : ∀ x ∈ E, x ^ 3 = 1) :
    ∃ (b : Module.Basis ι K (ι → K)) (d : GL ι K → ι → K),
      ∀ x ∈ E, ∀ a, (x : Matrix ι ι K) *ᵥ b a = d x a • b a := by
  classical
  set f : E → Module.End K (ι → K) :=
    fun x => Matrix.toLinAlgEquiv' ((x : GL ι K) : Matrix ι ι K) with hfdef
  have hfcomm : ∀ i j, Commute (f i) (f j) := fun i j => by
    change Matrix.toLinAlgEquiv' _ * Matrix.toLinAlgEquiv' _ =
      Matrix.toLinAlgEquiv' _ * Matrix.toLinAlgEquiv' _
    rw [← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, hcomm _ i.2 _ j.2]
  have hf3 : ∀ i, f i ^ 3 = 1 := fun i => by
    change (Matrix.toLinAlgEquiv' _) ^ 3 = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hexp _ i.2, Units.val_one, map_one]
  have hsep : (X ^ 3 - C (1 : K)).Separable :=
    separable_X_pow_sub_C 1 (by exact_mod_cast h3) one_ne_zero
  have hss : ∀ i, (f i).IsSemisimple := fun i =>
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (by simp [hf3 i])
  set W : (E → K) → Submodule K (ι → K) := fun χ => ⨅ i, (f i).maxGenEigenspace (χ i) with hW
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hfcomm j i) φ)
  have htop : ⨆ χ, W χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun i j _ => hfcomm i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  set b₀ := hint.collectedBasis (fun χ => Module.finBasis K (W χ))
  let e := b₀.indexEquiv (Pi.basisFun K ι)
  refine ⟨b₀.reindex e, fun x a => if hx : x ∈ E then (e.symm a).1 ⟨x, hx⟩ else 0, ?_⟩
  intro x hx a
  have hmem : b₀.reindex e a ∈ W (e.symm a).1 := by
    rw [Module.Basis.reindex_apply]
    exact hint.collectedBasis_mem _ _
  have h1 : b₀.reindex e a ∈ (f ⟨x, hx⟩).maxGenEigenspace ((e.symm a).1 ⟨x, hx⟩) :=
    (Submodule.mem_iInf _).mp hmem ⟨x, hx⟩
  rw [(hss ⟨x, hx⟩).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff] at h1
  simp only [hx, ↓reduceDIte]
  rw [← h1]
  rfl

theorem exists_root_sq_add_self_add_one (L : Type) [Field L] [IsAlgClosed L] :
    ∃ ω : L, ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L)
    (by
      rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · simp
      · rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp)
  exact ⟨ω, by simpa using hω⟩

theorem exists_sq_add_self_add_one {L : Type} [Field L] [IsAlgClosed L] :
    ∃ μ : Lˣ, (μ : L) ^ 2 + μ + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L).degree ≠ 0 := by
    have h : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L).degree = 2 := by
      compute_degree!
    rw [h]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : z ^ 2 + z + 1 = 0 := by
    simpa [Polynomial.IsRoot] using hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz'
  exact ⟨Units.mk0 z hz0, by simpa using hz'⟩

theorem exists_unit_sq_ne_one_alg {L : Type} [Field L] [IsAlgClosed L] :
    ∃ u : Lˣ, u ^ 2 ≠ 1 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset L)
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  refine ⟨Units.mk0 c hc0, fun h => hc ?_⟩
  have h2 : c ^ 2 = 1 := by simpa using congrArg (fun x : Lˣ => (x : L)) h
  have h3 : (c - 1) * (c + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · simp [sub_eq_zero.1 h]
  · simp [eq_neg_of_add_eq_zero_left h]

theorem exists_zeta5 {L : Type} [Field L] [CharP L 2] [IsAlgClosed L] :
    ∃ ζ : Lˣ, orderOf ζ = 5 := by
  have : NeZero ((5 : ℕ) : L) := NeZero.of_not_dvd L (p := 2) (by norm_num)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L 5
  have hu : IsUnit ζ := hζ.isUnit (by norm_num)
  have hζu : IsPrimitiveRoot hu.unit 5 := IsPrimitiveRoot.coe_units_iff.1 (by simpa using hζ)
  exact ⟨hu.unit, hζu.eq_orderOf.symm⟩

section

open scoped Matrix
variable {L : Type} [Field L] [IsAlgClosed L]

theorem exists_zpow_root {d : ℤ} (hd : d ≠ 0) (c : Lˣ) : ∃ x : Lˣ, x ^ d = c := by
  have hroot : ∀ (n : ℕ), n ≠ 0 → ∀ c : Lˣ, ∃ x : Lˣ, x ^ n = c := fun n hn c => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (c : L) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hy
      exact c.ne_zero hy.symm
    exact ⟨Units.mk0 y hy0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hy])⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · obtain ⟨x, hx⟩ := hroot n (by rintro rfl; exact hd rfl) c
    exact ⟨x, by rw [zpow_natCast, hx]⟩
  · obtain ⟨x, hx⟩ := hroot n (by rintro rfl; exact hd rfl) c⁻¹
    exact ⟨x, by rw [zpow_neg, zpow_natCast, hx, inv_inv]⟩

end

section

open scoped MatrixGroups commutatorElement
variable {L : Type} [Field L] [CharP L 2]

omit [CharP L 2] in
theorem exists_omega [IsAlgClosed L] : ∃ ω : L, ω ^ 2 + ω + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L).degree = 2 := by
    compute_degree!
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial L)
    (by rw [hdeg]; norm_num)
  exact ⟨ω, by simpa using hω⟩

end

section

open scoped commutatorElement
variable {L : Type} [Field L]

theorem ggLieAut_exists_zpow_ne_one [IsAlgClosed L] {k : ℤ} (hk : k ≠ 0) : ∃ c : Lˣ, c ^ k ≠ 1 := by
  classical
  have hn : 0 < k.natAbs := Int.natAbs_pos.2 hk
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    ((Polynomial.nthRoots k.natAbs (1 : L)).toFinset ∪ {0})
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, Finset.mem_singleton] at hx
  have hx0 : x ≠ 0 := hx.2
  refine ⟨Units.mk0 x hx0, fun h => hx.1 ?_⟩
  rw [Polynomial.mem_nthRoots hn]
  have h' : (Units.mk0 x hx0) ^ k.natAbs = 1 := by
    rcases Int.natAbs_eq k with h1 | h1
    · rw [h1] at h; exact_mod_cast h
    · rw [h1, zpow_neg, inv_eq_one] at h; exact_mod_cast h
  have := congrArg Units.val h'
  simpa using this

end

section

variable {L : Type} [Field L]

theorem exists_unit_sq [IsAlgClosed L] (x : Lˣ) : ∃ y : Lˣ, y ^ 2 = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : L) (by norm_num : 0 < 2)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

end

section

variable {L : Type} [Field L] [CharP L 2] [IsAlgClosed L]

theorem card_rootsOfUnity_of_odd {m : ℕ} (hm : Odd m) : Nat.card (rootsOfUnity m L) = m := by
  have hm0 : (m : L) ≠ 0 := fun h => by
    have := (CharP.cast_eq_zero_iff L 2 m).1 h
    exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 this)
  have : NeZero m := ⟨hm.pos.ne'⟩
  have : NeZero (m : L) := ⟨hm0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  exact hζ.card_rootsOfUnity

end

end CFSG
