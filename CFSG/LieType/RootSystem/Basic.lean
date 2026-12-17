module

public import Mathlib.GroupTheory.Coxeter.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Matrix
import CFSG.Mathlib.Algebra.Module.Submodule.LinearMap

public section

namespace CFSG.LieType.RootSystem

variable {I : Type} [Fintype I] [DecidableEq I]

@[expose] def coroot (A : Matrix I I ℤ) (i : I) : (I → ℤ) →ₗ[ℤ] ℤ :=
  ∑ j, A i j • LinearMap.proj j

omit [DecidableEq I] in
theorem coroot_apply (A : Matrix I I ℤ) (i : I) (v : I → ℤ) :
    coroot A i v = ∑ j, A i j * v j := by
  simp [coroot]

theorem coroot_single (A : Matrix I I ℤ) (i j : I) : coroot A i (Pi.single j 1) = A i j := by
  simp [coroot_apply, Pi.single_apply]

@[expose] def reflection (A : Matrix I I ℤ) (i : I) : Module.End ℤ (I → ℤ) :=
  LinearMap.id - (coroot A i).smulRight (Pi.single i 1)

theorem reflection_apply (A : Matrix I I ℤ) (i : I) (v : I → ℤ) :
    reflection A i v = v - (∑ j, A i j * v j) • Pi.single i 1 := by
  simp [reflection, coroot_apply]

theorem reflection_apply_coroot (A : Matrix I I ℤ) (i : I) (v : I → ℤ) :
    reflection A i v = v - coroot A i v • Pi.single i 1 := by
  simp [reflection]

theorem reflection_apply_of_ne (A : Matrix I I ℤ) {i k : I} (h : k ≠ i) (v : I → ℤ) :
    reflection A i v k = v k := by
  simp [reflection_apply_coroot, h]

theorem coroot_reflection {A : Matrix I I ℤ} {i : I} (h : A i i = 2) (v : I → ℤ) :
    coroot A i (reflection A i v) = -coroot A i v := by
  rw [reflection_apply_coroot, map_sub, map_zsmul, coroot_single, h]
  simp only [smul_eq_mul]
  ring

theorem reflection_single_self {A : Matrix I I ℤ} {i : I} (h : A i i = 2) :
    reflection A i (Pi.single i 1) = -Pi.single i 1 := by
  rw [reflection_apply_coroot, coroot_single, h]
  module

theorem reflection_mul_self {A : Matrix I I ℤ} {i : I} (h : A i i = 2) :
    reflection A i * reflection A i = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, reflection_apply_coroot A i (reflection A i v), coroot_reflection h,
    reflection_apply_coroot, one_apply_eq_self]
  simp

section RankTwo

def pair (i j : I) : ℤ × ℤ →ₗ[ℤ] (I → ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight (Pi.single i 1) +
    (LinearMap.snd ℤ ℤ ℤ).smulRight (Pi.single j 1)

omit [Fintype I] in
theorem pair_apply (i j : I) (z : ℤ × ℤ) :
    pair i j z = z.1 • Pi.single i 1 + z.2 • Pi.single j 1 := by
  simp [pair]

theorem reflection_pair_left {A : Matrix I I ℤ} {i : I} (j : I) (h : A i i = 2) (z : ℤ × ℤ) :
    reflection A i (pair i j z) = pair i j (-z.1 - A i j * z.2, z.2) := by
  rw [pair_apply, reflection_apply_coroot, map_add, map_zsmul, map_zsmul, coroot_single,
    coroot_single, h, pair_apply]
  module

theorem reflection_pair_right {A : Matrix I I ℤ} (i : I) {j : I} (h : A j j = 2) (z : ℤ × ℤ) :
    reflection A j (pair i j z) = pair i j (z.1, -z.2 - A j i * z.1) := by
  rw [pair_apply, reflection_apply_coroot, map_add, map_zsmul, map_zsmul, coroot_single,
    coroot_single, h, pair_apply]
  module

private def rot (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := ((a * b - 1) * z.1 + a * z.2, -b * z.1 - z.2)

private theorem reflection_mul_reflection_pair {A : Matrix I I ℤ} {i j : I} (hi : A i i = 2)
    (hj : A j j = 2) (z : ℤ × ℤ) :
    (reflection A i * reflection A j) (pair i j z) = pair i j (rot (A i j) (A j i) z) := by
  rw [mul_apply_eq_comp, reflection_pair_right i hj, reflection_pair_left j hi]
  simp only [rot]
  congr 2 <;> ring

private theorem pow_pair {A : Matrix I I ℤ} {i j : I} (hi : A i i = 2) (hj : A j j = 2) (k : ℕ)
    (z : ℤ × ℤ) :
    ((reflection A i * reflection A j) ^ k) (pair i j z) =
      pair i j ((rot (A i j) (A j i))^[k] z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, reflection_mul_reflection_pair hi hj,
      Function.iterate_succ_apply']

private theorem pow_eq_one_of_sum {A : Matrix I I ℤ} {i j : I} (hi : A i i = 2) (hj : A j j = 2)
    (m : ℕ) (hm : ∀ z : ℤ × ℤ, ∑ k ∈ Finset.range m, (rot (A i j) (A j i))^[k] z = 0) :
    (reflection A i * reflection A j) ^ m = 1 := by
  refine LinearMap.ext fun v => ?_
  have hv : (reflection A i * reflection A j) v - v =
      pair i j (-coroot A i (reflection A j v), -coroot A j v) := by
    rw [mul_apply_eq_comp, reflection_apply_coroot A i, reflection_apply_coroot A j,
      pair_apply]
    simp only [neg_smul]
    abel
  rw [one_apply_eq_self, ← sub_eq_zero, ← coboundary_pow, hv, LinearMap.sum_apply]
  simp only [pow_pair hi hj]
  rw [← map_sum, hm, map_zero]

private theorem int_pair_cases {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) (hab : a = 0 ↔ b = 0)
    (h : a * b ∈ ({0, 1, 2, 3} : Set ℤ)) :
    (a = 0 ∧ b = 0) ∨ (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = -2) ∨ (a = -2 ∧ b = -1) ∨
      (a = -1 ∧ b = -3) ∨ (a = -3 ∧ b = -1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  have h3 : a * b ≤ 3 := by omega
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp_all
  have hb' : b < 0 := lt_of_le_of_ne hb fun h => absurd (hab.mpr h) ha'.ne
  have hab1 : -3 ≤ a := by nlinarith
  have hab2 : -3 ≤ b := by nlinarith
  interval_cases a <;> interval_cases b <;> simp_all

end RankTwo

/-! The Coxeter matrix of a Cartan matrix with the entries `TauCeti.coxeterOrder (A i j * A j i)`, copied from
TauCeti 8b658d3 (`TauCeti.coxeterMatrixOfCartanMatrix`). TauCeti d91980b replaced it by
`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix`, which needs `DecidableEq` and has a different entry API;
this copy keeps the construction every root-system file here is written against. -/

section OfCartanMatrix

/-- **The Coxeter matrix read off a Cartan matrix.** The entry at a pair of nodes is the Coxeter
order `TauCeti.coxeterOrder` of their Cartan product; on the diagonal that is `1`, a node having
Cartan product `4` with itself.

Only two properties of the matrix are used, and both are hypotheses here: its diagonal entries are
`2`, and off the diagonal its Cartan products lie in `{0, 1, 2, 3}`, the four values that name a
dihedral order. It is the construction behind `TauCeti.coxeterMatrixOfBase`, applied to the Cartan
matrix of a base, and behind `TauCeti.DynkinType.coxeterMatrix`, applied to a standard Cartan
matrix in the Bourbaki numbering.

The body is not exposed: `CFSG.LieType.RootSystem.coxeterMatrixOfCartanMatrix_apply` is the entry API. -/
def coxeterMatrixOfCartanMatrix {B : Type*} (A : Matrix B B ℤ) (hdiag : ∀ i, A i i = 2)
    (hmem : ∀ i j, i ≠ j → A i j * A j i ∈ ({0, 1, 2, 3} : Set ℤ)) : CoxeterMatrix B where
  M := .of fun i j ↦ TauCeti.coxeterOrder (A i j * A j i)
  isSymm := by
    ext i j
    simp [Matrix.transpose_apply, mul_comm]
  diagonal i := by simp [hdiag i]
  off_diagonal i j hij := by
    have := TauCeti.two_le_coxeterOrder (hmem i j hij)
    simp only [Matrix.of_apply]
    omega

-- `(rfl)`, not `rfl`: the body of `coxeterMatrixOfCartanMatrix` is deliberately left unexposed, and
-- the parenthesised form keeps this proof out of the exported definitional-equality check.
/-- The entry of the Coxeter matrix of a Cartan matrix at a pair of nodes is `TauCeti.coxeterOrder` applied
to the product of the two Cartan entries. -/
@[simp]
lemma coxeterMatrixOfCartanMatrix_apply {B : Type*} (A : Matrix B B ℤ) (hdiag : ∀ i, A i i = 2)
    (hmem : ∀ i j, i ≠ j → A i j * A j i ∈ ({0, 1, 2, 3} : Set ℤ)) (i j : B) :
    coxeterMatrixOfCartanMatrix A hdiag hmem i j = TauCeti.coxeterOrder (A i j * A j i) := (rfl)

/-- **Two distinct nodes carry the Coxeter entry `2` exactly when the Cartan entry between them
vanishes**, provided the zero pattern of the Cartan matrix is symmetric: the product of the two
entries then vanishes exactly when the first of them does. On the diagonal both sides fail. -/
lemma coxeterMatrixOfCartanMatrix_apply_eq_two_iff {B : Type*} (A : Matrix B B ℤ)
    (hdiag : ∀ i, A i i = 2) (hmem : ∀ i j, i ≠ j → A i j * A j i ∈ ({0, 1, 2, 3} : Set ℤ))
    (hsymm : ∀ i j, A i j = 0 → A j i = 0) {i j : B} :
    coxeterMatrixOfCartanMatrix A hdiag hmem i j = 2 ↔ A i j = 0 := by
  rw [coxeterMatrixOfCartanMatrix_apply, TauCeti.coxeterOrder_eq_two_iff, mul_eq_zero]
  exact or_iff_left_iff_imp.mpr (hsymm j i)

end OfCartanMatrix

variable {A : Matrix I I ℤ} (hA : TauCeti.IsFiniteType A)

omit [DecidableEq I] in
include hA in
omit [Fintype I] in
theorem cartan_pair_cases {i j : I} (hij : i ≠ j) :
    (A i j = 0 ∧ A j i = 0) ∨ (A i j = -1 ∧ A j i = -1) ∨ (A i j = -1 ∧ A j i = -2) ∨
      (A i j = -2 ∧ A j i = -1) ∨ (A i j = -1 ∧ A j i = -3) ∨ (A i j = -3 ∧ A j i = -1) :=
  int_pair_cases (hA.isGeneralizedCartan.offDiag_nonpos _ _ hij) (hA.isGeneralizedCartan.offDiag_nonpos _ _ hij.symm)
    (hA.isGeneralizedCartan.zero_comm _ _) (hA.apply_mul_apply_mem_of_ne hij)

abbrev coxeterMatrix : CoxeterMatrix I :=
  coxeterMatrixOfCartanMatrix A hA.isGeneralizedCartan.diag fun _ _ h => hA.apply_mul_apply_mem_of_ne h

theorem isLiftable : (coxeterMatrix hA).IsLiftable (reflection A) := by
  intro i j
  simp only [coxeterMatrix, coxeterMatrixOfCartanMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [hA.isGeneralizedCartan.diag, (by norm_num : (2 : ℤ) * 2 = 4), TauCeti.coxeterOrder_four, pow_one]
    exact reflection_mul_self (hA.isGeneralizedCartan.diag i)
  refine pow_eq_one_of_sum (hA.isGeneralizedCartan.diag i) (hA.isGeneralizedCartan.diag j) _ ?_
  rcases cartan_pair_cases hA hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ <;>
  · rw [h1, h2]
    intro z
    norm_num [Finset.sum_range_succ, Function.iterate_succ_apply', rot]
    ext <;> simp <;> ring

@[expose] noncomputable def weylAction : (coxeterMatrix hA).Group →* Module.End ℤ (I → ℤ) :=
  (coxeterMatrix hA).toCoxeterSystem.lift ⟨reflection A, isLiftable hA⟩

theorem weylAction_simple (i : I) :
    weylAction hA ((coxeterMatrix hA).toCoxeterSystem.simple i) = reflection A i :=
  (coxeterMatrix hA).toCoxeterSystem.lift_apply_simple (isLiftable hA) i

@[expose] def roots (D : Set I) : Set (I → ℤ) :=
  {γ | ∃ (w : (coxeterMatrix hA).Group) (i : I), γ = weylAction hA w (Pi.single i 1)} ∪
    {γ | ∃ (w : (coxeterMatrix hA).Group), ∃ i ∈ D, γ = 2 • weylAction hA w (Pi.single i 1)}

theorem weylAction_mul_apply (w w' : (coxeterMatrix hA).Group) (v : I → ℤ) :
    weylAction hA (w * w') v = weylAction hA w (weylAction hA w' v) := by
  rw [map_mul, mul_apply_eq_comp]

theorem weylAction_inv_apply_apply (w : (coxeterMatrix hA).Group) (v : I → ℤ) :
    weylAction hA w⁻¹ (weylAction hA w v) = v := by
  rw [← weylAction_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self]

theorem weylAction_apply_inv_apply (w : (coxeterMatrix hA).Group) (v : I → ℤ) :
    weylAction hA w (weylAction hA w⁻¹ v) = v := by
  rw [← weylAction_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]

theorem weylAction_apply_injective (w : (coxeterMatrix hA).Group) :
    Function.Injective (weylAction hA w) := fun u v h => by
  rw [← weylAction_inv_apply_apply hA w u, h, weylAction_inv_apply_apply]

theorem weylAction_single_ne_zero (w : (coxeterMatrix hA).Group) (i : I) :
    weylAction hA w (Pi.single i 1) ≠ 0 := by
  rw [← map_zero (weylAction hA w), Ne, (weylAction_apply_injective hA w).eq_iff]
  simp

theorem weylAction_simple_single (i : I) :
    weylAction hA ((coxeterMatrix hA).toCoxeterSystem.simple i) (Pi.single i 1) =
      -Pi.single i 1 := by
  rw [weylAction_simple, reflection_single_self (hA.isGeneralizedCartan.diag i)]

theorem weylAction_simple_apply_of_ne (i : I) (v : I → ℤ) {j : I} (h : j ≠ i) :
    weylAction hA ((coxeterMatrix hA).toCoxeterSystem.simple i) v j = v j := by
  rw [weylAction_simple, reflection_apply_of_ne A h]

end CFSG.LieType.RootSystem

end

namespace CFSG.HardMathSupport.Curtis.UnitaryLevi

end CFSG.HardMathSupport.Curtis.UnitaryLevi

namespace CFSG.HardMathSupport.Dickson.Bal207.OrthFix

public theorem _root_.CFSG.RankThree.GF2n.Smith81.factorization_two_eq_of_odd {N a u : ℕ} (hN : N = 2 ^ a * u) (hu : Odd u) :
    N.factorization 2 = a := by
  subst hN
  have hu0 : u ≠ 0 := fun h => by
    rw [h] at hu
    exact (by decide : ¬ Odd 0) hu
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hu0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat, add_zero]

end CFSG.HardMathSupport.Dickson.Bal207.OrthFix

namespace CFSG
open Matrix
variable {K : Type} [Field K]

public theorem inv_mul_mulVec (A : GL (Fin 3) K) (w : Fin 3 → K) :
    ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ ((A : Matrix (Fin 3) (Fin 3) K) *ᵥ w) =
      w := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

end CFSG

namespace CFSG.GH74.L5U5
open Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem scalar_neg_one_eq (n : ℕ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : Fˣ) : GL (Fin n) F) = -1 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one, Units.val_neg,
    Units.val_one, map_neg, map_one]

end CFSG.GH74.L5U5

namespace CFSG

public theorem sixK_k7_aux_four_mul_lt (n : ℕ) (hn : 2 ≤ n) : 4 * n < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    linarith

end CFSG

namespace CFSG.LieType.Universal.Spin
variable (n : ℕ)

public theorem mul_single (f : Fin n → ℤ) (a : Fin n) (x : ℤ) :
    (fun b => f b * (Pi.single a x : Fin n → ℤ) b) = Pi.single a (f a * x) := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb]

end CFSG.LieType.Universal.Spin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_exists_ne_zero_ne_one {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 2 ≤ a) (hK : Nat.card K = 2 ^ a) : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hlt : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK]
    have h2 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    have h3 : 2 < 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset K))
    (t := Finset.univ) hlt
  have hc' : c ≠ 0 ∧ c ≠ 1 := by simpa using hc
  exact ⟨c, hc'.1, hc'.2⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem casegamma_card_le_three_of_cyclic {B : Subgroup G} (hB : IsCyclic B)
    (hB3 : ∀ x ∈ B, x ^ 3 = 1) : Nat.card B ≤ 3 := by
  obtain ⟨g, hg⟩ := hB.exists_generator
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  have : g ^ 3 = 1 := Subtype.ext (by simpa using hB3 g g.2)
  exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)

end CFSG

namespace CFSG.OddTranspositions

public theorem natCard_le_two_of_unique {X : Type*} [Group X] {F : Subgroup X}
    (h : ∀ y ∈ F, ∀ y' ∈ F, y ≠ 1 → y' ≠ 1 → y = y') : Nat.card F ≤ 2 := by
  classical
  by_cases hex : ∃ y₀ ∈ F, y₀ ≠ 1
  · obtain ⟨y₀, hy₀, hy₀1⟩ := hex
    have hsub : (F : Set X) ⊆ {1, y₀} := by
      intro y hy
      by_cases hy1 : y = 1
      · exact Or.inl hy1
      · exact Or.inr (h y hy y₀ hy₀ hy1 hy₀1)
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le 1 {y₀}).trans ?_
    rw [Set.ncard_singleton]
  · have hex' : ∀ y ∈ F, y = 1 := fun y hy => by
      by_contra h1
      exact hex ⟨y, hy, h1⟩
    have : F = ⊥ := (Subgroup.eq_bot_iff_forall F).mpr hex'
    rw [this, Subgroup.card_bot]
    norm_num

end CFSG.OddTranspositions

namespace CFSG.Quasithin.Z3Cg2
open scoped Matrix
variable {V : Type} [CommGroup V] {D : Subgroup (MulAut V)} {F : Type} [Field F] {d : ℕ} {ρ : ↥D →* Matrix.GeneralLinearGroup (Fin d) F}

public theorem rho_mul_self {y : MulAut V} (hy : y ∈ D) (h : y * y = 1) :
    (ρ ⟨y, hy⟩ : Matrix (Fin d) (Fin d) F) * (ρ ⟨y, hy⟩ : Matrix (Fin d) (Fin d) F) = 1 := by
  have h1 : (⟨y, hy⟩ : ↥D) * ⟨y, hy⟩ = 1 := Subtype.ext h
  have h2 : ρ ⟨y, hy⟩ * ρ ⟨y, hy⟩ = 1 := by rw [← map_mul, h1, map_one]
  have h3 := congrArg
    (fun u : Matrix.GeneralLinearGroup (Fin d) F => (u : Matrix (Fin d) (Fin d) F)) h2
  simpa using h3

end CFSG.Quasithin.Z3Cg2

namespace CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem subsingleton_sl_of_le_one {a : ℕ} (ha : a ≤ 1) : Subsingleton SL(a, F) := by
  interval_cases a
  · infer_instance
  · refine ⟨fun A B => Subtype.ext ?_⟩
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    have h1 := A.2
    have h2 := B.2
    rw [Matrix.det_unique] at h1 h2
    simp only [Fin.default_eq_zero] at h1 h2
    rw [h1, h2]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.EvenSporadicStandard.TwoB

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c1_factorization_two_pow_mul {a m : ℕ} (hm : ¬ 2 ∣ m) (hm0 : m ≠ 0) :
    (2 ^ a * m).factorization 2 = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hm0]
  simp [Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm]

end CFSG.EvenSporadicStandard.TwoB

namespace CFSG.Quasithin.Vol2.Ch10.SecA

public theorem two_pow_mul_odd_inj {n a u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ n * u = 2 ^ a * v) : n = a ∧ u = v := by
  have key : ∀ {n a u v : ℕ}, Odd u → 2 ^ n * u = 2 ^ a * v → n ≤ a → n = a := by
    intro n a u v hu h hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases k with _ | k
    · rfl
    · exfalso
      rw [h', pow_succ] at hu
      exact (Nat.not_even_iff_odd.mpr hu) ⟨2 ^ k * v, by ring⟩
  have hna : n = a := by
    rcases le_total n a with hle | hle
    · exact key hu h hle
    · exact (key hv h.symm hle).symm
  subst hna
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG

public theorem not_dvd_pow_pow_add_one {p a k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ¬ p ∣ (p ^ a) ^ k + 1 := by
  intro h
  have h1 : p ∣ (p ^ a) ^ k := by
    rw [← pow_mul]
    exact dvd_pow_self p (by positivity)
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h))

end CFSG

namespace CFSG.LieType.Universal.Spin
variable (n : ℕ)

public theorem _root_.CFSG.LieType.Universal.Symplectic.single_comp_swap (a p q : Fin n) (x : ℤ) :
    Pi.single a x ∘ Equiv.swap p q = Pi.single (Equiv.swap p q a) x := by
  rw [Pi.single_comp_equiv, Equiv.symm_swap]

end CFSG.LieType.Universal.Spin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive.Three

public theorem eq_three_of_dvd_six {c : ℕ} (hodd : Odd c) (h1 : c ≠ 1) (h6 : c ∣ 6) : c = 3 := by
  obtain ⟨k, rfl⟩ := hodd
  have hle : 2 * k + 1 ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  have hk : k ≤ 2 := by omega
  interval_cases k
  · exact absurd rfl h1
  · rfl
  · exact absurd h6 (by decide)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive.Three

namespace CFSG.Quasithin.Vol2.Ch11.SecO1
open scoped IsMulCommutative
variable {K : Type} [Field K]

public theorem exists_units_ne_one [Finite K] {n : ℕ} (hn : 2 ≤ n) (hK : Nat.card K = 2 ^ n) :
    ∃ c : Kˣ, c ≠ 1 := by
  obtain ⟨c, hc0, hc1⟩ := LocalAnalysis.UniquenessCase.PartTwo.s16h_exists_ne_zero_ne_one hn hK
  exact ⟨Units.mk0 c hc0, fun h => hc1 (by simpa using congrArg Units.val h)⟩

end CFSG.Quasithin.Vol2.Ch11.SecO1

namespace CFSG.Quasithin.H
open Matrix
open scoped Matrix
variable {K : Type} [Field K]

public theorem transvection_mulVec {d : ℕ} (i j : Fin d) (c : K) (v : Fin d → K) :
    Matrix.transvection i j c *ᵥ v = v + Pi.single i (c * v j) := by
  ext k
  simp only [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases hk : k = i
  · subst hk
    simp [Finset.sum_ite_eq]
  · simp [hk, Ne.symm hk]

end CFSG.Quasithin.H
