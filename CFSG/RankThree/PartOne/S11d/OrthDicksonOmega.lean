module

public import CFSG.RankThree.Classical.SteinbergBJOrthogonalHighWitt
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalModelAbelianization

public section

namespace CFSG.RankThree.PartOne.FieldFix

open Module QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.RankThree.OrthogonalInvolutions
open CFSG.RankThree.Classical2 (orthDerived)
open scoped commutatorElement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem orthDerived_le_omegaGroup [CharP K 2] [FiniteDimensional K V]
    (hQ : Q.polarBilin.Nondegenerate) : orthDerived Q ≤ omegaGroup Q hQ := by
  rw [orthDerived, Subgroup.commutator_le]
  intro g hg h hh
  have hk : (⟨⁅g, h⁆, Subgroup.commutator_le_self _
      (Subgroup.commutator_mem_commutator hg hh)⟩ :
      TauCeti.QuadraticMap.orthogonalGroup Q) ∈ (dicksonHom Q hQ).ker := by
    rw [MonoidHom.mem_ker]
    have : (⟨⁅g, h⁆, Subgroup.commutator_le_self _
        (Subgroup.commutator_mem_commutator hg hh)⟩ :
        TauCeti.QuadraticMap.orthogonalGroup Q) =
        ⁅(⟨g, hg⟩ : TauCeti.QuadraticMap.orthogonalGroup Q), ⟨h, hh⟩⁆ := rfl
    rw [this, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  rw [dicksonHom_ker, Subgroup.mem_subgroupOf] at hk
  exact hk

theorem omegaGroup_le_orthDerived [Finite K] [CharP K 2] [FiniteDimensional K V]
    (hQ : Q.polarBilin.Nondegenerate)
    (hT : ∃ T : Submodule K V, finrank K T = 3 ∧ ∀ x ∈ T, Q x = 0) :
    omegaGroup Q hQ ≤ orthDerived Q := by
  classical
  obtain ⟨hΩE, hgen⟩ := CFSG.RankThree.Classical.orthDerived_eq_and_le_closure hQ hT
  obtain ⟨P, r, hr, hP, -, -⟩ := CFSG.RankThree.Classical.exists_hypPair_tail_decomposition hQ hT
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨-, hcard⟩ := CFSG.LocalAnalysis.ComponentInitial.char_two_orthogonal_abelianization_bound
    h2 hQ (hP 0 1 (by omega) (by omega) (by omega)) hΩE.ge hgen
  have : Nontrivial V := by
    obtain ⟨T, hT3, -⟩ := hT
    exact Module.nontrivial_of_finrank_pos (R := K)
      (lt_of_lt_of_le (by norm_num : 0 < 3) (hT3 ▸ Submodule.finrank_le T))
  have : Finite V := Module.finite_of_finite K
  have : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun e : V ≃ₗ[K] V => (e : V → V))
    fun e₁ e₂ h => LinearEquiv.ext (congrFun h)
  have hΩO : omegaGroup Q hQ ≤ TauCeti.QuadraticMap.orthogonalGroup Q := omegaGroup_le Q hQ
  have hNΩ : orthDerived Q ≤ omegaGroup Q hQ := orthDerived_le_omegaGroup hQ
  have hmul := Subgroup.relIndex_mul_relIndex (orthDerived Q) (omegaGroup Q hQ)
    (TauCeti.QuadraticMap.orthogonalGroup Q) hNΩ hΩO
  rw [relIndex_omegaGroup Q hQ] at hmul
  have hsub : (orthDerived Q).subgroupOf (TauCeti.QuadraticMap.orthogonalGroup Q) =
      commutator (TauCeti.QuadraticMap.orthogonalGroup Q) := by
    rw [orthDerived, ← Subgroup.map_subtype_commutator]
    exact Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _
  have hNO : (orthDerived Q).relIndex (TauCeti.QuadraticMap.orthogonalGroup Q) ≤ 2 := by
    rw [Subgroup.relIndex, hsub]
    exact hcard
  have hne : (orthDerived Q).relIndex (omegaGroup Q hQ) ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact Subgroup.relIndex_eq_one.mp (by omega)

end CFSG.RankThree.PartOne.FieldFix

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open scoped commutatorElement
open Module
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal (reflect reflect_conj regular_quadMinus toLinEquiv toLinEquiv_apply statedOmega_eq_comap)

public theorem k328r3c_dickson {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [CharP K 2] {Q : QuadraticForm K V}
    (hQ : (polarBilin Q).Nondegenerate)
    (hT : ∃ T : Submodule K V, finrank K T = 3 ∧ ∀ x ∈ T, Q x = 0)
    {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) {a : V} (ha : Q a ≠ 0) :
    g ∈ CFSG.RankThree.Classical2.orthDerived Q ∨
      g * CFSG.ClassicalGroups.Orthogonal.reflect Q a ∈ CFSG.RankThree.Classical2.orthDerived Q := by
  let _ : Invertible (Q a) := invertibleOfNonzero ha
  have hr := TauCeti.QuadraticMap.reflection_mem_orthogonalGroup Q a
  have hmul := CFSG.RankThree.OrthogonalInvolutions.natCast_finrank_commSpace_mul hQ hg hr
  rw [CFSG.RankThree.OrthogonalInvolutions.finrank_commSpace_reflection hQ a, Nat.cast_one] at hmul
  rw [CFSG.ClassicalGroups.Orthogonal.reflect_eq_reflection]
  have hΩ := CFSG.RankThree.PartOne.FieldFix.omegaGroup_le_orthDerived hQ hT
  by_cases hev : Even (finrank K (CFSG.RankThree.OrthogonalInvolutions.commSpace g))
  · exact Or.inl (hΩ ⟨hg, hev⟩)
  · refine Or.inr (hΩ ⟨mul_mem hg hr, ?_⟩)
    rw [← ZMod.natCast_eq_zero_iff_even, hmul, ← Nat.cast_one, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff_even, Nat.even_add_one]
    exact hev

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.SeitzReduction.SymplecticPilot
open Subgroup
open Module
open QuadraticMap
open CFSG.RankThree.Classical2 (orthDerived)
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem nm_mem_orthDerived_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (hT : ∃ U : Submodule K V, finrank K U = 3 ∧ ∀ u ∈ U, Q u = 0) {p : ℕ} (hodd : Odd p)
    {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (hgp : g ^ p = 1) :
    g ∈ orthDerived Q := by
  refine CFSG.RankThree.PartOne.FieldFix.omegaGroup_le_orthDerived hQ hT
    (CFSG.RankThree.OrthogonalInvolutions.mem_omegaGroup.mpr ⟨hg, ?_⟩)
  have h2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  have hz : CFSG.RankThree.OrthogonalInvolutions.dicksonHom Q hQ ⟨g, hg⟩ = 1 := by
    have hzp : (CFSG.RankThree.OrthogonalInvolutions.dicksonHom Q hQ ⟨g, hg⟩) ^ p = 1 := by
      rw [← map_pow]
      have : (⟨g, hg⟩ : ↥(TauCeti.QuadraticMap.orthogonalGroup Q)) ^ p = 1 := Subtype.ext hgp
      rw [this, map_one]
    obtain ⟨k, hk⟩ := hodd
    have : (CFSG.RankThree.OrthogonalInvolutions.dicksonHom Q hQ ⟨g, hg⟩) ^ (2 * k + 1) =
        CFSG.RankThree.OrthogonalInvolutions.dicksonHom Q hQ ⟨g, hg⟩ := by
      rw [pow_succ, pow_mul, h2, one_pow, one_mul]
    rw [← this, ← hk]
    exact hzp
  rw [CFSG.RankThree.OrthogonalInvolutions.dicksonHom_apply, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff_even] at hz
  exact hz

end CFSG.SeitzReduction.SymplecticPilot

namespace CFSG.StandardType.ClassicalPosition

public theorem bmdual_finrank_commSpace_toLinEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Type) [Field F] (A : GL ι F) :
    Module.finrank F (CFSG.RankThree.OrthogonalInvolutions.commSpace
        (CFSG.ClassicalGroups.Orthogonal.toLinEquiv ι F A)) =
      (((A : Matrix ι ι F) - 1)).rank := by
  unfold CFSG.RankThree.OrthogonalInvolutions.commSpace
  have h1 : ((CFSG.ClassicalGroups.Orthogonal.toLinEquiv ι F A : (ι → F) ≃ₗ[F] (ι → F)) :
      (ι → F) →ₗ[F] (ι → F)) = (A : Matrix ι ι F).mulVecLin := by
    apply LinearMap.ext
    intro v
    exact CFSG.ClassicalGroups.Orthogonal.toLinEquiv_apply A v
  have h2 : (A : Matrix ι ι F).mulVecLin - 1 =
      ((A : Matrix ι ι F) - 1).mulVecLin := by
    apply LinearMap.ext
    intro v
    simp
  rw [h1, h2, Matrix.range_mulVecLin, Matrix.finrank_span_range_col]

end CFSG.StandardType.ClassicalPosition
