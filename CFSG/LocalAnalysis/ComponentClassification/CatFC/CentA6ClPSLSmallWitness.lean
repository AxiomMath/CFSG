module

public import CFSG.LocalAnalysis.ComponentClassification.CatFC.CentA6Witness
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBProjectiveInvolutionQuotient
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.ComponentClassification.CatFC.PSLSmall

open Subgroup CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank Matrix
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.CatalogueBHigherLinearAction
open CFSG.ComponentClassification.CatalogueBProjectiveInvolution
  (ordinaryCentralizerScalar ordinaryCentralizerProjection)

noncomputable def slHomOfPerfect {Q : Type*} [Group Q] (hQ : commutator Q = ⊤) {n : ℕ} {K : Type}
    [Field K] (f : Q →* GL (Fin n) K) : Q →* SpecialLinearGroup (Fin n) K :=
  (CatalogueBGeneralLinear.rangeEquivSpecialLinear n K).toMonoidHom.comp
    (f.codRestrict (CatalogueBGeneralLinear.specialLinearRange n K) (fun g => by
      rw [CatalogueBGeneralLinear.specialLinearRange_eq_detKernel]
      exact PSLA6.det_eq_one_of_perfect hQ f g))

theorem toGL_slHomOfPerfect {Q : Type*} [Group Q] (hQ : commutator Q = ⊤) {n : ℕ} {K : Type}
    [Field K] (f : Q →* GL (Fin n) K) (g : Q) :
    SpecialLinearGroup.toGL (slHomOfPerfect hQ f g) = f g :=
  CatalogueBGeneralLinear.rangeEquivSpecialLinear_toGL n K _

section Witness

variable {n : ℕ} {K : Type} [Field K] [Finite K]

abbrev slToPsl (n : ℕ) (K : Type) [Field K] :
    SpecialLinearGroup (Fin n) K →* ProjectiveSpecialLinearGroup (Fin n) K :=
  QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K))

theorem psl_witness {σ : MulAut (ProjectiveSpecialLinearGroup (Fin n) K)}
    {D : Subgroup ↥(fixedSubgroup σ)} (h : A6Hyp σ D) {Q : Type} [Group Q] [Finite Q]
    (hQ : commutator Q = ⊤) (ψ : Q →* SpecialLinearGroup (Fin n) K)
    (hfix : ∀ g, σ (slToPsl n K (ψ g)) = slToPsl n K (ψ g)) {k : ℕ}
    (hk : Nat.card ((slToPsl n K).comp ψ).ker ≤ k) : Nat.card Q ≤ 360 * k := by
  let φ : Q →* ↥(fixedSubgroup σ) :=
    ((slToPsl n K).comp ψ).codRestrict (fixedSubgroup σ) (fun g => hfix g)
  have hker : φ.ker = ((slToPsl n K).comp ψ).ker := by
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      exact congrArg Subtype.val hg
    · intro hg
      exact Subtype.ext hg
  exact h.perfect_card_le_mul φ hQ (by rw [hker]; exact hk)

end Witness

theorem lt_card_SL_of_three_le {t : ℕ} {K : Type*} [Field K] [Finite K] (ht : 3 ≤ t)
    (hK : 3 ≤ Nat.card K) : 720 * t < Nat.card (SpecialLinearGroup (Fin t) K) := by
  refine lt_of_lt_of_le (lt_three_pow_mul_two_pow ht) (le_trans ?_ (card_SL_ge t (by omega)))
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hK _) (Nat.pow_le_pow_left (by omega) _)

section Inner

variable {n : ℕ} {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem fixed_of_centralizer {Q : Type} [Group Q] (hQ : commutator Q = ⊤) (A : GL (Fin n) K)
    (χ : Q →* Subgroup.centralizer ({A} : Set (GL (Fin n) K))) (g : Q) :
    innerDiagonalAction n K A
        (slToPsl n K (slHomOfPerfect hQ ((Subgroup.centralizer ({A} : Set (GL (Fin n) K))).subtype.comp χ) g)) =
      slToPsl n K (slHomOfPerfect hQ ((Subgroup.centralizer ({A} : Set (GL (Fin n) K))).subtype.comp χ) g) := by
  rw [innerDiagonalAction_mk]
  congr 1
  apply SpecialLinearGroup.toGL_injective
  rw [toGL_slConjugation, toGL_slHomOfPerfect]
  exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp (χ g).2).symm

theorem inner_factor_card_le {A : GL (Fin n) K}
    {D : Subgroup ↥(fixedSubgroup (innerDiagonalAction n K A))}
    (h : A6Hyp (innerDiagonalAction n K A) D) {r s : ℕ} (hs : 1 ≤ s)
    (e : Subgroup.centralizer ({A} : Set (GL (Fin n) K)) ≃* GL (Fin r) K × GL (Fin s) K)
    (hsc : ∀ c : Kˣ, e (ordinaryCentralizerScalar A c) =
      (GeneralLinearGroup.scalar (Fin r) c, GeneralLinearGroup.scalar (Fin s) c))
    (hperf : commutator (SpecialLinearGroup (Fin r) K) = ⊤) :
    Nat.card (SpecialLinearGroup (Fin r) K) ≤ 360 := by
  let χ : SpecialLinearGroup (Fin r) K →* Subgroup.centralizer ({A} : Set (GL (Fin n) K)) :=
    e.symm.toMonoidHom.comp ((MonoidHom.inl _ _).comp SpecialLinearGroup.toGL)
  let f := (Subgroup.centralizer ({A} : Set (GL (Fin n) K))).subtype.comp χ
  let ψ := slHomOfPerfect hperf f
  have hψGL : ∀ g, SpecialLinearGroup.toGL (ψ g) = (χ g).val := fun g =>
    toGL_slHomOfPerfect hperf f g
  have hker : ((slToPsl n K).comp ψ).ker = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have h1 : ψ g ∈ Subgroup.center (SpecialLinearGroup (Fin n) K) :=
      (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hg)
    have h2 : (χ g).val ∈ Subgroup.center (GL (Fin n) K) := by
      rw [← hψGL]
      exact (Matrix.SpecialLinearGroup.toGL_mem_center_iff _).mpr h1
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h2
    obtain ⟨c, hc⟩ := h2
    have h3 : χ g = ordinaryCentralizerScalar A c := Subtype.ext hc.symm
    have h4 : e (χ g) = (SpecialLinearGroup.toGL g, 1) := by simp [χ]
    rw [h3, hsc] at h4
    have h5 := Prod.mk.inj h4
    have hc1 : c = 1 := ivk95l_scalar_eq_one hs h5.2
    have h6 : SpecialLinearGroup.toGL g = 1 := by
      rw [← h5.1, hc1, map_one]
    exact Subgroup.mem_bot.mpr (SpecialLinearGroup.toGL_injective (by rw [h6, map_one]))
  have := psl_witness h hperf ψ (fun g => fixed_of_centralizer hperf A χ g) (k := 1)
    (by rw [hker]; simp)
  simpa using this

end Inner

end CFSG.ComponentClassification.CatFC.PSLSmall
