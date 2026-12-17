module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataBasic
public import CFSG.ClassicalGroups.Orthogonal.Basic

public noncomputable section

namespace CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear

open Matrix CatalogueBHigherLinearField CFSG.ClassicalGroups.Orthogonal
open CFSG.Assembly.LowTwoRank

universe u

variable {K : Type u} [Field K] {d : ℕ}

@[expose] def matrixConjugation (g : coordinateSemilinearGroup d K) :
    MulAut (GL (Fin d) K) :=
  (glFieldAut (Fin d) K g.right).trans (MulAut.conj g.left)

theorem matrixConjugation_apply (g : coordinateSemilinearGroup d K)
    (A : GL (Fin d) K) :
    matrixConjugation g A = g.left * glFieldAut (Fin d) K g.right A * g.left⁻¹ := rfl

theorem matrixConjugation_inl (g : coordinateSemilinearGroup d K)
    (A : GL (Fin d) K) :
    SemidirectProduct.inl (matrixConjugation g A) =
      g * SemidirectProduct.inl A * g⁻¹ := by
  apply SemidirectProduct.ext
  · simp [matrixConjugation, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
  · simp

@[expose] def matrixConjugationHom :
    coordinateSemilinearGroup d K →* MulAut (GL (Fin d) K) where
  toFun := matrixConjugation
  map_one' := by
    apply MulEquiv.ext
    intro A
    apply SemidirectProduct.inl_injective (φ := glFieldAut (Fin d) K)
    rw [matrixConjugation_inl]
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro A
    apply SemidirectProduct.inl_injective (φ := glFieldAut (Fin d) K)
    change SemidirectProduct.inl (matrixConjugation (g * h) A) =
      SemidirectProduct.inl (matrixConjugation g (matrixConjugation h A))
    rw [matrixConjugation_inl, matrixConjugation_inl, matrixConjugation_inl]
    group

theorem matrixConjugation_vector (g : coordinateSemilinearGroup d K)
    (A : GL (Fin d) K) (v : Fin d → K) :
    matrixLinearEquiv (matrixConjugation g A) v =
      coordinateSemilinearMap g
        (matrixLinearEquiv A ((coordinateSemilinearMap g).symm v)) := by
  have h := congrArg (fun x : coordinateSemilinearGroup d K => coordinateSemilinearMap x v)
    (matrixConjugation_inl g A)
  rw [coordinateSemilinearMap_mul, coordinateSemilinearMap_mul,
    coordinateSemilinearMap_inv] at h
  simpa [coordinateSemilinearMap, coordinateFieldMap] using h

@[expose] def matrixLinearIso :
    GL (Fin d) K ≃* ((Fin d → K) ≃ₗ[K] (Fin d → K)) :=
  GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K))

@[expose] def matrixIsometries (Q : QuadraticForm K (Fin d → K)) :
    Subgroup (GL (Fin d) K) :=
  (TauCeti.QuadraticMap.orthogonalGroup Q).comap matrixLinearIso.toMonoidHom

theorem mem_matrixIsometries_iff (Q : QuadraticForm K (Fin d → K))
    (A : GL (Fin d) K) :
    A ∈ matrixIsometries Q ↔ ∀ v, Q (matrixLinearEquiv A v) = Q v := by
  change matrixLinearEquiv A ∈ TauCeti.QuadraticMap.orthogonalGroup Q ↔ _
  exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff

theorem matrixConjugation_mem_isometries (Q : QuadraticForm K (Fin d → K))
    (g : similarityPairs Q) (A : GL (Fin d) K) (hA : A ∈ matrixIsometries Q) :
    matrixConjugation g.val A ∈ matrixIsometries Q := by
  rw [mem_matrixIsometries_iff] at hA ⊢
  intro v
  rw [matrixConjugation_vector, multiplier_spec, hA, ← multiplier_spec,
    AddEquiv.apply_symm_apply]

theorem matrixIsometries_invariant (Q : QuadraticForm K (Fin d → K))
    (g : similarityPairs Q) :
    (matrixIsometries Q).map (matrixConjugation g.val).toMonoidHom =
      matrixIsometries Q := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact matrixConjugation_mem_isometries Q g B hB
  · intro hA
    refine ⟨matrixConjugation g⁻¹.val A,
      matrixConjugation_mem_isometries Q g⁻¹ A hA, ?_⟩
    change matrixConjugationHom g.val (matrixConjugationHom g.val⁻¹ A) = A
    rw [map_inv]
    exact (matrixConjugationHom g.val).apply_symm_apply A

theorem matrixConjugation_scalar (g : coordinateSemilinearGroup d K) (c : Kˣ) :
    matrixConjugation g (GeneralLinearGroup.scalar (Fin d) c) =
      GeneralLinearGroup.scalar (Fin d) (Units.map g.right.toMonoidHom c) := by
  rw [matrixConjugation_apply]
  change g.left * glFieldEquiv (Fin d) g.right (GeneralLinearGroup.scalar (Fin d) c) *
    g.left⁻¹ = _
  rw [glFieldEquiv_scalar]
  have hc : GeneralLinearGroup.scalar (Fin d) (Units.map g.right.toMonoidHom c) ∈
      Subgroup.center (GL (Fin d) K) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨Units.map g.right.toMonoidHom c, rfl⟩
  rw [Subgroup.mem_center_iff.mp hc g.left, mul_assoc, mul_inv_cancel, mul_one]

@[expose] def matrixScalars (d : ℕ) (K : Type u) [Field K] :
    Subgroup (GL (Fin d) K) := (GeneralLinearGroup.scalar (Fin d)).range

theorem matrixScalars_invariant (g : coordinateSemilinearGroup d K) :
    (matrixScalars d K).map (matrixConjugation g).toMonoidHom =
      matrixScalars d K := by
  ext A
  constructor
  · rintro ⟨B, ⟨c, rfl⟩, rfl⟩
    exact ⟨Units.map g.right.toMonoidHom c, (matrixConjugation_scalar g c).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨GeneralLinearGroup.scalar (Fin d) (Units.map g.right.symm.toMonoidHom c),
      ⟨Units.map g.right.symm.toMonoidHom c, rfl⟩, ?_⟩
    change matrixConjugation g
      (GeneralLinearGroup.scalar (Fin d) (Units.map g.right.symm.toMonoidHom c)) = _
    rw [matrixConjugation_scalar (d := d)]
    congr 1
    apply Units.ext
    exact g.right.apply_symm_apply (c : K)

end CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear

end

namespace CFSG.ComponentClassification.UnbalancedCatalog
open Matrix
open QuadraticMap
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
variable {K : Type} [Field K] {d : ℕ} {Q : QuadraticForm K (Fin d → K)}

public theorem map_mulVec_of_mem {g : GL (Fin d) K} (hg : g ∈ matrixIsometries Q) (x : Fin d → K) :
    Q ((g : Matrix (Fin d) (Fin d) K) *ᵥ x) = Q x :=
  (mem_matrixIsometries_iff Q g).mp hg x

end CFSG.ComponentClassification.UnbalancedCatalog

namespace CFSG.RankThree.PartOne.AUTSL
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open Matrix
variable {K : Type} [Field K] {d : ℕ}

public theorem matrixLinearIso_apply (A : GL (Fin d) K) (v : Fin d → K) :
    matrixLinearIso A v = A.val *ᵥ v := rfl

end CFSG.RankThree.PartOne.AUTSL

namespace CFSG.OddTranspositions.PartFour
open Matrix
open QuadraticMap
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear

public theorem mul_self_eq_one_of_rank_eq_one {K : Type} [Field K] [CharP K 2] {d : ℕ}
    {Q : QuadraticForm K (Fin d → K)} (hQ : Q.polarBilin.Nondegenerate) {s : GL (Fin d) K}
    (hs : s ∈ matrixIsometries Q) (hr : ((s : Matrix (Fin d) (Fin d) K) - 1).rank = 1) :
    s * s = 1 := by
  set S : Matrix (Fin d) (Fin d) K := (s : Matrix (Fin d) (Fin d) K) with hSdef
  have hiso : ∀ x, Q (S *ᵥ x) = Q x := (mem_matrixIsometries_iff Q s).mp hs
  have hpol : ∀ x y, polar Q (S *ᵥ x) (S *ᵥ y) = polar Q x y := fun x y => by
    rw [polar, polar, ← Matrix.mulVec_add, hiso, hiso, hiso]
  rw [← Matrix.finrank_range_mulVecLin] at hr
  obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.mp hr
  set w' : Fin d → K := (w : Fin d → K) with hw'def
  have hw'0 : w' ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hc : ∀ x, ∃ a : K, S *ᵥ x = x + a • w' := by
    intro x
    obtain ⟨a, ha⟩ := hw ⟨_, LinearMap.mem_range_self (S - 1).mulVecLin x⟩
    refine ⟨a, ?_⟩
    have h : a • w' = (S - 1) *ᵥ x := congrArg Subtype.val ha
    rw [h, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hww : polar Q w' w' = 0 := by rw [polar_self, two_nsmul, CharTwo.add_self_eq_zero]
  obtain ⟨μ, hμ⟩ := hc w'
  have hkey : ∀ y, μ * polar Q y w' = 0 := by
    intro y
    obtain ⟨a, ha⟩ := hc y
    have h := hpol y w'
    rw [ha, hμ] at h
    simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, hww,
      smul_eq_mul] at h
    linear_combination h
  have hSw : S *ᵥ w' = w' := by
    by_cases hμ0 : μ = 0
    · rw [hμ, hμ0, zero_smul, add_zero]
    · exfalso
      apply hw'0
      apply hQ.1
      intro y
      rw [polarBilin_apply_apply, polar_comm]
      exact (mul_eq_zero.mp (hkey y)).resolve_left hμ0
  have hSS : ∀ x, S *ᵥ (S *ᵥ x) = x := by
    intro x
    obtain ⟨a, ha⟩ := hc x
    rw [ha, Matrix.mulVec_add, Matrix.mulVec_smul, ha, hSw, add_assoc, ← add_smul,
      CharTwo.add_self_eq_zero, zero_smul, add_zero]
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  exact hSS x

end CFSG.OddTranspositions.PartFour
