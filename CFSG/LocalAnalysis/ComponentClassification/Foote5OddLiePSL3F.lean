module

public import CFSG.ClassicalInvolution.Balance.StrongLocalBalanceLinearBlocks
import CFSG.Mathlib.Order.Hom.PowersetCard

public section

namespace CFSG.ComponentClassification.Foote5.OddLieCore

open CFSG Subgroup Matrix
open CFSG.ClassicalInvolution.Balance.StrongBalance.Linear
open CFSG.ComponentClassification.CatalogueBHigherLinearAction (slConjugation slConjugation_matrix)
open scoped MatrixGroups

variable {k : Type} [Field k] {n : ℕ}

section Finite

variable [Finite k]

section Three

variable (hk : Nat.card k = 3)
include hk

theorem center_mul_self {z : SL(n, k)} (hz : z ∈ center SL(n, k)) : z * z = 1 := by
  obtain ⟨r, hrn, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  apply Subtype.ext
  change (z : Matrix (Fin n) (Fin n) k) * z = 1
  rw [← hr]
  rcases eq_zero_or_one_or_neg_one hk r with h | h | h
  · rw [h] at hrn
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin n)) with h0 | h0
    · ext i
      exact absurd i.2 (by simp at h0; omega)
    · rw [zero_pow h0.ne'] at hrn
      exact absurd hrn zero_ne_one
  · rw [h, map_one, one_mul]
  · rw [h, ← map_mul]
    simp

end Three

theorem isQuasisimple_coordBlockSL_three {J : Finset (Fin n)} (hJ : 3 ≤ J.card) :
    Open.IsQuasisimple (coordBlockSL k J) :=
  Open.IsQuasisimple.of_mulEquiv
    ((MonoidHom.ofInjective (blockSLOn_injective (k := k) J)).trans
      (MulEquiv.subgroupCongr (range_blockSLOn J))).symm
    ((AssemblyBPredicates.isQuasisimple_iff_native _).mpr
      (CatalogueBGeneralLinear.specialLinear_quasisimple J.card k (by omega)
        (Or.inl (by omega)) (Or.inl (by omega))))

theorem isComponentOf_block_centralizer_three (h2 : (2 : k) ≠ 0) {X : Type} [Group X]
    (Ψ : SL(n, k) →* X) (hker : Ψ.ker ≤ center SL(n, k)) (f : X) (σ : Fin n → Bool)
    (hf : ∀ y, f * Ψ y * f⁻¹ = Ψ (slConjugation n k (signGL k σ) y)) (b : Bool)
    (hcard : 3 ≤ (coordSet σ b).card) :
    Open.IsComponentOf ((coordBlockSL k (coordSet σ b)).map Ψ)
      (Ψ.range ⊓ centralizer ({f} : Set X)) := by
  have hQ : Open.IsComponentOf (coordBlockSL k (coordSet σ b))
      (CFSG.ClassicalInvolution.Balance.fixedGroup (slConjugation n k (signGL k σ))) := by
    have hle : coordBlockSL k (coordSet σ b) ≤
        CFSG.ClassicalInvolution.Balance.fixedGroup (slConjugation n k (signGL k σ)) := by
      intro s hs
      rw [CFSG.ClassicalInvolution.Balance.mem_fixedGroup]
      refine slConjugation_diagGL_fixes_coordBlockSL _ ?_ hs
      intro i hi j hj
      rw [mem_coordSet] at hi hj
      rw [hi, hj]
    refine ⟨hle, Quasithin.A3.subnormal_of_normal hle ?_,
      isQuasisimple_coordBlockSL_three hcard⟩
    rw [Subgroup.normal_subgroupOf_iff hle]
    intro s y hs hy
    exact conj_mem_coordBlockSL (compIndicator_comm_of_fixed_signGL h2
      (CFSG.ClassicalInvolution.Balance.mem_fixedGroup.mp hy) b) hs
  have hmain := CFSG.ClassicalInvolution.Balance.isComponentOf_map_centralizer hker 1 f
    (slConjugation n k (signGL k σ)) (fun y => by simpa using hf y) hQ
  have e : (MulAut.conj (1 : SL(n, k))).toMonoidHom = MonoidHom.id _ := by
    ext
    simp
  rwa [e, MonoidHom.comp_id] at hmain

end Finite

@[expose] noncomputable def slFinCongr {a b : ℕ} (h : a = b) : SL(a, k) ≃* SL(b, k) where
  toFun X := ⟨reindexAlgEquiv k k (finCongr h) (X : Matrix (Fin a) (Fin a) k), by
    rw [coe_reindexAlgEquiv, det_reindex_self]
    exact X.2⟩
  invFun X := ⟨reindexAlgEquiv k k (finCongr h.symm) (X : Matrix (Fin b) (Fin b) k), by
    rw [coe_reindexAlgEquiv, det_reindex_self]
    exact X.2⟩
  left_inv X := by
    ext i j
    simp
  right_inv X := by
    ext i j
    simp
  map_mul' X Y := Subtype.ext (map_mul (reindexAlgEquiv k k (finCongr h)) _ _)

theorem slFinCongr_apply {a b : ℕ} (h : a = b) (X : SL(a, k)) (i j : Fin b) :
    ((slFinCongr h X : SL(b, k)) : Matrix (Fin b) (Fin b) k) i j =
      (X : Matrix (Fin a) (Fin a) k) (Fin.cast h.symm i) (Fin.cast h.symm j) := rfl

@[expose] noncomputable def blockTwo (J : Finset (Fin n)) (hJ : J.card = 2) :
    SL(2, k) →* SL(n, k) :=
  (blockSLOn k J).comp (slFinCongr hJ.symm).toMonoidHom

theorem blockTwo_injective (J : Finset (Fin n)) (hJ : J.card = 2) :
    Function.Injective (blockTwo (k := k) J hJ) :=
  (blockSLOn_injective J).comp (slFinCongr hJ.symm).injective

theorem range_blockTwo (J : Finset (Fin n)) (hJ : J.card = 2) :
    (blockTwo (k := k) J hJ).range = coordBlockSL k J := by
  rw [blockTwo, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
    (slFinCongr hJ.symm).surjective, ← MonoidHom.range_eq_map, range_blockSLOn]

@[expose] noncomputable def blockPt (J : Finset (Fin n)) (hJ : J.card = 2) (a : Fin 2) :
    Fin n :=
  (J.equivFin.symm (Fin.cast hJ.symm a)).1

theorem blockPt_mem (J : Finset (Fin n)) (hJ : J.card = 2) (a : Fin 2) :
    blockPt J hJ a ∈ J :=
  (J.equivFin.symm (Fin.cast hJ.symm a)).2

theorem blockPt_injective (J : Finset (Fin n)) (hJ : J.card = 2) :
    Function.Injective (blockPt J hJ) := by
  intro a b h
  have h1 : J.equivFin.symm (Fin.cast hJ.symm a) = J.equivFin.symm (Fin.cast hJ.symm b) :=
    Subtype.ext h
  have h2 := J.equivFin.symm.injective h1
  exact Fin.cast_injective _ h2

theorem eq_blockPt_of_mem (J : Finset (Fin n)) (hJ : J.card = 2) {c : Fin n} (hc : c ∈ J) :
    c = blockPt J hJ 0 ∨ c = blockPt J hJ 1 := by
  have hca : c = blockPt J hJ (Fin.cast hJ (J.equivFin ⟨c, hc⟩)) := by
    simp [blockPt]
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (Fin.cast hJ (J.equivFin ⟨c, hc⟩)) with h | h
  · left
    calc c = blockPt J hJ (Fin.cast hJ (J.equivFin ⟨c, hc⟩)) := hca
      _ = blockPt J hJ 0 := by rw [h]
  · right
    calc c = blockPt J hJ (Fin.cast hJ (J.equivFin ⟨c, hc⟩)) := hca
      _ = blockPt J hJ 1 := by rw [h]

theorem blockTwo_apply_pt (J : Finset (Fin n)) (hJ : J.card = 2) (X : SL(2, k)) (a b : Fin 2) :
    ((blockTwo J hJ X : SL(n, k)) : Matrix (Fin n) (Fin n) k) (blockPt J hJ a) (blockPt J hJ b) =
      (X : Matrix (Fin 2) (Fin 2) k) a b := by
  change blockOn k J _ _ _ = _
  rw [blockOn_apply_mem J _ (blockPt_mem J hJ a) (blockPt_mem J hJ b)]
  change ((slFinCongr hJ.symm X : SL(J.card, k)) : Matrix (Fin J.card) (Fin J.card) k) _ _ = _
  rw [slFinCongr_apply]
  simp [blockPt]

theorem blockTwo_apply_not_mem (J : Finset (Fin n)) (hJ : J.card = 2) (X : SL(2, k))
    {c d : Fin n} (hcd : c ∉ J ∨ d ∉ J) :
    ((blockTwo J hJ X : SL(n, k)) : Matrix (Fin n) (Fin n) k) c d = if c = d then 1 else 0 :=
  blockOn_apply_not_mem J _ hcd

end CFSG.ComponentClassification.Foote5.OddLieCore
