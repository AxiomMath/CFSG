module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeSplit

public section

namespace CFSG.StandardType.TablePThreeKG

open CFSG CFSG.Assembly

abbrev PSLg (m : ℕ) (E : Type) [Field E] : Type :=
  LargeEvenProj (LargeEvenSLGroup (Fin m) E)

@[expose] def LinShapeConcl {X : Type} [Group X] (q N : ℕ) (A : Subgroup (MulAut X))
    (J : Subgroup X) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Finite E) (m j : ℕ),
    2 ≤ m ∧ (m = 2 → 4 ≤ Nat.card E) ∧ 1 ≤ j ∧ j ≤ 3 ∧ Nat.card E = q ^ j ∧ j * m ≤ N ∧
    Nonempty (J ⧸ Subgroup.center J ≃* PSLg m E) ∧
    (j = 3 → 3 ∣ q - 1 ∧ N = 3 * m) ∧ (j = 2 → q = 2) ∧
    (m = 3 → (j = 1 ∧ 3 ∣ q - 1 ∨ j = 2) → Subgroup.center J ≠ ⊥) ∧
    (m = 2 → (j = 3 → Nat.card A ≤ 3 ^ 3) ∧ (j ≠ 3 → Nat.card A < 3 ^ 3))

@[expose] def LinJ (J : Type) [Group J] (m : ℕ) (E : Type) [Field E] : Prop :=
  2 ≤ m ∧ (m = 2 → 4 ≤ Nat.card E) ∧ Nonempty (J ⧸ Subgroup.center J ≃* PSLg m E)

end CFSG.StandardType.TablePThreeKG

end

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly
open CFSG.LocalAnalysis.ComponentInitial

public lemma linShape_recipeEquiv_conj
    {K : Type} [Field K] {N : ℕ} {d : GL (Fin N) K} {δ' : MulAut (PSLg N K)}
    (hd : LargeEvenGraphAut (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K))
        (fun h h' => (h' : GL (Fin N) K) = d * h * d⁻¹) δ') :
    MulAut.congr (CFSG.StandardType.TypeA.recipeEquiv N K) δ' =
      LinearFlag.conjAut N K d := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g, rfl⟩ := LinearFlag.proj_surjective N K x
  set h : LargeEvenSLGroup (Fin N) K := (CFSG.StandardType.TypeA.slKerEquiv N K).symm g
  have hg : (CFSG.StandardType.TypeA.slKerEquiv N K) h = g :=
    MulEquiv.apply_symm_apply _ _
  have hmem : d * (h : GL (Fin N) K) * d⁻¹ ∈ LargeEvenSLGroup (Fin N) K := by
    rw [CFSG.StandardType.TypeA.mem_largeEvenSLGroup_iff,
      ← Matrix.GeneralLinearGroup.val_det_apply]
    rw [map_mul, map_mul, map_inv]
    have hdet : Matrix.GeneralLinearGroup.det (h : GL (Fin N) K) = 1 := by
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply,
        CFSG.StandardType.TypeA.mem_largeEvenSLGroup_iff.mp h.2]
      rfl
    rw [hdet, mul_one, mul_inv_cancel]
    rfl
  let h' : LargeEvenSLGroup (Fin N) K := ⟨d * (h : GL (Fin N) K) * d⁻¹, hmem⟩
  have hrel : (h' : GL (Fin N) K) = d * h * d⁻¹ := rfl
  have h1 : δ' (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h) =
      LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h' := hd h h' hrel
  have h2 : (CFSG.StandardType.TypeA.slKerEquiv N K) h' =
      (ComponentClassification.CatalogueBHigherLinearAction.slConjugation N K d)
        ((CFSG.StandardType.TypeA.slKerEquiv N K) h) := by
    apply Subtype.ext
    simp only [CFSG.StandardType.TypeA.coe_slKerEquiv,
      LinearFlag.coe_slConjugation]
    rfl
  have hx : LinearFlag.proj N K g =
      (CFSG.StandardType.TypeA.recipeEquiv N K)
        (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h) := by
    rw [← hg, ← CFSG.StandardType.TypeA.recipeEquiv_mk h]
  rw [hx]
  calc (MulAut.congr (CFSG.StandardType.TypeA.recipeEquiv N K) δ')
        ((CFSG.StandardType.TypeA.recipeEquiv N K)
          (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h))
      = (CFSG.StandardType.TypeA.recipeEquiv N K)
          (δ' (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h)) := by
        simp [MulAut.congr_apply, MulEquiv.trans_apply]
    _ = (CFSG.StandardType.TypeA.recipeEquiv N K)
          (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h') := by rw [h1]
    _ = LinearFlag.proj N K ((CFSG.StandardType.TypeA.slKerEquiv N K) h') :=
        CFSG.StandardType.TypeA.recipeEquiv_mk h'
    _ = LinearFlag.proj N K
          ((ComponentClassification.CatalogueBHigherLinearAction.slConjugation N K d)
            ((CFSG.StandardType.TypeA.slKerEquiv N K) h)) := by rw [h2]
    _ = LinearFlag.conjAut N K d
          (LinearFlag.proj N K ((CFSG.StandardType.TypeA.slKerEquiv N K) h)) :=
        (LinearFlag.conjAut_proj d _).symm
    _ = LinearFlag.conjAut N K d
          ((CFSG.StandardType.TypeA.recipeEquiv N K)
            (LargeEvenProjMk (LargeEvenSLGroup (Fin N) K) h)) := by
        rw [CFSG.StandardType.TypeA.recipeEquiv_mk]

end CFSG.StandardType.TablePThreeKG
