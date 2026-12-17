module

public import CFSG.LocalAnalysis.StandardType.FF81.RootFusionLinDefs
public import CFSG.LocalAnalysis.StandardType.GGInvolutionClassSL
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.StandardType.FF81.RootFusionLin

open Matrix

@[expose] noncomputable def jN (N r : ℕ) : GL (Fin N) (ZMod 2) :=
  Matrix.SpecialLinearGroup.toGL (CFSG.StandardType.ggInvSL N r (ZMod 2))

theorem nonempty_mulEquiv_gl_of_sl {X : Type*} [Group X] {n : ℕ}
    (h : Nonempty (X ≃* Matrix.SpecialLinearGroup (Fin n) (ZMod 2))) :
    Nonempty (X ≃* GL (Fin n) (ZMod 2)) := by
  obtain ⟨e⟩ := h
  exact ⟨e.trans (MulEquiv.ofBijective _ (toGL_bijective n))⟩

theorem exists_isConj_jN (N : ℕ) (x : GL (Fin N) (ZMod 2)) (hx : orderOf x = 2) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * r ≤ N ∧ IsConj (jN N r) x := by
  obtain ⟨u, hu⟩ := (toGL_bijective N).2 x
  have hu2 : orderOf u = 2 := by
    have h := orderOf_injective (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup (Fin N) (ZMod 2) →* GL (Fin N) (ZMod 2))
      (toGL_bijective N).1 u
    rw [hu] at h
    exact h.symm.trans hx
  obtain ⟨l, hl1, hl2, a, rfl⟩ := CFSG.StandardType.ggSLInvolutionClassInput (ZMod 2) N u hu2
  refine ⟨l, hl1, hl2, ?_⟩
  rw [isConj_iff]
  refine ⟨Matrix.SpecialLinearGroup.toGL a, ?_⟩
  rw [← hu]
  simp [jN]

theorem nonempty_mulEquiv_cent (N r : ℕ) (h : 2 * r ≤ N) :
    Nonempty (Cent r (N - 2 * r) ≃*
      Subgroup.centralizer ({jN N r} : Set (GL (Fin N) (ZMod 2)))) := by
  let e : BlkIdx r (N - 2 * r) ≃ Fin N :=
    (Equiv.sumComm (Fin r) (Fin (N - 2*r) ⊕ Fin r)).trans
      ((Equiv.sumCongr
          ((Equiv.sumComm (Fin (N - 2*r)) (Fin r)).trans
            finSumFinEquiv)
          (Equiv.refl (Fin r))).trans
        (finSumFinEquiv.trans (finCongr (by omega))))
  have h1 : ∀ i : Fin r, e (.inl i) = (⟨N - r + i.1, by omega⟩ : Fin N) := by
    intro i
    simp [e]
    ext; simp; omega
  have h2 : ∀ j : Fin (N - 2*r), e (.inr (.inl j)) = (⟨r + j.1, by omega⟩ : Fin N) := by
    intro j
    simp [e]
    ext; simp
  have h3 : ∀ i : Fin r, e (.inr (.inr i)) = (⟨i.1, by omega⟩ : Fin N) := by
    intro i
    simp [e]
    ext; simp
  have hmat : (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) e)
      (jGL r (N - 2*r) : Matrix (BlkIdx r (N-2*r)) (BlkIdx r (N-2*r)) (ZMod 2)) =
      (jN N r : Matrix (Fin N) (Fin N) (ZMod 2)) := by
    ext a b
    obtain ⟨a', rfl⟩ := e.surjective a
    obtain ⟨b', rfl⟩ := e.surjective b
    rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a' with i | i | i <;> rcases b' with j | j | j <;>
      simp only [jGL, uGL, uMat, blk, Matrix.of_apply, jN,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, CFSG.StandardType.coe_ggInvSL,
        ggInvMatrix, ggInvNil_apply, Matrix.add_apply, Matrix.one_apply, h1, h2, h3]
    all_goals (split_ifs <;> simp_all <;> omega)
  let Φ : GL (BlkIdx r (N - 2*r)) (ZMod 2) ≃* GL (Fin N) (ZMod 2) :=
    Units.mapEquiv (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) e)
  have hΦ : Φ (jGL r (N - 2*r)) = jN N r := by
    apply Units.ext
    simp only [Φ, Units.coe_mapEquiv]
    exact hmat
  have hcent : (Cent r (N - 2*r)).map (Φ : GL (BlkIdx r (N-2*r)) (ZMod 2) →*
        GL (Fin N) (ZMod 2)) =
      Subgroup.centralizer ({jN N r} : Set (GL (Fin N) (ZMod 2))) := by
    rw [show Cent r (N - 2*r) = Subgroup.centralizer {jGL r (N - 2*r)} from rfl]
    rw [inv_map_centralizer Φ (jGL r (N - 2*r)), hΦ]
  exact ⟨(Φ.subgroupMap (Cent r (N - 2*r))).trans (MulEquiv.subgroupCongr hcent)⟩

theorem nonempty_mulEquiv_cent_of_isConj (N r : ℕ) (h : 2 * r ≤ N)
    {z : GL (Fin N) (ZMod 2)} (hz : IsConj (jN N r) z) :
    Nonempty (Cent r (N - 2 * r) ≃* Subgroup.centralizer ({z} : Set (GL (Fin N) (ZMod 2)))) := by
  obtain ⟨e₁⟩ := nonempty_mulEquiv_cent N r h
  obtain ⟨e₂⟩ := nonempty_centralizer_mulEquiv_of_isConj hz
  exact ⟨e₁.trans e₂⟩

end CFSG.StandardType.FF81.RootFusionLin

end
