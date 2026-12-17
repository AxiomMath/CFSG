module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X7Iso

public section

namespace CFSG.HardMathSupport.U4FF

namespace ClassFinal

open CFSG.QuasithinUnique.Setup.X7 (matRep MatIso matIso_of_reindex)

section Conj

variable {G : Type} [Group G] {E : Type} [Field E] {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem exists_conj_of_single (R₁ : G →* Matrix κ κ E) (R₂ : G →* Matrix (Fin m) (Fin m) E)
    (A : G → Matrix (Fin m) (Fin m) E) (Φ : (matRep R₁).Equiv (matRep R₂)) (e : κ ≃ Fin m)
    (P' : GL (Fin m) E)
    (hP' : ∀ g, (P' : Matrix (Fin m) (Fin m) E) * Matrix.reindex e e (R₁ g) =
      A g * (P' : Matrix (Fin m) (Fin m) E)) :
    ∃ P : GL (Fin m) E, ∀ g, (P : Matrix (Fin m) (Fin m) E) * R₂ g =
      A g * (P : Matrix (Fin m) (Fin m) E) := by
  classical
  obtain ⟨P₁, Q₁, h₁⟩ := MatIso.exists_of_equiv Φ
  let φ := Matrix.reindexAlgEquiv E E e
  let R₁' : G →* Matrix (Fin m) (Fin m) E :=
    { toFun := fun g => φ (R₁ g)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun g h => by rw [map_mul, map_mul] }
  have hperm : MatIso R₁ R₁' (CFSG.QuasithinUnique.Setup.X7.permMat E e)
      (CFSG.QuasithinUnique.Setup.X7.permMat E e.symm) :=
    matIso_of_reindex e (fun g x' x => by
      simp [R₁', φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply])
  have t1 := h₁.symm.trans hperm
  have hPinv : (P' : Matrix (Fin m) (Fin m) E) * ((P'⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E)
      = 1 := Units.mul_inv P'
  have hPinv' : ((P'⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) * (P' : Matrix (Fin m) (Fin m) E)
      = 1 := Units.inv_mul P'
  refine ⟨⟨(P' : Matrix (Fin m) (Fin m) E) * (CFSG.QuasithinUnique.Setup.X7.permMat E e * Q₁),
    (P₁ * CFSG.QuasithinUnique.Setup.X7.permMat E e.symm) *
      ((P'⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E), ?_, ?_⟩, fun g => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFSG.QuasithinUnique.Setup.X7.permMat E e * Q₁),
      t1.mul_inv, Matrix.one_mul, hPinv]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((P'⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E),
      hPinv', Matrix.one_mul, t1.inv_mul]
  · show (P' : Matrix (Fin m) (Fin m) E) * (CFSG.QuasithinUnique.Setup.X7.permMat E e * Q₁) * R₂ g =
      A g * ((P' : Matrix (Fin m) (Fin m) E) * (CFSG.QuasithinUnique.Setup.X7.permMat E e * Q₁))
    have h2 := t1.comm g
    have h3 : (P' : Matrix (Fin m) (Fin m) E) * R₁' g = A g * (P' : Matrix (Fin m) (Fin m) E) :=
      hP' g
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h3, Matrix.mul_assoc]

end Conj

end ClassFinal

end CFSG.HardMathSupport.U4FF
