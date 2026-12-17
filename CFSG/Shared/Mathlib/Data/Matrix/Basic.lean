module

public import Mathlib.FieldTheory.Finite.GaloisField
import CFSG.Mathlib.Data.Matrix.Basic

namespace CFSG.StandardType.RCKRP

public lemma rckLiftHom_s₁_mul {n f : ℕ} {B : Type} [Group B]
    {s' s₁ : B → GL (Fin n ⊕ Fin n) (GaloisField 2 f)}
    {ε : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)}
    (hform : ∀ b : B, ((s₁ b : GL (Fin n ⊕ Fin n) (GaloisField 2 f)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) =
      ((s' b : GL (Fin n ⊕ Fin n) (GaloisField 2 f)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) * ε + (1 - ε))
    (hε : IsIdempotentElem ε)
    (hεcomm : ∀ b : B, ((s' b : GL (Fin n ⊕ Fin n) (GaloisField 2 f)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) * ε =
      ε * ((s' b : GL (Fin n ⊕ Fin n) (GaloisField 2 f)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)))
    (hs'_mul : ∀ b b' : B, s' (b * b') = s' b * s' b') :
    ∀ b b' : B, s₁ (b * b') = s₁ b * s₁ b' := by
  intro b b'
  apply Units.ext
  rw [Units.val_mul, hform (b * b'), hform b, hform b', hs'_mul b b']
  exact (rckLiftHom_rho_mul hε (hεcomm b) (hεcomm b')).symm

end CFSG.StandardType.RCKRP
