module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

namespace CFSG.StandardType

/-- The Coxeter matrix of type `Dₙ` in Bourbaki's numbering of the nodes: Mathlib's
`CartanMatrix.D n` is read through `Fin.rev`. -/
@[expose] def ggCoxeterMatrixD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j =>
    if i = j then 1 else if CartanMatrix.D n i.rev j.rev = 0 then 2 else 3
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply,
      (CartanMatrix.D_isSymm n).apply j.rev i.rev, eq_comm (a := j)]
  diagonal i := by simp
  off_diagonal i j h := by
    simp only [Matrix.of_apply, h, ite_false]
    split_ifs <;> omega

theorem ggCoxeterMatrixD_apply (n : ℕ) (i j : Fin n) :
    ggCoxeterMatrixD n i j =
      if i = j then 1 else if CartanMatrix.D n i.rev j.rev = 0 then 2 else 3 := rfl

end CFSG.StandardType

end

namespace CFSG.StandardType

public theorem ggQ2mcr_D_ne_six (n : ℕ) (u v : Fin n) : ggCoxeterMatrixD n u v ≠ 6 := by
  intro h
  rw [ggCoxeterMatrixD_apply] at h
  split_ifs at h <;> omega

end CFSG.StandardType

namespace CFSG.ClassicalInvolution.PhanDn

public theorem ggCoxeterMatrixD_simplyLaced {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    CFSG.StandardType.ggCoxeterMatrixD n i j = 2 ∨
      CFSG.StandardType.ggCoxeterMatrixD n i j = 3 := by
  rw [CFSG.StandardType.ggCoxeterMatrixD_apply, ite_eq_right hij]
  split_ifs <;> simp

end CFSG.ClassicalInvolution.PhanDn

namespace CFSG.StandardType.GGResIIShape.A5b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 5) i j = (CartanMatrix.A 5) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 5) j i

end CFSG.StandardType.GGResIIShape.A5b0c1

namespace CFSG.StandardType.GGResIIShape.D5b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.D 5) i j = (CartanMatrix.D 5) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.D_isSymm (n := 5)) j i

end CFSG.StandardType.GGResIIShape.D5b0c1

namespace CFSG.StandardType.GGResIIShape.A3b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 3) i j = (CartanMatrix.A 3) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 3) j i

end CFSG.StandardType.GGResIIShape.A3b0c1

namespace CFSG.StandardType.GGResIIShape.A6b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 6) i j = (CartanMatrix.A 6) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 6) j i

end CFSG.StandardType.GGResIIShape.A6b0c1

namespace CFSG.StandardType.GGResIIShape.A7b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 7) i j = (CartanMatrix.A 7) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 7) j i

end CFSG.StandardType.GGResIIShape.A7b0c1

namespace CFSG.StandardType.GGResIIShape.A8b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 8) i j = (CartanMatrix.A 8) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 8) j i

end CFSG.StandardType.GGResIIShape.A8b0c1

namespace CFSG.StandardType.GGResIIShape.D7b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.D 7) i j = (CartanMatrix.D 7) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.D_isSymm (n := 7)) j i

end CFSG.StandardType.GGResIIShape.D7b0c1

namespace CFSG.StandardType.GGResIIShape.A4b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 4) i j = (CartanMatrix.A 4) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 4) j i

end CFSG.StandardType.GGResIIShape.A4b0c1

namespace CFSG.StandardType.GGResIIShape.A2b0c1

public theorem hsymm : ∀ i j, (CartanMatrix.A 2) i j = (CartanMatrix.A 2) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.A_isSymm 2) j i

end CFSG.StandardType.GGResIIShape.A2b0c1
