module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.LocalAnalysis.SectionRank.Ccomm.ElementaryAut
import CFSG.Mathlib.Algebra.Field.ZMod

namespace CFSG.Quasithin.J4Rad

public theorem exists_mulEquiv_GL_of_eight {W : Type*} [Group W] [Finite W]
    (hcomm : ∀ a b : W, a * b = b * a) (hsq : ∀ a : W, a * a = 1) (hcard : Nat.card W = 8) :
    Nonempty (MulAut W ≃* GL (Fin 3) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_of_elementary (p := 2) hcomm
    (fun a => by rw [pow_two]; exact hsq a) (n := 3) (by rw [hcard]; norm_num)
  exact ⟨CFSG.SectionRank.Ccomm.elemAutEquivGL e⟩

end CFSG.Quasithin.J4Rad
