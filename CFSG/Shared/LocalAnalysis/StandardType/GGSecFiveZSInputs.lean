module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveZSInputs
import CFSG.Mathlib.RingTheory.Polynomial.Dickson

namespace CFSG.StandardType

public lemma l05nK42_permMap_mul
    {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) V) (σ τ : Equiv.Perm (Fin n)) :
    ZS.permMap p b (σ * τ) = ZS.permMap p b σ * ZS.permMap p b τ := by
  apply l6km_ext_basis (b := b)
  intro k
  rw [mul_apply_eq_comp, l05nK42_permMap_apply, l05nK42_permMap_apply, l05nK42_permMap_apply,
    Equiv.Perm.mul_apply]

end CFSG.StandardType
