module

public import CFSG.LocalAnalysis.ComponentClassification.PerfectAutomorphisms
import CFSG.Mathlib.GroupTheory.Subgroup.Center

namespace CFSG.LocalAnalysis.GLTheoremA.S172A
open CFSG.ComponentClassification.PerfectAutomorphisms
variable {X : Type} [Group X]

public theorem centerQuotientHom_conj_eq_one_iff [Group.IsPerfect X] (g : X) :
    centerQuotientHom X (MulAut.conj g) = 1 ↔ g ∈ Subgroup.center X := by
  rw [← mulAut_conj_eq_one_iff]
  constructor
  · intro h
    apply centerQuotientHom_injective X
    rw [h, map_one]
  · intro h
    rw [h, map_one]

end CFSG.LocalAnalysis.GLTheoremA.S172A
