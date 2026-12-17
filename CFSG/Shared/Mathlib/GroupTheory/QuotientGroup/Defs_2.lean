module

public import Mathlib.GroupTheory.QuotientGroup.Defs

namespace CFSG.GH74.GLS.SP.UnHeisSub
variable {U : Type*} [Group U] {X₂ : Subgroup U}

public theorem mk_mul_of_mem [X₂.Normal] {b : U} (hb : b ∈ X₂) (z : U) :
    ((b * z : U) : U ⧸ X₂) = (z : U ⧸ X₂) := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff b).2 hb, one_mul]

end CFSG.GH74.GLS.SP.UnHeisSub

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.PerfectCentral
variable {Γ : Type*} [Group Γ]

public theorem mk'_eq_one_iff {Z : Subgroup Γ} [Z.Normal] {x : Γ} :
    QuotientGroup.mk' Z x = 1 ↔ x ∈ Z := by
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.PerfectCentral

namespace CFSG.LocalAnalysis.GLTheoremA.I113

public theorem mk'_eq_one_iff {Y : Type*} [Group Y] (N : Subgroup Y) [N.Normal] (y : Y) :
    QuotientGroup.mk' N y = 1 ↔ y ∈ N := QuotientGroup.eq_one_iff y

end CFSG.LocalAnalysis.GLTheoremA.I113
