module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Mathlib.Algebra.Group.End

namespace CFSG.LocalAnalysis.GLTheoremA.KDRank3SmallReeMain
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open scoped Pointwise
variable {S : Type} {T : Type} [Group S] [Group T] [Finite S] (e : S ≃* T)

omit [Finite S] in
public theorem congr_mem_inner_iff (f : MulAut S) :
    MulAut.congr e f ∈ CFSG.ComponentClassification.OuterAutomorphisms.inner T ↔
      f ∈ CFSG.ComponentClassification.OuterAutomorphisms.inner S := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨e.symm t, ?_⟩
    apply (MulAut.congr e).injective
    rw [congr_conj', e.apply_symm_apply]
    exact ht
  · rintro ⟨g, rfl⟩
    exact ⟨e g, (congr_conj' e g).symm⟩

end CFSG.LocalAnalysis.GLTheoremA.KDRank3SmallReeMain
