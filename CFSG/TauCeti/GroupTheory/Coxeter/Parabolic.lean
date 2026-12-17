module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic

/-!
# Supplementary lemmas for `TauCeti.GroupTheory.Coxeter.Parabolic`

Lemmas about notions from `TauCeti.GroupTheory.Coxeter.Parabolic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {ι : Type} {M : CoxeterMatrix ι} {W : Type} [Group W] {cs : CoxeterSystem M W} {J : Set ι} {I : Set ι}

lemma p9uFA_finite_parabolic_of_subset {I J : Set ι} (hIJ : I ⊆ J)
    [Finite (cs.parabolic J)] : Finite (cs.parabolic I) :=
  Finite.of_injective (Subgroup.inclusion (cs.parabolic_mono hIJ))
    (Subgroup.inclusion_injective (cs.parabolic_mono hIJ))

end

end CFSG
