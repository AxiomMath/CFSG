module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic

namespace CFSG.Section10
universe u

/-- Clifford's irreducibility criterion in the semidirect-product form used in
Section 10: an irreducible character of `K` with inertia subgroup `K` induces
irreducibly to `L`. -/
public theorem inducedCF_isIrreducible_of_semidirect_no_nontrivial_complement_fixed
    {L : Type u} [Group L] [Finite L]
    (K W : Subgroup L) [K.Normal]
    (hsemi : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) K W)
    {X : Section1.ClassFunction K}
    (hXirr : Section1.IsIrreducibleCharacterOnGroup X)
    (hnoFix :
      ∀ g : L, g ∈ W → g ≠ 1 →
        Section1.conjugateOnNormal K X g ≠ X) :
    Section1.IsIrreducibleCharacterOnGroup (Section1.inducedCF K X) := by
  rcases hXirr with ⟨n, ρ, hρirr, rfl⟩
  have hXclass : Section1.IsClassFunction ρ.character := by
    intro x g
    simpa [mul_assoc] using Representation.char_conj (ρ := ρ) g x
  have hIeq :
      Section1.inertiaSubgroup K ρ.character = K :=
    inertiaSubgroup_eq_of_semidirect_no_nontrivial_complement_fixed
      K W hsemi hXclass hnoFix
  exact
    Section1.proposition_1_5_b_irreducible_rep_orbit_relIndex_canonical
      K ρ hρirr (by simp [hIeq])

end CFSG.Section10
