module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.Perm.Sign

namespace CFSG.OddStandard.SmallF3.Omega

public lemma alt_two_transitive (i j a b : Fin 5) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ ∈ alternatingGroup (Fin 5), σ i = a ∧ σ j = b := by
  obtain ⟨σ, hσ, hσa, hσb⟩ := exists_even_perm_pair i j a b hij hab
  exact ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hσ, hσa, hσb⟩

end CFSG.OddStandard.SmallF3.Omega
