module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Std.Tactic.BVDecide.Normalize.Prop
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import Certificates.Kernel.Misc.Perm.A6
public import CFSG.RankThree.Native.ONTripleA6Inputs
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2

public section

namespace CFSG.RankThree.Native.ONTriple

open Equiv Equiv.Perm

theorem closure_sK_eq_alt :
    Subgroup.closure {g | g ∈ [sK1, sK2]} = alternatingGroup (Fin 6) := by
  have hle : Subgroup.closure {g | g ∈ [sK1, sK2]} ≤ alternatingGroup (Fin 6) := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hg
    rcases hg with rfl | rfl
    · exact Equiv.Perm.mem_alternatingGroup.2 CertificateChecks.KernelMisc.A6.sign_sK.1
    · exact Equiv.Perm.mem_alternatingGroup.2 CertificateChecks.KernelMisc.A6.sign_sK.2
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six, CertificateChecks.KernelMisc.A6.card_closure]

theorem dV_check (j : ℕ) (hj : j < 2) (m : ℕ) (hm : m < 3) : ∀ i < 3, ∀ i' < 3,
    sV j m i' = sV j m i ∨ sV j m i' = cj (sY j) (sV j m i) ∨
      sV j m i' = cj (sY j) (cj (sY j) (sV j m i)) := by
  interval_cases j <;> interval_cases m <;> decide

end CFSG.RankThree.Native.ONTriple
