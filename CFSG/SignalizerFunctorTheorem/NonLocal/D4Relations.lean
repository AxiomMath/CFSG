module

public import CFSG.LieType.Chevalley.EvenTrialityTraceCommutators

public noncomputable section

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open scoped commutatorElement

namespace CFSG.SignalizerFunctorTheorem.NonLocal

section Pairs

variable {K : Type} [Field K]

theorem commute_of_d4CommB_nc {α β : Fin TwistTag.D4.tag.rank → ℤ} (h : d4CommB α β = true)
    (s t : K) : Commute (pinnedX TwistTag.D4.tag K α s) (pinnedX TwistTag.D4.tag K β t) := by
  simp only [d4CommB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hα, hβ⟩, hne⟩, hne'⟩, hn⟩ := h
  have hn' : ¬IsRoot TwistTag.D4.tag (α + β) := fun hr => by
    rw [← d4IsRootB_iff, hn] at hr
    exact Bool.false_ne_true hr
  exact (simply_laced_root_commutator_unit TwistTag.D4.tag (Or.inl rfl) (d4IsRootB_iff.1 hα)
    (d4IsRootB_iff.1 hβ) hne hne').2 hn' K _ (mem_rootSubgroup.2 ⟨s, rfl⟩) _
    (mem_rootSubgroup.2 ⟨t, rfl⟩)

end Pairs

section OrbitProducts

variable {K : Type} [Field K] [CharP K 2]


end OrbitProducts

section Main

variable {K : Type} [Field K] [CharP K 2]


omit [CharP K 2] in
theorem commute_trialityOrbit_nc
    {p : Fin 6 × Fin 6} (hp : p ∈ trialityCommPairs)
    {g g' : ModGL TwistTag.D4.tag K}
    (hg : g ∈ rootSpan TwistTag.D4.tag K (trialityOrbit p.1 : Set (Fin TwistTag.D4.tag.rank → ℤ)))
    (hg' : g' ∈ rootSpan TwistTag.D4.tag K
      (trialityOrbit p.2 : Set (Fin TwistTag.D4.tag.rank → ℤ))) : Commute g g' :=
  commute_of_mem_rootSpan (fun α hα β hβ s t =>
    commute_of_d4CommB_nc (trialityOrbit_comm p hp α hα β hβ) s t) hg hg'



end Main

end CFSG.SignalizerFunctorTheorem.NonLocal
