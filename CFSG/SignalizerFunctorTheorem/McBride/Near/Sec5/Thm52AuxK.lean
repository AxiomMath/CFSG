module

public import CFSG.SignalizerFunctorTheorem.McBride.Prelim.Semisimple

public section

open CFSG.SignalizerFunctorTheorem.Nonsolvable

namespace CFSG.SignalizerFunctorTheorem.McBride.Near.Thm52Aux

variable {G : Type*} [Group G]

theorem le_sol_of_isSubnormal [Finite G] {X U : Subgroup G} (hUX : U ≤ X)
    (hU : (U.subgroupOf X).IsSubnormal) (hs : Group.IsSolvable U) : U ≤ sol X := by
  have hs' : Group.IsSolvable (U.subgroupOf X) :=
    have := hs
    isSolvable_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hUX).symm
  have h := Subgroup.map_mono (f := X.subtype) (le_solvableRadical_of_isSubnormal hU hs')
  rwa [Subgroup.map_subgroupOf_eq_of_le hUX] at h

theorem le_kOf_of_isSubnormal_of_isSolvable [Finite G] {X U : Subgroup G} (hUX : U ≤ X)
    (hU : (U.subgroupOf X).IsSubnormal) (hs : Group.IsSolvable U) : U ≤ kOf X :=
  (le_sol_of_isSubnormal hUX hU hs).trans (sol_le_kOf X)

theorem le_normalizer_iSup {ι : Sort*} {Q : Subgroup G} (K' : ι → Subgroup G)
    (hinv : ∀ i, Q ≤ Subgroup.normalizer (K' i : Set G)) :
    Q ≤ Subgroup.normalizer ((⨆ i, K' i : Subgroup G) : Set G) := by
  have key : ∀ a ∈ Q, ∀ m ∈ (⨆ i, K' i : Subgroup G), a * m * a⁻¹ ∈ (⨆ i, K' i : Subgroup G) := by
    intro a ha m hm
    refine Subgroup.iSup_induction K' (C := fun m => a * m * a⁻¹ ∈ (⨆ i, K' i : Subgroup G)) hm
      (fun i x hx => ?_) (by simp) (fun x y hx hy => ?_)
    · exact Subgroup.mem_iSup_of_mem i ((Subgroup.mem_normalizer_iff.mp (hinv i ha) x).mp hx)
    · rw [show a * (x * y) * a⁻¹ = a * x * a⁻¹ * (a * y * a⁻¹) by group]
      exact mul_mem hx hy
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro m
  refine ⟨key a ha m, fun h => ?_⟩
  simpa [mul_assoc] using key a⁻¹ (inv_mem ha) _ h

end CFSG.SignalizerFunctorTheorem.McBride.Near.Thm52Aux
