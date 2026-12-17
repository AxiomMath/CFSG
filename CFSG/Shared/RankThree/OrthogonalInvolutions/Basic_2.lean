module

public import CFSG.ClassicalGroups.Orthogonal.Eichler
public import CFSG.RankThree.OrthogonalInvolutions.Basic
import CFSG.ClassicalGroups.Orthogonal.Hyperbolic

namespace CFSG.ClassicalGroups.Orthogonal
open Module
open QuadraticMap
open CFSG.RankThree.OrthogonalInvolutions
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem span_le_commSpace_eichler [FiniteDimensional K V] (hQ : (polarBilin Q).Nondegenerate)
    {u w : V} (hu : Q u = 0) (hw : polar Q u w = 0) (hli : LinearIndependent K ![u, w]) :
    Submodule.span K {u, w} ≤ commSpace (eichler Q u w) := by
  obtain ⟨g, hg⟩ := exists_dual_family hQ hli
  have h00 : polar Q u (g 0) = 1 := by simpa using hg 0 0
  have h01 : polar Q u (g 1) = 0 := by simpa using hg 0 1
  have h10 : polar Q w (g 0) = 0 := by simpa using hg 1 0
  have h11 : polar Q w (g 1) = 1 := by simpa using hg 1 1
  have hu1 : u ∈ commSpace (eichler Q u w) := by
    have hmem := sub_mem_commSpace (eichler Q u w) (g 1)
    rw [eichler_apply hu hw, polar_comm Q (g 1) u, polar_comm Q (g 1) w, h01, h11] at hmem
    have e : g 1 + (0 : K) • w - (1 + Q w * 0) • u - g 1 = -u := by module
    rw [e] at hmem
    simpa using Submodule.neg_mem _ hmem
  have hw1 : w ∈ commSpace (eichler Q u w) := by
    have hmem := sub_mem_commSpace (eichler Q u w) (g 0)
    rw [eichler_apply hu hw, polar_comm Q (g 0) u, polar_comm Q (g 0) w, h00, h10] at hmem
    have e : g 0 + (1 : K) • w - (0 + Q w * 1) • u - g 0 = w - Q w • u := by module
    rw [e] at hmem
    have := Submodule.add_mem _ hmem (Submodule.smul_mem _ (Q w) hu1)
    simpa using this
  refine Submodule.span_le.mpr ?_
  rintro z (rfl | rfl)
  · exact hu1
  · exact hw1

end CFSG.ClassicalGroups.Orthogonal
