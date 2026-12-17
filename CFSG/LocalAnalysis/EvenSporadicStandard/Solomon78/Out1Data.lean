module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.Data
public import CFSG.LocalAnalysis.EvenSporadicStandard.HypOne.Generic
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoCo1.HypOnePerfect

public section

namespace CFSG.EvenSporadicStandard.Solomon78

open Subgroup CFSG.Blueprint.NativeSporadic CFSG.ComponentClassification.M12Cover
open CFSG.EvenSporadicStandard.HypOne CFSG.EvenSporadicStandard.TwoCo1.HypOne
open scoped commutatorElement

theorem PerfectInvolutions.transport {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : PerfectInvolutions X) : PerfectInvolutions Y := by
  intro w hw
  have hw' : orderOf (e.symm w) = 2 :=
    (orderOf_injective e.symm.toMonoidHom e.symm.injective w).trans hw
  have h1 := h (e.symm w) hw'
  have hmap : (centralizer ({e.symm w} : Set X)).map e.toMonoidHom ≤
      centralizer ({w} : Set Y) := by
    rintro _ ⟨y, hy, rfl⟩
    refine mem_centralizer_singleton_iff.2 ?_
    rw [commute_iff_eq]
    have hy' : y * e.symm w = e.symm w * y := (mem_centralizer_singleton_iff.1 hy).eq
    simpa using congrArg e.toMonoidHom hy'
  have h2 := mem_map_of_mem e.toMonoidHom h1
  rw [map_commutator] at h2
  have := commutator_mono hmap hmap h2
  simpa using this

theorem mem_commutator_centralizer_of_comm_pair {Y : Type*} [Group Y] {a x y : Y}
    (hx : x * a = a * x) (hy : y * a = a * y) (hxy : x * y = a * (y * x)) :
    a ∈ ⁅centralizer ({a} : Set Y), centralizer ({a} : Set Y)⁆ := by
  have h := commutator_mem_commutator (mem_centralizer_singleton_iff.2 hx)
    (mem_centralizer_singleton_iff.2 hy)
  have e : ⁅x, y⁆ = a := by
    rw [commutatorElement_def]
    calc x * y * x⁻¹ * y⁻¹ = a * (y * x) * x⁻¹ * y⁻¹ := by rw [hxy]
      _ = a := by group
  rwa [e] at h

end CFSG.EvenSporadicStandard.Solomon78
