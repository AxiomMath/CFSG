module

public import Mathlib.Algebra.Module.Equiv.Basic
import CFSG.Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO.D4
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem funCongrLeft_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (fun π : Equiv.Perm ι => LinearEquiv.funCongrLeft K K π) := by
  intro π σ h
  have h2 : ∀ j : ι, π.symm j = σ.symm j := by
    intro j
    have h1 : (Pi.single (π.symm j) (1:K) : ι → K) = Pi.single (σ.symm j) 1 := by
      have hh := congrArg (fun e : (ι → K) ≃ₗ[K] (ι → K) => e (Pi.single j 1)) h
      rwa [CFSG.funCongrLeft_single, CFSG.funCongrLeft_single] at hh
    have h3 := congrFun h1 (π.symm j)
    simp only [Pi.single_apply] at h3
    rw [ite_true] at h3
    by_contra hne
    rw [ite_eq_right hne] at h3
    exact one_ne_zero h3
  have hsymm : π.symm = σ.symm := Equiv.ext h2
  simpa using congrArg Equiv.symm hsymm

end CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO.D4
