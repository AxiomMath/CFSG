module

public import CFSG.LocalAnalysis.EvenSporadicStandard.SolomonRed.Shape
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.EvenSporadicStandard.HSStd.InvCent

open Subgroup

theorem nonempty_mulEquiv_range_conj {A : Type*} [Group A] [IsSimpleGroup A]
    (hnab : ∃ a b : A, a * b ≠ b * a) :
    Nonempty (↥(MulAut.conj : A →* MulAut A).range ≃* A) :=
  ⟨(MonoidHom.ofInjective (conj_injective_of_simple hnab)).symm⟩

end CFSG.EvenSporadicStandard.HSStd.InvCent
