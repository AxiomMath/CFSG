module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpPfCore
import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDiscPf5Hyp

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDisc
set_option linter.unusedSectionVars false
variable {n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R} {t : Y}

public theorem members_sylow_q8 (h : PerpHypS n Y R S t) :
    ∀ M ∈ CoreAssembly.conjClass (tightCore R), ∀ P : Subgroup Y, IsSylow2In P M →
      Nonempty (↥P ≃* QuaternionGroup 2) := by
  have hC := CoreData.of_S h.core
  rintro _ ⟨g', rfl⟩
  apply forall_sylow_iso_of_exists
  obtain ⟨P, hP', ⟨e⟩⟩ := hC.datum.exists_sylow_q8 hC.q8
  exact ⟨conjSub g' P, hP'.conj g', ⟨(Subgroup.equivMapOfInjective P (MulAut.conj g').toMonoidHom
    (MulAut.conj g').injective).symm.trans e⟩⟩

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23
