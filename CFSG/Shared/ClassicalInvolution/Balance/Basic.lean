module

public import CFSG.Foundations.Basic
import CFSG.ClassicalInvolution.Balance.Basic
import CFSG.GroupTheory.LocalCores.Layer.CentralExtension

namespace CFSG.OddStandard.SmallF3.Omega

public theorem isQuasisimple_quotient_oddCore {L : Type} [Group L] [Finite L] (hL : CFSG.IsQuasisimple L) :
    CFSG.IsQuasisimple (L ⧸ oddCore L) := by
  have h' : CFSG.Open.IsQuasisimple L := ⟨hL.1.commutator_eq_top, hL.2.1⟩
  have hO : CFSG.oddCore L ≤ Subgroup.center L :=
    CFSG.ClassicalInvolution.Balance.oddCore_le_center_of_isQuasisimple h'
  exact (CFSG.LocalCores.quasisimple_central_quotient hL (CFSG.oddCore L) hO).1

end CFSG.OddStandard.SmallF3.Omega
