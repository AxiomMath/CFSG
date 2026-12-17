module

public import CFSG.Sporadic.Bridge.Y443Relabel
public import CFSG.Milestones.FAM_M_finiteness
public import CFSG.Milestones.FAM_M_simplicity

public section

namespace CFSG.AGLEmbedding.Norton.OrdinaryProofs

theorem carrier_M_simple :
    IsSimpleGroup (CFSG.Blueprint.NativeSporadic.Carrier .M) := by
  have : IsSimpleGroup CFSG.Open.MonsterY443Derived :=
    CFSG.Milestones.fam_m_simplicity
  exact MulEquiv.isSimpleGroup CFSG.Sporadic.Bridge.Y443.commutatorMulEquiv

end CFSG.AGLEmbedding.Norton.OrdinaryProofs

end
