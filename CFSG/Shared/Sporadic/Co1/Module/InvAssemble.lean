module

public import CFSG.Sporadic.Co1.Module.InvRepsBase
import CFSG.Monster.B.TwoA.Census.LatticeInv
import CFSG.Sporadic.Co1.Module.InvAssemble
import CFSG.Sporadic.Co1.Module.InvClass

namespace CFSG.Monster.GMS.S365
open CFSG.Blueprint.NativeSporadic
open CFSG.Monster.B.TwoA.Census
open scoped Matrix
open CFSG.Sporadic.Co1.Module (RepFacts rep_facts exists_conj_three_of_chevalley matHom countsOK_facts repOK_facts orderOf_eq_of_orderIs rowsSA v₂)

public theorem co1_classes :
    ∃ sA sB sC : Co1, RepFacts sA sB sC ∧
    ∀ s : Co1, orderOf s = 2 → IsConj s sA ∨ IsConj s sB ∨ IsConj s sC := by
  obtain ⟨sA, sB, sC, hrep⟩ := rep_facts
  obtain ⟨-, -, hmem, hcls, -⟩ := lattice_quotient_three_involution_classes
  obtain ⟨c, hc⟩ := exists_conj_three_of_chevalley monoN hmem hcls
  exact ⟨sA, sB, sC, hrep, co1Inv_classes hrep c hc⟩

end CFSG.Monster.GMS.S365
