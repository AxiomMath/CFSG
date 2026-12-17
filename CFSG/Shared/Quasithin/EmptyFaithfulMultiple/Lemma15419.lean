module

public import CFSG.Quasithin.EmptyFaithfulMultiple.Statements
import CFSG.Quasithin.EmptyFaithfulMultiple.Lemma15419

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L15420
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem eOf_le_baum (T : Subgroup G) : eOf T ≤ baum T := fun _ he =>
  ⟨B6.thompsonJ_le T (eOf_le_centerOf T he).1, Subgroup.mem_centralizer_iff.mpr fun _ hf =>
    (Subgroup.mem_centralizer_iff.mp (eOf_le_centerOf T he).2 _ (eOf_le_centerOf T hf).1)⟩

end CFSG.Quasithin.EmptyFaithfulMultiple.L15420
