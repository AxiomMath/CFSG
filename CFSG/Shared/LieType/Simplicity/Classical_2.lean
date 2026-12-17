module

public import CFSG.Blueprint.Catalog
public import CFSG.GroupTheory.PCore.Defs
import CFSG.LieType.Simplicity.Classical

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open CFSG.Blueprint
variable {G : Type} [Group G]

public theorem simple_oddCore_of_lieModel [Finite G] {X : Subgroup G}
    {tag : CFSG.Open.StatedLieTag} {n f : ℕ} (hn : n ≠ 0)
    (hm : LieModel (X ⧸ CFSG.oddCore X) tag n 3 f) :
    IsSimpleGroup (X ⧸ CFSG.oddCore X) :=
  (CFSG.LieType.Simplicity.fam_classical_converse (X ⧸ CFSG.oddCore X)
    ⟨tag, n, 3, f, hm.statedClassicalModel_of_ne_zero hn⟩).2.2

end CFSG.OddStandard.SmallF3.Omega
