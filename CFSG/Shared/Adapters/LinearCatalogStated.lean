module

public import CFSG.Open.StatedDefs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.Adapters.LinearCatalogStated

namespace CFSG.HardMathSupport.Cooperstein.Coordinator
open CFSG.Quasithin
open CFSG.QuasithinUnique.Setup
open CFSG.Assembly.LowTwoRank
open TauCeti

public theorem statedClassicalModel_PSL_of_lieA {X : Type} [Group X] {r : ℕ} {q : PrimePower}
    (hv : (LieTypeIndex.A r q).Valid) (e : X ≃* (CFSGIndex.lie ⟨.A r q, hv⟩).Group) :
    StatedClassicalModel X .PSL (r + 1) q.p q.exponent :=
  CFSG.Open.StatedAPI.statedClassicalModel_of_mulEquiv_typeA hv e

end CFSG.HardMathSupport.Cooperstein.Coordinator
