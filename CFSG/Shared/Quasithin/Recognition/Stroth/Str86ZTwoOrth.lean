module

public import CFSG.Quasithin.Recognition.Stroth.Str86ZTwoOrth
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.Quasithin.Stroth
open CFSG.Quasithin
open CFSG.LieType.BorelTits
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem lemmaF_P2_le_normalizer_u3H {L1 L2 S : Subgroup G} (hF : F112Hyp L1 L2 S) :
    P2 L1 L2 S ≤ Subgroup.normalizer (u3H L1 L2 S : Set G) :=
  le_normalizer_sup' (sup_le Subgroup.le_normalizer (lemmaF_bigB_le_normalizer_L2 hF))
    (le_normalizer_pCoreOf 2 (P2 L1 L2 S))

end CFSG.Quasithin.Stroth
