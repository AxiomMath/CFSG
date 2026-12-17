module

public import CFSG.LocalAnalysis.QuasithinUnique.BenderInterfaces
import CFSG.LocalAnalysis.QuasithinUnique.CharTwoOfNoComponent

namespace CFSG.Quasithin.H13.Sec1216Gen
open CFSG.QuasithinUnique
open scoped IsMulCommutative commutatorElement Matrix
variable {G : Type} [Group G]

public theorem charTwo_of_no_component [Finite G] {X : Subgroup G}
    (hE : ∀ K : Subgroup G, ¬ IsComponentIn K X) (hodd : oddCoreIn X = ⊥) : CharTwo X :=
  CFSG.QuasithinUnique.charTwo_of_forall_not_isComponentIn hE hodd

end CFSG.Quasithin.H13.Sec1216Gen
