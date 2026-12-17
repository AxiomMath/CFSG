module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S43BaseDefs
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Quasithin.EmptyFaithful.SzF53BasE

namespace CFSG.Quasithin.F53.Stellmacher.S43.Even.C18
open CosetGeom
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {G : Type} [Group G] {H : Subgroup G} {M : Subgroup G} [Finite G] {β : Geo H M}

omit [Finite G] in
public theorem stab_le_normalizer_Vst (β : Geo H M) :
    stab β ≤ Subgroup.normalizer (Vst β : Set G) :=
  le_normalizer_commutator_of (stab_le_normalizer_Vn β) (le_normalizer_pCoreOf 2 (stab β))

end CFSG.Quasithin.F53.Stellmacher.S43.Even.C18
