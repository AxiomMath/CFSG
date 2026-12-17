module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
import CFSG.LocalAnalysis.AGLEmbedding.ConjPowInjective

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem injective_map_conj_pow {L : Subgroup G} {t : G} {m : ℕ}
    (hmove : ∀ a : ℕ, 0 < a → a < m → t ^ a ∉ Subgroup.normalizer (L : Set G)) :
    Function.Injective fun i : Fin m => L.map (MulAut.conj (t ^ (i : ℕ))).toMonoidHom :=
  injective_map_conj_pow_of_forall_lt hmove

end CFSG.AGLEmbedding
