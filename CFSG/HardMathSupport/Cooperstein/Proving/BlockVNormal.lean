module

public import CFSG.HardMathSupport.Cooperstein.Coordinator.Star

public section

namespace CFSG.HardMathSupport.Cooperstein.Proving

open CFSG.AGLEmbedding (blockV)
open scoped commutatorElement

variable {G : Type} [Group G]

theorem le_normalizer_blockV (S L : Subgroup G) :
    S ≤ Subgroup.normalizer ((blockV S L : Subgroup G) : Set G) :=
  fun _ hs =>
    CFSG.HardMathSupport.Cooperstein.Coordinator.sup_le_normalizer_blockV S L
      ((le_sup_right : S ≤ L ⊔ S) hs)

end CFSG.HardMathSupport.Cooperstein.Proving

end
