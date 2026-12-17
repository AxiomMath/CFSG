module

public import CFSG.LocalAnalysis.EvenBN.G2.LocalNDefs
public import CFSG.LocalAnalysis.EvenBN.G2.QFacts
import CFSG.LocalAnalysis.EvenBN.G2.LocalQ55

namespace CFSG.LocalAnalysis.EvenBN.G2.SeriesN2Aux
open Subgroup
open scoped commutatorElement Pointwise MatrixGroups
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {f : ℕ} {t : G} {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem K₂_le_normalizer (hW : CFSG.Walter.WalterOrderForm) (h : Setup G L f t)
    (d : G2Data L K) (hK : Nat.card K = 2 ^ f) (hQ : h.QFacts d) :
    yamadaK₂ d ≤ normalizer (yamadaM₆ d t : Set G) :=
  (commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb) :
      yamadaK₂ d ≤ L ⊓ normalizer (d.Y : Set G)).trans
    (h.normalizer_L_le_yamadaD₇_M₆ hW d hK hQ).2

end CFSG.LocalAnalysis.EvenBN.G2.SeriesN2Aux

namespace CFSG.LocalAnalysis.EvenBN.G2.ProductN2CharAux
open Subgroup
open scoped CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase
open scoped commutatorElement Pointwise MatrixGroups
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {f : ℕ} {t : G} {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem yamadaK₁_le_normalizer_D₇ (hW : CFSG.Walter.WalterOrderForm) (h : Setup G L f t)
    (d : G2Data L K) (hK : Nat.card K = 2 ^ f) (hQ : h.QFacts d) :
    yamadaK₁ d ≤ normalizer (yamadaD₇ d t : Set G) :=
  (commutator_le.2 fun a ha b hb => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb) :
        yamadaK₁ d ≤ L ⊓ normalizer (d.U : Set G)).trans
    (h.normalizer_L_le_yamadaD₇_M₆ hW d hK hQ).1

end CFSG.LocalAnalysis.EvenBN.G2.ProductN2CharAux
