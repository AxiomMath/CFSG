module

public import CFSG.Monster.Generated.Data
import CFSG.LocalAnalysis.ComponentClassification.SteinbergMGmatInner
import CFSG.Monster.SteinbergMHmatInnerAut
import CFSG.Sporadic.Co2Schreier.FullAut
import CFSG.Sporadic.Schreier.Co1OddInner

namespace CFSG.RankThree.PartOne.SPOR
open CFSG
open CFSG.Monster.Generated (Gmat)

public theorem allInner_Gmat :
    ∀ α : MulAut Gmat, ∃ g : Gmat, α = MulAut.conj g :=
  CFSG.ComponentClassification.BMCase.gmat_automorphisms_inner
    (CFSG.Monster.Existence.Hmat_perfect_and_inner_of_Co1_inner
      (Sporadic.Co1Schreier.full_automorphisms_inner_of_inputs
          Sporadic.Co2Schreier.CTUC_Co2_full_automorphisms_inner)).2

end CFSG.RankThree.PartOne.SPOR
