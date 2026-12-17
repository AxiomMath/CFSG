module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanAlphaThreeLie
import CFSG.HardMathSupport.Lang.AlphaThree.TwistedATwo
import CFSG.HardMathSupport.Lang.AlphaThree.E6
import CFSG.HardMathSupport.Lang.AlphaThree.TwistedE6Final
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.AGLEmbedding

open TauCeti


theorem alphaThreeLieResidual_holds : AlphaThreeLieResidual := by
  refine alphaThreeLieResidual_of_normalizerGen fun ⟨d, hv⟩ hd => ?_
  rcases hd with ⟨r, q, rfl, hr, -, hq⟩ | ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
  · obtain ⟨hp, he⟩ := primePower_card_two hq
    exact CFSG.HardMathSupport.Lang.AlphaThree.liftableNormalizerGen_twistedA_two r q hv hr hp he
  · exact CFSG.HardMathSupport.Lang.AlphaThree.liftableNormalizerGen_E6 q hv hq
  · exact CFSG.HardMathSupport.Lang.AlphaThree.liftableNormalizerGen_twistedE6 q hv hq

end CFSG.AGLEmbedding
