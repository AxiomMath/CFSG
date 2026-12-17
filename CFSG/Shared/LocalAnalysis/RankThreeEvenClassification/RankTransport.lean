module

public import CFSG.Open.LocalVocabulary
import CFSG.Assembly.Defs
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
import CFSG.LocalAnalysis.RankThreeEvenClassification.RankTransport
import CFSG.Mathlib.Algebra.Field.ZMod

namespace CFSG.RankThree.PartTwo.Sec4.Item434RemL43

public theorem isElemAbelian_range_mult {ι : Type*} {Y : Type*} [Group Y]
    (f : Multiplicative (ι → ZMod 3) →* Y) : CFSG.Assembly.IsElemAbelian 3 f.range := by
  rw [MonoidHom.range_eq_map]
  exact CFSG.RankThreeEvenClassification.Helpers.isElemAbelian_map 3 f ⊤
    ⟨inferInstance, fun x _ => pow_three_mult x⟩

end CFSG.RankThree.PartTwo.Sec4.Item434RemL43
